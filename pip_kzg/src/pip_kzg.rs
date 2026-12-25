//! PIP_KZG (Protocol 6 in Appendix C):
//! Shred-to-shine instantiation of PIP with multilinear KZG (mKZG).
//!
//! Splits a `mu`-variable multilinear polynomial of size `N = 2^mu` into
//! `ell = 2^{log_l}` sub-polynomials of size `m = N / ell` (`sub_nv = mu - log_l` variables),
//! reducing the SRS size by a factor of `ell` (16x for the paper's default `ell = 16`, `log_l = 4`)
//! and shifting opening work from an `O(N)` G1 MSM to an `O(N)` field linear combination plus
//! an `O(m)` G1 MSM.

use crate::mkzg::{Commitment, MultilinearKzgPCS, MultilinearKzgProof};
use crate::srs::{
    eq_tensor, MultilinearProverParam, MultilinearUniversalParams, MultilinearVerifierParam,
};
use ark_ec::{pairing::Pairing, scalar_mul::variable_base::VariableBaseMSM, CurveGroup};
use ark_ff::Zero;
use ark_poly::DenseMultilinearExtension;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::rand::Rng;
use core::marker::PhantomData;

/// Default `log2(ell) = 4` (`ell = 16` shards), matching Appendix C.2 of the paper.
pub const DEFAULT_LOG_SHARDS: usize = 4;

/// Commitment for PIP_KZG: `ell` sub-commitments `(C_1, ..., C_ell)`.
#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Debug, PartialEq, Eq)]
pub struct PipKzgCommitment<E: Pairing> {
    pub sub_commitments: Vec<Commitment<E>>,
}

/// Evaluation proof for PIP_KZG (Protocol 6).
#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Debug, PartialEq, Eq)]
pub struct PipKzgProof<E: Pairing> {
    pub sub_proof: MultilinearKzgProof<E>,
}

impl<E: Pairing> PipKzgProof<E> {
    /// Total opening communication size in bytes as in Protocol 6 Step 1 & Step 3:
    /// `ell` sub-commitments `C_1, ..., C_ell` plus `log m` opening proof G1 elements.
    pub fn total_proof_size_bytes(&self, commitment: &PipKzgCommitment<E>) -> usize {
        (self.sub_proof.proofs.len() + commitment.sub_commitments.len())
            * core::mem::size_of::<E::G1Affine>()
    }
}

/// PIP_KZG polynomial commitment scheme (Protocol 6).
pub struct PipKzgPCS<E: Pairing> {
    _phantom: PhantomData<E>,
}

impl<E: Pairing> PipKzgPCS<E> {
    /// Generate SRS for a `num_vars`-variable polynomial split into `2^{log_shards}` shards.
    /// Only requires an mKZG SRS for `sub_nv = num_vars - log_shards` variables (`2^{log_shards}`x smaller).
    pub fn gen_srs_for_testing<R: Rng>(
        rng: &mut R,
        num_vars: usize,
        log_shards: usize,
    ) -> Result<MultilinearUniversalParams<E>, String> {
        if num_vars <= log_shards {
            return Err(format!(
                "num_vars ({}) must be greater than log_shards ({})",
                num_vars, log_shards
            ));
        }
        MultilinearKzgPCS::<E>::gen_srs_for_testing(rng, num_vars - log_shards)
    }

    /// Trim SRS for `num_vars` variables with `2^{log_shards}` shards.
    pub fn trim(
        srs: &MultilinearUniversalParams<E>,
        num_vars: usize,
        log_shards: usize,
    ) -> Result<(MultilinearProverParam<E>, MultilinearVerifierParam<E>), String> {
        if num_vars <= log_shards {
            return Err(format!(
                "num_vars ({}) must be greater than log_shards ({})",
                num_vars, log_shards
            ));
        }
        MultilinearKzgPCS::<E>::trim(srs, num_vars - log_shards)
    }

    /// Commit to a `num_vars`-variable multilinear polynomial by shredding it into
    /// `ell = 2^{log_shards}` sub-polynomials of size `m = 2^{num_vars - log_shards}`
    /// and committing to each with the size-`m` mKZG SRS.
    pub fn commit(
        ck: &MultilinearProverParam<E>,
        poly: &DenseMultilinearExtension<E::ScalarField>,
        log_shards: usize,
    ) -> Result<PipKzgCommitment<E>, String> {
        if poly.num_vars <= log_shards {
            return Err(format!(
                "poly.num_vars ({}) must exceed log_shards ({})",
                poly.num_vars, log_shards
            ));
        }
        let sub_nv = poly.num_vars - log_shards;
        let num_shards = 1usize << log_shards;
        let shard_size = 1usize << sub_nv;

        let mut sub_commitments = Vec::with_capacity(num_shards);
        for j in 0..num_shards {
            let chunk = &poly.evaluations[j * shard_size..(j + 1) * shard_size];
            let sub_poly = DenseMultilinearExtension::from_evaluations_slice(sub_nv, chunk);
            sub_commitments.push(MultilinearKzgPCS::commit(ck, &sub_poly)?);
        }

        Ok(PipKzgCommitment { sub_commitments })
    }

    /// Open `poly` at `point` (Protocol 6):
    /// 1. Compute `w = eq_tensor(x_high)` of length `ell = 2^{log_shards}`.
    /// 2. Form the virtual size-`m` polynomial `f' = \sum_{j=0}^{ell-1} w_j * f_j` in `O(N)` field ops.
    /// 3. Run `mKZG::open` on `f'` at `x_low` in `O(m)` G1 group ops.
    pub fn open(
        ck: &MultilinearProverParam<E>,
        poly: &DenseMultilinearExtension<E::ScalarField>,
        point: &[E::ScalarField],
        log_shards: usize,
    ) -> Result<(PipKzgProof<E>, E::ScalarField), String> {
        if poly.num_vars != point.len() {
            return Err(format!(
                "poly.num_vars ({}) does not match point.len() ({})",
                poly.num_vars,
                point.len()
            ));
        }
        if poly.num_vars <= log_shards {
            return Err(format!(
                "poly.num_vars ({}) must exceed log_shards ({})",
                poly.num_vars, log_shards
            ));
        }

        let sub_nv = poly.num_vars - log_shards;
        let num_shards = 1usize << log_shards;
        let shard_size = 1usize << sub_nv;

        let x_low = &point[..sub_nv];
        let x_high = &point[sub_nv..];
        let w = eq_tensor(x_high);

        // Virtual combined polynomial f' = sum_j w_j * f_j
        let mut combined_evals = vec![E::ScalarField::zero(); shard_size];
        for (j, &wj) in w.iter().enumerate().take(num_shards) {
            let chunk = &poly.evaluations[j * shard_size..(j + 1) * shard_size];
            for (acc, &val) in combined_evals.iter_mut().zip(chunk.iter()) {
                *acc += wj * val;
            }
        }

        let virtual_poly = DenseMultilinearExtension::from_evaluations_vec(sub_nv, combined_evals);
        let (sub_proof, eval) = MultilinearKzgPCS::open(ck, &virtual_poly, x_low)?;
        Ok((PipKzgProof { sub_proof }, eval))
    }

    /// Verify opening of `commitment` at `point` to `value` (Protocol 6):
    /// 1. Compute `w = eq_tensor(x_high)` and homomorphically combine `C' = \sum_j w_j * C_j`.
    /// 2. Run `mKZG::verify(vk, C', x_low, value, sub_proof)`.
    pub fn verify(
        vk: &MultilinearVerifierParam<E>,
        commitment: &PipKzgCommitment<E>,
        point: &[E::ScalarField],
        value: &E::ScalarField,
        proof: &PipKzgProof<E>,
        log_shards: usize,
    ) -> Result<bool, String> {
        if point.len() <= log_shards {
            return Err(format!(
                "point.len() ({}) must exceed log_shards ({})",
                point.len(),
                log_shards
            ));
        }
        let num_shards = 1usize << log_shards;
        if commitment.sub_commitments.len() != num_shards {
            return Err(format!(
                "expected {} sub-commitments, got {}",
                num_shards,
                commitment.sub_commitments.len()
            ));
        }

        let sub_nv = point.len() - log_shards;
        let x_low = &point[..sub_nv];
        let x_high = &point[sub_nv..];
        let w = eq_tensor(x_high);

        let bases: Vec<E::G1Affine> = commitment.sub_commitments.iter().map(|c| c.0).collect();
        let combined_comm = Commitment(E::G1::msm_unchecked(&bases, &w).into_affine());

        MultilinearKzgPCS::verify(vk, &combined_comm, x_low, value, &proof.sub_proof)
    }
}
