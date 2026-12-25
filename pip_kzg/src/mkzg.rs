//! Self-contained multilinear KZG (mKZG) polynomial commitment scheme.

use crate::srs::{MultilinearProverParam, MultilinearUniversalParams, MultilinearVerifierParam};
use ark_ec::{
    pairing::Pairing,
    scalar_mul::{fixed_base::FixedBase, variable_base::VariableBaseMSM},
    AffineRepr, CurveGroup,
};
use ark_ff::{One, PrimeField, Zero};
use ark_poly::{DenseMultilinearExtension, MultilinearExtension};
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::rand::Rng;
use core::marker::PhantomData;
use core::ops::Mul;

#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Copy, Debug, PartialEq, Eq)]
pub struct Commitment<E: Pairing>(pub E::G1Affine);

#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Debug, PartialEq, Eq)]
pub struct MultilinearKzgProof<E: Pairing> {
    pub proofs: Vec<E::G1Affine>,
}

impl<E: Pairing> MultilinearKzgProof<E> {
    pub fn proof_size_bytes(&self) -> usize {
        self.proofs.len() * core::mem::size_of::<E::G1Affine>()
    }
}

/// Multilinear KZG PCS (PST13 / HyperPlonk).
pub struct MultilinearKzgPCS<E: Pairing> {
    _phantom: PhantomData<E>,
}

impl<E: Pairing> MultilinearKzgPCS<E> {
    pub fn gen_srs_for_testing<R: Rng>(
        rng: &mut R,
        num_vars: usize,
    ) -> Result<MultilinearUniversalParams<E>, String> {
        MultilinearUniversalParams::<E>::gen_srs_for_testing(rng, num_vars)
    }

    pub fn trim(
        srs: &MultilinearUniversalParams<E>,
        supported_num_vars: usize,
    ) -> Result<(MultilinearProverParam<E>, MultilinearVerifierParam<E>), String> {
        srs.trim(supported_num_vars)
    }

    pub fn commit(
        ck: &MultilinearProverParam<E>,
        poly: &DenseMultilinearExtension<E::ScalarField>,
    ) -> Result<Commitment<E>, String> {
        if ck.num_vars < poly.num_vars {
            return Err(format!(
                "MLE num_vars ({}) exceeds SRS limit ({})",
                poly.num_vars, ck.num_vars
            ));
        }
        let ignored = ck.num_vars - poly.num_vars;
        let comm = E::G1::msm_unchecked(&ck.powers_of_g[ignored].evals, &poly.evaluations)
            .into_affine();
        Ok(Commitment(comm))
    }

    pub fn open(
        ck: &MultilinearProverParam<E>,
        poly: &DenseMultilinearExtension<E::ScalarField>,
        point: &[E::ScalarField],
    ) -> Result<(MultilinearKzgProof<E>, E::ScalarField), String> {
        if poly.num_vars > ck.num_vars {
            return Err(format!(
                "Polynomial num_vars {} exceeds SRS limit {}",
                poly.num_vars, ck.num_vars
            ));
        }
        if poly.num_vars != point.len() {
            return Err(format!(
                "Polynomial num_vars {} does not match point len {}",
                poly.num_vars,
                point.len()
            ));
        }

        let nv = poly.num_vars;
        let ignored = ck.num_vars - nv + 1;
        let mut f = poly.to_evaluations();
        let mut proofs = Vec::with_capacity(nv);

        for (i, (&point_at_k, gi)) in point
            .iter()
            .zip(ck.powers_of_g[ignored..ignored + nv].iter())
            .enumerate()
        {
            let k = nv - 1 - i;
            let cur_dim = 1 << k;
            let mut q = vec![E::ScalarField::zero(); cur_dim];
            let mut r = vec![E::ScalarField::zero(); cur_dim];

            for b in 0..cur_dim {
                q[b] = f[(b << 1) + 1] - f[b << 1];
                r[b] = f[b << 1] + q[b] * point_at_k;
            }
            f = r;
            proofs.push(E::G1::msm_unchecked(&gi.evals, &q).into_affine());
        }

        Ok((MultilinearKzgProof { proofs }, f[0]))
    }

    pub fn verify(
        vk: &MultilinearVerifierParam<E>,
        commitment: &Commitment<E>,
        point: &[E::ScalarField],
        value: &E::ScalarField,
        proof: &MultilinearKzgProof<E>,
    ) -> Result<bool, String> {
        let num_var = point.len();
        if num_var > vk.num_vars {
            return Err(format!(
                "point length ({}) exceeds SRS limit ({})",
                num_var, vk.num_vars
            ));
        }
        if proof.proofs.len() != num_var {
            return Err(format!(
                "proof length ({}) does not match point len ({})",
                proof.proofs.len(),
                num_var
            ));
        }

        let scalar_size = E::ScalarField::MODULUS_BIT_SIZE as usize;
        let window_size = FixedBase::get_mul_window_size(num_var);
        let h_table = FixedBase::get_window_table(scalar_size, window_size, vk.h.into_group());
        let h_mul: Vec<E::G2> = FixedBase::msm(scalar_size, window_size, &h_table, point);

        let ignored = vk.num_vars - num_var;
        let h_vec: Vec<E::G2> = (0..num_var)
            .map(|i| vk.h_mask[ignored + i].into_group() - h_mul[i])
            .collect();
        let h_vec: Vec<E::G2Affine> = E::G2::normalize_batch(&h_vec);

        let mut ps: Vec<E::G1Prepared> = proof
            .proofs
            .iter()
            .map(|&x| E::G1Prepared::from(x))
            .collect();
        let mut hs: Vec<E::G2Prepared> = h_vec.into_iter().map(E::G2Prepared::from).collect();

        ps.push(E::G1Prepared::from(
            (vk.g.mul(*value) - commitment.0.into_group()).into_affine(),
        ));
        hs.push(E::G2Prepared::from(vk.h));

        let res = E::multi_pairing(ps, hs) == ark_ec::pairing::PairingOutput(E::TargetField::one());
        Ok(res)
    }
}
