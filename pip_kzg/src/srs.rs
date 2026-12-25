//! Structured Reference String (SRS) for multilinear KZG (mKZG) and PIP_KZG.
//! Adapted from HyperPlonk's multilinear KZG implementation.

use ark_ec::{pairing::Pairing, scalar_mul::fixed_base::FixedBase, AffineRepr, CurveGroup};
use ark_ff::{Field, PrimeField, Zero};
use ark_poly::DenseMultilinearExtension;
use ark_serialize::{CanonicalDeserialize, CanonicalSerialize};
use ark_std::{collections::LinkedList, rand::Rng, UniformRand};
use core::iter::FromIterator;

/// Evaluations over {0,1}^n stored as affine curve points.
#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Debug)]
pub struct Evaluations<C: AffineRepr> {
    pub evals: Vec<C>,
}

/// Universal SRS for multilinear KZG supporting up to `prover_param.num_vars` variables.
#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Debug)]
pub struct MultilinearUniversalParams<E: Pairing> {
    pub prover_param: MultilinearProverParam<E>,
    pub h_mask: Vec<E::G2Affine>,
}

/// Prover parameters for multilinear KZG.
#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Debug)]
pub struct MultilinearProverParam<E: Pairing> {
    pub num_vars: usize,
    /// `powers_of_g[i]` has length `2^{num_vars - i}` for `0 <= i <= num_vars`.
    pub powers_of_g: Vec<Evaluations<E::G1Affine>>,
    pub g: E::G1Affine,
    pub h: E::G2Affine,
}

/// Verifier parameters for multilinear KZG.
#[derive(CanonicalSerialize, CanonicalDeserialize, Clone, Debug)]
pub struct MultilinearVerifierParam<E: Pairing> {
    pub num_vars: usize,
    pub g: E::G1Affine,
    pub h: E::G2Affine,
    pub h_mask: Vec<E::G2Affine>,
}

impl<E: Pairing> MultilinearProverParam<E> {
    /// Size in bytes of the top-level G1 SRS vector (`2^{num_vars}` G1 affine elements),
    /// matching the SRS size metric reported in the paper's benchmarks.
    pub fn srs_g1_top_bytes(&self) -> usize {
        self.powers_of_g[0].evals.len() * core::mem::size_of::<E::G1Affine>()
    }

    /// Total size in bytes of all G1 elements across all levels of `powers_of_g`.
    pub fn srs_g1_all_bytes(&self) -> usize {
        let count: usize = self.powers_of_g.iter().map(|e| e.evals.len()).sum();
        count * core::mem::size_of::<E::G1Affine>()
    }
}

impl<E: Pairing> MultilinearUniversalParams<E> {
    /// Generate a testing SRS for `num_vars` variables.
    /// WARNING: FOR TESTING/BENCHMARKING ONLY.
    pub fn gen_srs_for_testing<R: Rng>(rng: &mut R, num_vars: usize) -> Result<Self, String> {
        if num_vars == 0 {
            return Err("constant polynomial not supported".to_string());
        }

        let g = E::G1::rand(rng);
        let h = E::G2::rand(rng);

        let t: Vec<_> = (0..num_vars).map(|_| E::ScalarField::rand(rng)).collect();
        let scalar_bits = E::ScalarField::MODULUS_BIT_SIZE as usize;

        let mut eq: LinkedList<DenseMultilinearExtension<E::ScalarField>> =
            LinkedList::from_iter(eq_extension(&t).into_iter());
        let mut eq_arr = LinkedList::new();
        let mut base = eq.pop_back().unwrap().evaluations;

        for i in (0..num_vars).rev() {
            eq_arr.push_front(remove_dummy_variable(&base, i)?);
            if i != 0 {
                let mul = eq.pop_back().unwrap().evaluations;
                base = base
                    .into_iter()
                    .zip(mul.into_iter())
                    .map(|(a, b)| a * b)
                    .collect();
            }
        }

        let mut pp_powers = Vec::new();
        let mut total_scalars = 0usize;
        for i in 0..num_vars {
            let eq_i = eq_arr.pop_front().unwrap();
            let size = 1 << (num_vars - i);
            pp_powers.extend((0..size).map(|x| eq_i[x]));
            total_scalars += size;
        }

        let window_size = FixedBase::get_mul_window_size(total_scalars);
        let g_table = FixedBase::get_window_table(scalar_bits, window_size, g);
        let pp_g = E::G1::normalize_batch(&FixedBase::msm(
            scalar_bits,
            window_size,
            &g_table,
            &pp_powers,
        ));

        let mut powers_of_g = Vec::with_capacity(num_vars + 1);
        let mut start = 0usize;
        for i in 0..num_vars {
            let size = 1 << (num_vars - i);
            let pp_k_g = Evaluations {
                evals: pp_g[start..(start + size)].to_vec(),
            };
            let t_eval_0 = eq_eval(&vec![E::ScalarField::zero(); num_vars - i], &t[i..num_vars])?;
            assert_eq!((g * t_eval_0).into_affine(), pp_k_g.evals[0]);
            powers_of_g.push(pp_k_g);
            start += size;
        }
        powers_of_g.push(Evaluations {
            evals: vec![g.into_affine()],
        });

        let prover_param = MultilinearProverParam {
            num_vars,
            powers_of_g,
            g: g.into_affine(),
            h: h.into_affine(),
        };

        let h_window = FixedBase::get_mul_window_size(num_vars);
        let h_table = FixedBase::get_window_table(scalar_bits, h_window, h);
        let h_mask = E::G2::normalize_batch(&FixedBase::msm(scalar_bits, h_window, &h_table, &t));

        Ok(Self {
            prover_param,
            h_mask,
        })
    }

    /// Trim universal SRS to support `supported_num_vars` variables.
    pub fn trim(
        &self,
        supported_num_vars: usize,
    ) -> Result<(MultilinearProverParam<E>, MultilinearVerifierParam<E>), String> {
        if supported_num_vars > self.prover_param.num_vars {
            return Err(format!(
                "SRS supports at most {} vars, requested {}",
                self.prover_param.num_vars, supported_num_vars
            ));
        }

        let to_reduce = self.prover_param.num_vars - supported_num_vars;
        let ck = MultilinearProverParam {
            num_vars: supported_num_vars,
            powers_of_g: self.prover_param.powers_of_g[to_reduce..].to_vec(),
            g: self.prover_param.g,
            h: self.prover_param.h,
        };
        let vk = MultilinearVerifierParam {
            num_vars: supported_num_vars,
            g: self.prover_param.g,
            h: self.prover_param.h,
            h_mask: self.h_mask[to_reduce..].to_vec(),
        };
        Ok((ck, vk))
    }
}

/// Generate eq(t, x) factors for each dimension.
pub(crate) fn eq_extension<F: PrimeField>(t: &[F]) -> Vec<DenseMultilinearExtension<F>> {
    let dim = t.len();
    let mut result = Vec::with_capacity(dim);
    for (i, &ti) in t.iter().enumerate() {
        let mut poly = Vec::with_capacity(1 << dim);
        for x in 0..(1 << dim) {
            let xi = if (x >> i) & 1 == 1 { F::one() } else { F::zero() };
            let ti_xi = ti * xi;
            poly.push(ti_xi + ti_xi - xi - ti + F::one());
        }
        result.push(DenseMultilinearExtension::from_evaluations_vec(dim, poly));
    }
    result
}

/// Evaluate eq(x, y) = \prod_i (x_i y_i + (1 - x_i)(1 - y_i)).
pub(crate) fn eq_eval<F: PrimeField>(x: &[F], y: &[F]) -> Result<F, String> {
    if x.len() != y.len() {
        return Err("x and y have different lengths".to_string());
    }
    let mut res = F::one();
    for (&xi, &yi) in x.iter().zip(y.iter()) {
        let xi_yi = xi * yi;
        res *= xi_yi + xi_yi - xi - yi + F::one();
    }
    Ok(res)
}

/// Compute tensor vector `w` of length `2^{point.len()}` where `w[b] = eq(b, point)`.
pub fn eq_tensor<F: Field>(point: &[F]) -> Vec<F> {
    let mut tensor = vec![F::one()];
    for &xi in point {
        let one_minus_xi = F::one() - xi;
        let len = tensor.len();
        tensor.resize(len * 2, F::zero());
        for j in 0..len {
            let v = tensor[j];
            tensor[j] = v * one_minus_xi;
            tensor[j + len] = v * xi;
        }
    }
    tensor
}

fn remove_dummy_variable<F: Field>(poly: &[F], pad: usize) -> Result<Vec<F>, String> {
    if pad == 0 {
        return Ok(poly.to_vec());
    }
    if !poly.len().is_power_of_two() {
        return Err("Size of polynomial must be a power of two".to_string());
    }
    let nv = ark_std::log2(poly.len()) as usize - pad;
    Ok((0..(1 << nv)).map(|x| poly[x << pad]).collect())
}
