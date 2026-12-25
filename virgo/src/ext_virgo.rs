//! Virgo IPA/FRI sub-protocol with quadratic extension-field (F_{p^2}) interactive challenges.
//!
//! Polynomial commitment (`u(X)|_{L_0}` and its Merkle tree) remains in the 64-bit Goldilocks
//! base field F_p, while the opening point, quotient polynomial `h(X)`, batching RLC challenge,
//! and FRI folding challenges are over the 128-bit quadratic extension field F_{p^2} = F_p[u]/(u^2 - 7).
//!
//! Because evaluation domains H and L_0 lie in F_p, FFT/IFFT and polynomial multiplication/division
//! by base-field u(X) and Z_H(X) split cleanly into two independent base-field operations on c0 and c1.

use ark_ff::{BigInteger, Field, One, PrimeField, UniformRand, Zero};
use ark_poly::polynomial::univariate::DensePolynomial as UnivariatePolynomial;
use ark_poly::{DenseUVPolynomial, EvaluationDomain, GeneralEvaluationDomain};
use rand::Rng;
use std::collections::HashMap;
use std::mem::size_of;
use utils::goldilocks::{Goldilocks, Goldilocks2};
use utils::helper::{Helper, MultilinearPolynomial};
use utils::merkle_tree::{MerkleTreeProver, MerkleTreeVerifier, MERKLE_ROOT_SIZE};
use utils::query_result::QueryResult;

#[inline(always)]
fn from_base(b: Goldilocks) -> Goldilocks2 {
    Goldilocks2::new(b, Goldilocks::zero())
}

#[inline(always)]
fn mul_base(a: Goldilocks2, b: Goldilocks) -> Goldilocks2 {
    Goldilocks2::new(a.c0 * b, a.c1 * b)
}

#[inline(always)]
fn ext_pair_to_bytes(a: Goldilocks2, b: Goldilocks2) -> Vec<u8> {
    let mut out = Vec::with_capacity(32);
    out.extend_from_slice(&a.c0.into_bigint().to_bytes_be());
    out.extend_from_slice(&a.c1.into_bigint().to_bytes_be());
    out.extend_from_slice(&b.c0.into_bigint().to_bytes_be());
    out.extend_from_slice(&b.c1.into_bigint().to_bytes_be());
    out
}

pub fn evaluate_mle_ext(
    poly: &MultilinearPolynomial<Goldilocks>,
    point: &[Goldilocks2],
) -> Goldilocks2 {
    let len = poly.coefficients().len();
    assert_eq!(1 << point.len(), len);
    let mut res: Vec<Goldilocks2> = poly.coefficients().iter().map(|&c| from_base(c)).collect();
    for (index, coeff) in point.iter().enumerate() {
        for i in (0..len).step_by(2 << index) {
            let x = *coeff * res[i + (1 << index)];
            res[i] += x;
        }
    }
    res[0]
}

#[derive(Debug, Clone)]
pub struct ExtVirgoOracle {
    pub rlc: Goldilocks2,
    pub folding_challenges: Vec<Goldilocks2>,
    pub query_list: Vec<usize>,
}

impl ExtVirgoOracle {
    pub fn new_with_rng<R: Rng>(rng: &mut R, total_round: usize, query_num: usize) -> Self {
        Self {
            rlc: Goldilocks2::rand(rng),
            folding_challenges: (0..total_round)
                .map(|_| Goldilocks2::rand(rng))
                .collect(),
            query_list: (0..query_num).map(|_| rng.gen()).collect(),
        }
    }
}

#[derive(Clone)]
struct BaseInterpolateValue {
    value: Vec<Goldilocks>,
    merkle_tree: MerkleTreeProver,
}

impl BaseInterpolateValue {
    fn new(value: Vec<Goldilocks>) -> Self {
        let len = value.len() / 2;
        let merkle_tree = MerkleTreeProver::new(
            (0..len)
                .map(|i| Helper::to_bytes_vec(&[value[i], value[i + len]]))
                .collect(),
        );
        Self { value, merkle_tree }
    }

    fn commit(&self) -> [u8; MERKLE_ROOT_SIZE] {
        self.merkle_tree.commit()
    }

    fn query(&self, leaf_indices: &[usize]) -> QueryResult<Goldilocks> {
        let len = self.merkle_tree.leave_num();
        let proof_values = leaf_indices
            .iter()
            .flat_map(|&j| [(j, self.value[j]), (j + len, self.value[j + len])])
            .collect();
        let proof_bytes = self.merkle_tree.open(&leaf_indices.to_vec());
        QueryResult {
            proof_bytes,
            proof_values,
        }
    }
}

#[derive(Clone)]
struct ExtInterpolateValue {
    value: Vec<Goldilocks2>,
    merkle_tree: MerkleTreeProver,
}

impl ExtInterpolateValue {
    fn new(value: Vec<Goldilocks2>) -> Self {
        let len = value.len() / 2;
        let merkle_tree = MerkleTreeProver::new(
            (0..len)
                .map(|i| ext_pair_to_bytes(value[i], value[i + len]))
                .collect(),
        );
        Self { value, merkle_tree }
    }

    fn leave_num(&self) -> usize {
        self.merkle_tree.leave_num()
    }

    fn commit(&self) -> [u8; MERKLE_ROOT_SIZE] {
        self.merkle_tree.commit()
    }

    fn query(&self, leaf_indices: &[usize]) -> ExtVirgoQueryResult {
        let len = self.merkle_tree.leave_num();
        let proof_values = leaf_indices
            .iter()
            .flat_map(|&j| [(j, self.value[j]), (j + len, self.value[j + len])])
            .collect();
        let proof_bytes = self.merkle_tree.open(&leaf_indices.to_vec());
        ExtVirgoQueryResult {
            proof_bytes,
            proof_values,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ExtVirgoQueryResult {
    pub proof_bytes: Vec<u8>,
    pub proof_values: HashMap<usize, Goldilocks2>,
}

impl ExtVirgoQueryResult {
    pub fn verify_merkle_tree(
        &self,
        leaf_indices: &[usize],
        merkle_verifier: &MerkleTreeVerifier,
    ) -> bool {
        let leaves: Vec<Vec<u8>> = leaf_indices
            .iter()
            .map(|&x| {
                ext_pair_to_bytes(
                    self.proof_values[&x],
                    self.proof_values[&(x + merkle_verifier.leave_number)],
                )
            })
            .collect();
        merkle_verifier.verify(self.proof_bytes.clone(), &leaf_indices.to_vec(), &leaves)
    }

    pub fn proof_size(&self) -> usize {
        self.proof_bytes.len() + self.proof_values.len() * size_of::<Goldilocks2>()
    }
}

#[derive(Clone)]
pub struct ExtVirgoProver {
    total_round: usize,
    vector_interpolation_coset: GeneralEvaluationDomain<Goldilocks>,
    fri_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    function_u: BaseInterpolateValue,
    poly_u: UnivariatePolynomial<Goldilocks>,
    polynomial: MultilinearPolynomial<Goldilocks>,
    function_h: Option<ExtInterpolateValue>,
    interpolation_v: Option<Vec<Goldilocks2>>,
    foldings: Vec<ExtInterpolateValue>,
    evaluation: Option<Goldilocks2>,
    final_value: Option<Goldilocks2>,
}

impl ExtVirgoProver {
    /// Commit phase (purely over 64-bit base field F_p).
    pub fn commit(
        total_round: usize,
        fri_cosets: &[GeneralEvaluationDomain<Goldilocks>],
        vector_interpolation_coset: &GeneralEvaluationDomain<Goldilocks>,
        polynomial: MultilinearPolynomial<Goldilocks>,
    ) -> (Self, [u8; MERKLE_ROOT_SIZE]) {
        assert_eq!(
            vector_interpolation_coset.size(),
            1 << polynomial.variable_num()
        );
        let interpolation = vector_interpolation_coset.ifft(polynomial.coefficients());
        let function_u = BaseInterpolateValue::new(fri_cosets[0].fft(&interpolation));
        let commitment = function_u.commit();
        let prover = Self {
            total_round,
            vector_interpolation_coset: *vector_interpolation_coset,
            fri_cosets: fri_cosets.to_vec(),
            function_u,
            poly_u: UnivariatePolynomial::from_coefficients_vec(interpolation),
            polynomial,
            function_h: None,
            interpolation_v: None,
            foldings: vec![],
            evaluation: None,
            final_value: None,
        };
        (prover, commitment)
    }

    fn initial_interpolation(&self, rlc: Goldilocks2) -> Vec<Goldilocks2> {
        let u = &self.function_u.value;
        let h = &self.function_h.as_ref().unwrap().value;
        let v = self.interpolation_v.as_ref().unwrap();
        let rlc_sq = rlc.square();
        let h_size = Goldilocks::from(self.vector_interpolation_coset.size() as u64);
        let eval = self.evaluation.unwrap();
        let domain_size = self.fri_cosets[0].size();
        let mut res = Vec::with_capacity(domain_size);

        for i in 0..domain_size {
            let x = self.fri_cosets[0].element(i);
            let x_inv = x.inverse().unwrap();
            let zh_x = self
                .vector_interpolation_coset
                .evaluate_vanishing_polynomial(x);
            let u_i = u[i];
            let h_i = h[i];
            let v_i = v[i];
            let g_num = mul_base(v_i, u_i * h_size) - mul_base(h_i, zh_x * h_size) - eval;
            let val = from_base(u_i) + rlc * h_i + rlc_sq * mul_base(g_num, x_inv);
            res.push(val);
        }
        res
    }

    fn evaluation_next_domain(
        &self,
        round: usize,
        rlc: Goldilocks2,
        challenge: Goldilocks2,
    ) -> Vec<Goldilocks2> {
        let coset = &self.fri_cosets[round];
        let len = coset.size();
        let mut res = Vec::with_capacity(len / 2);
        if round == 0 {
            let func = self.initial_interpolation(rlc);
            for i in 0..(len / 2) {
                let x = func[i];
                let nx = func[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                res.push((x + nx) + challenge * mul_base(x - nx, coset_inv));
            }
        } else {
            let last = &self.foldings.last().unwrap().value;
            for i in 0..(len / 2) {
                let x = last[i];
                let nx = last[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                res.push((x + nx) + challenge * mul_base(x - nx, coset_inv));
            }
        }
        res
    }

    /// Open phase (over 128-bit extension field F_{p^2}).
    pub fn open(
        &mut self,
        open_point: &[Goldilocks2],
        oracle: &ExtVirgoOracle,
        verifier: &mut ExtVirgoVerifier,
    ) -> (
        QueryResult<Goldilocks>,
        ExtVirgoQueryResult,
        Vec<ExtVirgoQueryResult>,
        HashMap<usize, Goldilocks2>,
    ) {
        assert_eq!(open_point.len(), self.total_round);
        self.foldings.clear();

        // Build public tensor vector over F_{p^2}
        let mut public_vector = vec![Goldilocks2::one()];
        for &p in open_point {
            let len = public_vector.len();
            for j in 0..len {
                public_vector.push(public_vector[j] * p);
            }
        }

        let v_eval_c0: Vec<Goldilocks> = public_vector.iter().map(|e| e.c0).collect();
        let v_eval_c1: Vec<Goldilocks> = public_vector.iter().map(|e| e.c1).collect();

        let poly_v0 = UnivariatePolynomial::from_coefficients_vec(
            self.vector_interpolation_coset.ifft(&v_eval_c0),
        );
        let poly_v1 = UnivariatePolynomial::from_coefficients_vec(
            self.vector_interpolation_coset.ifft(&v_eval_c1),
        );

        let (h0, _) = (&self.poly_u * &poly_v0)
            .divide_by_vanishing_poly(self.vector_interpolation_coset)
            .unwrap();
        let (h1, _) = (&self.poly_u * &poly_v1)
            .divide_by_vanishing_poly(self.vector_interpolation_coset)
            .unwrap();

        let h_l0_c0 = self.fri_cosets[0].fft(h0.coeffs());
        let h_l0_c1 = self.fri_cosets[0].fft(h1.coeffs());
        let h_l0: Vec<Goldilocks2> = h_l0_c0
            .into_iter()
            .zip(h_l0_c1.into_iter())
            .map(|(c0, c1)| Goldilocks2::new(c0, c1))
            .collect();
        let function_h = ExtInterpolateValue::new(h_l0);
        verifier.set_h_root(function_h.commit());
        self.function_h = Some(function_h);

        let v_l0_c0 = self.fri_cosets[0].fft(poly_v0.coeffs());
        let v_l0_c1 = self.fri_cosets[0].fft(poly_v1.coeffs());
        let v_l0: Vec<Goldilocks2> = v_l0_c0
            .into_iter()
            .zip(v_l0_c1.into_iter())
            .map(|(c0, c1)| Goldilocks2::new(c0, c1))
            .collect();
        self.interpolation_v = Some(v_l0);
        self.evaluation = Some(evaluate_mle_ext(&self.polynomial, open_point));

        // FRI folding rounds
        for i in 0..self.total_round {
            let challenge = oracle.folding_challenges[i];
            let next_eval = self.evaluation_next_domain(i, oracle.rlc, challenge);
            if i < self.total_round - 1 {
                self.foldings.push(ExtInterpolateValue::new(next_eval));
            } else {
                let x = next_eval[0];
                for &val in &next_eval {
                    assert_eq!(x, val);
                }
                self.final_value = Some(x);
            }
        }
        for fold in &self.foldings {
            verifier.receive_folding_root(fold.leave_num(), fold.commit());
        }
        verifier.set_final_value(self.final_value.unwrap());

        // Query phase
        let mut folding_res = Vec::with_capacity(self.total_round - 1);
        let mut u_res = None;
        let mut h_res = None;
        let mut v_values = None;
        let mut leaf_indices = oracle.query_list.clone();

        for i in 0..self.total_round {
            let len = self.fri_cosets[i].size() / 2;
            leaf_indices = leaf_indices.iter().map(|&v| v % len).collect();
            leaf_indices.sort();
            leaf_indices.dedup();

            if i == 0 {
                u_res = Some(self.function_u.query(&leaf_indices));
                h_res = Some(self.function_h.as_ref().unwrap().query(&leaf_indices));
                let iv = self.interpolation_v.as_ref().unwrap();
                v_values = Some(
                    leaf_indices
                        .iter()
                        .flat_map(|&j| [(j, iv[j]), (j + len, iv[j + len])])
                        .collect(),
                );
            } else {
                folding_res.push(self.foldings[i - 1].query(&leaf_indices));
            }
        }

        (u_res.unwrap(), h_res.unwrap(), folding_res, v_values.unwrap())
    }
}

#[derive(Clone)]
pub struct ExtVirgoVerifier {
    total_round: usize,
    interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    vector_interpolation_coset: GeneralEvaluationDomain<Goldilocks>,
    u_root: MerkleTreeVerifier,
    h_root: Option<MerkleTreeVerifier>,
    folding_roots: Vec<MerkleTreeVerifier>,
    oracle: ExtVirgoOracle,
    final_value: Option<Goldilocks2>,
}

impl ExtVirgoVerifier {
    pub fn new(
        total_round: usize,
        cosets: &[GeneralEvaluationDomain<Goldilocks>],
        vector_interpolation_coset: &GeneralEvaluationDomain<Goldilocks>,
        polynomial_commitment: [u8; MERKLE_ROOT_SIZE],
        oracle: &ExtVirgoOracle,
    ) -> Self {
        Self {
            total_round,
            interpolate_cosets: cosets.to_vec(),
            vector_interpolation_coset: *vector_interpolation_coset,
            u_root: MerkleTreeVerifier {
                leave_number: cosets[0].size() / 2,
                merkle_root: polynomial_commitment,
            },
            h_root: None,
            folding_roots: vec![],
            oracle: oracle.clone(),
            final_value: None,
        }
    }

    pub fn set_h_root(&mut self, h_root: [u8; MERKLE_ROOT_SIZE]) {
        self.h_root = Some(MerkleTreeVerifier {
            merkle_root: h_root,
            leave_number: self.interpolate_cosets[0].size() / 2,
        });
    }

    pub fn receive_folding_root(
        &mut self,
        leave_number: usize,
        folding_root: [u8; MERKLE_ROOT_SIZE],
    ) {
        self.folding_roots.push(MerkleTreeVerifier {
            leave_number,
            merkle_root: folding_root,
        });
    }

    pub fn set_final_value(&mut self, value: Goldilocks2) {
        self.final_value = Some(value);
    }

    pub fn verify(
        &self,
        evaluation: Goldilocks2,
        u_proof: &QueryResult<Goldilocks>,
        h_proof: &ExtVirgoQueryResult,
        folding_proofs: &[ExtVirgoQueryResult],
        v_values: &HashMap<usize, Goldilocks2>,
    ) -> bool {
        let mut leaf_indices = self.oracle.query_list.clone();
        let rlc = self.oracle.rlc;
        let rlc_sq = rlc.square();
        let h_size = Goldilocks::from(self.vector_interpolation_coset.size() as u64);

        for i in 0..self.total_round {
            let domain_size = self.interpolate_cosets[i].size();
            leaf_indices = leaf_indices
                .iter()
                .map(|&v| v % (domain_size >> 1))
                .collect();
            leaf_indices.sort();
            leaf_indices.dedup();

            if i == 0 {
                if !u_proof.verify_merkle_tree(&leaf_indices, &self.u_root) {
                    return false;
                }
                if !h_proof.verify_merkle_tree(&leaf_indices, self.h_root.as_ref().unwrap()) {
                    return false;
                }
            } else if !folding_proofs[i - 1]
                .verify_merkle_tree(&leaf_indices, &self.folding_roots[i - 1])
            {
                return false;
            }

            let challenge = self.oracle.folding_challenges[i];
            let get_val = |index: usize| -> Goldilocks2 {
                if i == 0 {
                    let u = u_proof.proof_values[&index];
                    let h = h_proof.proof_values[&index];
                    let v = v_values[&index];
                    let x = self.interpolate_cosets[0].element(index);
                    let x_inv = x.inverse().unwrap();
                    let zh_x = self
                        .vector_interpolation_coset
                        .evaluate_vanishing_polynomial(x);
                    let g_num = mul_base(v, u * h_size) - mul_base(h, zh_x * h_size) - evaluation;
                    from_base(u) + rlc * h + rlc_sq * mul_base(g_num, x_inv)
                } else {
                    folding_proofs[i - 1].proof_values[&index]
                }
            };

            for &j in &leaf_indices {
                let x = get_val(j);
                let nx = get_val(j + domain_size / 2);
                let coset_inv = self.interpolate_cosets[i].element(j).inverse().unwrap();
                let v = (x + nx) + challenge * mul_base(x - nx, coset_inv);
                if i < self.total_round - 1 {
                    if v != folding_proofs[i].proof_values[&j] {
                        return false;
                    }
                } else if v != self.final_value.unwrap() {
                    return false;
                }
            }
        }
        true
    }
}

pub fn ext_virgo_proof_size_bytes(
    total_round: usize,
    u_proof: &QueryResult<Goldilocks>,
    h_proof: &ExtVirgoQueryResult,
    folding_proofs: &[ExtVirgoQueryResult],
    v_values: &HashMap<usize, Goldilocks2>,
) -> usize {
    u_proof.proof_size()
        + h_proof.proof_size()
        + folding_proofs.iter().map(|x| x.proof_size()).sum::<usize>()
        + v_values.len() * size_of::<Goldilocks2>()
        + total_round * MERKLE_ROOT_SIZE
        + size_of::<Goldilocks2>()
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use utils::CODE_RATE;

    #[test]
    fn test_ext_virgo_completeness_and_soundness() {
        let mut rng = StdRng::seed_from_u64(99);
        let nv = 10;
        let poly = MultilinearPolynomial::<Goldilocks>::rand(nv);
        let point: Vec<Goldilocks2> = (0..nv).map(|_| Goldilocks2::rand(&mut rng)).collect();
        let eval = evaluate_mle_ext(&poly, &point);

        let vector_coset = GeneralEvaluationDomain::new_coset(1 << nv, Goldilocks::one()).unwrap();
        let mut fri_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (nv + CODE_RATE),
            Goldilocks::from(7u64),
        )
        .unwrap()];
        for i in 1..nv {
            fri_cosets.push(Helper::pow(&fri_cosets[i - 1], 2));
        }

        let oracle = ExtVirgoOracle::new_with_rng(&mut rng, nv, 34);
        let (mut prover, commit) =
            ExtVirgoProver::commit(nv, &fri_cosets, &vector_coset, poly);
        let mut verifier =
            ExtVirgoVerifier::new(nv, &fri_cosets, &vector_coset, commit, &oracle);
        let (u_p, h_p, fold_p, v_vals) = prover.open(&point, &oracle, &mut verifier);

        assert!(verifier.verify(eval, &u_p, &h_p, &fold_p, &v_vals));
        assert!(!verifier.verify(eval + Goldilocks2::one(), &u_p, &h_p, &fold_p, &v_vals));
    }
}
