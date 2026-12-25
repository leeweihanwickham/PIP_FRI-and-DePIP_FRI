//! PolyFRIM with quadratic extension-field (F_{p^2}) interactive challenges.
//!
//! Polynomial commitment (NTT over L_0 and initial Merkle tree) stays in the 64-bit Goldilocks
//! base field F_p, while opening points and FRI folding challenges are sampled from the 128-bit
//! quadratic extension field F_{p^2} = F_p[u]/(u^2 - 7).

use ark_ff::{BigInteger, Field, PrimeField, UniformRand, Zero};
use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
use rand::Rng;
use std::collections::HashMap;
use std::mem::size_of;
use utils::goldilocks::{Goldilocks, Goldilocks2};
use utils::helper::{Helper, MultilinearPolynomial};
use utils::merkle_tree::{MerkleTreeProver, MerkleTreeVerifier, MERKLE_ROOT_SIZE};
use utils::query_result::QueryResult;
use utils::CODE_RATE;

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
pub struct ExtPolyfrimOracle {
    pub folding_challenges: Vec<Goldilocks2>,
    pub query_list: Vec<usize>,
}

impl ExtPolyfrimOracle {
    pub fn new_with_rng<R: Rng>(rng: &mut R, total_round: usize, query_num: usize) -> Self {
        Self {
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

    fn query(&self, leaf_indices: &[usize]) -> ExtPolyfrimQueryResult {
        let len = self.merkle_tree.leave_num();
        let proof_values = leaf_indices
            .iter()
            .flat_map(|&j| [(j, self.value[j]), (j + len, self.value[j + len])])
            .collect();
        let proof_bytes = self.merkle_tree.open(&leaf_indices.to_vec());
        ExtPolyfrimQueryResult {
            proof_bytes,
            proof_values,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ExtPolyfrimQueryResult {
    pub proof_bytes: Vec<u8>,
    pub proof_values: HashMap<usize, Goldilocks2>,
}

impl ExtPolyfrimQueryResult {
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

fn fold_base_to_ext(
    values: &[Goldilocks],
    parameter: Goldilocks2,
    coset: &GeneralEvaluationDomain<Goldilocks>,
) -> Vec<Goldilocks2> {
    let len = values.len() / 2;
    let inv_2 = Goldilocks::from(2u64).inverse().unwrap();
    (0..len)
        .map(|i| {
            let x = values[i];
            let nx = values[i + len];
            let coset_inv = coset.element(i).inverse().unwrap();
            let diff_scaled = (x - nx) * coset_inv;
            let new_v = from_base(x + nx) + mul_base(parameter, diff_scaled);
            mul_base(new_v, inv_2)
        })
        .collect()
}

fn fold_ext(
    values: &[Goldilocks2],
    parameter: Goldilocks2,
    coset: &GeneralEvaluationDomain<Goldilocks>,
) -> Vec<Goldilocks2> {
    let len = values.len() / 2;
    let inv_2 = Goldilocks::from(2u64).inverse().unwrap();
    (0..len)
        .map(|i| {
            let x = values[i];
            let nx = values[i + len];
            let coset_inv = coset.element(i).inverse().unwrap();
            let new_v = (x + nx) + parameter * mul_base(x - nx, coset_inv);
            mul_base(new_v, inv_2)
        })
        .collect()
}

#[derive(Clone)]
pub struct ExtPolyfrimProver {
    total_round: usize,
    interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    initial_function: BaseInterpolateValue,
    ext_functions: Vec<ExtInterpolateValue>, // f_1, ..., f_{total_round - 1}
    foldings: Vec<ExtInterpolateValue>,      // p_0, ..., p_{total_round - 2}
    final_value: Option<Goldilocks2>,
}

impl ExtPolyfrimProver {
    /// Commit phase (purely over 64-bit base field F_p).
    pub fn commit(
        total_round: usize,
        interpolate_cosets: &[GeneralEvaluationDomain<Goldilocks>],
        polynomial: &MultilinearPolynomial<Goldilocks>,
    ) -> (Self, [u8; MERKLE_ROOT_SIZE]) {
        let interpolation = interpolate_cosets[0].fft(polynomial.coefficients());
        let initial_function = BaseInterpolateValue::new(interpolation);
        let commitment = initial_function.commit();
        let prover = Self {
            total_round,
            interpolate_cosets: interpolate_cosets.to_vec(),
            initial_function,
            ext_functions: vec![],
            foldings: vec![],
            final_value: None,
        };
        (prover, commitment)
    }

    fn evaluation_next_domain(
        &self,
        round: usize,
        last_challenge: Option<Goldilocks2>,
        cur_challenge: Goldilocks2,
    ) -> Vec<Goldilocks2> {
        let coset = &self.interpolate_cosets[round];
        let len = coset.size();
        let mut res = Vec::with_capacity(len / 2);

        if round == 0 {
            assert!(last_challenge.is_none());
            let f0 = &self.initial_function.value;
            for i in 0..(len / 2) {
                let x = f0[i];
                let nx = f0[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                let new_v = from_base(x + nx) + mul_base(cur_challenge, (x - nx) * coset_inv);
                res.push(new_v);
            }
        } else {
            let prev_fold = &self.foldings[round - 1].value;
            let fv = &self.ext_functions[round - 1].value;
            let last_sq = last_challenge.unwrap().square();
            for i in 0..(len / 2) {
                let phi_x = prev_fold[i] + last_sq * fv[i];
                let phi_nx = prev_fold[i + len / 2] + last_sq * fv[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                let new_v =
                    (phi_x + phi_nx) + cur_challenge * mul_base(phi_x - phi_nx, coset_inv);
                res.push(new_v);
            }
        }
        res
    }

    /// Open phase (over 128-bit extension field F_{p^2}).
    pub fn open(
        &mut self,
        open_point: &[Goldilocks2],
        oracle: &ExtPolyfrimOracle,
        verifier: &mut ExtPolyfrimVerifier,
    ) -> (
        QueryResult<Goldilocks>,
        Vec<ExtPolyfrimQueryResult>,
        Vec<ExtPolyfrimQueryResult>,
    ) {
        self.ext_functions.clear();
        self.foldings.clear();

        // 1. Fold functions f_0 -> f_1 -> ... -> f_{total_round}
        let mut evaluation = None;
        for round in 0..self.total_round {
            let next_eval = if round == 0 {
                fold_base_to_ext(
                    &self.initial_function.value,
                    open_point[0],
                    &self.interpolate_cosets[0],
                )
            } else {
                fold_ext(
                    &self.ext_functions[round - 1].value,
                    open_point[round],
                    &self.interpolate_cosets[round],
                )
            };
            if round < self.total_round - 1 {
                self.ext_functions.push(ExtInterpolateValue::new(next_eval));
            } else {
                assert_eq!(next_eval.len(), 1 << CODE_RATE);
                evaluation = Some(next_eval[0]);
            }
        }
        for func in &self.ext_functions {
            verifier.set_function(func.leave_num(), &func.commit());
        }
        verifier.set_evaluation(evaluation.unwrap());

        // 2. Rolling batch FRI foldings over F_{p^2}
        for i in 0..self.total_round {
            let cur_challenge = oracle.folding_challenges[i];
            let last_challenge = if i > 0 {
                Some(oracle.folding_challenges[i - 1])
            } else {
                None
            };
            let next_eval = self.evaluation_next_domain(i, last_challenge, cur_challenge);
            if i < self.total_round - 1 {
                self.foldings.push(ExtInterpolateValue::new(next_eval));
            } else {
                assert_eq!(next_eval.len(), 1 << CODE_RATE);
                self.final_value = Some(next_eval[0]);
            }
        }
        for fold in &self.foldings {
            verifier.receive_folding_root(fold.leave_num(), fold.commit());
        }
        verifier.set_final_value(self.final_value.unwrap());

        // 3. Query phase
        let mut folding_res = Vec::with_capacity(self.total_round - 1);
        let mut ext_func_res = Vec::with_capacity(self.total_round - 1);
        let mut initial_func_res = None;
        let mut leaf_indices = oracle.query_list.clone();

        for i in 0..self.total_round {
            let len = self.interpolate_cosets[i].size();
            leaf_indices = leaf_indices.iter().map(|&v| v % (len >> 1)).collect();
            leaf_indices.sort();
            leaf_indices.dedup();

            if i == 0 {
                initial_func_res = Some(self.initial_function.query(&leaf_indices));
            } else {
                ext_func_res.push(self.ext_functions[i - 1].query(&leaf_indices));
                folding_res.push(self.foldings[i - 1].query(&leaf_indices));
            }
        }

        (initial_func_res.unwrap(), folding_res, ext_func_res)
    }
}

#[derive(Clone)]
pub struct ExtPolyfrimVerifier {
    total_round: usize,
    interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    initial_root: MerkleTreeVerifier,
    ext_function_roots: Vec<MerkleTreeVerifier>,
    folding_roots: Vec<MerkleTreeVerifier>,
    oracle: ExtPolyfrimOracle,
    final_value: Option<Goldilocks2>,
    evaluation: Option<Goldilocks2>,
    open_point: Vec<Goldilocks2>,
}

impl ExtPolyfrimVerifier {
    pub fn new(
        total_round: usize,
        cosets: &[GeneralEvaluationDomain<Goldilocks>],
        commit: [u8; MERKLE_ROOT_SIZE],
        oracle: &ExtPolyfrimOracle,
        open_point: &[Goldilocks2],
    ) -> Self {
        Self {
            total_round,
            interpolate_cosets: cosets.to_vec(),
            initial_root: MerkleTreeVerifier {
                merkle_root: commit,
                leave_number: cosets[0].size() / 2,
            },
            ext_function_roots: vec![],
            folding_roots: vec![],
            oracle: oracle.clone(),
            final_value: None,
            evaluation: None,
            open_point: open_point.to_vec(),
        }
    }

    pub fn set_evaluation(&mut self, evaluation: Goldilocks2) {
        self.evaluation = Some(evaluation);
    }

    pub fn set_function(&mut self, leave_number: usize, function_root: &[u8; MERKLE_ROOT_SIZE]) {
        self.ext_function_roots.push(MerkleTreeVerifier {
            merkle_root: *function_root,
            leave_number,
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
        initial_func_proof: &QueryResult<Goldilocks>,
        folding_proof: &[ExtPolyfrimQueryResult],
        ext_func_proof: &[ExtPolyfrimQueryResult],
        evaluation: Goldilocks2,
    ) -> bool {
        let two = Goldilocks::from(2u64);
        let mut leaf_indices = self.oracle.query_list.clone();

        for i in 0..self.total_round {
            let domain_size = self.interpolate_cosets[i].size();
            leaf_indices = leaf_indices
                .iter()
                .map(|&v| v % (domain_size >> 1))
                .collect();
            leaf_indices.sort();
            leaf_indices.dedup();

            if i == 0 {
                if !initial_func_proof.verify_merkle_tree(&leaf_indices, &self.initial_root) {
                    return false;
                }
            } else {
                if !ext_func_proof[i - 1]
                    .verify_merkle_tree(&leaf_indices, &self.ext_function_roots[i - 1])
                {
                    return false;
                }
                if !folding_proof[i - 1]
                    .verify_merkle_tree(&leaf_indices, &self.folding_roots[i - 1])
                {
                    return false;
                }
            }

            let cur_challenge = self.oracle.folding_challenges[i];

            for &j in &leaf_indices {
                let coset_inv = self.interpolate_cosets[i].element(j).inverse().unwrap();
                let (f_x, f_nx) = if i == 0 {
                    (
                        from_base(initial_func_proof.proof_values[&j]),
                        from_base(initial_func_proof.proof_values[&(j + domain_size / 2)]),
                    )
                } else {
                    (
                        ext_func_proof[i - 1].proof_values[&j],
                        ext_func_proof[i - 1].proof_values[&(j + domain_size / 2)],
                    )
                };

                // Check FRI folding
                if i == 0 {
                    let v = (f_x + f_nx) + cur_challenge * mul_base(f_x - f_nx, coset_inv);
                    if v != folding_proof[0].proof_values[&j] {
                        return false;
                    }
                } else {
                    let p_x = folding_proof[i - 1].proof_values[&j];
                    let p_nx = folding_proof[i - 1].proof_values[&(j + domain_size / 2)];
                    let last_sq = self.oracle.folding_challenges[i - 1].square();
                    let phi_x = p_x + last_sq * f_x;
                    let phi_nx = p_nx + last_sq * f_nx;
                    let new_v =
                        (phi_x + phi_nx) + cur_challenge * mul_base(phi_x - phi_nx, coset_inv);
                    if i == self.total_round - 1 {
                        if new_v != self.final_value.unwrap() {
                            return false;
                        }
                    } else if new_v != folding_proof[i].proof_values[&j] {
                        return false;
                    }
                }

                // Check function folding
                let v = (f_x + f_nx) + self.open_point[i] * mul_base(f_x - f_nx, coset_inv);
                if i < self.total_round - 1 {
                    if v != mul_base(ext_func_proof[i].proof_values[&j], two) {
                        return false;
                    }
                } else {
                    if v != mul_base(evaluation, two) {
                        return false;
                    }
                    if v != mul_base(self.evaluation.unwrap(), two) {
                        return false;
                    }
                }
            }
        }
        true
    }
}

pub fn ext_polyfrim_proof_size_bytes(
    total_round: usize,
    initial_func_proof: &QueryResult<Goldilocks>,
    folding_proof: &[ExtPolyfrimQueryResult],
    ext_func_proof: &[ExtPolyfrimQueryResult],
) -> usize {
    let body: usize = initial_func_proof.proof_size()
        + folding_proof.iter().map(|x| x.proof_size()).sum::<usize>()
        + ext_func_proof.iter().map(|x| x.proof_size()).sum::<usize>();
    let roots = (2 * total_round - 2) * MERKLE_ROOT_SIZE;
    let finals = 2 * size_of::<Goldilocks2>();
    body + roots + finals
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn test_ext_polyfrim_completeness_and_soundness() {
        let mut rng = StdRng::seed_from_u64(77);
        let nv = 10;
        let poly = MultilinearPolynomial::<Goldilocks>::rand(nv);
        let point: Vec<Goldilocks2> = (0..nv).map(|_| Goldilocks2::rand(&mut rng)).collect();
        let eval = evaluate_mle_ext(&poly, &point);

        let mut cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (nv + CODE_RATE),
            Goldilocks::rand(&mut rng),
        )
        .unwrap()];
        for i in 1..nv {
            cosets.push(Helper::pow(&cosets[i - 1], 2));
        }

        let oracle = ExtPolyfrimOracle::new_with_rng(&mut rng, nv, 34);
        let (mut prover, commit) = ExtPolyfrimProver::commit(nv, &cosets, &poly);
        let mut verifier = ExtPolyfrimVerifier::new(nv, &cosets, commit, &oracle, &point);
        let (init_p, fold_p, func_p) = prover.open(&point, &oracle, &mut verifier);

        assert!(verifier.verify(&init_p, &fold_p, &func_p, eval));
        assert!(!verifier.verify(&init_p, &fold_p, &func_p, eval + Goldilocks2::from(1u64)));
    }
}
