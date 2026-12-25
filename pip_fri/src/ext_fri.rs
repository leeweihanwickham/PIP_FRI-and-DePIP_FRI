//! PIP_FRI and zk-PIP_FRI with quadratic extension-field (F_{p^2}) interactive challenges.
//!
//! Polynomial coefficients, base-field NTTs, and the initial packed Merkle tree commitment
//! remain in the 64-bit Goldilocks base field F_p, while all interactive algebraic challenges
//! (evaluation point, batching RLC challenge, ZK masking challenge alpha, and FRI folding
//! challenges) are sampled from the 128-bit quadratic extension field F_{p^2} = F_p[u]/(u^2 - 7).
//!
//! This eliminates the 64-bit base-field soundness ceiling (e.g., 1/|F_p| alpha-cancellation in
//! Protocol 3 and |L_0|/|F_p| correlated-agreement terms) while keeping commitment overhead
//! essentially unchanged.

use ark_ff::{BigInteger, Field, One, PrimeField, UniformRand, Zero};
use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
use rand::Rng;
use std::collections::HashMap;
use std::mem::size_of;
use utils::goldilocks::{Goldilocks, Goldilocks2};
use utils::helper::MultilinearPolynomial;
use utils::interpolate_vecs_value::{get_poly_num, InterpolateVecsValue, QueryVecsResult};
use utils::merkle_tree::{MerkleTreeProver, MerkleTreeVerifier, MERKLE_ROOT_SIZE};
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

/// Evaluate a base-field multilinear polynomial at an F_{p^2} point.
pub fn evaluate_mle_ext(
    poly: &MultilinearPolynomial<Goldilocks>,
    point: &[Goldilocks2],
) -> Goldilocks2 {
    let len = poly.coefficients().len();
    assert_eq!(1 << point.len(), len);
    let mut res: Vec<Goldilocks2> = poly
        .coefficients()
        .iter()
        .map(|&c| from_base(c))
        .collect();
    for (index, coeff) in point.iter().enumerate() {
        for i in (0..len).step_by(2 << index) {
            let x = *coeff * res[i + (1 << index)];
            res[i] += x;
        }
    }
    res[0]
}

/// Tensor product \otimes_k (1, x_k) over F_{p^2}.
pub fn get_tensor_ext(x: &[Goldilocks2]) -> Vec<Goldilocks2> {
    let mut ret = vec![Goldilocks2::one()];
    for &xi in x {
        let mut session: Vec<Goldilocks2> = ret.iter().map(|&e| e * xi).collect();
        ret.append(&mut session);
    }
    ret
}

/// Query counts for 100-bit target query soundness at rate rho = 1/8 (CODE_RATE = 3):
/// - Conjectural capacity bound: ceil(100 / log2(1/rho)) = ceil(100 / 3) = 34
/// - Proved Johnson bound:       ceil(100 / log2(1/sqrt(rho))) = ceil(100 / 1.5) = 67
/// - Proved unique decoding:     ceil(100 / log2(2/(1+rho))) = ceil(100 / log2(16/9)) = 121
pub const QUERIES_CONJECTURAL_100: usize = 34;
pub const QUERIES_JOHNSON_100: usize = 67;
pub const QUERIES_UNIQUE_DECODING_100: usize = 121;

/// Random oracle sampling all algebraic challenges in F_{p^2} (128-bit).
#[derive(Debug, Clone)]
pub struct ExtRandomOracle {
    /// Independent challenge alpha in F_{p^2} for Protocol 3 ZK masking combination.
    pub alpha: Goldilocks2,
    /// Batch FRI RLC challenge in F_{p^2}.
    pub rlc: Goldilocks2,
    /// Per-round FRI folding challenges in F_{p^2}.
    pub folding_challenges: Vec<Goldilocks2>,
    /// Query indices for the query phase.
    pub query_list: Vec<usize>,
}

impl ExtRandomOracle {
    pub fn new(total_round: usize, query_num: usize) -> Self {
        let mut rng = rand::thread_rng();
        Self::new_with_rng(&mut rng, total_round, query_num)
    }

    pub fn new_with_rng<R: Rng>(rng: &mut R, total_round: usize, query_num: usize) -> Self {
        Self {
            alpha: Goldilocks2::rand(rng),
            rlc: Goldilocks2::rand(rng),
            folding_challenges: (0..total_round)
                .map(|_| Goldilocks2::rand(rng))
                .collect(),
            query_list: (0..query_num).map(|_| rng.gen()).collect(),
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

    fn query(&self, leaf_indices: &[usize]) -> ExtQueryResult {
        let len = self.merkle_tree.leave_num();
        let proof_values = leaf_indices
            .iter()
            .flat_map(|&j| [(j, self.value[j]), (j + len, self.value[j + len])])
            .collect();
        let proof_bytes = self.merkle_tree.open(&leaf_indices.to_vec());
        ExtQueryResult {
            proof_bytes,
            proof_values,
        }
    }
}

#[derive(Clone, Debug)]
pub struct ExtQueryResult {
    pub proof_bytes: Vec<u8>,
    pub proof_values: HashMap<usize, Goldilocks2>,
}

impl ExtQueryResult {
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

    pub fn path_proof_size(&self) -> usize {
        self.proof_bytes.len()
    }

    pub fn field_proof_size(&self) -> usize {
        self.proof_values.len() * size_of::<Goldilocks2>()
    }

    pub fn proof_size(&self) -> usize {
        self.path_proof_size() + self.field_proof_size()
    }
}

/// Linear combination of base-field vectors with F_{p^2} weights.
fn linear_combine_base_with_ext(
    weights: &[Goldilocks2],
    vecs: &[Vec<Goldilocks>],
) -> Vec<Goldilocks2> {
    assert_eq!(weights.len(), vecs.len());
    let len = vecs[0].len();
    let mut acc = vec![Goldilocks2::zero(); len];
    for (&w, v) in weights.iter().zip(vecs.iter()) {
        for (dst, &src) in acc.iter_mut().zip(v.iter()) {
            *dst += mul_base(w, src);
        }
    }
    acc
}

/// Horner-order RLC matching original prover/verifier:
/// `(((v_0 * r + v_1) * r + v_2) * ... + v_{k-1})`
/// computed via precomputed powers `r^{k-1}, r^{k-2}, ..., 1` using cheap F_{p^2} * F_p muls.
fn rlc_base_vecs_ext(rlc: Goldilocks2, vecs: &[Vec<Goldilocks>]) -> Vec<Goldilocks2> {
    let k = vecs.len();
    let mut weights = vec![Goldilocks2::one(); k];
    for i in (0..k - 1).rev() {
        weights[i] = weights[i + 1] * rlc;
    }
    linear_combine_base_with_ext(&weights, vecs)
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
            let diff_scaled = mul_base(x - nx, coset_inv);
            let new_v = (x + nx) + parameter * diff_scaled;
            mul_base(new_v, inv_2)
        })
        .collect()
}

// ============================================================================
// Non-ZK PIP_FRI with F_{p^2} challenges
// ============================================================================

#[derive(Clone)]
pub struct ExtProver {
    pub total_round: usize,
    pub interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    pub interpolate_initial_polynomials: InterpolateVecsValue<Goldilocks>,
    functions: Vec<ExtInterpolateValue>,
    foldings: Vec<ExtInterpolateValue>,
    final_value: Option<Goldilocks2>,
}

impl ExtProver {
    /// Commit phase (purely over 64-bit base field F_p):
    /// shreds polynomial into shards, runs base-field NTTs, and builds the packed Merkle tree.
    pub fn commit(
        total_round: usize,
        interpolate_cosets: &[GeneralEvaluationDomain<Goldilocks>],
        polynomial: &MultilinearPolynomial<Goldilocks>,
    ) -> (Self, [u8; MERKLE_ROOT_SIZE]) {
        let poly_num = get_poly_num(polynomial);
        let interpolation_sub_polynomials: Vec<Vec<Goldilocks>> = polynomial
            .chunks(poly_num)
            .iter()
            .map(|x| interpolate_cosets[0].fft(x.coefficients()))
            .collect();
        let interpolate_initial_polynomials =
            InterpolateVecsValue::new(interpolation_sub_polynomials);
        let commitment = interpolate_initial_polynomials.commit();

        let prover = Self {
            total_round,
            interpolate_cosets: interpolate_cosets.to_vec(),
            interpolate_initial_polynomials,
            functions: vec![],
            foldings: vec![],
            final_value: None,
        };
        (prover, commitment)
    }

    fn evaluation_next_domain(
        &self,
        round: usize,
        rlc_poly: &[Goldilocks2],
        last_challenge: Option<Goldilocks2>,
        cur_challenge: Goldilocks2,
    ) -> Vec<Goldilocks2> {
        let len = self.interpolate_cosets[round].size();
        let get_folding_value = if round == 0 {
            rlc_poly
        } else {
            &self.foldings[round - 1].value
        };
        let coset = &self.interpolate_cosets[round];
        let mut res = Vec::with_capacity(len / 2);

        if round == 0 {
            assert!(last_challenge.is_none());
            for i in 0..(len / 2) {
                let x = get_folding_value[i];
                let nx = get_folding_value[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                let new_v = (x + nx) + cur_challenge * mul_base(x - nx, coset_inv);
                res.push(new_v);
            }
        } else {
            let fv = &self.functions[round - 1].value;
            let last_sq = last_challenge.unwrap().square();
            for i in 0..(len / 2) {
                let phi_x = get_folding_value[i] + last_sq * fv[i];
                let phi_nx = get_folding_value[i + len / 2] + last_sq * fv[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                let new_v = (phi_x + phi_nx) + cur_challenge * mul_base(phi_x - phi_nx, coset_inv);
                res.push(new_v);
            }
        }
        res
    }

    /// Open phase (over 128-bit extension field F_{p^2}).
    pub fn open(
        &mut self,
        sub_open_point: &[Goldilocks2],
        tensor: &[Goldilocks2],
        oracle: &ExtRandomOracle,
        verifier: &mut ExtVerifier,
    ) -> (
        QueryVecsResult<Goldilocks>,
        Vec<ExtQueryResult>,
        Vec<ExtQueryResult>,
    ) {
        self.functions.clear();
        self.foldings.clear();

        let base_vecs = &self.interpolate_initial_polynomials.values;
        let rlc_polynomial = rlc_base_vecs_ext(oracle.rlc, base_vecs);
        let tensor_polynomial = linear_combine_base_with_ext(tensor, base_vecs);

        // 1. Fold target virtual polynomial f_0 -> f_1 -> ... -> f_{total_round}
        let mut evaluation = None;
        for round in 0..self.total_round {
            let next_eval = fold_ext(
                if round == 0 {
                    &tensor_polynomial
                } else {
                    &self.functions[round - 1].value
                },
                sub_open_point[round],
                &self.interpolate_cosets[round],
            );
            if round < self.total_round - 1 {
                self.functions.push(ExtInterpolateValue::new(next_eval));
            } else {
                evaluation = Some(next_eval[0]);
            }
        }
        for func in &self.functions {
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
            let next_eval =
                self.evaluation_next_domain(i, &rlc_polynomial, last_challenge, cur_challenge);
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
        let mut functions_res = Vec::with_capacity(self.total_round - 1);
        let mut polynomial_res = None;
        let mut leaf_indices = oracle.query_list.clone();

        for i in 0..self.total_round {
            let len = self.interpolate_cosets[i].size();
            leaf_indices = leaf_indices.iter().map(|&v| v % (len >> 1)).collect();
            leaf_indices.sort();
            leaf_indices.dedup();

            if i == 0 {
                polynomial_res = Some(self.interpolate_initial_polynomials.query(&leaf_indices));
            } else {
                functions_res.push(self.functions[i - 1].query(&leaf_indices));
                folding_res.push(self.foldings[i - 1].query(&leaf_indices));
            }
        }
        (polynomial_res.unwrap(), folding_res, functions_res)
    }
}

#[derive(Clone, Debug)]
pub struct ExtVerifier {
    total_round: usize,
    interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    initial_proof: MerkleTreeVerifier,
    function_root: Vec<MerkleTreeVerifier>,
    folding_root: Vec<MerkleTreeVerifier>,
    oracle: ExtRandomOracle,
    final_value: Option<Goldilocks2>,
    evaluation: Option<Goldilocks2>,
    open_point: Vec<Goldilocks2>,
    combination: Vec<Goldilocks2>,
}

impl ExtVerifier {
    pub fn new(
        total_round: usize,
        commitment: [u8; MERKLE_ROOT_SIZE],
        coset: &[GeneralEvaluationDomain<Goldilocks>],
        oracle: &ExtRandomOracle,
        open_point: &[Goldilocks2],
        combination: &[Goldilocks2],
    ) -> Self {
        Self {
            total_round,
            interpolate_cosets: coset.to_vec(),
            initial_proof: MerkleTreeVerifier::new(coset[0].size() / 2, &commitment),
            function_root: vec![],
            folding_root: vec![],
            oracle: oracle.clone(),
            final_value: None,
            evaluation: None,
            open_point: open_point.to_vec(),
            combination: combination.to_vec(),
        }
    }

    pub fn set_evaluation(&mut self, evaluation: Goldilocks2) {
        self.evaluation = Some(evaluation);
    }

    pub fn set_function(&mut self, leave_number: usize, function_root: &[u8; MERKLE_ROOT_SIZE]) {
        self.function_root.push(MerkleTreeVerifier {
            merkle_root: *function_root,
            leave_number,
        });
    }

    pub fn receive_folding_root(
        &mut self,
        leave_number: usize,
        folding_root: [u8; MERKLE_ROOT_SIZE],
    ) {
        self.folding_root.push(MerkleTreeVerifier {
            leave_number,
            merkle_root: folding_root,
        });
    }

    pub fn set_final_value(&mut self, value: Goldilocks2) {
        self.final_value = Some(value);
    }

    pub fn verify(
        &self,
        polynomial_proof: &QueryVecsResult<Goldilocks>,
        folding_proof: &[ExtQueryResult],
        function_proof: &[ExtQueryResult],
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
                if !polynomial_proof.verify_merkle_tree(&leaf_indices, &self.initial_proof) {
                    return false;
                }
            } else {
                if !function_proof[i - 1].verify_merkle_tree(&leaf_indices, &self.function_root[i - 1])
                {
                    return false;
                }
                if !folding_proof[i - 1].verify_merkle_tree(&leaf_indices, &self.folding_root[i - 1])
                {
                    return false;
                }
            }

            let last_challenge = if i == 0 {
                None
            } else {
                Some(self.oracle.folding_challenges[i - 1])
            };
            let cur_challenge = self.oracle.folding_challenges[i];

            let get_folding_value: HashMap<usize, Goldilocks2> = if i == 0 {
                let values_map = &polynomial_proof.proof_values;
                let mut new_map = HashMap::with_capacity(leaf_indices.len() * 2);
                for &j in &leaf_indices {
                    let f_x_vals = &values_map[&j];
                    let f_nx_vals = &values_map[&(j + domain_size / 2)];
                    let mut f_x = from_base(f_x_vals[0]);
                    let mut f_nx = from_base(f_nx_vals[0]);
                    for k in 1..f_x_vals.len() {
                        f_x = f_x * self.oracle.rlc + from_base(f_x_vals[k]);
                        f_nx = f_nx * self.oracle.rlc + from_base(f_nx_vals[k]);
                    }
                    new_map.insert(j, f_x);
                    new_map.insert(j + domain_size / 2, f_nx);
                }
                new_map
            } else {
                folding_proof[i - 1].proof_values.clone()
            };

            let function_values: HashMap<usize, Goldilocks2> = if i == 0 {
                let values_map = &polynomial_proof.proof_values;
                let mut new_map = HashMap::with_capacity(leaf_indices.len() * 2);
                for &j in &leaf_indices {
                    let f_x_vals = &values_map[&j];
                    let f_nx_vals = &values_map[&(j + domain_size / 2)];
                    let mut f_x = Goldilocks2::zero();
                    let mut f_nx = Goldilocks2::zero();
                    for k in 0..self.combination.len() {
                        f_x += mul_base(self.combination[k], f_x_vals[k]);
                        f_nx += mul_base(self.combination[k], f_nx_vals[k]);
                    }
                    new_map.insert(j, f_x);
                    new_map.insert(j + domain_size / 2, f_nx);
                }
                new_map
            } else {
                function_proof[i - 1].proof_values.clone()
            };

            for &j in &leaf_indices {
                let coset_inv = self.interpolate_cosets[i].element(j).inverse().unwrap();
                let f_x = function_values[&j];
                let f_nx = function_values[&(j + domain_size / 2)];

                // Check FRI folding consistency
                if i != 0 {
                    let p_x = get_folding_value[&j];
                    let p_nx = get_folding_value[&(j + domain_size / 2)];
                    let last_sq = last_challenge.unwrap().square();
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
                } else {
                    let x = get_folding_value[&j];
                    let nx = get_folding_value[&(j + domain_size / 2)];
                    let v = (x + nx) + cur_challenge * mul_base(x - nx, coset_inv);
                    if v != folding_proof[0].proof_values[&j] {
                        return false;
                    }
                }

                // Check function folding consistency (including round i = 0!)
                let v = (f_x + f_nx) + self.open_point[i] * mul_base(f_x - f_nx, coset_inv);
                if i < self.total_round - 1 {
                    if v != mul_base(function_proof[i].proof_values[&j], two) {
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

// ============================================================================
// ZK-PIP_FRI (Protocol 3) with F_{p^2} challenges
// ============================================================================

#[derive(Clone)]
pub struct ExtZKProver {
    pub total_round: usize,
    pub interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    pub interpolate_initial_polynomials: InterpolateVecsValue<Goldilocks>,
    pub poly_s: MultilinearPolynomial<Goldilocks>,
    functions: Vec<ExtInterpolateValue>,
    foldings: Vec<ExtInterpolateValue>,
    final_value: Option<Goldilocks2>,
}

impl ExtZKProver {
    /// Commit phase for Protocol 3 (purely over 64-bit base field F_p):
    /// pads each shard with m random F_p entries, samples random masking polynomial s(X),
    /// runs base-field NTTs, and builds a single packed Merkle tree.
    pub fn commit(
        total_round: usize,
        interpolate_cosets: &[GeneralEvaluationDomain<Goldilocks>],
        polynomial: &MultilinearPolynomial<Goldilocks>,
    ) -> (Self, [u8; MERKLE_ROOT_SIZE]) {
        let poly_num = get_poly_num(polynomial);
        let mut rng = rand::thread_rng();

        let mut interpolation_sub_polynomials: Vec<Vec<Goldilocks>> = polynomial
            .chunks(poly_num)
            .iter()
            .map(|x| {
                let coeffs = x.coefficients();
                let mut combined = Vec::with_capacity(coeffs.len() * 2);
                combined.extend_from_slice(coeffs);
                combined.extend((0..coeffs.len()).map(|_| Goldilocks::rand(&mut rng)));
                interpolate_cosets[0].fft(&combined)
            })
            .collect();

        let poly_s: MultilinearPolynomial<Goldilocks> = MultilinearPolynomial::rand(total_round);
        let interpolation_s = interpolate_cosets[0].fft(poly_s.coefficients());
        interpolation_sub_polynomials.push(interpolation_s);

        let interpolate_initial_polynomials =
            InterpolateVecsValue::new(interpolation_sub_polynomials);
        let commitment = interpolate_initial_polynomials.commit();

        let prover = Self {
            total_round,
            interpolate_cosets: interpolate_cosets.to_vec(),
            interpolate_initial_polynomials,
            poly_s,
            functions: vec![],
            foldings: vec![],
            final_value: None,
        };
        (prover, commitment)
    }

    fn evaluation_next_domain(
        &self,
        round: usize,
        rlc_poly: &[Goldilocks2],
        last_challenge: Option<Goldilocks2>,
        cur_challenge: Goldilocks2,
    ) -> Vec<Goldilocks2> {
        let len = self.interpolate_cosets[round].size();
        let get_folding_value = if round == 0 {
            rlc_poly
        } else {
            &self.foldings[round - 1].value
        };
        let coset = &self.interpolate_cosets[round];
        let mut res = Vec::with_capacity(len / 2);

        if round == 0 {
            assert!(last_challenge.is_none());
            for i in 0..(len / 2) {
                let x = get_folding_value[i];
                let nx = get_folding_value[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                let new_v = (x + nx) + cur_challenge * mul_base(x - nx, coset_inv);
                res.push(new_v);
            }
        } else {
            let fv = &self.functions[round - 1].value;
            let last_sq = last_challenge.unwrap().square();
            for i in 0..(len / 2) {
                let phi_x = get_folding_value[i] + last_sq * fv[i];
                let phi_nx = get_folding_value[i + len / 2] + last_sq * fv[i + len / 2];
                let coset_inv = coset.element(i).inverse().unwrap();
                let new_v = (phi_x + phi_nx) + cur_challenge * mul_base(phi_x - phi_nx, coset_inv);
                res.push(new_v);
            }
        }
        res
    }

    /// Open phase for Protocol 3 with independent alpha in F_{p^2} (128-bit cancellation bound).
    pub fn open(
        &mut self,
        sub_open_point: &[Goldilocks2],
        tensor: &[Goldilocks2],
        oracle: &ExtRandomOracle,
        verifier: &mut ExtZKVerifier,
    ) -> (
        QueryVecsResult<Goldilocks>,
        Vec<ExtQueryResult>,
        Vec<ExtQueryResult>,
    ) {
        self.functions.clear();
        self.foldings.clear();

        let all_vecs = &self.interpolate_initial_polynomials.values;
        let num_sub = all_vecs.len() - 1;
        let sub_vecs = &all_vecs[..num_sub];
        let s_vec = &all_vecs[num_sub];

        // RLC over all (ell + 1) base-field codewords using oracle.rlc in F_{p^2}
        let rlc_polynomial = rlc_base_vecs_ext(oracle.rlc, all_vecs);

        // Virtual masked polynomial f' + alpha * s using independent oracle.alpha in F_{p^2}
        let mut tensor_polynomial = linear_combine_base_with_ext(tensor, sub_vecs);
        for (dst, &s_val) in tensor_polynomial.iter_mut().zip(s_vec.iter()) {
            *dst += mul_base(oracle.alpha, s_val);
        }

        // 1. Fold masked target polynomial
        let mut evaluation = None;
        for round in 0..self.total_round {
            let next_eval = fold_ext(
                if round == 0 {
                    &tensor_polynomial
                } else {
                    &self.functions[round - 1].value
                },
                sub_open_point[round],
                &self.interpolate_cosets[round],
            );
            if round < self.total_round - 1 {
                self.functions.push(ExtInterpolateValue::new(next_eval));
            } else {
                evaluation = Some(next_eval[0]);
            }
        }
        for func in &self.functions {
            verifier.set_function(func.leave_num(), &func.commit());
        }
        let evaluation_s = evaluate_mle_ext(&self.poly_s, sub_open_point);
        verifier.set_s_evaluation(evaluation_s);
        verifier.set_evaluation(evaluation.unwrap());

        // 2. Rolling batch FRI foldings over F_{p^2}
        for i in 0..self.total_round {
            let cur_challenge = oracle.folding_challenges[i];
            let last_challenge = if i > 0 {
                Some(oracle.folding_challenges[i - 1])
            } else {
                None
            };
            let next_eval =
                self.evaluation_next_domain(i, &rlc_polynomial, last_challenge, cur_challenge);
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
        let mut functions_res = Vec::with_capacity(self.total_round - 1);
        let mut polynomial_res = None;
        let mut leaf_indices = oracle.query_list.clone();

        for i in 0..self.total_round {
            let len = self.interpolate_cosets[i].size();
            leaf_indices = leaf_indices.iter().map(|&v| v % (len >> 1)).collect();
            leaf_indices.sort();
            leaf_indices.dedup();

            if i == 0 {
                polynomial_res = Some(self.interpolate_initial_polynomials.query(&leaf_indices));
            } else {
                functions_res.push(self.functions[i - 1].query(&leaf_indices));
                folding_res.push(self.foldings[i - 1].query(&leaf_indices));
            }
        }
        (polynomial_res.unwrap(), folding_res, functions_res)
    }
}

#[derive(Clone, Debug)]
pub struct ExtZKVerifier {
    total_round: usize,
    interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    initial_proof: MerkleTreeVerifier,
    function_root: Vec<MerkleTreeVerifier>,
    folding_root: Vec<MerkleTreeVerifier>,
    oracle: ExtRandomOracle,
    final_value: Option<Goldilocks2>,
    evaluation: Option<Goldilocks2>,
    evaluation_s: Option<Goldilocks2>,
    open_point: Vec<Goldilocks2>,
    combination: Vec<Goldilocks2>,
}

impl ExtZKVerifier {
    pub fn new(
        total_round: usize,
        commitment: [u8; MERKLE_ROOT_SIZE],
        coset: &[GeneralEvaluationDomain<Goldilocks>],
        oracle: &ExtRandomOracle,
        open_point: &[Goldilocks2],
        combination: &[Goldilocks2],
    ) -> Self {
        Self {
            total_round,
            interpolate_cosets: coset.to_vec(),
            initial_proof: MerkleTreeVerifier::new(coset[0].size() / 2, &commitment),
            function_root: vec![],
            folding_root: vec![],
            oracle: oracle.clone(),
            final_value: None,
            evaluation: None,
            evaluation_s: None,
            open_point: open_point.to_vec(),
            combination: combination.to_vec(),
        }
    }

    pub fn set_evaluation(&mut self, evaluation: Goldilocks2) {
        self.evaluation = Some(evaluation);
    }

    pub fn set_s_evaluation(&mut self, evaluation_s: Goldilocks2) {
        self.evaluation_s = Some(evaluation_s);
    }

    pub fn set_function(&mut self, leave_number: usize, function_root: &[u8; MERKLE_ROOT_SIZE]) {
        self.function_root.push(MerkleTreeVerifier {
            merkle_root: *function_root,
            leave_number,
        });
    }

    pub fn receive_folding_root(
        &mut self,
        leave_number: usize,
        folding_root: [u8; MERKLE_ROOT_SIZE],
    ) {
        self.folding_root.push(MerkleTreeVerifier {
            leave_number,
            merkle_root: folding_root,
        });
    }

    pub fn set_final_value(&mut self, value: Goldilocks2) {
        self.final_value = Some(value);
    }

    pub fn verify(
        &self,
        polynomial_proof: &QueryVecsResult<Goldilocks>,
        folding_proof: &[ExtQueryResult],
        function_proof: &[ExtQueryResult],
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
                if !polynomial_proof.verify_merkle_tree(&leaf_indices, &self.initial_proof) {
                    return false;
                }
            } else {
                if !function_proof[i - 1].verify_merkle_tree(&leaf_indices, &self.function_root[i - 1])
                {
                    return false;
                }
                if !folding_proof[i - 1].verify_merkle_tree(&leaf_indices, &self.folding_root[i - 1])
                {
                    return false;
                }
            }

            let last_challenge = if i == 0 {
                None
            } else {
                Some(self.oracle.folding_challenges[i - 1])
            };
            let cur_challenge = self.oracle.folding_challenges[i];

            let get_folding_value: HashMap<usize, Goldilocks2> = if i == 0 {
                let values_map = &polynomial_proof.proof_values;
                let mut new_map = HashMap::with_capacity(leaf_indices.len() * 2);
                for &j in &leaf_indices {
                    let f_x_vals = &values_map[&j];
                    let f_nx_vals = &values_map[&(j + domain_size / 2)];
                    let mut f_x = from_base(f_x_vals[0]);
                    let mut f_nx = from_base(f_nx_vals[0]);
                    for k in 1..f_x_vals.len() {
                        f_x = f_x * self.oracle.rlc + from_base(f_x_vals[k]);
                        f_nx = f_nx * self.oracle.rlc + from_base(f_nx_vals[k]);
                    }
                    new_map.insert(j, f_x);
                    new_map.insert(j + domain_size / 2, f_nx);
                }
                new_map
            } else {
                folding_proof[i - 1].proof_values.clone()
            };

            let function_values: HashMap<usize, Goldilocks2> = if i == 0 {
                let values_map = &polynomial_proof.proof_values;
                let mut new_map = HashMap::with_capacity(leaf_indices.len() * 2);
                for &j in &leaf_indices {
                    let f_x_vals = &values_map[&j];
                    let f_nx_vals = &values_map[&(j + domain_size / 2)];
                    assert_eq!(f_x_vals.len(), self.combination.len() + 1);
                    let mut f_x = Goldilocks2::zero();
                    let mut f_nx = Goldilocks2::zero();
                    for k in 0..self.combination.len() {
                        f_x += mul_base(self.combination[k], f_x_vals[k]);
                        f_nx += mul_base(self.combination[k], f_nx_vals[k]);
                    }
                    // Add independent alpha * s(x) masking term (Protocol 3)
                    let s_idx = self.combination.len();
                    f_x += mul_base(self.oracle.alpha, f_x_vals[s_idx]);
                    f_nx += mul_base(self.oracle.alpha, f_nx_vals[s_idx]);
                    new_map.insert(j, f_x);
                    new_map.insert(j + domain_size / 2, f_nx);
                }
                new_map
            } else {
                function_proof[i - 1].proof_values.clone()
            };

            for &j in &leaf_indices {
                let coset_inv = self.interpolate_cosets[i].element(j).inverse().unwrap();
                let f_x = function_values[&j];
                let f_nx = function_values[&(j + domain_size / 2)];

                if i != 0 {
                    let p_x = get_folding_value[&j];
                    let p_nx = get_folding_value[&(j + domain_size / 2)];
                    let last_sq = last_challenge.unwrap().square();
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
                } else {
                    let x = get_folding_value[&j];
                    let nx = get_folding_value[&(j + domain_size / 2)];
                    let v = (x + nx) + cur_challenge * mul_base(x - nx, coset_inv);
                    if v != folding_proof[0].proof_values[&j] {
                        return false;
                    }
                }

                // Check masked function folding consistency (including round i = 0!)
                let v = (f_x + f_nx) + self.open_point[i] * mul_base(f_x - f_nx, coset_inv);
                if i < self.total_round - 1 {
                    if v != mul_base(function_proof[i].proof_values[&j], two) {
                        return false;
                    }
                } else {
                    let target = evaluation + self.oracle.alpha * self.evaluation_s.unwrap();
                    if v != mul_base(target, two) {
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

pub fn ext_proof_size_bytes(
    total_round: usize,
    polynomial_proof: &QueryVecsResult<Goldilocks>,
    folding_proof: &[ExtQueryResult],
    function_proof: &[ExtQueryResult],
    is_zk: bool,
) -> usize {
    let path_and_vals: usize = folding_proof.iter().map(|x| x.proof_size()).sum::<usize>()
        + polynomial_proof.proof_size()
        + function_proof.iter().map(|x| x.proof_size()).sum::<usize>();
    let roots = (2 * total_round - 3) * MERKLE_ROOT_SIZE;
    let final_scalars = if is_zk { 3 } else { 2 } * size_of::<Goldilocks2>();
    path_and_vals + roots + final_scalars
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use utils::helper::Helper;
    use utils::interpolate_vecs_value::get_sub_variable_num;

    #[test]
    fn test_ext_pip_fri_completeness_and_soundness() {
        let mut rng = StdRng::seed_from_u64(123);
        let variable_num = 12;
        let polynomial = MultilinearPolynomial::<Goldilocks>::rand(variable_num);
        let point: Vec<Goldilocks2> = (0..variable_num)
            .map(|_| Goldilocks2::rand(&mut rng))
            .collect();
        let eval = evaluate_mle_ext(&polynomial, &point);

        let sub_variable_num = get_sub_variable_num(&polynomial);
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        let tensor = get_tensor_ext(remaining_var);

        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (sub_variable_num + CODE_RATE),
            Goldilocks::rand(&mut rng),
        )
        .unwrap()];
        for i in 1..sub_variable_num {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
        }

        let oracle = ExtRandomOracle::new_with_rng(&mut rng, sub_variable_num, QUERIES_CONJECTURAL_100);
        let (mut prover, commitment) =
            ExtProver::commit(sub_variable_num, &interpolate_cosets, &polynomial);
        let mut verifier = ExtVerifier::new(
            sub_variable_num,
            commitment,
            &interpolate_cosets,
            &oracle,
            sub_open_point,
            &tensor,
        );

        let (poly_proof, fold_proof, func_proof) =
            prover.open(sub_open_point, &tensor, &oracle, &mut verifier);
        assert!(verifier.verify(&poly_proof, &fold_proof, &func_proof, eval));
        assert!(!verifier.verify(
            &poly_proof,
            &fold_proof,
            &func_proof,
            eval + Goldilocks2::one()
        ));
    }

    #[test]
    fn test_ext_zk_pip_fri_completeness_and_soundness() {
        let mut rng = StdRng::seed_from_u64(456);
        let variable_num = 12;
        let polynomial = MultilinearPolynomial::<Goldilocks>::rand(variable_num);
        let point: Vec<Goldilocks2> = (0..variable_num)
            .map(|_| Goldilocks2::rand(&mut rng))
            .collect();
        let eval = evaluate_mle_ext(&polynomial, &point);

        let sub_variable_num = get_sub_variable_num(&polynomial);
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        let mut zk_open_point = sub_open_point.to_vec();
        zk_open_point.push(Goldilocks2::zero());
        let tensor = get_tensor_ext(remaining_var);

        let total_round = sub_variable_num + 1;
        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (total_round + CODE_RATE),
            Goldilocks::rand(&mut rng),
        )
        .unwrap()];
        for i in 1..total_round {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
        }

        let oracle = ExtRandomOracle::new_with_rng(&mut rng, total_round, QUERIES_CONJECTURAL_100);
        let (mut prover, commitment) =
            ExtZKProver::commit(total_round, &interpolate_cosets, &polynomial);
        let mut verifier = ExtZKVerifier::new(
            total_round,
            commitment,
            &interpolate_cosets,
            &oracle,
            &zk_open_point,
            &tensor,
        );

        let (poly_proof, fold_proof, func_proof) =
            prover.open(&zk_open_point, &tensor, &oracle, &mut verifier);
        assert!(verifier.verify(&poly_proof, &fold_proof, &func_proof, eval));
        assert!(!verifier.verify(
            &poly_proof,
            &fold_proof,
            &func_proof,
            eval + Goldilocks2::one()
        ));
    }
}
