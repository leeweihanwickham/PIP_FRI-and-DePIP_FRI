//! DeepFold with quadratic extension-field (F_{p^2}) interactive challenges (STEP = 1).
//!
//! Polynomial NTT and initial Merkle tree commitment remain in the 64-bit Goldilocks base field
//! F_p, while DEEP out-of-domain points, opening points, sumcheck evaluations, and FRI folding
//! challenges are sampled from the 128-bit quadratic extension field F_{p^2} = F_p[u]/(u^2 - 7).

use ark_ff::{BigInteger, Field, One, PrimeField, UniformRand, Zero};
use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
use rand::Rng;
use std::collections::HashMap;
use std::mem::size_of;
use utils::goldilocks::{Goldilocks, Goldilocks2};
use utils::helper::{Helper, MultilinearPolynomial};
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

#[derive(Debug, Clone)]
pub struct ExtDeepFoldOracle {
    pub folding_challenges: Vec<Goldilocks2>,
    pub deep: Vec<Goldilocks2>,
    pub query_list: Vec<usize>,
}

impl ExtDeepFoldOracle {
    pub fn new_with_rng<R: Rng>(rng: &mut R, total_round: usize, query_num: usize) -> Self {
        Self {
            folding_challenges: (0..total_round)
                .map(|_| Goldilocks2::rand(rng))
                .collect(),
            deep: (0..total_round)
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
                .map(|i| Helper::as_bytes_vec(&[value[i], value[i + len]]))
                .collect(),
        );
        Self { value, merkle_tree }
    }

    fn commit(&self) -> [u8; MERKLE_ROOT_SIZE] {
        self.merkle_tree.commit()
    }

    fn query(&self, leaf_indices: &[usize]) -> BaseVQueryResult {
        let len = self.merkle_tree.leave_num();
        let proof_values = leaf_indices
            .iter()
            .flat_map(|&j| [(j, self.value[j]), (j + len, self.value[j + len])])
            .collect();
        let proof_bytes = self.merkle_tree.open(&leaf_indices.to_vec());
        BaseVQueryResult {
            proof_bytes,
            proof_values,
        }
    }
}

#[derive(Clone)]
pub struct BaseVQueryResult {
    pub proof_bytes: Vec<u8>,
    pub proof_values: HashMap<usize, Goldilocks>,
}

impl BaseVQueryResult {
    pub fn verify_merkle_tree(
        &self,
        leaf_indices: &[usize],
        merkle_verifier: &MerkleTreeVerifier,
    ) -> bool {
        let len = merkle_verifier.leave_number;
        let leaves: Vec<Vec<u8>> = leaf_indices
            .iter()
            .map(|&x| Helper::as_bytes_vec(&[self.proof_values[&x], self.proof_values[&(x + len)]]))
            .collect();
        merkle_verifier.verify(self.proof_bytes.clone(), &leaf_indices.to_vec(), &leaves)
    }

    pub fn proof_size(&self) -> usize {
        self.proof_bytes.len() + self.proof_values.len() * size_of::<Goldilocks>()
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

    fn commit(&self) -> [u8; MERKLE_ROOT_SIZE] {
        self.merkle_tree.commit()
    }

    fn query(&self, leaf_indices: &[usize]) -> ExtVQueryResult {
        let len = self.merkle_tree.leave_num();
        let proof_values = leaf_indices
            .iter()
            .flat_map(|&j| [(j, self.value[j]), (j + len, self.value[j + len])])
            .collect();
        let proof_bytes = self.merkle_tree.open(&leaf_indices.to_vec());
        ExtVQueryResult {
            proof_bytes,
            proof_values,
        }
    }
}

#[derive(Clone)]
pub struct ExtVQueryResult {
    pub proof_bytes: Vec<u8>,
    pub proof_values: HashMap<usize, Goldilocks2>,
}

impl ExtVQueryResult {
    pub fn verify_merkle_tree(
        &self,
        leaf_indices: &[usize],
        merkle_verifier: &MerkleTreeVerifier,
    ) -> bool {
        let len = merkle_verifier.leave_number;
        let leaves: Vec<Vec<u8>> = leaf_indices
            .iter()
            .map(|&x| ext_pair_to_bytes(self.proof_values[&x], self.proof_values[&(x + len)]))
            .collect();
        merkle_verifier.verify(self.proof_bytes.clone(), &leaf_indices.to_vec(), &leaves)
    }

    pub fn proof_size(&self) -> usize {
        self.proof_bytes.len() + self.proof_values.len() * size_of::<Goldilocks2>()
    }
}

#[derive(Clone)]
struct ExtDeepEval {
    point: Vec<Goldilocks2>,
    first_eval: Goldilocks2,
    else_evals: Vec<Goldilocks2>,
}

impl ExtDeepEval {
    fn eval_ext(point: &[Goldilocks2], poly_hypercube: &[Goldilocks2]) -> Goldilocks2 {
        let mut buf = poly_hypercube.to_vec();
        let mut len = buf.len();
        assert_eq!(len, 1 << point.len());
        let one = Goldilocks2::one();
        for &v in point {
            let one_minus_v = one - v;
            len >>= 1;
            for i in 0..len {
                buf[i] = buf[i] * one_minus_v + buf[i + len] * v;
            }
        }
        buf[0]
    }

    fn eval_from_base(point: &[Goldilocks2], base_hypercube: &[Goldilocks]) -> Goldilocks2 {
        let len = base_hypercube.len();
        assert_eq!(len, 1 << point.len());
        let half = len >> 1;
        let v0 = point[0];
        let one_minus_v0 = Goldilocks2::one() - v0;
        let mut buf: Vec<Goldilocks2> = (0..half)
            .map(|i| mul_base(one_minus_v0, base_hypercube[i]) + mul_base(v0, base_hypercube[i + half]))
            .collect();
        let mut cur_len = half;
        let one = Goldilocks2::one();
        for &v in &point[1..] {
            let one_minus_v = one - v;
            cur_len >>= 1;
            for i in 0..cur_len {
                buf[i] = buf[i] * one_minus_v + buf[i + cur_len] * v;
            }
        }
        buf[0]
    }

    fn new_from_base(point: Vec<Goldilocks2>, base_hypercube: &[Goldilocks]) -> Self {
        let first_eval = Self::eval_from_base(&point, base_hypercube);
        Self {
            point,
            first_eval,
            else_evals: vec![],
        }
    }

    fn new_from_ext(point: Vec<Goldilocks2>, ext_hypercube: &[Goldilocks2]) -> Self {
        let first_eval = Self::eval_ext(&point, ext_hypercube);
        Self {
            point,
            first_eval,
            else_evals: vec![],
        }
    }

    fn append_else_eval(&mut self, ext_hypercube: &[Goldilocks2]) {
        let mut point = self.point[self.else_evals.len()..].to_vec();
        point[0] += Goldilocks2::one();
        self.else_evals.push(Self::eval_ext(&point, ext_hypercube));
    }

    fn verify(&self, challenges: &[Goldilocks2]) -> Goldilocks2 {
        let (_, ch) = challenges.split_at(challenges.len() - self.point.len());
        let mut y_0 = self.first_eval;
        assert_eq!(self.point.len(), self.else_evals.len());
        for ((&x, &eval), &challenge) in self
            .point
            .iter()
            .zip(self.else_evals.iter())
            .zip(ch.iter())
        {
            y_0 += (eval - y_0) * (challenge - x);
        }
        y_0
    }
}

#[derive(Clone, Copy)]
pub struct ExtDeepFoldCommit {
    pub merkle_root: [u8; MERKLE_ROOT_SIZE],
    pub deep: Goldilocks2,
}

#[derive(Clone)]
pub struct ExtDeepFoldProof {
    pub merkle_roots: Vec<[u8; MERKLE_ROOT_SIZE]>,
    pub initial_query: BaseVQueryResult,
    pub ext_queries: Vec<ExtVQueryResult>,
    pub deep_evals: Vec<(Goldilocks2, Vec<Goldilocks2>)>,
    pub shuffle_evals: Vec<Goldilocks2>,
    pub evaluation: Goldilocks2,
    pub final_value: Goldilocks2,
}

impl ExtDeepFoldProof {
    pub fn size(&self) -> usize {
        self.merkle_roots.len() * MERKLE_ROOT_SIZE
            + self.initial_query.proof_size()
            + self.ext_queries.iter().map(|x| x.proof_size()).sum::<usize>()
            + (self.deep_evals.iter().map(|x| x.1.len()).sum::<usize>()
                + self.shuffle_evals.len()
                + 2)
                * size_of::<Goldilocks2>()
    }
}

#[derive(Clone)]
pub struct ExtDeepFoldProver {
    total_round: usize,
    interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    initial_interpolation: BaseInterpolateValue,
    ext_interpolations: Vec<ExtInterpolateValue>,
    base_hypercube: Vec<Goldilocks>,
    first_deep: ExtDeepEval,
    oracle: ExtDeepFoldOracle,
}

impl ExtDeepFoldProver {
    /// Commit phase: base-field NTT + base-field Merkle tree + F_{p^2} initial DEEP evaluation.
    pub fn commit(
        total_round: usize,
        interpolate_cosets: &[GeneralEvaluationDomain<Goldilocks>],
        polynomial: &MultilinearPolynomial<Goldilocks>,
        oracle: &ExtDeepFoldOracle,
    ) -> (Self, ExtDeepFoldCommit) {
        let point: Vec<Goldilocks2> = std::iter::successors(Some(oracle.deep[0]), |&x| Some(x * x))
            .take(total_round)
            .collect();
        let base_hypercube = polynomial.evaluate_hypercube();
        let initial_interpolation =
            BaseInterpolateValue::new(interpolate_cosets[0].fft(polynomial.coefficients()));
        let first_deep = ExtDeepEval::new_from_base(point, &base_hypercube);

        let commit = ExtDeepFoldCommit {
            merkle_root: initial_interpolation.commit(),
            deep: first_deep.first_eval,
        };
        let prover = Self {
            total_round,
            interpolate_cosets: interpolate_cosets.to_vec(),
            initial_interpolation,
            ext_interpolations: vec![],
            base_hypercube,
            first_deep,
            oracle: oracle.clone(),
        };
        (prover, commit)
    }

    fn fold_round(&self, round: usize, challenge: Goldilocks2) -> Vec<Goldilocks2> {
        let coset = &self.interpolate_cosets[round];
        let len = coset.size();
        let inv_2 = Goldilocks::from(2u64).inverse().unwrap();
        if round == 0 {
            let vals = &self.initial_interpolation.value;
            (0..(len / 2))
                .map(|i| {
                    let x = vals[i];
                    let nx = vals[i + len / 2];
                    let coset_inv = coset.element(i).inverse().unwrap();
                    let new_v = from_base(x + nx) + mul_base(challenge, (x - nx) * coset_inv);
                    mul_base(new_v, inv_2)
                })
                .collect()
        } else {
            let vals = &self.ext_interpolations[round - 1].value;
            (0..(len / 2))
                .map(|i| {
                    let x = vals[i];
                    let nx = vals[i + len / 2];
                    let coset_inv = coset.element(i).inverse().unwrap();
                    let new_v = (x + nx) + challenge * mul_base(x - nx, coset_inv);
                    mul_base(new_v, inv_2)
                })
                .collect()
        }
    }

    fn sumcheck_next_domain(hypercube: &mut Vec<Goldilocks2>, m: usize, challenge: Goldilocks2) {
        let one_minus = Goldilocks2::one() - challenge;
        for i in 0..m {
            hypercube[i] = hypercube[i] * one_minus + hypercube[i + m] * challenge;
        }
        hypercube.truncate(m);
    }

    pub fn generate_proof(&mut self, point: Vec<Goldilocks2>) -> ExtDeepFoldProof {
        self.ext_interpolations.clear();
        let mut hypercube: Vec<Goldilocks2> =
            self.base_hypercube.iter().map(|&x| from_base(x)).collect();
        let mut shuffle_eval = ExtDeepEval::new_from_ext(point, &hypercube);
        let mut deep_eval = vec![self.first_deep.clone()];
        let mut final_value = None;

        for i in 0..=self.total_round {
            if i < self.total_round {
                let challenge = self.oracle.folding_challenges[i];
                shuffle_eval.append_else_eval(&hypercube);
                for d in &mut deep_eval {
                    d.append_else_eval(&hypercube);
                }

                if i < self.total_round - 1 {
                    let m = 1 << (self.total_round - i - 1);
                    Self::sumcheck_next_domain(&mut hypercube, m, challenge);
                    let deep_point: Vec<Goldilocks2> =
                        std::iter::successors(Some(self.oracle.deep[i + 1]), |&x| Some(x * x))
                            .take(self.total_round - i - 1)
                            .collect();
                    deep_eval.push(ExtDeepEval::new_from_ext(deep_point, &hypercube));
                }

                let next_eval = self.fold_round(i, challenge);
                self.ext_interpolations
                    .push(ExtInterpolateValue::new(next_eval));
            } else {
                let last_vals = &self.ext_interpolations[self.total_round - 1].value;
                assert_eq!(last_vals.len(), 1 << CODE_RATE);
                final_value = Some(last_vals[0]);
            }
        }

        // Query phase
        let mut leaf_indices = self.oracle.query_list.clone();
        let mut initial_query = None;
        let mut ext_queries = Vec::with_capacity(self.total_round);

        for i in 0..=self.total_round {
            let len = self.interpolate_cosets[i].size();
            leaf_indices = leaf_indices.iter().map(|&v| v % (len >> 1)).collect();
            leaf_indices.sort();
            leaf_indices.dedup();
            if i == 0 {
                initial_query = Some(self.initial_interpolation.query(&leaf_indices));
            } else {
                ext_queries.push(self.ext_interpolations[i - 1].query(&leaf_indices));
            }
        }

        let merkle_roots = (0..(self.total_round - 1))
            .map(|x| self.ext_interpolations[x].commit())
            .collect();

        ExtDeepFoldProof {
            merkle_roots,
            initial_query: initial_query.unwrap(),
            ext_queries,
            deep_evals: deep_eval
                .iter()
                .map(|x| (x.first_eval, x.else_evals.clone()))
                .collect(),
            shuffle_evals: shuffle_eval.else_evals,
            evaluation: shuffle_eval.first_eval,
            final_value: final_value.unwrap(),
        }
    }
}

#[derive(Clone)]
pub struct ExtDeepFoldVerifier {
    total_round: usize,
    interpolate_cosets: Vec<GeneralEvaluationDomain<Goldilocks>>,
    initial_root: MerkleTreeVerifier,
    first_deep: Goldilocks2,
    oracle: ExtDeepFoldOracle,
    open_point: Vec<Goldilocks2>,
}

impl ExtDeepFoldVerifier {
    pub fn new(
        total_round: usize,
        cosets: &[GeneralEvaluationDomain<Goldilocks>],
        commit: ExtDeepFoldCommit,
        oracle: &ExtDeepFoldOracle,
        open_point: Vec<Goldilocks2>,
    ) -> Self {
        Self {
            total_round,
            interpolate_cosets: cosets.to_vec(),
            initial_root: MerkleTreeVerifier::new(cosets[0].size() / 2, &commit.merkle_root),
            first_deep: commit.deep,
            oracle: oracle.clone(),
            open_point,
        }
    }

    pub fn verify(&self, proof: &ExtDeepFoldProof) -> bool {
        if self.first_deep != proof.deep_evals[0].0 {
            return false;
        }
        let mut ext_roots = Vec::with_capacity(proof.merkle_roots.len());
        let mut leave_number = self.interpolate_cosets[0].size() / 2;
        for &merkle_root in &proof.merkle_roots {
            leave_number /= 2;
            ext_roots.push(MerkleTreeVerifier {
                merkle_root,
                leave_number,
            });
        }

        let shuffle_eval = ExtDeepEval {
            point: self.open_point.clone(),
            first_eval: proof.evaluation,
            else_evals: proof.shuffle_evals.clone(),
        };
        let deep_evals: Vec<ExtDeepEval> = proof
            .deep_evals
            .iter()
            .enumerate()
            .map(|(idx, (first_eval, else_evals))| ExtDeepEval {
                point: std::iter::successors(Some(self.oracle.deep[idx]), |&x| Some(x * x))
                    .take(self.total_round - idx)
                    .collect(),
                first_eval: *first_eval,
                else_evals: else_evals.clone(),
            })
            .collect();

        let inv_2 = Goldilocks::from(2u64).inverse().unwrap();
        let mut leaf_indices = self.oracle.query_list.clone();

        for i in 0..self.total_round {
            let domain_size = self.interpolate_cosets[i].size();
            leaf_indices = leaf_indices
                .iter()
                .map(|&v| v % (domain_size / 2))
                .collect();
            leaf_indices.sort();
            leaf_indices.dedup();

            if i == 0 {
                if !proof
                    .initial_query
                    .verify_merkle_tree(&leaf_indices, &self.initial_root)
                {
                    return false;
                }
            } else if !proof.ext_queries[i - 1]
                .verify_merkle_tree(&leaf_indices, &ext_roots[i - 1])
            {
                return false;
            }

            if i == self.total_round - 1 {
                let challenges = &self.oracle.folding_challenges[0..self.total_round];
                if shuffle_eval.verify(challenges) != proof.final_value {
                    return false;
                }
                for d in &deep_evals {
                    if d.verify(challenges) != proof.final_value {
                        return false;
                    }
                }
            }

            let challenge = self.oracle.folding_challenges[i];
            for &k in &leaf_indices {
                let coset_inv = self.interpolate_cosets[i].element(k).inverse().unwrap();
                let (x, nx) = if i == 0 {
                    (
                        from_base(proof.initial_query.proof_values[&k]),
                        from_base(proof.initial_query.proof_values[&(k + domain_size / 2)]),
                    )
                } else {
                    (
                        proof.ext_queries[i - 1].proof_values[&k],
                        proof.ext_queries[i - 1].proof_values[&(k + domain_size / 2)],
                    )
                };
                let folded = mul_base((x + nx) + challenge * mul_base(x - nx, coset_inv), inv_2);
                if folded != proof.ext_queries[i].proof_values[&k] {
                    return false;
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn test_ext_deepfold_completeness_and_soundness() {
        let mut rng = StdRng::seed_from_u64(88);
        let nv = 10;
        let poly = MultilinearPolynomial::<Goldilocks>::rand(nv);
        let mut cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (nv + CODE_RATE),
            Goldilocks::from(1u64),
        )
        .unwrap()];
        for i in 1..=nv {
            cosets.push(Helper::pow(&cosets[i - 1], 2));
        }

        let oracle = ExtDeepFoldOracle::new_with_rng(&mut rng, nv, 34);
        let point: Vec<Goldilocks2> = (0..nv).map(|_| Goldilocks2::rand(&mut rng)).collect();

        let (mut prover, commit) = ExtDeepFoldProver::commit(nv, &cosets, &poly, &oracle);
        let verifier = ExtDeepFoldVerifier::new(nv, &cosets, commit, &oracle, point.clone());
        let proof = prover.generate_proof(point);
        assert!(verifier.verify(&proof));

        let mut bad_proof = proof.clone();
        bad_proof.evaluation += Goldilocks2::one();
        assert!(!verifier.verify(&bad_proof));
    }
}
