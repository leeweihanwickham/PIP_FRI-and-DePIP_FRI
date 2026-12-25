#[cfg(test)]
mod tests {
    use std::mem::size_of;

    use crate::{zkprover::ZKProver, zkverifier::ZKVerifier};
    use ark_ff::{Field, UniformRand};
    use ark_poly::{GeneralEvaluationDomain, EvaluationDomain};
    use utils::helper::MultilinearPolynomial;
    use utils::merkle_tree::MERKLE_ROOT_SIZE;
    use utils::fiat_shamir::RandomOracle;
    use utils::{CODE_RATE, SECURITY_BITS};
    use utils::goldilocks::Goldilocks as T;
    use utils::helper::Helper;
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use utils::interpolate_vecs_value::*;

    #[test]
    fn zk_pip_fri_test() {
        let variable_num: usize = 14;
        let mut rng = StdRng::seed_from_u64(0u64);
        let polynomial = MultilinearPolynomial::rand(variable_num);
        let point = (0..variable_num)
            .map(|_| T::rand(&mut rng))
            .collect::<Vec<T>>();
        let eval = polynomial.evaluate(&point);

        // Divide and generate public informations
        // let poly_num = get_poly_num(&polynomial);
        // println!("poly num is: {:?}", poly_num);
        let sub_variable_num = get_sub_variable_num(&polynomial);
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        let mut sub_open_point = sub_open_point.to_vec();
        sub_open_point.push(T::ZERO);
        // w_1, w_2, ...,
        let tensor = get_tensor(&remaining_var.to_vec());

        // Setup
        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (sub_variable_num + 1 + CODE_RATE),
            T::rand(&mut rng),
        ).unwrap()];
        for i in 1..(sub_variable_num + 1) {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i-1], 2));
        }
        let oracle = RandomOracle::new(sub_variable_num + 1, SECURITY_BITS / CODE_RATE);
        let mut prover = ZKProver::new(sub_variable_num + 1, &interpolate_cosets, polynomial, &oracle, &tensor);

        // commit
        let commitment = prover.commit_polynomial();
        let mut verifier = ZKVerifier::new(sub_variable_num + 1, commitment, &interpolate_cosets, &oracle, &sub_open_point, &tensor);

        // open
        let (polynomial_proof, folding_proof, function_proof) = prover.open(&sub_open_point, &mut verifier);
    
        // verify
        let is_valid = verifier.verify(&polynomial_proof, &folding_proof, &function_proof, eval);
        assert!(is_valid);

        // proof_size
        let proof_size = folding_proof.iter().map(|x| x.proof_size()).sum::<usize>()
            + polynomial_proof.proof_size()
            + function_proof.iter().map(|x| x.proof_size()).sum::<usize>()
            + (2 * (sub_variable_num + 1) - 3) * MERKLE_ROOT_SIZE
            + 2 * size_of::<T>();
        println!("proof size is: {:?}KB", proof_size / 1024);
    }

    fn output_proof_size(variable_num: usize) -> (usize, usize) {
        let mut rng = StdRng::seed_from_u64(0u64);
        let polynomial = MultilinearPolynomial::rand(variable_num);
        let point = (0..variable_num)
            .map(|_| T::rand(&mut rng))
            .collect::<Vec<T>>();
        let eval = polynomial.evaluate(&point);

        // Divide and generate public informations
        // let poly_num = get_poly_num(&polynomial);
        let poly_num = get_poly_num(&polynomial);
        println!("poly num is: {:?}", poly_num);
        let sub_variable_num = get_sub_variable_num(&polynomial);
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        let mut sub_open_point = sub_open_point.to_vec();
        sub_open_point.push(T::ZERO);
        // w_1, w_2, ...,
        let tensor = get_tensor(&remaining_var.to_vec());

        // Setup
        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (sub_variable_num + 1 + CODE_RATE),
            T::rand(&mut rng),
        ).unwrap()];
        for i in 1..(sub_variable_num + 1) {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i-1], 2));
        }
        let oracle = RandomOracle::new(sub_variable_num + 1, SECURITY_BITS / CODE_RATE);
        let mut prover = ZKProver::new(sub_variable_num + 1, &interpolate_cosets, polynomial, &oracle, &tensor);

        // commit
        let commitment = prover.commit_polynomial();
        let mut verifier = ZKVerifier::new(sub_variable_num + 1, commitment, &interpolate_cosets, &oracle, &sub_open_point, &tensor);

        // open
        let (polynomial_proof, folding_proof, function_proof) = prover.open(&sub_open_point, &mut verifier);
    
        // verify
        let is_valid = verifier.verify(&polynomial_proof, &folding_proof, &function_proof, eval);
        assert!(is_valid);

        // proof_size
        (folding_proof.iter().map(|x| x.path_proof_size()).sum::<usize>()
            + polynomial_proof.path_proof_size()
            + function_proof.iter().map(|x| x.path_proof_size()).sum::<usize>(),
        folding_proof.iter().map(|x| x.field_proof_size()).sum::<usize>()
            + polynomial_proof.field_proof_size()
            + function_proof.iter().map(|x| x.field_proof_size()).sum::<usize>()
            + (2 * (sub_variable_num + 1) - 3) * MERKLE_ROOT_SIZE
            // and s(x)
            + 3 * size_of::<T>())
    }

    #[test]
    fn test_zk_reject_forged_first_fold() {
        use utils::merkle_tree::MerkleTreeProver;
        use utils::query_result::QueryResult;

        let variable_num: usize = 7;
        let mut rng = StdRng::seed_from_u64(0u64);
        let polynomial = MultilinearPolynomial::new(vec![T::ZERO; 1 << variable_num]);
        let point = vec![T::ZERO; variable_num];

        let sub_variable_num = get_sub_variable_num(&polynomial);
        let total_round = sub_variable_num + 1;
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        let mut sub_open_point = sub_open_point.to_vec();
        sub_open_point.push(T::ZERO);
        let tensor = get_tensor(&remaining_var.to_vec());

        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (total_round + CODE_RATE),
            T::rand(&mut rng),
        )
        .unwrap()];
        for i in 1..total_round {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
        }
        let oracle = RandomOracle::new(total_round, SECURITY_BITS / CODE_RATE);
        let mut prover = ZKProver::new(total_round, &interpolate_cosets, polynomial, &oracle, &tensor);
        let commitment = prover.commit_polynomial();

        // Honest proof must verify cleanly (validating both round-0 masking term and first-fold check).
        let mut honest_verifier = ZKVerifier::new(
            total_round,
            commitment,
            &interpolate_cosets,
            &oracle,
            &sub_open_point,
            &tensor,
        );
        let (polynomial_proof, folding_proof, function_proof) =
            prover.open(&sub_open_point, &mut honest_verifier);
        assert!(honest_verifier.verify(
            &polynomial_proof,
            &folding_proof,
            &function_proof,
            T::ZERO,
        ));

        // Build a forged proof that keeps the honest commitment, round-0 opening, and round-0
        // FRI folding p_0, shifts f_1 by +1, and recomputes all subsequent functions & foldings
        // honestly so only the round-0 first-fold check can detect the forgery.
        let fold_fn = |vals: &[T], param: T, coset: &GeneralEvaluationDomain<T>| -> Vec<T> {
            let half = vals.len() / 2;
            let inv2 = T::from(2u64).inverse().unwrap();
            (0..half)
                .map(|i| {
                    let x = vals[i];
                    let nx = vals[i + half];
                    ((x + nx) + param * (x - nx) * coset.element(i).inverse().unwrap()) * inv2
                })
                .collect()
        };
        let build_tree = |vals: &[T]| -> MerkleTreeProver {
            let half = vals.len() / 2;
            MerkleTreeProver::new(
                (0..half)
                    .map(|i| Helper::to_bytes_vec(&[vals[i], vals[i + half]]))
                    .collect(),
            )
        };
        let query_tree = |vals: &[T], tree: &MerkleTreeProver, indices: &[usize]| -> QueryResult<T> {
            let half = tree.leave_num();
            QueryResult {
                proof_bytes: tree.open(&indices.to_vec()),
                proof_values: indices
                    .iter()
                    .flat_map(|&j| [(j, vals[j]), (j + half, vals[j + half])])
                    .collect(),
            }
        };

        let all_vecs = &prover.interpolate_initial_polynomials.values;
        let num_sub = all_vecs.len() - 1;
        let s_vec = &all_vecs[num_sub];

        let mut rlc_poly = all_vecs[0].clone();
        for vec in all_vecs.iter().skip(1) {
            for (dst, &v) in rlc_poly.iter_mut().zip(vec.iter()) {
                *dst = *dst * oracle.rlc + v;
            }
        }
        let mut f0 = Helper::linear_combine(&tensor, &all_vecs[..num_sub].to_vec());
        for (dst, &sv) in f0.iter_mut().zip(s_vec.iter()) {
            *dst += oracle.rlc * sv;
        }

        // Shift f_1 by +1 and propagate honestly through remaining rounds.
        let mut forged_funcs: Vec<Vec<T>> = Vec::new();
        let mut cur_f = fold_fn(&f0, sub_open_point[0], &interpolate_cosets[0]);
        for v in &mut cur_f {
            *v += T::ONE;
        }
        forged_funcs.push(cur_f);
        let mut forged_eval = T::ZERO;
        for r in 1..total_round {
            let next_f = fold_fn(&forged_funcs[r - 1], sub_open_point[r], &interpolate_cosets[r]);
            if r < total_round - 1 {
                forged_funcs.push(next_f);
            } else {
                forged_eval = next_f[0];
            }
        }

        // Recompute FRI foldings honestly from honest rlc_poly and forged_funcs.
        let mut forged_folds: Vec<Vec<T>> = Vec::new();
        let mut final_value = T::ZERO;
        for r in 0..total_round {
            let coset = &interpolate_cosets[r];
            let half = coset.size() / 2;
            let c_cur = oracle.folding_challenges[r];
            let next_fold: Vec<T> = if r == 0 {
                (0..half)
                    .map(|i| {
                        let x = rlc_poly[i];
                        let nx = rlc_poly[i + half];
                        (x + nx) + c_cur * (x - nx) * coset.element(i).inverse().unwrap()
                    })
                    .collect()
            } else {
                let c_prev_sq = oracle.folding_challenges[r - 1].pow([2u64]);
                let p_prev = &forged_folds[r - 1];
                let f_cur = &forged_funcs[r - 1];
                (0..half)
                    .map(|i| {
                        let phi_x = p_prev[i] + c_prev_sq * f_cur[i];
                        let phi_nx = p_prev[i + half] + c_prev_sq * f_cur[i + half];
                        (phi_x + phi_nx)
                            + c_cur * (phi_x - phi_nx) * coset.element(i).inverse().unwrap()
                    })
                    .collect()
            };
            if r < total_round - 1 {
                forged_folds.push(next_fold);
            } else {
                final_value = next_fold[0];
            }
        }

        let func_trees: Vec<MerkleTreeProver> =
            forged_funcs.iter().map(|v| build_tree(v)).collect();
        let fold_trees: Vec<MerkleTreeProver> =
            forged_folds.iter().map(|v| build_tree(v)).collect();

        let mut forged_verifier = ZKVerifier::new(
            total_round,
            commitment,
            &interpolate_cosets,
            &oracle,
            &sub_open_point,
            &tensor,
        );
        for t in &func_trees {
            forged_verifier.set_function(t.leave_num(), &t.commit());
        }
        for t in &fold_trees {
            forged_verifier.receive_folding_root(t.leave_num(), t.commit());
        }
        forged_verifier.set_s_evaluation(prover.poly_s.evaluate(&sub_open_point));
        forged_verifier.set_evaluation(forged_eval);
        forged_verifier.set_final_value(final_value);

        let mut leaf_indices = oracle.query_list.clone();
        let mut forged_func_proof = Vec::new();
        let mut forged_fold_proof = Vec::new();
        for r in 0..total_round {
            let half = interpolate_cosets[r].size() >> 1;
            leaf_indices = leaf_indices.iter().map(|&v| v % half).collect();
            leaf_indices.sort();
            leaf_indices.dedup();
            if r > 0 {
                forged_func_proof.push(query_tree(
                    &forged_funcs[r - 1],
                    &func_trees[r - 1],
                    &leaf_indices,
                ));
                forged_fold_proof.push(query_tree(
                    &forged_folds[r - 1],
                    &fold_trees[r - 1],
                    &leaf_indices,
                ));
            }
        }

        assert!(
            !forged_verifier.verify(
                &polynomial_proof,
                &forged_fold_proof,
                &forged_func_proof,
                T::ONE,
            ),
            "zk verifier must reject forged first-fold opening"
        );
    }

    #[test]
    fn test_proof_size() {
        for i in 18..=18 {
            let (path_proof_size, field_proof_size) = output_proof_size(i);
            println!(
                "zk-PIP-FRI (path, field)_proof_size of {} variables is ({}, {}) Kbytes",
                i, path_proof_size / 1024, field_proof_size / 1024
            );
        }
    }
}