#[cfg(test)]
mod tests {
    use std::mem::size_of;

    use crate::{prover::Prover, verifier::Verifier};
    use ark_ff::UniformRand;
    use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
    use rand::rngs::StdRng;
    use rand::SeedableRng;
    use utils::fiat_shamir::RandomOracle;
    use utils::goldilocks::Goldilocks as T;
    use utils::helper::Helper;
    use utils::helper::MultilinearPolynomial;
    use utils::interpolate_vecs_value::*;
    use utils::merkle_tree::MERKLE_ROOT_SIZE;
    use utils::{CODE_RATE, SECURITY_BITS};

    #[test]
    fn pip_fri_test() {
        let variable_num: usize = 14;
        let mut rng = StdRng::seed_from_u64(0u64);
        let polynomial = MultilinearPolynomial::rand(variable_num);
        let point = (0..variable_num)
            .map(|_| T::rand(&mut rng))
            .collect::<Vec<T>>();
        let eval = polynomial.evaluate(&point);

        // Divide and generate public informations
        let poly_num = get_poly_num(&polynomial);
        // let poly_num = 2;
        println!("poly num is: {:?}", poly_num);
        let sub_variable_num = get_sub_variable_num(&polynomial);
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        // w_1, w_2, ...,
        let tensor = get_tensor(&remaining_var.to_vec());

        // Setup
        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (sub_variable_num + CODE_RATE),
            T::rand(&mut rng),
        )
        .unwrap()];
        for i in 1..sub_variable_num {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
        }
        let oracle = RandomOracle::new(sub_variable_num, SECURITY_BITS / CODE_RATE);
        let mut prover = Prover::new(
            sub_variable_num,
            &interpolate_cosets,
            polynomial,
            &oracle,
            &tensor,
        );

        // commit
        let commitment = prover.commit_polynomial();
        let mut verifier = Verifier::new(
            sub_variable_num,
            commitment,
            &interpolate_cosets,
            &oracle,
            &sub_open_point.to_vec(),
            &tensor,
        );

        // open
        let (polynomial_proof, folding_proof, function_proof) =
            prover.open(&sub_open_point.to_vec(), &mut verifier);

        // verify
        let is_valid = verifier.verify(&polynomial_proof, &folding_proof, &function_proof, eval);
        assert!(is_valid);

        // proof_size
        let proof_size = folding_proof.iter().map(|x| x.proof_size()).sum::<usize>()
            + polynomial_proof.proof_size()
            + function_proof.iter().map(|x| x.proof_size()).sum::<usize>()
            + (2 * sub_variable_num - 3) * MERKLE_ROOT_SIZE
            + 2 * size_of::<T>();
        println!("proof size is: {:?}", proof_size / 1024);
    }

    fn output_proof_size(variable_num: usize) -> (usize, usize) {
        let mut rng = StdRng::seed_from_u64(0u64);
        let polynomial = MultilinearPolynomial::rand(variable_num);
        let point = (0..variable_num)
            .map(|_| T::rand(&mut rng))
            .collect::<Vec<T>>();
        let eval = polynomial.evaluate(&point);

        // Divide and generate public informations
        let poly_num = get_poly_num(&polynomial);
        println!("poly num is: {:?}", poly_num);
        let sub_variable_num = get_sub_variable_num(&polynomial);
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        // w_1, w_2, ...,
        let tensor = get_tensor(&remaining_var.to_vec());

        // Setup
        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (sub_variable_num + CODE_RATE),
            T::rand(&mut rng),
        )
        .unwrap()];
        for i in 1..sub_variable_num {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
        }
        let oracle = RandomOracle::new(sub_variable_num, SECURITY_BITS / CODE_RATE);
        let mut prover = Prover::new(
            sub_variable_num,
            &interpolate_cosets,
            polynomial,
            &oracle,
            &tensor,
        );

        // commit
        let commitment = prover.commit_polynomial();
        let mut verifier = Verifier::new(
            sub_variable_num,
            commitment,
            &interpolate_cosets,
            &oracle,
            &sub_open_point.to_vec(),
            &tensor,
        );

        // open
        let (polynomial_proof, folding_proof, function_proof) =
            prover.open(&sub_open_point.to_vec(), &mut verifier);

        // verify
        let is_valid = verifier.verify(&polynomial_proof, &folding_proof, &function_proof, eval);
        assert!(is_valid);

        // proof_size
        (
            folding_proof
                .iter()
                .map(|x| x.path_proof_size())
                .sum::<usize>()
                + polynomial_proof.path_proof_size()
                + function_proof
                    .iter()
                    .map(|x| x.path_proof_size())
                    .sum::<usize>(),
            folding_proof
                .iter()
                .map(|x| x.field_proof_size())
                .sum::<usize>()
                + polynomial_proof.field_proof_size()
                + function_proof
                    .iter()
                    .map(|x| x.field_proof_size())
                    .sum::<usize>()
                + (2 * sub_variable_num - 3) * MERKLE_ROOT_SIZE
                + 2 * size_of::<T>(),
        )
    }

    #[test]
    fn test_reject_forged_first_fold() {
        use ark_ff::Field;
        use utils::merkle_tree::MerkleTreeProver;
        use utils::query_result::QueryResult;

        // Reproduces the reported zero-as-one forged first-fold opening (7 variables, 2 rounds).
        let variable_num: usize = 7;
        let mut rng = StdRng::seed_from_u64(0u64);
        let polynomial = MultilinearPolynomial::new(vec![T::ZERO; 1 << variable_num]);
        let point = vec![T::ZERO; variable_num];

        let sub_variable_num = get_sub_variable_num(&polynomial);
        assert_eq!(sub_variable_num, 2);
        let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
        let tensor = get_tensor(&remaining_var.to_vec());

        let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
            1 << (sub_variable_num + CODE_RATE),
            T::rand(&mut rng),
        )
        .unwrap()];
        for i in 1..sub_variable_num {
            interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
        }
        let oracle = RandomOracle::new(sub_variable_num, SECURITY_BITS / CODE_RATE);
        let mut prover = Prover::new(
            sub_variable_num,
            &interpolate_cosets,
            polynomial,
            &oracle,
            &tensor,
        );
        let commitment = prover.commit_polynomial();

        // Honest zero opening must pass.
        let mut honest_verifier = Verifier::new(
            sub_variable_num,
            commitment,
            &interpolate_cosets,
            &oracle,
            &sub_open_point.to_vec(),
            &tensor,
        );
        let (polynomial_proof, folding_proof, function_proof) =
            prover.open(&sub_open_point.to_vec(), &mut honest_verifier);
        assert!(honest_verifier.verify(
            &polynomial_proof,
            &folding_proof,
            &function_proof,
            T::ZERO,
        ));

        // Forged opening: retain honest zero commitment & round-0 polynomial opening,
        // substitute constant-1 first function oracle f_1 and consistent folding/final_value,
        // and claim evaluation = 1.
        let round1_size = interpolate_cosets[1].size();
        let half = round1_size / 2;
        let forged_f1 = vec![T::ONE; round1_size];
        let f1_tree = MerkleTreeProver::new(
            (0..half)
                .map(|i| Helper::to_bytes_vec(&[forged_f1[i], forged_f1[i + half]]))
                .collect(),
        );
        let folding0 = vec![T::ZERO; round1_size];
        let fold0_tree = MerkleTreeProver::new(
            (0..half)
                .map(|i| Helper::to_bytes_vec(&[folding0[i], folding0[i + half]]))
                .collect(),
        );

        let mut r0_indices: Vec<usize> = oracle
            .query_list
            .iter()
            .map(|&v| v % (interpolate_cosets[0].size() >> 1))
            .collect();
        r0_indices.sort();
        r0_indices.dedup();
        let mut r1_indices: Vec<usize> = r0_indices.iter().map(|&v| v % half).collect();
        r1_indices.sort();
        r1_indices.dedup();

        let forged_f1_query = QueryResult {
            proof_bytes: f1_tree.open(&r1_indices),
            proof_values: r1_indices
                .iter()
                .flat_map(|&j| [(j, forged_f1[j]), (j + half, forged_f1[j + half])])
                .collect(),
        };
        let fold0_query = QueryResult {
            proof_bytes: fold0_tree.open(&r1_indices),
            proof_values: r1_indices
                .iter()
                .flat_map(|&j| [(j, folding0[j]), (j + half, folding0[j + half])])
                .collect(),
        };

        let mut forged_verifier = Verifier::new(
            sub_variable_num,
            commitment,
            &interpolate_cosets,
            &oracle,
            &sub_open_point.to_vec(),
            &tensor,
        );
        forged_verifier.set_function(f1_tree.leave_num(), &f1_tree.commit());
        forged_verifier.set_evaluation(T::ONE);
        forged_verifier.receive_folding_root(fold0_tree.leave_num(), fold0_tree.commit());
        let c0_sq = oracle.folding_challenges[0].pow([2u64]);
        forged_verifier.set_final_value(c0_sq + c0_sq);

        assert!(
            !forged_verifier.verify(
                &polynomial_proof,
                &vec![fold0_query],
                &vec![forged_f1_query],
                T::ONE,
            ),
            "verifier must reject forged first-fold opening"
        );
    }

    #[test]
    fn test_proof_size() {
        for i in 17..=20 {
            let (path_proof_size, field_proof_size) = output_proof_size(i);
            println!(
                "PIP-FRI (path, field)_proof_size of {} variables is ({}, {}) Kbytes",
                i,
                path_proof_size / 1024,
                field_proof_size / 1024
            );
            println!(
                "PIP-FRI total_proof_size of {} variables is {} Kbytes",
                i,
                (path_proof_size + field_proof_size) / 1024
            );
        }
    }
}
