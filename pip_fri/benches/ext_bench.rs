//! Benchmark comparing base-field (F_p, 64-bit) PIP_FRI / zk-PIP_FRI against
//! quadratic extension-field (F_{p^2}, 128-bit) interactive challenges across
//! three query-soundness regimes at code rate rho = 1/8:
//! - q' = 34  (100-bit conjectural capacity bound)
//! - q' = 67  (100-bit proved Johnson list-decoding bound)
//! - q' = 121 (100-bit proved unique-decoding bound)

use ark_ff::{UniformRand, Zero};
use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
use pip_fri::ext_fri::{
    evaluate_mle_ext, ext_proof_size_bytes, get_tensor_ext, ExtProver, ExtRandomOracle,
    ExtVerifier, ExtZKProver, ExtZKVerifier, QUERIES_CONJECTURAL_100, QUERIES_JOHNSON_100,
    QUERIES_UNIQUE_DECODING_100,
};
use pip_fri::prover::{Prover, MERKLE_ROOT_SIZE};
use pip_fri::verifier::Verifier;
use pip_fri::zkprover::ZKProver;
use pip_fri::zkverifier::ZKVerifier;
use rand::rngs::StdRng;
use rand::SeedableRng;
use std::mem::size_of;
use std::time::Instant;
use utils::fiat_shamir::RandomOracle;
use utils::goldilocks::{Goldilocks, Goldilocks2};
use utils::helper::{Helper, MultilinearPolynomial};
use utils::interpolate_vecs_value::{get_sub_variable_num, get_tensor};
use utils::{CODE_RATE, SECURITY_BITS};

fn bench_base_pip_fri(variable_num: usize, reps: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let polynomial = MultilinearPolynomial::<Goldilocks>::rand(variable_num);
    let point: Vec<Goldilocks> = (0..variable_num)
        .map(|_| Goldilocks::rand(&mut rng))
        .collect();
    let eval = polynomial.evaluate(&point);

    let sub_variable_num = get_sub_variable_num(&polynomial);
    let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
    let tensor = get_tensor(&remaining_var.to_vec());

    let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (sub_variable_num + CODE_RATE),
        Goldilocks::rand(&mut rng),
    )
    .unwrap()];
    for i in 1..sub_variable_num {
        interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
    }

    let q_base = SECURITY_BITS / CODE_RATE; // original 33 queries
    let oracle = RandomOracle::new(sub_variable_num, q_base);

    let t0 = Instant::now();
    let mut prover = Prover::new(
        sub_variable_num,
        &interpolate_cosets,
        polynomial.clone(),
        &oracle,
        &tensor,
    );
    let mut commitment = prover.commit_polynomial();
    for _ in 1..reps {
        prover = Prover::new(
            sub_variable_num,
            &interpolate_cosets,
            polynomial.clone(),
            &oracle,
            &tensor,
        );
        commitment = prover.commit_polynomial();
    }
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0 / reps as f64;

    let mut verifier = Verifier::new(
        sub_variable_num,
        commitment,
        &interpolate_cosets,
        &oracle,
        &sub_open_point.to_vec(),
        &tensor,
    );
    let t1 = Instant::now();
    let (poly_proof, fold_proof, func_proof) =
        prover.open(&sub_open_point.to_vec(), &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 20;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&poly_proof, &fold_proof, &func_proof, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = fold_proof.iter().map(|x| x.proof_size()).sum::<usize>()
        + poly_proof.proof_size()
        + func_proof.iter().map(|x| x.proof_size()).sum::<usize>()
        + (2 * sub_variable_num - 3) * MERKLE_ROOT_SIZE
        + 2 * size_of::<Goldilocks>();

    println!(
        "PIP_FRI    | Fp  (q={:3}) | mu={:2} | commit={:8.2} ms | open={:8.2} ms | prover={:8.2} ms | verify={:6.2} ms | proof={:6.1} KB",
        q_base,
        variable_num,
        commit_ms,
        open_ms,
        commit_ms + open_ms,
        verify_ms,
        proof_bytes as f64 / 1024.0
    );
}

fn bench_ext_pip_fri(variable_num: usize, query_num: usize, label: &str, reps: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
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

    let oracle = ExtRandomOracle::new_with_rng(&mut rng, sub_variable_num, query_num);

    let t0 = Instant::now();
    let (mut prover, mut commitment) =
        ExtProver::commit(sub_variable_num, &interpolate_cosets, &polynomial);
    for _ in 1..reps {
        (prover, commitment) =
            ExtProver::commit(sub_variable_num, &interpolate_cosets, &polynomial);
    }
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0 / reps as f64;

    let mut verifier = ExtVerifier::new(
        sub_variable_num,
        commitment,
        &interpolate_cosets,
        &oracle,
        sub_open_point,
        &tensor,
    );
    let t1 = Instant::now();
    let (poly_proof, fold_proof, func_proof) =
        prover.open(sub_open_point, &tensor, &oracle, &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 20;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&poly_proof, &fold_proof, &func_proof, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes =
        ext_proof_size_bytes(sub_variable_num, &poly_proof, &fold_proof, &func_proof, false);

    println!(
        "PIP_FRI    | {} (q={:3}) | mu={:2} | commit={:8.2} ms | open={:8.2} ms | prover={:8.2} ms | verify={:6.2} ms | proof={:6.1} KB",
        label,
        query_num,
        variable_num,
        commit_ms,
        open_ms,
        commit_ms + open_ms,
        verify_ms,
        proof_bytes as f64 / 1024.0
    );
}

fn bench_base_zk_pip_fri(variable_num: usize, reps: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let polynomial = MultilinearPolynomial::<Goldilocks>::rand(variable_num);
    let point: Vec<Goldilocks> = (0..variable_num)
        .map(|_| Goldilocks::rand(&mut rng))
        .collect();
    let eval = polynomial.evaluate(&point);

    let sub_variable_num = get_sub_variable_num(&polynomial);
    let (sub_open_point, remaining_var) = point.split_at(sub_variable_num);
    let mut zk_open_point = sub_open_point.to_vec();
    zk_open_point.push(Goldilocks::zero());
    let tensor = get_tensor(&remaining_var.to_vec());

    let total_round = sub_variable_num + 1;
    let mut interpolate_cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (total_round + CODE_RATE),
        Goldilocks::rand(&mut rng),
    )
    .unwrap()];
    for i in 1..total_round {
        interpolate_cosets.push(Helper::pow(&interpolate_cosets[i - 1], 2));
    }

    let q_base = SECURITY_BITS / CODE_RATE;
    let oracle = RandomOracle::new(total_round, q_base);

    let t0 = Instant::now();
    let mut prover = ZKProver::new(
        total_round,
        &interpolate_cosets,
        polynomial.clone(),
        &oracle,
        &tensor,
    );
    let mut commitment = prover.commit_polynomial();
    for _ in 1..reps {
        prover = ZKProver::new(
            total_round,
            &interpolate_cosets,
            polynomial.clone(),
            &oracle,
            &tensor,
        );
        commitment = prover.commit_polynomial();
    }
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0 / reps as f64;

    let mut verifier = ZKVerifier::new(
        total_round,
        commitment,
        &interpolate_cosets,
        &oracle,
        &zk_open_point,
        &tensor,
    );
    let t1 = Instant::now();
    let (poly_proof, fold_proof, func_proof) = prover.open(&zk_open_point, &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 20;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&poly_proof, &fold_proof, &func_proof, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = fold_proof.iter().map(|x| x.proof_size()).sum::<usize>()
        + poly_proof.proof_size()
        + func_proof.iter().map(|x| x.proof_size()).sum::<usize>()
        + (2 * total_round - 3) * MERKLE_ROOT_SIZE
        + 3 * size_of::<Goldilocks>();

    println!(
        "zk-PIP_FRI | Fp  (q={:3}) | mu={:2} | commit={:8.2} ms | open={:8.2} ms | prover={:8.2} ms | verify={:6.2} ms | proof={:6.1} KB",
        q_base,
        variable_num,
        commit_ms,
        open_ms,
        commit_ms + open_ms,
        verify_ms,
        proof_bytes as f64 / 1024.0
    );
}

fn bench_ext_zk_pip_fri(variable_num: usize, query_num: usize, label: &str, reps: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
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

    let oracle = ExtRandomOracle::new_with_rng(&mut rng, total_round, query_num);

    let t0 = Instant::now();
    let (mut prover, mut commitment) =
        ExtZKProver::commit(total_round, &interpolate_cosets, &polynomial);
    for _ in 1..reps {
        (prover, commitment) = ExtZKProver::commit(total_round, &interpolate_cosets, &polynomial);
    }
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0 / reps as f64;

    let mut verifier = ExtZKVerifier::new(
        total_round,
        commitment,
        &interpolate_cosets,
        &oracle,
        &zk_open_point,
        &tensor,
    );
    let t1 = Instant::now();
    let (poly_proof, fold_proof, func_proof) =
        prover.open(&zk_open_point, &tensor, &oracle, &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 20;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&poly_proof, &fold_proof, &func_proof, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes =
        ext_proof_size_bytes(total_round, &poly_proof, &fold_proof, &func_proof, true);

    println!(
        "zk-PIP_FRI | {} (q={:3}) | mu={:2} | commit={:8.2} ms | open={:8.2} ms | prover={:8.2} ms | verify={:6.2} ms | proof={:6.1} KB",
        label,
        query_num,
        variable_num,
        commit_ms,
        open_ms,
        commit_ms + open_ms,
        verify_ms,
        proof_bytes as f64 / 1024.0
    );
}

fn main() {
    let min_mu: usize = std::env::var("MIN_MU")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(18);
    let max_mu: usize = std::env::var("MAX_MU")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(22);

    println!("=== PIP_FRI & zk-PIP_FRI: Base-field F_p vs Extension-field F_{{p^2}} Challenges (rho = 1/8) ===");
    for mu in min_mu..=max_mu {
        let reps = if mu <= 20 { 3 } else { 1 };
        bench_base_pip_fri(mu, reps);
        bench_ext_pip_fri(mu, QUERIES_CONJECTURAL_100, "Fp2", reps);
        bench_ext_pip_fri(mu, QUERIES_JOHNSON_100, "Fp2", reps);
        bench_ext_pip_fri(mu, QUERIES_UNIQUE_DECODING_100, "Fp2", reps);
        println!("---");
        bench_base_zk_pip_fri(mu, reps);
        bench_ext_zk_pip_fri(mu, QUERIES_CONJECTURAL_100, "Fp2", reps);
        bench_ext_zk_pip_fri(mu, QUERIES_JOHNSON_100, "Fp2", reps);
        bench_ext_zk_pip_fri(mu, QUERIES_UNIQUE_DECODING_100, "Fp2", reps);
        println!("==========================================================================================");
    }
}
