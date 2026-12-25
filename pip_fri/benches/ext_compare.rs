//! Unified apples-to-apples benchmark comparing PIP_FRI, DeepFold, PolyFRIM, and Virgo (IPA)
//! under quadratic extension-field (F_{p^2}, 128-bit) interactive challenges (with base-field
//! 64-bit Goldilocks polynomial commitments) across three 100-bit query-soundness regimes at
//! rate rho = 1/8:
//! - q' = 34  (100-bit conjectural capacity bound)
//! - q' = 67  (100-bit proved Johnson list-decoding bound)
//! - q' = 121 (100-bit proved unique-decoding bound)
//! alongside the original base-field F_p (q' = 33) baseline on the same machine.

use ark_ff::{One, UniformRand};
use ark_poly::{EvaluationDomain, GeneralEvaluationDomain};
use deepfold::ext_deepfold::{ExtDeepFoldOracle, ExtDeepFoldProver, ExtDeepFoldVerifier};
use deepfold::prover::{Prover as BaseDeepFoldProver, RandomOracle as BaseDeepFoldOracle};
use deepfold::verifier::Verifier as BaseDeepFoldVerifier;
use pip_fri::ext_fri::{
    evaluate_mle_ext, ext_proof_size_bytes, get_tensor_ext, ExtProver, ExtRandomOracle,
    ExtVerifier, QUERIES_CONJECTURAL_100, QUERIES_JOHNSON_100, QUERIES_UNIQUE_DECODING_100,
};
use pip_fri::prover::{Prover as BasePipProver, MERKLE_ROOT_SIZE};
use pip_fri::verifier::Verifier as BasePipVerifier;
use polyfrim::ext_polyfrim::{
    evaluate_mle_ext as polyfrim_eval_ext, ext_polyfrim_proof_size_bytes, ExtPolyfrimOracle,
    ExtPolyfrimProver, ExtPolyfrimVerifier,
};
use polyfrim::prover::One2ManyProver as BasePolyfrimProver;
use polyfrim::verifier::One2ManyVerifier as BasePolyfrimVerifier;
use rand::rngs::StdRng;
use rand::SeedableRng;
use std::mem::size_of;
use std::time::Instant;
use utils::fiat_shamir::RandomOracle;
use utils::goldilocks::{Goldilocks, Goldilocks2};
use utils::helper::{Helper, MultilinearPolynomial};
use utils::interpolate_vecs_value::{get_sub_variable_num, get_tensor};
use utils::{CODE_RATE, SECURITY_BITS};
use virgo::ext_virgo::{
    evaluate_mle_ext as virgo_eval_ext, ext_virgo_proof_size_bytes, ExtVirgoOracle, ExtVirgoProver,
    ExtVirgoVerifier,
};
use virgo::prover::FriProver as BaseVirgoProver;
use virgo::verifier::FriVerifier as BaseVirgoVerifier;

fn print_row(
    scheme: &str,
    field: &str,
    q: usize,
    mu: usize,
    commit_ms: f64,
    open_ms: f64,
    verify_ms: f64,
    proof_kb: f64,
) {
    println!(
        "{:<10} | {:<3} (q={:3}) | mu={:2} | commit={:9.2} ms | open={:9.2} ms | prover={:9.2} ms | verify={:6.2} ms | proof={:6.1} KB",
        scheme,
        field,
        q,
        mu,
        commit_ms,
        open_ms,
        commit_ms + open_ms,
        verify_ms,
        proof_kb
    );
}

// ============================================================================
// PIP_FRI
// ============================================================================

fn bench_pip_fri_base(mu: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let point: Vec<Goldilocks> = (0..mu).map(|_| Goldilocks::rand(&mut rng)).collect();
    let eval = poly.evaluate(&point);
    let sub_nv = get_sub_variable_num(&poly);
    let (sub_pt, rem) = point.split_at(sub_nv);
    let tensor = get_tensor(&rem.to_vec());

    let mut cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (sub_nv + CODE_RATE),
        Goldilocks::rand(&mut rng),
    )
    .unwrap()];
    for i in 1..sub_nv {
        cosets.push(Helper::pow(&cosets[i - 1], 2));
    }
    let q = SECURITY_BITS / CODE_RATE;
    let oracle = RandomOracle::new(sub_nv, q);

    let t0 = Instant::now();
    let mut prover = BasePipProver::new(sub_nv, &cosets, poly, &oracle, &tensor);
    let commit = prover.commit_polynomial();
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let mut verifier = BasePipVerifier::new(sub_nv, commit, &cosets, &oracle, &sub_pt.to_vec(), &tensor);
    let t1 = Instant::now();
    let (pp, fp, fnp) = prover.open(&sub_pt.to_vec(), &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&pp, &fp, &fnp, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = fp.iter().map(|x| x.proof_size()).sum::<usize>()
        + pp.proof_size()
        + fnp.iter().map(|x| x.proof_size()).sum::<usize>()
        + (2 * sub_nv - 3) * MERKLE_ROOT_SIZE
        + 2 * size_of::<Goldilocks>();
    print_row("PIP_FRI", "Fp", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

fn bench_pip_fri_ext(mu: usize, q: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let point: Vec<Goldilocks2> = (0..mu).map(|_| Goldilocks2::rand(&mut rng)).collect();
    let eval = evaluate_mle_ext(&poly, &point);
    let sub_nv = get_sub_variable_num(&poly);
    let (sub_pt, rem) = point.split_at(sub_nv);
    let tensor = get_tensor_ext(rem);

    let mut cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (sub_nv + CODE_RATE),
        Goldilocks::rand(&mut rng),
    )
    .unwrap()];
    for i in 1..sub_nv {
        cosets.push(Helper::pow(&cosets[i - 1], 2));
    }
    let oracle = ExtRandomOracle::new_with_rng(&mut rng, sub_nv, q);

    let t0 = Instant::now();
    let (mut prover, commit) = ExtProver::commit(sub_nv, &cosets, &poly);
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let mut verifier = ExtVerifier::new(sub_nv, commit, &cosets, &oracle, sub_pt, &tensor);
    let t1 = Instant::now();
    let (pp, fp, fnp) = prover.open(sub_pt, &tensor, &oracle, &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&pp, &fp, &fnp, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = ext_proof_size_bytes(sub_nv, &pp, &fp, &fnp, false);
    print_row("PIP_FRI", "Fp2", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

// ============================================================================
// DeepFold
// ============================================================================

fn bench_deepfold_base(mu: usize) {
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let mut cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (mu + CODE_RATE),
        Goldilocks::from(1u64),
    )
    .unwrap()];
    for i in 1..=mu {
        cosets.push(Helper::pow(&cosets[i - 1], 2));
    }
    let q = SECURITY_BITS / CODE_RATE;
    let oracle = BaseDeepFoldOracle::new(mu, q);

    let t0 = Instant::now();
    let prover = BaseDeepFoldProver::new(mu, &cosets, poly, &oracle, 1);
    let commit = prover.commit_polynomial();
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let verifier = BaseDeepFoldVerifier::new(mu, &cosets, commit, &oracle, 1);
    let point = verifier.get_open_point();

    let t1 = Instant::now();
    let proof = prover.generate_proof(point);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;
    let proof_bytes = proof.size();

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.clone().verify(proof.clone()));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    print_row("DeepFold", "Fp", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

fn bench_deepfold_ext(mu: usize, q: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let mut cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (mu + CODE_RATE),
        Goldilocks::from(1u64),
    )
    .unwrap()];
    for i in 1..=mu {
        cosets.push(Helper::pow(&cosets[i - 1], 2));
    }
    let oracle = ExtDeepFoldOracle::new_with_rng(&mut rng, mu, q);
    let point: Vec<Goldilocks2> = (0..mu).map(|_| Goldilocks2::rand(&mut rng)).collect();

    let t0 = Instant::now();
    let (mut prover, commit) = ExtDeepFoldProver::commit(mu, &cosets, &poly, &oracle);
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let verifier = ExtDeepFoldVerifier::new(mu, &cosets, commit, &oracle, point.clone());
    let t1 = Instant::now();
    let proof = prover.generate_proof(point);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;
    let proof_bytes = proof.size();

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&proof));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    print_row("DeepFold", "Fp2", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

// ============================================================================
// PolyFRIM
// ============================================================================

fn bench_polyfrim_base(mu: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let point: Vec<Goldilocks> = (0..mu).map(|_| Goldilocks::rand(&mut rng)).collect();
    let eval = poly.evaluate(&point);
    let mut cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (mu + CODE_RATE),
        Goldilocks::rand(&mut rng),
    )
    .unwrap()];
    for i in 1..mu {
        cosets.push(Helper::pow(&cosets[i - 1], 2));
    }
    let q = SECURITY_BITS / CODE_RATE;
    let oracle = RandomOracle::new(mu, q);

    let t0 = Instant::now();
    let mut prover = BasePolyfrimProver::new(mu, &cosets, poly, &oracle);
    let commit = prover.commit_polynomial();
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let mut verifier = BasePolyfrimVerifier::new(mu, &cosets, commit, &oracle, &point);
    let t1 = Instant::now();
    let (fp, fnp) = prover.open(&mut verifier, &point);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&fp, &fnp, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = fp.iter().map(|x| x.proof_size()).sum::<usize>()
        + fnp.iter().map(|x| x.proof_size()).sum::<usize>()
        + (2 * mu - 2) * MERKLE_ROOT_SIZE
        + 2 * size_of::<Goldilocks>();
    print_row("PolyFRIM", "Fp", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

fn bench_polyfrim_ext(mu: usize, q: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let point: Vec<Goldilocks2> = (0..mu).map(|_| Goldilocks2::rand(&mut rng)).collect();
    let eval = polyfrim_eval_ext(&poly, &point);
    let mut cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (mu + CODE_RATE),
        Goldilocks::rand(&mut rng),
    )
    .unwrap()];
    for i in 1..mu {
        cosets.push(Helper::pow(&cosets[i - 1], 2));
    }
    let oracle = ExtPolyfrimOracle::new_with_rng(&mut rng, mu, q);

    let t0 = Instant::now();
    let (mut prover, commit) = ExtPolyfrimProver::commit(mu, &cosets, &poly);
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let mut verifier = ExtPolyfrimVerifier::new(mu, &cosets, commit, &oracle, &point);
    let t1 = Instant::now();
    let (init_p, fold_p, func_p) = prover.open(&point, &oracle, &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(&init_p, &fold_p, &func_p, eval));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = ext_polyfrim_proof_size_bytes(mu, &init_p, &fold_p, &func_p);
    print_row("PolyFRIM", "Fp2", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

// ============================================================================
// Virgo (IPA / FRI sub-protocol)
// ============================================================================

fn bench_virgo_base(mu: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let point: Vec<Goldilocks> = (0..mu).map(|_| Goldilocks::rand(&mut rng)).collect();
    let eval = poly.evaluate(&point);
    let vector_coset = GeneralEvaluationDomain::new_coset(1 << mu, Goldilocks::one()).unwrap();
    let mut fri_cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (mu + CODE_RATE),
        Goldilocks::from(7u64),
    )
    .unwrap()];
    for i in 1..mu {
        fri_cosets.push(Helper::pow(&fri_cosets[i - 1], 2));
    }
    let q = SECURITY_BITS / CODE_RATE;
    let oracle = RandomOracle::new(mu, q);

    let t0 = Instant::now();
    let mut prover = BaseVirgoProver::new(mu, &fri_cosets, &vector_coset, poly, &oracle);
    let commit = prover.commit_first_polynomial();
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let mut verifier = BaseVirgoVerifier::new(mu, &fri_cosets, &vector_coset, commit, &oracle);
    let t1 = Instant::now();
    prover.commit_functions(&mut verifier, &point);
    prover.prove();
    prover.commit_foldings(&mut verifier);
    let (fold_p, func_p, v_vals) = prover.query();
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(eval, &fold_p, &v_vals, &func_p));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = fold_p.iter().map(|x| x.proof_size()).sum::<usize>()
        + func_p.iter().map(|x| x.proof_size()).sum::<usize>()
        + v_vals.len() * size_of::<Goldilocks>()
        + mu * MERKLE_ROOT_SIZE
        + size_of::<Goldilocks>();
    print_row("Virgo-IPA", "Fp", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

fn bench_virgo_ext(mu: usize, q: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let poly = MultilinearPolynomial::<Goldilocks>::rand(mu);
    let point: Vec<Goldilocks2> = (0..mu).map(|_| Goldilocks2::rand(&mut rng)).collect();
    let eval = virgo_eval_ext(&poly, &point);
    let vector_coset = GeneralEvaluationDomain::new_coset(1 << mu, Goldilocks::one()).unwrap();
    let mut fri_cosets = vec![GeneralEvaluationDomain::new_coset(
        1 << (mu + CODE_RATE),
        Goldilocks::from(7u64),
    )
    .unwrap()];
    for i in 1..mu {
        fri_cosets.push(Helper::pow(&fri_cosets[i - 1], 2));
    }
    let oracle = ExtVirgoOracle::new_with_rng(&mut rng, mu, q);

    let t0 = Instant::now();
    let (mut prover, commit) = ExtVirgoProver::commit(mu, &fri_cosets, &vector_coset, poly);
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0;

    let mut verifier = ExtVirgoVerifier::new(mu, &fri_cosets, &vector_coset, commit, &oracle);
    let t1 = Instant::now();
    let (u_p, h_p, fold_p, v_vals) = prover.open(&point, &oracle, &mut verifier);
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0;

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(verifier.verify(eval, &u_p, &h_p, &fold_p, &v_vals));
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    let proof_bytes = ext_virgo_proof_size_bytes(mu, &u_p, &h_p, &fold_p, &v_vals);
    print_row("Virgo-IPA", "Fp2", q, mu, commit_ms, open_ms, verify_ms, proof_bytes as f64 / 1024.0);
}

fn main() {
    let min_mu: usize = std::env::var("MIN_MU")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(18);
    let max_mu: usize = std::env::var("MAX_MU")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20);

    println!(
        "=== Unified Comparison: PIP_FRI vs DeepFold vs PolyFRIM vs Virgo-IPA (Fp vs Fp2, rho = 1/8, mu = {}..={}) ===",
        min_mu, max_mu
    );
    for mu in min_mu..=max_mu {
        bench_pip_fri_base(mu);
        bench_pip_fri_ext(mu, QUERIES_CONJECTURAL_100);
        bench_pip_fri_ext(mu, QUERIES_JOHNSON_100);
        bench_pip_fri_ext(mu, QUERIES_UNIQUE_DECODING_100);
        println!("---");
        bench_deepfold_base(mu);
        bench_deepfold_ext(mu, QUERIES_CONJECTURAL_100);
        bench_deepfold_ext(mu, QUERIES_JOHNSON_100);
        bench_deepfold_ext(mu, QUERIES_UNIQUE_DECODING_100);
        println!("---");
        bench_polyfrim_base(mu);
        bench_polyfrim_ext(mu, QUERIES_CONJECTURAL_100);
        bench_polyfrim_ext(mu, QUERIES_JOHNSON_100);
        bench_polyfrim_ext(mu, QUERIES_UNIQUE_DECODING_100);
        println!("---");
        bench_virgo_base(mu);
        bench_virgo_ext(mu, QUERIES_CONJECTURAL_100);
        bench_virgo_ext(mu, QUERIES_JOHNSON_100);
        bench_virgo_ext(mu, QUERIES_UNIQUE_DECODING_100);
        println!("==================================================================================================");
    }
}
