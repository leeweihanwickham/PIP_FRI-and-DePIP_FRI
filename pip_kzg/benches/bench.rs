use ark_bn254::{Bn254, Fr};
use ark_ff::UniformRand;
use ark_poly::{DenseMultilinearExtension, MultilinearExtension};
use pip_kzg::mkzg::MultilinearKzgPCS;
use pip_kzg::pip_kzg::{PipKzgPCS, DEFAULT_LOG_SHARDS};
use rand::rngs::StdRng;
use rand::SeedableRng;
use std::time::Instant;

fn bench_mkzg(nv: usize, reps: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let srs = MultilinearKzgPCS::<Bn254>::gen_srs_for_testing(&mut rng, nv).unwrap();
    let (ck, vk) = MultilinearKzgPCS::trim(&srs, nv).unwrap();

    let poly = DenseMultilinearExtension::<Fr>::rand(nv, &mut rng);
    let point: Vec<Fr> = (0..nv).map(|_| Fr::rand(&mut rng)).collect();
    let expected = poly.evaluate(&point).unwrap();

    let t0 = Instant::now();
    let mut comm = MultilinearKzgPCS::commit(&ck, &poly).unwrap();
    for _ in 1..reps {
        comm = MultilinearKzgPCS::commit(&ck, &poly).unwrap();
    }
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0 / reps as f64;

    let t1 = Instant::now();
    let (mut proof, mut eval) = MultilinearKzgPCS::open(&ck, &poly, &point).unwrap();
    for _ in 1..reps {
        (proof, eval) = MultilinearKzgPCS::open(&ck, &poly, &point).unwrap();
    }
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0 / reps as f64;
    assert_eq!(eval, expected);

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(MultilinearKzgPCS::verify(&vk, &comm, &point, &eval, &proof).unwrap());
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    println!(
        "mKZG   | mu={:2} | SRS={:7.1} KB | commit={:9.2} ms | open={:9.2} ms | prover={:9.2} ms | verify={:6.2} ms | proof={:.3} KB",
        nv,
        ck.srs_g1_top_bytes() as f64 / 1024.0,
        commit_ms,
        open_ms,
        commit_ms + open_ms,
        verify_ms,
        proof.proof_size_bytes() as f64 / 1024.0
    );
}

fn bench_pip_kzg(nv: usize, log_shards: usize, reps: usize) {
    let mut rng = StdRng::seed_from_u64(0u64);
    let srs = PipKzgPCS::<Bn254>::gen_srs_for_testing(&mut rng, nv, log_shards).unwrap();
    let (ck, vk) = PipKzgPCS::trim(&srs, nv, log_shards).unwrap();

    let poly = DenseMultilinearExtension::<Fr>::rand(nv, &mut rng);
    let point: Vec<Fr> = (0..nv).map(|_| Fr::rand(&mut rng)).collect();
    let expected = poly.evaluate(&point).unwrap();

    let t0 = Instant::now();
    let mut comm = PipKzgPCS::commit(&ck, &poly, log_shards).unwrap();
    for _ in 1..reps {
        comm = PipKzgPCS::commit(&ck, &poly, log_shards).unwrap();
    }
    let commit_ms = t0.elapsed().as_secs_f64() * 1000.0 / reps as f64;

    let t1 = Instant::now();
    let (mut proof, mut eval) = PipKzgPCS::open(&ck, &poly, &point, log_shards).unwrap();
    for _ in 1..reps {
        (proof, eval) = PipKzgPCS::open(&ck, &poly, &point, log_shards).unwrap();
    }
    let open_ms = t1.elapsed().as_secs_f64() * 1000.0 / reps as f64;
    assert_eq!(eval, expected);

    let v_reps = 10;
    let t2 = Instant::now();
    for _ in 0..v_reps {
        assert!(PipKzgPCS::verify(&vk, &comm, &point, &eval, &proof, log_shards).unwrap());
    }
    let verify_ms = t2.elapsed().as_secs_f64() * 1000.0 / v_reps as f64;

    println!(
        "PIPKZG | mu={:2} | SRS={:7.1} KB | commit={:9.2} ms | open={:9.2} ms | prover={:9.2} ms | verify={:6.2} ms | proof={:.3} KB",
        nv,
        ck.srs_g1_top_bytes() as f64 / 1024.0,
        commit_ms,
        open_ms,
        commit_ms + open_ms,
        verify_ms,
        proof.total_proof_size_bytes(&comm) as f64 / 1024.0
    );
}

fn main() {
    let min_nv: usize = std::env::var("MIN_NV")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(16);
    let max_nv: usize = std::env::var("MAX_NV")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20);
    let log_shards: usize = std::env::var("LOG_SHARDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(DEFAULT_LOG_SHARDS);

    println!(
        "=== BN254 mKZG vs PIP_KZG (ell = {}, mu = {}..={}) ===",
        1 << log_shards,
        min_nv,
        max_nv
    );
    for nv in min_nv..=max_nv {
        let reps = if nv <= 18 { 3 } else { 1 };
        bench_mkzg(nv, reps);
        bench_pip_kzg(nv, log_shards, reps);
    }
}
