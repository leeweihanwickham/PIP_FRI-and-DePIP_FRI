pub mod mkzg;
pub mod pip_kzg;
pub mod srs;

#[cfg(test)]
mod tests {
    use crate::mkzg::MultilinearKzgPCS;
    use crate::pip_kzg::{PipKzgPCS, DEFAULT_LOG_SHARDS};
    use ark_bn254::{Bn254, Fr};
    use ark_ff::UniformRand;
    use ark_poly::{DenseMultilinearExtension, MultilinearExtension};
    use ark_std::test_rng;

    #[test]
    fn test_mkzg_completeness_and_soundness() {
        let mut rng = test_rng();
        let nv = 8;
        let srs = MultilinearKzgPCS::<Bn254>::gen_srs_for_testing(&mut rng, nv).unwrap();
        let (ck, vk) = MultilinearKzgPCS::trim(&srs, nv).unwrap();

        let poly = DenseMultilinearExtension::<Fr>::rand(nv, &mut rng);
        let point: Vec<Fr> = (0..nv).map(|_| Fr::rand(&mut rng)).collect();
        let expected_eval = poly.evaluate(&point).unwrap();

        let comm = MultilinearKzgPCS::commit(&ck, &poly).unwrap();
        let (proof, eval) = MultilinearKzgPCS::open(&ck, &poly, &point).unwrap();
        assert_eq!(eval, expected_eval);
        assert!(MultilinearKzgPCS::verify(&vk, &comm, &point, &eval, &proof).unwrap());

        let wrong_eval = eval + Fr::from(1u64);
        assert!(!MultilinearKzgPCS::verify(&vk, &comm, &point, &wrong_eval, &proof).unwrap());
    }

    #[test]
    fn test_pip_kzg_completeness_soundness_and_srs_ratio() {
        let mut rng = test_rng();
        let nv = 10;
        let log_shards = DEFAULT_LOG_SHARDS; // ell = 16

        let mkzg_srs = MultilinearKzgPCS::<Bn254>::gen_srs_for_testing(&mut rng, nv).unwrap();
        let (mkzg_ck, _) = MultilinearKzgPCS::trim(&mkzg_srs, nv).unwrap();

        let pip_srs = PipKzgPCS::<Bn254>::gen_srs_for_testing(&mut rng, nv, log_shards).unwrap();
        let (pip_ck, pip_vk) = PipKzgPCS::trim(&pip_srs, nv, log_shards).unwrap();

        // Exact 16x SRS reduction for ell = 16
        assert_eq!(mkzg_ck.srs_g1_top_bytes(), pip_ck.srs_g1_top_bytes() * (1 << log_shards));

        let poly = DenseMultilinearExtension::<Fr>::rand(nv, &mut rng);
        let point: Vec<Fr> = (0..nv).map(|_| Fr::rand(&mut rng)).collect();
        let expected_eval = poly.evaluate(&point).unwrap();

        let comm = PipKzgPCS::commit(&pip_ck, &poly, log_shards).unwrap();
        let (proof, eval) = PipKzgPCS::open(&pip_ck, &poly, &point, log_shards).unwrap();
        assert_eq!(eval, expected_eval);
        assert!(PipKzgPCS::verify(&pip_vk, &comm, &point, &eval, &proof, log_shards).unwrap());

        let wrong_eval = eval + Fr::from(1u64);
        assert!(
            !PipKzgPCS::verify(&pip_vk, &comm, &point, &wrong_eval, &proof, log_shards).unwrap()
        );
    }
}
