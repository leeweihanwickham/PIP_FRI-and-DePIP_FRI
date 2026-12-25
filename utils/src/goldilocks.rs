use ark_ff::fields::{Field, Fp2, Fp2Config, Fp64, MontBackend, MontFp};

#[derive(ark_ff::MontConfig)]
#[modulus = "18446744069414584321"]
#[generator = "7"]
pub struct FqConfig;
pub type Goldilocks = Fp64<MontBackend<FqConfig, 1>>;

/// Quadratic extension of the Goldilocks field: F_{p^2} = F_p[u] / (u^2 - 7).
/// Since 7 is a generator (primitive root) of F_p^*, 7 is a quadratic non-residue
/// and 7^((p-1)/2) = -1 = p - 1 in F_p.
pub struct Fq2Config;

impl Fp2Config for Fq2Config {
    type Fp = Goldilocks;
    const NONRESIDUE: Goldilocks = MontFp!("7");
    const FROBENIUS_COEFF_FP2_C1: &'static [Goldilocks] = &[
        MontFp!("1"),
        MontFp!("18446744069414584320"), // p - 1 = -1 mod p
    ];
}

pub type Goldilocks2 = Fp2<Fq2Config>;

#[cfg(test)]
mod tests {
    use super::*;
    use ark_ff::{Field, One, UniformRand, Zero};
    use rand::rngs::StdRng;
    use rand::SeedableRng;

    #[test]
    fn test_goldilocks2_arithmetic() {
        let mut rng = StdRng::seed_from_u64(42);
        let u = Goldilocks2::new(Goldilocks::zero(), Goldilocks::one());
        // u^2 == 7
        assert_eq!(u * u, Goldilocks2::new(Goldilocks::from(7u64), Goldilocks::zero()));
        // Frobenius: u^p == -u
        let p: u64 = 18446744069414584321;
        assert_eq!(u.pow([p]), -u);

        for _ in 0..32 {
            let a = Goldilocks2::rand(&mut rng);
            let b = Goldilocks2::rand(&mut rng);
            if !a.is_zero() {
                assert_eq!(a * a.inverse().unwrap(), Goldilocks2::one());
            }
            assert_eq!((a + b) * (a - b), a * a - b * b);
        }
    }
}
