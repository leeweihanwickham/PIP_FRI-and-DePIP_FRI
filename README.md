<h1 align="center">PIP<sub>FRI</sub> and DePIP<sub>FRI</sub>: Shred-to-Shine Metamorphosis of (Distributed) Polynomial Commitments </h1>

This is the Rust library for ___PIP<sub>FRI</sub>___ and ___DePIP<sub>FRI</sub>___.
PIP<sub>FRI</sub> is an efficient FRI-based multilinear polynomial commitment scheme and DePIP<sub>FRI</sub> is its distributed version.
They are preferable for efficient running times (proving and verification) and poly-log proof size.
They are also plausibly post-quantum secure in the random oracle model.

## Overview

This repository is built on the implementations of [PolyFRIM](https://github.com/guo-yanpei/PolyFRIM) (USENIX Security 2024) and [Deepfold](https://github.com/guo-yanpei/deepfold-bench) (USENIX Security 2025).
Different from their implementations, we use the `arkworks` ecosystem for finite fields and polynomial operations such as FFTs.

## Implementation details

- **Field and hash**: 
The field is $\mathbb{F}_{p}$ where $p = 2^{64} - 2^{32} + 1$, i.e., the Goldilocks field.
It is feasible to change it following the arkworks.
We use the [$\mathsf{rs}\_\mathsf{merkle}$](https://docs.rs/rs_merkle/latest/rs_merkle) package to build Merkle trees.
We use the hash function Blake3 with output size of 256 bits. 

- **FRI details**: 
The chosen code rate is $2^{-3}$.
The security level is 100 bit.
The soundness choice is the conjectured one, same as implemenations like [plonky2](https://github.com/0xPolygonZero/plonky2) and [estark](https://ia.cr/2021/582).
To modify these parameters, adjust the `SECURITY_BITS` and `CODE_RATE` in [utils](utils/src/lib.rs).
We do not use the grinding technique, also know as the proof-of-work technique.
We reduce the polynomial degree stricly by half in each round until a constant.

- **Others**: 
We currently do not provide multi-core acceleration.

- **Verifier update**:
Fixed an omitted round-0 first-fold consistency check in [`de_pip_fri/src/verifier.rs`](de_pip_fri/src/verifier.rs), [`pip_fri/src/verifier.rs`](pip_fri/src/verifier.rs), and [`pip_fri/src/zkverifier.rs`](pip_fri/src/zkverifier.rs) (including the round-0 masking term in `zkverifier.rs`) to match Protocol 3 Step 4(c) and Protocol 5 in the paper.

## Setup

1. **Install Rust**: Follow the instructions on [Rust Installation](https://www.rust-lang.org/tools/install).
   
2. **Verify Installation**: Post-installation, ensure everything is set up correctly with:
   ```bash
   cargo --version
   rustup --version
   ```

3. **Use the Nightly Toolchain**: 
   ```bash
   rustup default nightly
   ```

## Non-Distributed PIP<sub>FRI</sub> Benchmarks
  
We provide implementations of the univariate [FRI-PCS](https://ia.cr/2019/1020) and multlinear PCSs including [Virgo](https://ia.cr/2019/1482) (S&P'20), [PolyFRIM](https://www.usenix.org/conference/usenixsecurity24/presentation/zhang-zongyang), [DeepFold](https://www.usenix.org/conference/usenixsecurity25/presentation/guo-yanpei) and PIP<sub>FRI</sub>.
The PCSs above are all FRI-based.

We use the open-source code of [WHIR](https://github.com/WizardOfMenlo/whir).
For a fair comparison, please use unified parameters such as the code rate, the degree-reduction in each round, and the usage of grinding.
Note that its underlying FRI is approximately 2 times faster in prover and 1.2 times faster in verifier than our implemented FRI.

For group-based PCSs, please refer to the open-sourced code of [mKZG](https://github.com/EspressoSystems/hyperplonk) (PST'13) and [Hyrax](https://github.com/arkworks-rs/poly-commit)(S&P'18) for benchmarks.

To benchmark a specific PCS: Choose from `fri`, `virgo`, `polyfrim`, `deepfold` or `pip_fri`, and run
  ```bash
  cargo bench -p <a_specific_pcs>
  ```

There is an exception for Virgo.
Virgo involves two parts, a GKR sub-protocol and an IPA.
Our code above only covers the latter.
For the former GKR part, we adopt the python script from [Virgo's implementation](https://github.com/sunblaze-ucb/Virgo). 

For Virgo, we have an exception with details below, which performance 

**Benchmarking GKR**:
1. Execute `bench_gkr.py` within the `virgo/` directory.
2. This script calls the executable `virgo/fft_gkr` and produces the GKR prover time, verifier time, and proof size.

For the final evaluation result of Virgo, it is essential to sum the results from the Rust implementation and the GKR. This summation is a manual process.

### Benchmarks of SNARKs

The performance of SNARKs is from two composoble parts: PIOP and PCS.
We use the open-source code of [Spartan](https://github.com/microsoft/Spartan) and [HyperPlonk](https://www.usenix.org/conference/usenixsecurity25/presentation/guo-yanpei) to obtain their PIOP and PCS performance, and then estimate the SNARKs' performance mannually.

### Extension-Field ($\mathbb{F}_{p^2}$) Challenge Benchmarks for PIP<sub>FRI</sub> and FRI-Based Baselines

To evaluate 128-bit algebraic/field soundness over the quadratic extension $\mathbb{F}_{p^2} = \mathbb{F}_p[u]/(u^2 - 7)$ (keeping polynomial commitments over the 64-bit Goldilocks base field $\mathbb{F}_p$) across conjectural ($q' = 34$), Johnson-bound ($q' = 67$), and unique-decoding ($q' = 121$) query regimes at $\rho = 1/8$:
```bash
# PIP_FRI and zk-PIP_FRI (Fp vs Fp2)
cargo bench -p pip_fri --bench ext_bench

# Unified comparison: PIP_FRI vs DeepFold vs PolyFRIM vs Virgo-IPA (Fp vs Fp2)
cargo bench -p pip_fri --bench ext_compare
```

### Matched Comparison with Open-Source WHIR (Single-Threaded, `Goldilocks2`, `Blake3`)

To compare PIP<sub>FRI</sub> ($\mathbb{F}_{p^2}$) against the open-source [WHIR](https://github.com/WizardOfMenlo/whir) PCS under matched hardware, single-threaded execution, base-field commitment with 128-bit quadratic extension challenges (`Goldilocks2`), hash (`Blake3`), rate ($\rho = 1/8$, `-r 3`), target security (`100` bits), and `PoW = 0` (`-p 0`):
```bash
# Inside a clone of WHIR, built with RUSTFLAGS='-C target-cpu=native' cargo build --release --bin main
for d in 18 20 22; do
  for fold in 1 4; do
    for sec in ConjectureList UniqueDecoding; do
      RAYON_NUM_THREADS=1 taskset -c 0 ./target/release/main \
        -t PCS -f Goldilocks2 --hash Blake3 -l 100 -p 0 -r 3 \
        -d $d -i $fold -k $fold --sec $sec --reps 50
    done
  done
  # ProvableList (fold=4) over Goldilocks2 triggers mandatory 22-31+ bit folding PoW;
  # use Goldilocks3 (192-bit) for zero-PoW ProvableList:
  RAYON_NUM_THREADS=1 taskset -c 0 ./target/release/main \
    -t PCS -f Goldilocks3 --hash Blake3 -l 100 -p 0 -r 3 \
    -d $d -i 4 -k 4 --sec ProvableList --reps 50
done
```

Representative single-threaded results on an Intel Xeon 6982P-C (`RUSTFLAGS='-C target-cpu=native'`, `Prover` = Commit + Open):

| Regime (initial $q'$) | $\mu$ | Scheme | Prover | Proof Size | Verifier |
|---|---:|---|---:|---:|---:|
| **ConjectureList** ($q'=34$) | 20 | **PIP<sub>FRI</sub> ($\mathbb{F}_{p^2}$, 0 PoW)** | **0.81 s** | 170.4 KiB | 1.44 ms |
| | 20 | WHIR (`fold=1`, `Goldilocks2`) | 7.60 s | 224.5 KiB | 1.50 ms |
| | 20 | WHIR (`fold=4`, `Goldilocks2`) | 4.50 s | **57.9 KiB** | **0.33 ms** |
| | 22 | **PIP<sub>FRI</sub> ($\mathbb{F}_{p^2}$, 0 PoW)** | **3.69 s** | 222.5 KiB | 1.72 ms |
| | 22 | WHIR (`fold=1`, `Goldilocks2`) | 32.3 s | 269.6 KiB | 1.80 ms |
| | 22 | WHIR (`fold=4`, `Goldilocks2`) | 19.6 s | **64.6 KiB** | **0.36 ms** |
| **ProvableList** ($q'=67$) | 20 | **PIP<sub>FRI</sub> ($\mathbb{F}_{p^2}$, 0 PoW)** | **0.81 s** | 282.2 KiB | 2.43 ms |
| | 20 | WHIR (`fold=1`, `Goldilocks2`, w/ folding PoW) | 8.90 s | 399.6 KiB | 2.70 ms |
| | 20 | WHIR (`fold=4`, `Goldilocks3`, 0 PoW) | 7.20 s | **126.0 KiB** | **0.91 ms** |
| | 22 | **PIP<sub>FRI</sub> ($\mathbb{F}_{p^2}$, 0 PoW)** | **3.71 s** | 378.2 KiB | 3.05 ms |
| | 22 | WHIR (`fold=1`, `Goldilocks2`, w/ 29.8b PoW) | 39.7 s | 488.0 KiB | 3.30 ms |
| | 22 | WHIR (`fold=4`, `Goldilocks3`, 0 PoW) | 31.9 s | **141.4 KiB** | **1.20 ms** |
| **UniqueDecoding** ($q'=121$, 0 PoW) | 20 | **PIP<sub>FRI</sub> ($\mathbb{F}_{p^2}$, 0 PoW)** | **0.81 s** | 456.2 KiB | 3.86 ms |
| | 20 | WHIR (`fold=1`, `Goldilocks2`, 0 PoW) | 9.50 s | 657.5 KiB | 4.50 ms |
| | 20 | WHIR (`fold=4`, `Goldilocks2`, 0 PoW) | 4.40 s | **312.6 KiB** | **1.70 ms** |
| | 22 | **PIP<sub>FRI</sub> ($\mathbb{F}_{p^2}$, 0 PoW)** | **3.71 s** | 608.2 KiB | 4.96 ms |
| | 22 | WHIR (`fold=1`, `Goldilocks2`, 0 PoW) | 40.3 s | 807.0 KiB | 5.40 ms |
| | 22 | WHIR (`fold=4`, `Goldilocks2`, 0 PoW) | 19.4 s | **370.0 KiB** | **1.90 ms** |

Note: Both codebases are evaluated using their public Rust implementations (WHIR uses `arkworks` field/NTT primitives while PIP<sub>FRI</sub> uses lightweight custom Goldilocks arithmetic). Under matched 2-way folding (`fold=1`), PIP<sub>FRI</sub> outperforms WHIR on prover time ($8.7\times$–$11.7\times$), proof size, and verifier time; under WHIR's default 16-way folding (`fold=4`), WHIR yields smaller proofs and faster verification while PIP<sub>FRI</sub> retains a $5.0\times$–$5.5\times$ prover speedup ($8.2\times$–$8.9\times$ for zero-PoW `ProvableList`).

### Pairing-Based PIP<sub>KZG</sub> Benchmarks

We provide a minimal, self-contained BN254 implementation of mKZG and PIP<sub>KZG</sub> (Protocol 6 in Appendix C, default $\ell = 16$ shards yielding a $16\times$ SRS reduction) in [`pip_kzg/`](pip_kzg/src):
```bash
cargo test -p pip_kzg
cargo bench -p pip_kzg --bench bench
```


## Distributed DePIP<sub>FRI</sub> Benchmarks

We provide implementations of [distributed FRI](fri/src/deprover.rs) (which serves as a sub-protocol of DePIP<sub>FRI</sub>) and [DePIP<sub>FRI</sub>](de_pip_fri/src).
The distributed network uses the [de_network](de_network/src) package.

Our open-sourced implementation provides examples in a distributed environments where each core of a single machine acts as a sub-prover (Our experiments ran on an AMD CPU with multiple cores).
This can be naturally extended to a truly distributed environment where each machine acts as a sub-prover, by changing the ip_address in the [data](de_pip_fri/data) folder.
Here, n_local means that the sub-prover number is n.
We only support the case such that n is power of two.

To run DePIP<sub>FRI</sub>, modify the `variable_num` in [de_pip_fri.rs](de_pip_fri/examples/de_pip_fri.rs).
Then, run

  ```
  cd de_pip_fri
  ./run_benchmark.sh <sub-prover number> <running times>
  ```

### Benchmarks of Other Distributed MLPCSs

For DemZKG and Dedory, we use the open-sourced code of [HyperPianist](https://github.com/AntCPLab/HyperPianist).

For DeVirgo, we estimate its performance assuming the optimal linear speedup of Virgo.
That is to say, when fixing a sub-prover number \ell and polynomial size N, we assume its prover time is 1/\ell of Virgo's prover time when its polynomial size is N.
Further, we assume the proof size and verifier time of DeVirgo are the same as those of Virgo with a polynomial size of N.

### Benchmarks of Distributed SNARKs

The performance of distributed SNARKs is from two composoble parts: distributed PIOP and distributed PCS.
We use the open-source code of HyperPianist to obtain their DePIOP and DePCS performance, and then estimate the DeSNARKs' performance mannually.
