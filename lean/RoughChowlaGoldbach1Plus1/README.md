# RoughChowlaGoldbach1Plus1

This standalone Lean 4.36.0 package proves the signed rough convolution identity for the ordered count of two genuine primes. With the measured finite counts, the condition $rr+ss>2rb$ supplies two prime witnesses. The BV form uses $rb≤4IW+e$ and $rr+ss>8IW+2e$. The whole-conjecture implication requires a verified finite prefix and an overlapping tail of certificates.

| Module | Kernel-checked result |
|---|---|
| `Factorization`, `Counts` | Ordinary primality by proper divisors, rough dichotomy below the cube, symmetric window, ordered rational-valued counts, and extraction of two primes. The needed AA4 proofs are included locally. |
| `Liouville` | `bigOmega` recursively divides out a prime. Each prime removal decreases the count by one. It is additive on products of positive integers. `liouville_mul` proves complete multiplicativity on that domain. |
| `Master` | The signed coefficient is the actual `liouville i * r N z i`. Both pointwise partitions, the three master identities, and the correlation ratio bounds are proved for the arithmetic indicators. |
| `Threshold` | The equivalence with $I<2-s$ in every linearly ordered commutative ring with $s>0$, $s^2=3$, $I≤1$. A rational cut isolates $2-√3$ strictly between adjacent millionths. |
| `Averaging` | A finite mean-square transfer for both signed and unsigned correlations, with arbitrary moving cutoffs and nonnegative target weights, including harmonic weights. |
| `Bridges` | The finite sieve and GEH-style bounds with error budgets, the direct measured upper test, and the all-even BV implication with explicit overlap. |
| `VerifyAxioms` | The audit traverses transitive dependencies for public and private package declarations and permits only `propext`, `Classical.choice`, and `Quot.sound`. |

The package uses only Lean's bundled libraries. The analytic proof of the level-$1/2$ upper sieve, the almost-all theorem and its exceptional-set scope are in the [AB4 manuscript](../../tracks/wave8_1plus1_rough_chowla_duality/THEOREMS.md). The Lean hypotheses on a tail of actual correlations record the pointwise input still required for strong binary Goldbach.

From this directory:

```sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
systemd-run --user --scope -p MemoryMax=12G lake build
systemd-run --user --scope -p MemoryMax=12G lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G lake env leanchecker --fresh RoughChowlaGoldbach1Plus1
```

The package audit is part of the default build. The root file `VerifyAxioms.lean` is also a direct audit entry point.
