# Conductor-weighted effective binary Goldbach transfer

This standalone Lean 4.36.0 package proves the finite conductor, major-arc and exponent calculations in Wave 11 AE1. The analytic manuscript deduces an effective exceptional-set exponent of \(12/13+\epsilon\), with the fixed example \(231/250=0.924\). Its target is an even integer with no representation as the sum of two primes, including repeated primes. [Analytic theorem and source audit](../../tracks/wave11_1plus1_effective_sub092/THEOREMS.md)

| File | Kernel-checked result |
|---|---|
| [Conductor.lean](ConductorWeightedEffective1Plus1/Conductor.lean) | Nested reduction kernels on units modulo prime powers force the product to have the larger level when the two levels differ. Their local products furnish the divisibility used in the gcd/lcm argument. `fixed_totient_decay` proves the squared bound with the actual totient denominator. `fixed_ratio_decay` proves its \(r/d\) consequence. `stronger_power_fails` checks the conductor-five counterexample. |
| [Schedule.lean](ConductorWeightedEffective1Plus1/Schedule.lean) | `dyadic_weight` uses the \(d/(d,r)\) factor. `repulsion_cofactor` uses the \(r/(d,r)\) factor. `all_strips_feasible` gives rational cutoffs for every \(0<f<1\) at the stated budget. `optimal_saving` and `balanced_width` give the upper bound and its approach from below. The concrete padded rational margins are checked by the kernel. `conditional_budget_arithmetic` checks only the arithmetic of the two hypothetical stronger schedules. |
| [WeightedArc.lean](ConductorWeightedEffective1Plus1/WeightedArc.lean) | `finite_cauchy` proves the finite Cauchy–Schwarz inequality. `major_expansion` expands the regular terms. `MajorTerms.two_sided` bounds the two weighted linear sums and the ordered quadratic sum in aggregate. `WeightedBlock.count` derives the finite exception count from a convolution split, the signed main gap, minor energy and a discard count. |
| [PrimePairs.lean](ConductorWeightedEffective1Plus1/PrimePairs.lean) | The executable exception predicate is equivalent to the absence of two natural primes, each at least 2. For such a target, every nonzero term of a prime-power-supported convolution belongs to the proper-prime-power contribution. |
| [Aggregation.lean](ConductorWeightedEffective1Plus1/Aggregation.lean) | The dyadic summation covers every integer cutoff and absorbs the finite range before the supplied analytic starting block. |

`effective_924_transfer` concludes \(E(Y)^{250}\le K^{250}Y^{231}\) for \(Y\ge4\) from `WeightedBlock` data for all sufficiently large blocks. Its explicit \(K\) is \(250(C+D+(2^{\mathrm{start}})^{19})2^{250}2^{231}\). `effective_926_transfer` is the analogous \(500,463\) specialization. Here \(C,D\) majorize the normalized minor energy and the discard count. No input field assumes the bound on the Goldbach exception count. The existence of the analytic block data is the mathematical argument in §§2–5 of the manuscript. The package imports `Std` and `Init` and the manifest has no external packages.

## Verification

Run these commands from the directory containing `lakefile.toml`.

```sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh ConductorWeightedEffective1Plus1
```

[VerifyAxioms.lean](VerifyAxioms.lean) uses the declaration's originating module to include private and generated declarations. It checks their dependencies transitively against `propext`, `Classical.choice` and `Quot.sound`. It also verifies that every source module containing declarations reached the audit. The [Python certificate](../../tracks/wave11_1plus1_effective_sub092/results.json) independently records exact finite Gauss calculations and the rational margins.
