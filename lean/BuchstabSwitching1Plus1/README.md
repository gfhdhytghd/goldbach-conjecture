# BuchstabSwitching1Plus1

Lean 4.36.0 formalization of the **Exact Two-Step Cube-Root Buchstab-Switching Identity**, the **Generalized Elliott–Halberstam Parity Conservation Law**, and the **Semiprime-Pair (`Q22`) & Rough-Pair (`(1 - I)^2`) Bridges to `1+1` Strong Binary Goldbach**.

See [`tracks/wave7_1plus1_buchstab_switching/THEOREMS.md`](../../tracks/wave7_1plus1_buchstab_switching/THEOREMS.md) for the complete derivation across $1/3 < \gamma < 1/2$.

## Kernel-Verified Components

- [`BuchstabSwitching1Plus1/Factorization.lean`](BuchstabSwitching1Plus1/Factorization.lean): Exact rough dichotomy above $N^{1/3}$ (`rough_dichotomy`, `semiprime_not_prime`, `prime_iff_rough_in_factor_window`, `semiprime_iff_two_rough_factors`, `sorted_factors_unique`).
- [`BuchstabSwitching1Plus1/Switching.lean`](BuchstabSwitching1Plus1/Switching.lean): Exact finite convolution identities (`dual_switching_identities`, `positive_switching_tests`, `true_primes_of_positive`), parity conservation accounting (`parity_accounting`), and rational square margin certificates (`positive_square_margin`, `rational_margin_enclosure`, `log_two_series_certificate`).
- [`BuchstabSwitching1Plus1/Antipodal.lean`](BuchstabSwitching1Plus1/Antipodal.lean): Sparse antipodal tightness model (`Antipodal.exact_sparse_witness`) and rough-midpoint monochromatic theorem (`Antipodal.midpoint_forces_monochromatic`).
- [`BuchstabSwitching1Plus1/Bridges.lean`](BuchstabSwitching1Plus1/Bridges.lean): Conditional bridges (`Q22_positivity_implies_strong_goldbach_1plus1`, `rough_pair_margin_implies_strong_goldbach_1plus1`).
- [`BuchstabSwitching1Plus1/VerifyAxioms.lean`](BuchstabSwitching1Plus1/VerifyAxioms.lean): Transitive axiom audit across all 150 public declarations (`0` `sorry`, `0` custom `axiom`, `0` `native_decide`; only `[propext, Classical.choice, Quot.sound]`).

## Verification

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean BuchstabSwitching1Plus1/VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh BuchstabSwitching1Plus1
python3 ../../tracks/wave7_1plus1_buchstab_switching/buchstab_switching_lab.py --verify
```
