# LowFreqKuznetsovRH1Plus1

Lean 4.36.0 formalization of **Low-Frequency Kuznetsov Power Saving ($\kappa = 25/256$, $O_\varepsilon(N^{231/256+\varepsilon})$) Under Ordinary $\zeta$-RH**, **Unconditional High-Level ($b_1 \ge N^{59/256}$) Spectral Large Sieve Elimination**, and the **High-Frequency Maass Stationary-Phase Saddle Ridge Reduction** for `1+1` Strong Binary Goldbach.

See [`tracks/wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md`](../../tracks/wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md) for the complete analytic proof, Bessel kernel stationary-phase asymptotics (`2|t_f| = y\sqrt{(2\pi P)^2 \mp Z^2}`), and holomorphic rapid decay when $P \gg Z$.

## Kernel-Verified Components

- [`LowFreqKuznetsovRH1Plus1/Arithmetic.lean`](LowFreqKuznetsovRH1Plus1/Arithmetic.lean): Simultaneous Möbius coprimality elimination (`AB1.simultaneous_mask`, `AB1.masked_completion`, `AB1.multiplier_mask`) and Vaughan divisor-split decomposition (`AB1.vaughan_divisor_sum`, `AB1.mangoldt_piece`).
- [`LowFreqKuznetsovRH1Plus1/Exponents.lean`](LowFreqKuznetsovRH1Plus1/Exponents.lean): Exact rational optimization certificate (`AB1.fixed_width_optimal`, `AB1.exponent_certificate`, `AB1.low_frequency_saving` with $\kappa = 25/256$) and saddle-point geometry (`AB1.maass_ridge_square`, `AB1.no_holomorphic_saddle`).
- [`LowFreqKuznetsovRH1Plus1/Packets.lean`](LowFreqKuznetsovRH1Plus1/Packets.lean) & [`Goldbach.lean`](LowFreqKuznetsovRH1Plus1/Goldbach.lean): Exact physical partition (`AB1.physical_split`) and end-to-end `1+1` Strong Binary Goldbach reduction (`AB1.strong_binary_goldbach_of_ridge`).
- [`VerifyAxioms.lean`](VerifyAxioms.lean): Transitive axiom audit across all 614 package theorem declarations (`0` `sorry`, `0` custom `axiom`, `0` `native_decide`; only `[propext, Classical.choice, Quot.sound]`).

## Verification

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh LowFreqKuznetsovRH1Plus1
python3 ../../tracks/wave8_1plus1_lowfreq_kuznetsov_rh/lowfreq_kuznetsov_lab.py --verify
```
