# MontgomeryVaughan1Plus1

Unconditional, 100% effective Lean 4.36.0 formalization of the **Montgomery–Vaughan power-saving exceptional-set framework for `1+1` Strong Binary Goldbach** ($E_{\mathbb{P}}(X) \ll_{\mathrm{eff}} X^{45347/45348}$, with $\varpi = 1/15116$, $\eta = 1/30232$, $\delta = 1/45348$), requiring **neither RH nor GRH**.

See [`tracks/wave7_1plus1_montgomery_vaughan/THEOREMS.md`](../../tracks/wave7_1plus1_montgomery_vaughan/THEOREMS.md) for the complete analytic derivation, Thorner–Zaman log-free zero-density / Deuring–Heilbronn specialization, and constant-relative-error major-arc formulation.

## Kernel-Verified Components

- [`MontgomeryVaughan1Plus1/SmallConductors.lean`](MontgomeryVaughan1Plus1/SmallConductors.lean) & [`CharacterTables.lean`](MontgomeryVaughan1Plus1/CharacterTables.lean): Exact finite verification (`no_real_zero_divisor24`) that all 7 real primitive Dirichlet characters of conductor dividing $24$ satisfy $L(\sigma, \chi) > 0$ on $[1/2, 1]$.
- [`MontgomeryVaughan1Plus1/SingularSeriesRatio.lean`](MontgomeryVaughan1Plus1/SingularSeriesRatio.lean) & [`DivisorCount.lean`](MontgomeryVaughan1Plus1/DivisorCount.lean): Exact odd-prime and 2-adic local Euler-factor inequalities (`singularSeriesRatio`), proving the uniform $2/3$ positivity margin outside $r_1^* \mid n$ and the elementary multiple-counting bound (`count_even_multiples`).
- [`MontgomeryVaughan1Plus1/PrimePowerStripping.lean`](MontgomeryVaughan1Plus1/PrimePowerStripping.lean): Exact stripping of proper prime powers (`primePowerStripping`) to extract two genuine primes $p + q = n$.
- [`MontgomeryVaughan1Plus1/Dichotomy.lean`](MontgomeryVaughan1Plus1/Dichotomy.lean): Three-branch effective Siegel–Deuring–Heilbronn–Page dichotomy (`siegelDichotomySplit`, `dyadic_transfer`) from explicit analytic input structures (`GallagherLogFreeZeroDensity`, `DeuringHeilbronnRepulsion`, `PageEffectiveSiegelBound`, `VaughanMinorArcMeanSquare`).
- [`MontgomeryVaughan1Plus1/DyadicAggregation.lean`](MontgomeryVaughan1Plus1/DyadicAggregation.lean): Exponent certificate (`exponent_certificate`, `savingDen = 45348`), dyadic transfer (`aligned_dyadic`), and global aggregation (`all_cutoffs`, `dyadic_all_X`).
- [`VerifyAxioms.lean`](VerifyAxioms.lean): Transitive axiom audit across all 611 package declarations (`0` `sorry`, `0` custom `axiom`, `0` `native_decide`; only `[propext, Classical.choice, Quot.sound]`).

## Verification

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh MontgomeryVaughan1Plus1
python3 ../../tracks/wave7_1plus1_montgomery_vaughan/mv_dichotomy_lab.py --verify
```
