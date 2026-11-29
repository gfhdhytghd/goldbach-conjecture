# Top-edge additive duality for two primes

This standalone Lean 4.36.0 package proves finite reductions for Wave 10 AD2. Both all-even conclusions produce two primes at least 2 whose sum is the specified even number. The remaining arithmetic premise is a one-sided inequality for the actual signed sums at every large even target. The analytic report gives a prime-modulus obstruction to the proposed power saving for the full left squared norm. [Mathematical report](../../tracks/wave10_1plus1_topedge_duality/THEOREMS.md)

| Source | Kernel-checked result |
| --- | --- |
| [Units.lean](TopEdgeAdditiveDuality1Plus1/Units.lean) | Units reduce to units. Each unit class modulo a positive `r` has exactly `φ(kr)/φ(r)` unit lifts modulo `kr`, between 1 and `k` for positive `k`. |
| [Energy.lean](TopEdgeAdditiveDuality1Plus1/Energy.lean) | Finite Cauchy, Gram/Bessel transposition, the fixed-divisor product estimate, and a dyadic counterexample to the proposed summation step. |
| [PrimeRow.lean](TopEdgeAdditiveDuality1Plus1/PrimeRow.lean) | For prime `q > G ≥ 1`, the physical tail forces `q ∣ av′` and a constant additive polynomial. For prime `v′ > q`, retained levels satisfy `gk ∣ a` and expanded levels satisfy `gk ∣ hda`. |
| [Physical.lean](TopEdgeAdditiveDuality1Plus1/Physical.lean) | The actual Vaughan coefficient on `m = av′z` splits into large gcd, short multiplier, and active multiplier. Completed rows split into zero, priced and upper frequencies. The tail is exactly a finite pairing against the prime endpoint. |
| [Window.lean](TopEdgeAdditiveDuality1Plus1/Window.lean) | Exact integer comparisons on rescaled rational exponents, including the unit-edge frontier and explicit saving and boundary examples. |
| [Goldbach.lean](TopEdgeAdditiveDuality1Plus1/Goldbach.lean) | `AD2.two_prime_goldbach_of_signed` uses the signed upper ridge and the physical tail. `AD2.two_prime_goldbach_of_energy` uses a finite squared radius computed from the physical columns. |

`AD2.Evidence` specifies the matching between selected factors and completed rows, the small-modulus and pole estimates, and the remaining one-sided prices. The finite range through `4 * 10^18` is an explicit premise of each all-even theorem. The copied upstream modules contain the finite delta identity, arithmetic functions, prime-power removal and Gram bounds used here. All package imports resolve locally. Analytic estimates involving RH, GRH, frequency decay and asymptotic prime counts are proved or discussed in the mathematical report.

## Verification

Run these commands in this directory.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh TopEdgeAdditiveDuality1Plus1
~~~

The audit confirms that every library source is imported, checks every declaration belonging to these modules, rejects package-defined primitive assumptions and restricts transitive axioms to `propext`, `Classical.choice` and `Quot.sound`. It checked 29 modules and 1,242 declarations, including 782 theorems. The separate Python program reproduces the finite Fourier calculations and the exact rational exponent optimization. [Axiom audit](VerifyAxioms.lean) · [Verification program](../../tracks/wave10_1plus1_topedge_duality/topedge_duality_lab.py) · [Numerical results](../../tracks/wave10_1plus1_topedge_duality/results.json)
