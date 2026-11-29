# PowerSavingShort1Plus1

This standalone Lean 4.36.0 package counts even integers in \((X,X+H]\) with no representation as the sum of two primes. A prime is an integer at least 2 whose positive divisors are 1 and itself. The package proves equivalence with its executable primality test.

| Module | Principal declarations | Mathematical content |
|---|---|---|
| [Windows](PowerSavingShort1Plus1/Windows.lean) | <code>multiple_count_exact</code>, <code>progression_discard</code>, <code>progression_rational_power</code> | Exact floor difference, endpoint allowance and integer form of a power-saving discard, including spacings above the window length. |
| [Fourier](PowerSavingShort1Plus1/Fourier.lean) | <code>gram_energy</code>, <code>finite_parseval</code>, <code>symmetric_local_energy</code>, <code>localized_bessel</code> | Finite real and imaginary Fourier coordinates over an ordered field. Symmetry preserves the whole local second-moment saving. |
| [Goldbach](PowerSavingShort1Plus1/Goldbach.lean) | <code>hasPair_iff</code>, <code>reflected_support</code>, <code>goldbach_charge</code>, <code>power_saving_of_energy</code> | The output counts genuine two-prime exceptions. A positive retained major contribution forces a large residual at each such exception. |
| [Transfer](PowerSavingShort1Plus1/Transfer.lean) | <code>localized_bessel_parseval</code>, <code>floorPower_exists_unique</code>, <code>window_power_bound_of_arc_inputs</code> | A finite frequency grid, local minor mass and long-slot orthogonality give a uniform output bound with explicit constants, given the stated major and energy budgets. Integer inequalities define each rational-power floor uniquely. |
| [FullScale](PowerSavingShort1Plus1/FullScale.lean) | <code>conductor_branch</code>, <code>localize_full_scale</code>, <code>nine_tenths_of_full_scale</code> | Localize a block energy and finitely many explicit progressions. For \(H=\lfloor X^{9/10}\rfloor,\ S=\lfloor X^{1/240}\rfloor\), an analytic cover implies \(E(X,H)S\le3CH\). |
| [Schedule](PowerSavingShort1Plus1/Schedule.lean) | <code>candidate_scale</code>, <code>compact_family_example</code>, <code>no_uniform_near_one_margin</code>, <code>detector_geometry</code>, <code>effective_full_scale</code> | Rational proofs of the open scale inequalities, the compact-strip saving, the absence of a uniform margin from \(cu\) as \(u\downarrow0\), the zero-detector scales, and the full-scale effective exponent budget. |

The [manuscript](../../tracks/wave11_1plus1_powersaving_short/THEOREMS.md) gives an effective analytic deduction for \(5/6<\theta\le1\) from full-scale estimates in AC3. For \(\theta=9/10\), AC3 and the window count supply a cover with \(O(S)\) progressions of spacing at least \(S^2\) and \(O(S^{210})\) retained large minor coefficients. The Lean theorem above proves the remaining arithmetic for every start and every such cover. The continuous Fourier estimates and the analytic existence of covers are proved in the manuscript and its cited inputs. They are hypotheses of the corresponding Lean reductions.

At \(19/100\), the arithmetic inequalities \(17/90<19/100<1/5\) hold. The manuscript proves the compact zero-sum saving \(X^{-1/12000}\) for \(1-\beta\ge1/20\). The unconditional Goldbach bound at this exponent remains open in this track. The finite checks include \(4=2+2\) and every even integer in \((100,200]\).

## Verification

Run these commands from this package directory. The Lake manifest has an empty external package list. The proof modules import only Lean's bundled libraries and this package. The audit uses the bundled Lean metaprogramming API.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh PowerSavingShort1Plus1
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 ../../tracks/wave11_1plus1_powersaving_short/powersaving_short_lab.py --verify
~~~

[VerifyAxioms.lean](VerifyAxioms.lean) selects every declaration by its originating package module, including private declarations and elaborator-generated helpers. It checks transitive dependencies against the three foundational declarations <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. A missing expected module or any other dependency fails verification.
