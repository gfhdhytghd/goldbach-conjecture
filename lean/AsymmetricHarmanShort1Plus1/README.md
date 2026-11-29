# AsymmetricHarmanShort1Plus1

A standalone Lean 4.36.0 package for the transfer from a signed lower sieve weight to a representation of an even integer as a sum of two primes. It uses the pinned Lean toolchain and has zero external packages.

The [AC4 manuscript](../../tracks/wave9_1plus1_asymmetric_harman_short/THEOREMS.md) proves the dyadic-summand result for window exponent greater than 7/55 using Alweiss–Luo and Matomäki–Radziwiłł–Tao. It also derives a centered result for exponent at least 4/7 from Baker–Harman. For centered exponents between 17/30 and 4/7 it identifies an unresolved estimate on the lower sieve weight. Both exponent-specific Lean deductions have explicit analytic hypotheses.

## Statements checked by Lean

| Declaration | Content |
|---|---|
| `asymmetric_convolution` | For a nonnegative first factor, a pointwise lower bound for the second factor gives a lower bound for every convolution coefficient. |
| `symmetric_counterexample` | On an even target, the true and mixed convolutions vanish while the signed square is positive. The exhibited weights have a positive value at 5 and the lower weight has a negative value at 9. |
| `finite_parseval`, `complex_bessel`, `asymmetric_minor_arc_cauchy_parseval` | Orthogonality evaluates the complete norm of a finite synthesis. Bessel bounds the sum of the paired real and imaginary coefficient squares. A peak estimate on the second transform and Parseval on the first bound the minor coefficient energy. |
| `integral_product_cap`, `localized_asymmetric_bound` | Two Cauchy–Schwarz inequalities turn the smoothed window kernel estimate into the localized energy estimate. Only the first transform has a local mass hypothesis. |
| `prime_power_stripping`, `prime_mass_from_minorant` | The mixed coefficient, minus the explicit proper-power budget, bounds the genuine-prime coefficient from below. The budget counts both orientations and is at most twice the number of listed base/exponent pairs times the squared log weight. |
| `count_true_primes` | A block of estimates gives a list of distinct even exceptions and two prime witnesses for every remaining even target. It checks the centered condition relative to each target's own midpoint, or the dyadic restriction on the first prime. |
| `choose_dyadic_scale`, `exponent_certificates`, `no_mrt_dyadic_scale_at_11_90` | Rational inequalities verify the 7/55 parameter choice, the comparison chains and the obstruction to 11/90 for this particular pair of inputs. |
| `bh_factor_range_obstruction`, `bh_limiting_type_II_range` | At 71/125, all six proper nonempty subproducts of the specified Baker–Harman block miss the proposed Type II interval. The parametric certificate gives a block for each rational exponent from 1/2 up to 4/7, with 4/7 excluded. |
| `centered_17_30_of_arc_estimates`, `restricted_7_55_of_arc_estimates`, `unrestricted_7_55_of_arc_estimates` | Given the corresponding analytic estimates, the prime conclusion holds in every sufficiently large window outside an exceptional set of the asserted size. |

## Inputs and interpretation

[Primes.lean](AsymmetricHarmanShort1Plus1/Primes.lean) defines a prime as a natural number at least two whose only divisors are one and itself. The output window consists of the even integers at least four in the left-open, right-closed interval. The two cutoffs act separately on the two prime factors. The logarithm may be any nonnegative monotone function into an ordered field. For the application take the real logarithm on positive integers and assign zero at zero.

[Fourier.lean](AsymmetricHarmanShort1Plus1/Fourier.lean) supplies finite Bessel and the arithmetic of exceptional sets. [ArcBounds.lean](AsymmetricHarmanShort1Plus1/ArcBounds.lean) uses an orthonormal family in a real inner-product space to represent complex Fourier coordinates. It proves Cauchy–Schwarz for an integral on an admissible algebra. The circle application interprets this as integration of bounded measurable functions. The product-norm identity, restriction of the integral to the minor arcs and the localized Poisson kernel estimate enter as hypotheses. The paper gives their circle interpretations.

[Goldbach.lean](AsymmetricHarmanShort1Plus1/Goldbach.lean) binds the minor residual to the actual mixed convolution minus its major coefficient. A block must supply a positive margin exceeding the prime-power cost, a lower bound on the main term, and mean-square estimates for its major error and minor residual. The exceptional set obeys a bound of the form `E.length * (x.log2+1)^a ≤ C*h` at every positive integral precision. Taking the ceiling of the desired real log power covers every fixed positive precision.

The window inequalities use ordinary integer powers. Rational lower and upper exponents bracket the fixed real window exponent strictly, so the integer part of the window length satisfies the inequalities for all sufficiently large starts. The dyadic summand cutoff uses the exact integer floor condition. A sufficiently narrow bracket satisfies the extra inequality needed to choose one dyadic scale for every length in that bracket. The localized manuscript proof verifies its arithmetic estimates using the published theorems. Their proofs and the realization of circle measure are outside this Lean package. The centered lower-weight estimate at 17/30 remains an analytic hypothesis in both the manuscript and Lean.

## Verification

Run these commands from this package directory.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh AsymmetricHarmanShort1Plus1
systemd-run --user --scope -p MemoryMax=12G python3 ../../tracks/wave9_1plus1_asymmetric_harman_short/asymmetric_harman_lab.py --verify
~~~

[VerifyAxioms.lean](VerifyAxioms.lean) audits all package declarations, including private and generated declarations, through their transitive dependencies. The audit checked 318 declarations and found precisely the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The clean build completed without warnings. The fresh kernel checker exited with status 0. The [integer experiment](../../tracks/wave9_1plus1_asymmetric_harman_short/asymmetric_harman_lab.py) independently verifies 102,154 interval/target pairs and the [stored certificates](../../tracks/wave9_1plus1_asymmetric_harman_short/results.json).
