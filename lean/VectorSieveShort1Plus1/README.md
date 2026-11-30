# VectorSieveShort1Plus1

Standalone Lean 4.36.0 package. The Lake manifest has no external packages. The library uses only the pinned toolchain's Init and Std modules. The audit imports the toolchain's Lean API to inspect every declaration owned by the library.

The [AF1 manuscript](../../tracks/wave12_1plus1_vector_sieve_short/THEOREMS.md) proves a weighted lower bound with one prime in \(Y<p\le2Y\) and a true prime as its complement. The published-input proof uses Grimmelt at the limiting exponent 7/120. The 13/225 proof uses the one-sided progression theorem in Runbo Li's arXiv v8 and an additional residue-class argument. Li's Theorem 6 already states unrestricted almost-all existence at this smaller exponent.

## What the kernel checks

| Source and declarations | Statement |
|---|---|
| [Weights.lean](VectorSieveShort1Plus1/Weights.lean) — `vector_slack_identity`, `vector_sieve_convolution_lower`, `harman_three_convolutions` | For arbitrary weights on the naturals taking values in a linearly ordered commutative ring, the two-term vector expression is a lower bound for each convolution coefficient. The three-convolution version follows by taking the short negative part to be the short upper weight minus its lower weight. |
| `nonnegative_model_lower`, `model_slack_identity`, `model_specialization`, `cross_differences_upper` | The model retains both signed replacement errors. Its exact difference from the true convolution is a sum of two nonnegative terms. The competing cross-product calculation yields an upper bound. |
| `coupled_vector_identity`, `sparse_vector_loss`, `coupled_density_margin` | When the long weights are \(a-e,a+e\), the exact loss is \(e*(s+t)\). Bounding its cost on the sparse support gives the coefficient bound. The corresponding four-weight density test gives at least \(51/2000000\). |
| `primeTest_iff`, `Witness770.ac4_counterexample` | Trial division is equivalent to the divisor definition of a prime at least two. On the specified AC4 support the true, signed-square and vector coefficients at 770 are **0, 4 and −5**. The kernel calculates these from the actual finite weights. |
| [Fourier.lean](VectorSieveShort1Plus1/Fourier.lean) and [Energy.lean](VectorSieveShort1Plus1/Energy.lean) — `finite_bessel`, `complex_bessel`, `finite_parseval`, `localized_two_term_bessel_parseval` | Orthogonal projections give finite Bessel and Parseval. Two applications of integral Cauchy–Schwarz bound each localized product under the stated smoothing-kernel estimate. For a difference of two complex coefficients the energy is at most twice the sum of the caps. |
| [Scales.lean](VectorSieveShort1Plus1/Scales.lean) — `buchstab_rectangle`, `buchstab_tagged_sum`, `buchstab_density_of_tagged_sums`, `density_ratio_iff` | A rational upper rectangle bounds every tagged sum in the short-side Buchstab density test. Its mean lies between 0 and 1/49000. Any integral approachable by such sums yields a mass difference of at least 29/49000 under the long-side density bounds. The proof works in any linearly ordered field. |
| `grimmelt_product_margin`, `cardiff_corner`, `bhp_reported_losses`, `li_table_arithmetic`, `choose_dyadic_scale`, `scale_barrier`, `exponent_audit` | The model densities give a product greater than 9/2000. The kernel checks the Cardiff corner, the four BHP endpoint losses, and Li's table arithmetic. Strict parameter choices and limiting products give 13/225 < 7/120 < 7/55. |
| [Moment.lean](VectorSieveShort1Plus1/Moment.lean) — `euler_factorization`, `incidence_tilt` | For any finite incidence lists with nonnegative rational weights, the generating polynomial factors into its column polynomials. Tilting at a rational value at least one bounds the sum with at least a specified number of incidences. This is the finite Euler-product step in manuscript (10). |
| [Goldbach.lean](VectorSieveShort1Plus1/Goldbach.lean) — `model_block_goldbach`, `model_block_vector_goldbach`, `cover_goldbach` | The residuals are convolutions of the actual weights. Each good target has two genuine prime witnesses and a quantitative count of distinct long-prime indices. A sparse change to both long weights also yields a positive vector coefficient on that same set. The cover keeps the same small-prime interval. |
| `dyadic_7_120_of_model_estimates`, `dyadic_13_225_of_model_estimates` | For rational window exponents up to one, a single rational dyadic exponent works for all precisions and sufficiently large integer starts, **given the corresponding analytic input**. Both integer lengths satisfy the exact floor-power condition. |
| `count_at_audited_scale` | A binary-logarithm cap for the prime weights gives the same conclusion with an entirely natural-number count bound \(Y\le D\,(\#\text{pairs})(\lfloor\log_2(X+H)\rfloor+1)^2\). |
| `concrete_window` | Unconditionally, every even target in (100,132] has at least two ordered representations with the small prime in (35,70]. |

The arithmetic count is `(pairs n Y).length`, where the filtered list contains the distinct long indices from 0 through the target. A good target satisfies `Y ≤ D * (count * (w (x+h))^2)` in the ordered field. The density cost `D` is fixed independently of the requested log saving. For the application take the prime log weight (natural log on positive integers, zero at zero). The integer exceptional-set loss `(x.log2+1)^a` covers every fixed real log power by increasing the natural precision.

## Scope of the infinite theorem

`AnalyticInput` requires covers with explicit minorants, global and local Fourier norm caps, the smoothing-kernel inequality, and a lower bound on the model coefficient away from a small exceptional list. Each piece has its own long support. Positive integration and the orthonormal synthesis space appear as structures with explicit laws. The kernel checks the deductions using these structures. The manuscript supplies the circle interpretation, external prime estimates, singular-series completion and the high-moment estimate. These analytic inputs have not been constructed in Lean from Init/Std. No declaration introduces them as a new logical axiom.

Manuscript §5.1 proves local Fourier estimates for both short weights using a Selberg square and Grimmelt's signed short minorant. The sparse long correction lets the model control the major-arc contribution jointly. Section 5.2 gives a second choice of weights with a direct one-cell Buchstab integral. Only its density calculation is proved. The improved range uses Li's progression theorem. The arithmetic certificate also aggregates the losses reported in his preprint's Table 1.

## Reproduce

From this package directory, with the pinned toolchain on the path:

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh VectorSieveShort1Plus1
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 ../../tracks/wave12_1plus1_vector_sieve_short/vector_sieve_short_lab.py --check
~~~

[VerifyAxioms.lean](VerifyAxioms.lean) uses module ownership to include generated and private declarations. The audit checked **497 declarations** and found only `propext`, `Classical.choice`, and `Quot.sound` as transitive dependencies. The 770 calculation used none. The separate fresh kernel check exited with status 0.
