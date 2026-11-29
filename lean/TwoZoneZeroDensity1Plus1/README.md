# TwoZoneZeroDensity1Plus1

Standalone Lean 4.36.0 package for the exceptional set of even integers at least 4 with no representation by two genuine primes. Equal summands are allowed. The package uses Lean's standard library and has zero external dependencies.

The [AB2 manuscript](../../tracks/wave8_1plus1_twozone_zerodensity/THEOREMS.md) supplies the analytic estimates at arc width 1/5275. Its concrete effective exponent is **10550/10551**. With Siegel's theorem the same proof gives **5275/5276** with an ineffective constant. The proposed width 5/24 is a supremum of a relaxed exponent calculation. The estimates for the near-one zeros at that width are missing.

## Kernel-checked results

| Declaration | Result |
|---|---|
| `four_fifths_counterexample`, `literal_left_supremum` | The proposed left interval up to 4/5 has maximum 5/2. Its proposed upper bound 12/5 fails. |
| `piecewise_supremum`, `weighted_supremum` | The corrected envelope attains 12/5 at 3/4. Multiplying by one minus the real part gives maximum 1 at 1/2. |
| `frequency_envelope`, `padded_height`, `projected_optimum`, `balance` | The exact conductor-frequency inequality, height-floor correction, relaxed width bound and optimal Page split. |
| `fixed_modulus_height` | The two terms in Chen–Gupta–Li's fixed-modulus theorem agree at `q = T^12`. |
| `joint_box_certificate` | The two integer comparisons bracketing the least admissible integer 5275 for the specific exponential majorant and tolerance in the manuscript. This declaration uses no axioms. |
| `zero_mass_partition`, `residual_small`, `regular_relative` | A finite list, including repeated zeros, splits at 4/5 and 9/10. The three budgets and the Mellin tail give an explicit relative error. |
| `singularSeriesRatio`, `two_thirds`, `count_even_multiples`, `large_gcd_count` | The arithmetic margin and the two actual discard counts, including large proper gcds. |
| `primePowerStripping`, `powerMass_le_explicit`, `exceptional_iff` | Exact two-prime stripping, quantitative contamination bound, and equivalence of the executable test to the existential definition. |
| `page_small_gap`, `construct_discard`, `block_transfer` | Effective conductor loss, discard mask and mean-square charging. The Siegel alternative uses a separate scaled gap input. |
| `dyadic_aggregation`, `all_cutoffs`, `floor_coverage`, `all_field_cutoffs` | Actual exceptional counts from 4 onward, including partial dyadic groups, and transfer to real cutoffs using the two defining inequalities of the floor. |
| `certified_page_family`, `certified_siegel_family` | Exact schedule families giving exponents approaching 1−1/10550 and 1−1/5275 from above. |
| `certified_page_bound`, `certified_siegel_bound` | Integer-power forms of the two concrete manuscript bounds, from the specified narrow-width analytic inputs. |
| `wide_page_transfer`, `wide_siegel_transfer` | At 41/200, the implications give 1439/1600 and 51/64. The wide-width analytic premises are unproved. |
| `interior_page_transfer`, `interior_siegel_transfer` | Conditional families approaching 43/48 and 19/24 as the width tends to 5/24 from below. |
| `pintz_comparison`, `pintz_from_threshold` | Given Pintz's external 18/25 theorem above its original threshold, the kernel derives 19/24 at every integer cutoff from 4. The multiplicative constant can be the threshold plus one. |

The finite arithmetic modules adapt [the AA2 package](../MontgomeryVaughan1Plus1/README.md) under a local namespace. No sibling package or build artifact is imported. The [transfer](TwoZoneZeroDensity1Plus1/Transfer.lean) and [aggregation](TwoZoneZeroDensity1Plus1/Aggregation.lean) are parameterized by a linearly ordered field. The explicit formula, zero-density and repulsion bounds, prime exponential sums and their real/complex analytic instantiation live in the manuscript. Lean checks the consequences of these inputs. It introduces no postulated constants of its own.

## Verification

Run these commands from the package directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh TwoZoneZeroDensity1Plus1
systemd-run --user --scope -p MemoryMax=12G python3 ../../tracks/wave8_1plus1_twozone_zerodensity/twozone_exponent_lab.py --verify
```

[VerifyAxioms.lean](VerifyAxioms.lean) enumerates every imported package declaration and checks its transitive dependencies. The allowed core axioms are `propext`, `Classical.choice` and `Quot.sound`. The [Python certificate](../../tracks/wave8_1plus1_twozone_zerodensity/results.json) records which exponents come from the narrow proof, the wide implications and the external literature.
