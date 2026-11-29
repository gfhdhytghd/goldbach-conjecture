# GoldenRoughChowla1Plus1

This standalone Lean 4.36.0 package proves fixed-target identities for ordered representations by two genuine primes. It uses Lean's standard distribution and has no external Lake dependencies.

## Declarations

| Module | Result |
|---|---|
| [Factorization](GoldenRoughChowla1Plus1/Factorization.lean) | Ordinary primality means at least two, with no proper divisor other than one. Roughness excludes prime factors strictly below the cutoff. |
| [Liouville](GoldenRoughChowla1Plus1/Liouville.lean) | Removing any prime factor reduces the multiplicity count by one, including repeated factors. The Liouville value is the corresponding power of minus one. |
| [Counts](GoldenRoughChowla1Plus1/Counts.lean) | A finite reflected sum counts ordered pairs on the symmetric window. A positive prime-pair count yields two prime witnesses whose sum equals the target. |
| [Identity](GoldenRoughChowla1Plus1/Identity.lean) | `factor_list`, `classes_disjoint` and `parity_split` establish the all-order partition. `all_order_identity`, `all_order_lower`, `cubic_classes` and `cubic_identity` prove the correlation formulas. `fourth_root_classes` and `fourth_root_three_primes` identify the fourth-root orders. `actual_cubic_cone` connects measured counts to the LP. |
| [Cone](GoldenRoughChowla1Plus1/Cone.lean) | `cone_lower` and `cone_attained` give the minimum and its witness over any linearly ordered commutative ring with decidable comparison, using denominator-cleared data. `integer_cone_witness` rounds rational bounds. `three_lower` and `three_attained` prove the full three-class projection over the rationals, including the optimizing table. |
| [Threshold](GoldenRoughChowla1Plus1/Threshold.lean) | `golden_model`, `golden_root` and `root_separation` prove the model identity, exact sign criterion and strict improvement in an ordered ring containing the indicated square roots. `golden_isolation` and `gamma_isolation` give rational enclosures. |

The integer window contains precisely those $m$ for which $z\le m$ and $m+z\le N$. Use the ceiling for a real cutoff. The all-order identities require only $2\le z$. Empty windows therefore also satisfy them.

## The exponential certificate

The smaller algebraic root has rational strict lower cut `belowGolden`. For rational arguments between zero and this root, the supremum of all exponential Taylor prefixes equals the exponential of the root. The proof of `gamma_isolation` bounds **every** such prefix above by a single rational, using a proved geometric tail. It also exhibits a particular prefix at a rational argument below the root for the opposite inequality. These statements in the rational order completion certify the strict bracket

$$
  405652806706/10^{12}<\gamma_\phi<405652806707/10^{12}.
$$

The [analytic manuscript](../../tracks/wave10_1plus1_golden_rough_chowla/THEOREMS.md) gives the corresponding real function and a narrower Arb enclosure.

## Two-prime extraction

- `all_order_extract` uses the strict measured bound at any cutoff.
- `measured_cubic_extract` uses the exact integer comparison between the weighted rough correlations and four times the switched count.
- `bv_extract` retains the absolute sieve error and the normalized margin at one target. `bv_eventual_extract` passes from arbitrary relative error in the sieve estimate to a threshold for each fixed positive margin.
- `measured_strong_extraction` and `bv_strong_extraction` combine an overlapping finite prefix and tail. Their conclusion quantifies over every even target at least four.

The factorization, finite summation, and Liouville foundations adapt the local AB4 package. The exponential-prefix estimates adapt the rational-series proofs from the local ChenSubTenGRH package. All required definitions are included here. The paper proof supplies the generalized Bombieri–Vinogradov estimate. The model correlation hypothesis at all large targets and an effective start for such a tail remain open.

## Verification

From this package directory:

~~~sh
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
systemd-run --user --scope -p MemoryMax=12G lake build
systemd-run --user --scope -p MemoryMax=12G lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G lake env leanchecker --fresh GoldenRoughChowla1Plus1
~~~

The [audit](VerifyAxioms.lean) selects constants by their defining package module, including private declarations and compiler-generated auxiliary names. For every selected declaration it checks all transitive axiom dependencies against `propext`, `Classical.choice`, and `Quot.sound`. A missing package or unexpected dependency fails the check. The fresh checker independently replays the compiled library.

On the delivered sources the build succeeded, the audit checked 294 declarations, and the fresh checker exited with status 0.
