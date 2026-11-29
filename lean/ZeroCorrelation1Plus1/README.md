# ZeroCorrelation1Plus1

This standalone Lean 4.36.0 package proves a conditional exceptional-set estimate and a one-sided criterion for a sum of two ordinary primes. It uses Lean Std and Init. The mathematical derivation, the original Languasco–Perelli hypothesis, and the low-zero experiment are in [Track Y4](../../tracks/wave5_1plus1_zero_correlations/THEOREMS.md).

## Theorems

Let E(Y) count the even integers in [4, Y] with no representation as two primes. With the unit calibration C = 1 for the coherent variance in equation (3) of Track Y4 on the whole Farey dissection and the published finite base, the kernel proves the following consequences of the explicit analytic inputs.

| Declaration | Statement in the real interpretation |
|---|---|
| `variance_le_four` | Dividing the coherent variance by the actual totient leaves a bound of 4 in normalized units. |
| `major_arc_L2` | Major squared quadratic error divided by X² is at most 29184 (log X)⁹ for X ≥ 2⁶⁰. |
| `major_from_core_DPC`, `polylog_if_minor_absorbed` | With DPC only on core denominators and an independent minor budget of K(log X)⁹, the block count is at most (64/9)(29184 + K)(log X)⁹. |
| `full_arc_L2` | The same energy over the whole circle is at most 111616 (log X)⁹. |
| `polylog_dyadic` | E(2X) − E(X) ≤ (7143424/9)(log X)⁹ for every real X ≥ 2. The statement counts the disjoint integer block directly. |
| `polylog_all_cutoffs` | E(Y) ≤ (14286848/9)(log Y)¹⁰ for every real Y ≥ 4. |
| `pointwise_zero_phase_bound_implies_1plus1` | A loss strictly below the main-term floor minus the proper-prime-power allowance produces two primes. |
| `pointwise_with_explicit_power_cap` | The same conclusion with the allowance proved from a bound on individual pair weights. |
| `all_even_of_phase_bounds`, `exceptionalCount_zero_of_all_even` | The pointwise criterion above a threshold, together with a finite prefix, gives zero exceptions at every cutoff. |

## What the kernel checks

- [ArcBudget.lean](ZeroCorrelation1Plus1/ArcBudget.lean) enumerates reduced numerators by the gcd condition and identifies each denominator's totient with its number of units. The coherent zero variance obeys a bound proportional to that totient. The proof cancels it using the explicit-formula comparison. It multiplies the local Sobolev and mass bounds, sums the resulting fourth and mixed moments, and combines the disjoint core and outer pieces. The rational identities for both energies and the final constant use `decide +kernel`.
- [PrimePowerBudget.lean](ZeroCorrelation1Plus1/PrimePowerBudget.lean) bounds the number of bad positions by twice the sum of the integer square root and the product of the binary logarithm with a cube-root bound. It enumerates squares and higher powers and includes their reflections. With c = ⌊∛n⌋ and a pair-weight cap (log n)², this gives equation (17) of the derivation.
- [Basic.lean](ZeroCorrelation1Plus1/Basic.lean) defines prime by trial divisibility, proper prime powers by an exponent of at least two, the actual convolution, and the cumulative exceptional count. Its support argument extracts the two prime witnesses. Equality of the phase loss to the exact margin gives no strict positivity.
- [ExceptionalSet.lean](ZeroCorrelation1Plus1/ExceptionalSet.lean) obtains the model floor 13/32 from the singular series and two truncation allowances. It combines the proper-power estimate with the pair-weight cap to obtain a gap of 3/8. It charges each exception to a sum of squared coefficient errors and descends by halving the real cutoff.

## Analytic inputs

`ExplicitGRHPlusDPCInputs` is a theorem parameter. Its large-block data supply the explicit-formula comparison for the coherent character sum, the local integral and Sobolev inequalities, the elementary Farey weight sums, the pole coefficient with its two tail bounds, a scalar bound on the pair-weight allowance, and Fourier Bessel. Numerator indices run over the specified reduced fractions. The analytic interpretation uses order ⌊√X⌋ and the symmetric inner arcs with denominators through ⌊√X / log X⌋. The additional uniform variance bound is supplied for both weights on all the cells. The finite base is E(2⁶¹) = 0, covered by the computation through 4 × 10¹⁸. [Track Y4, §§2–4](../../tracks/wave5_1plus1_zero_correlations/THEOREMS.md) · [Published finite verification](https://sweet.ua.pt/tos/bib/4.12.html)

The package uses a linearly ordered field with the few elementary real-floor and logarithm laws specified by `Scale`. Complex zero sums, analytic continuation, integrals, and GRH are interpreted on paper. The finite computation enters as an input. No proof of the coherent hypothesis or its derivation from ordinary pair statistics is part of the formal result.

## Verification

Run in this directory with the pinned toolchain.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh ZeroCorrelation1Plus1
~~~

[VerifyAxioms.lean](VerifyAxioms.lean) audits the public conclusions. The only reported foundational axioms are Lean's `propext`, `Classical.choice`, and `Quot.sound`. There are no custom axioms, proof holes, native decisions, or external Lean packages.
