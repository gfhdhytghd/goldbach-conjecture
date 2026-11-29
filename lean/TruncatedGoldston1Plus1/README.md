# TruncatedGoldston1Plus1

Lean 4.36.0 package for the finite reduction of binary Goldbach to a truncated convolution estimate, and for the lower bound obtained from an upper majorant. Both arithmetic certificates conclude that the input is a sum of **two primes** in the ordinary divisor sense. Equal primes are allowed.

## Build and audit

Run in this package directory. Lake reads the pinned toolchain and uses only Lean's bundled libraries. The manifest has no external packages.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
LEAN_NUM_THREADS=1 lake env leanchecker --fresh TruncatedGoldston1Plus1
~~~

The entry point imports [VerifyAxioms.lean](TruncatedGoldston1Plus1/VerifyAxioms.lean), which prints dependencies for 16 declarations. The build reports zero warnings. The fresh checker exits successfully. The printed dependencies are subsets of the standard Lean principles \(\mathrm{propext}\), \(\mathrm{Classical.choice}\) and \(\mathrm{Quot.sound}\). The project sources contain zero proof placeholders, custom axiom declarations or native decision proofs.

To use the API:

~~~lean
import TruncatedGoldston1Plus1
open TruncatedGoldston1Plus1

#check truncated_decomposition_identity
#check exact_residual_iff
#check truncated_goldston_cap_implies_strong_goldbach_1plus1
#check sub_two_majorant_implies_strong_goldbach_1plus1
~~~

## Definitions and coefficient rings

All identifiers below are in the namespace used in the example. The operation \(\operatorname{conv}_N(f,g)\) sums \(f(n)g(N-n)\) for \(1\le n<N\). It counts both orders of a distinct pair and counts the diagonal once. The finite algebra is valid for any instance of Lean's bundled commutative ring class. Order arguments use a linearly ordered commutative ring. The quadratic sign theorem specializes to the rationals.

The parameter \(L:\mathbb N\to K\) supplies the prime weights; the analytic application takes \(L(n)=\log n\) at positive integers. The package does not need a real logarithm implementation. The function called \(\operatorname{mangoldt}\) takes value \(L(p)\) at exactly the positive powers of a prime \(p\), and zero elsewhere. The unique prime base is proved from divisibility. The function called \(\operatorname{primeWeight}\) takes value \(L(p)\) only at primes. The truncation takes the three independent inputs \(M=\lfloor R\rfloor\), \(\log R\) and \(L\), yielding \(\sum_{d\mid n,\,d\le M}\mu(d)(\log R-L(d))\). The divisor recurrence for the integer Möbius function is checked inside the package.

## Finite theorems

| Declaration | Statement and scope |
|---|---|
| truncated_decomposition_identity | For all \(N,f,g\), \(\operatorname{conv}_N(f,f)=2\operatorname{conv}_N(f,g)-\operatorname{conv}_N(g,g)+\operatorname{conv}_N(f-g,f-g)\). |
| majorant_lower_bound_1plus1 | An interior majorant \(w\ge f\) on \([R_0,N-R_0]\) gives \(\operatorname{conv}_N(f,f)\ge2\operatorname{conv}_N(f,w)-\operatorname{conv}_N(w,w)-E_{\rm end}\). The theorem even permits signed \(f\). |
| endpointError_nonneg, endpointError_zero_of_global | The endpoint charge sums the negative parts of the defect products outside the interior. It is nonnegative, and vanishes for a global majorant. |
| majorant_coefficient_identity, kappa_two_minus_kappa_pos, kappa_four_coefficient | The correlation coefficient is \(k(2-k)\). For rational \(k\) it is positive exactly on \((0,2)\), zero at \(2\), negative above \(2\), and equals \(-8\) at \(4\). |
| moebius_divisor_sum, mangoldt_at_power, properPower_not_prime | The Möbius divisor sum is the unit sequence. A prime power carries its base weight. A power of prime base and exponent at least two is composite. |
| exact_power_stripping, powerMass_cap | Removing the contribution \(P_N\) of pairs with at least one proper power gives the prime-only convolution exactly. If \(0\le L(p)\le H\) for primes \(p\le N\) and \(H\ge0\), then \(P_N\le2\lfloor\sqrt N\rfloor\lfloor\log_2N\rfloor H^2\). |
| exact_residual_iff | With weights strictly positive on primes and an arbitrary approximant \(g\), there is a prime pair exactly when \(E>P_N-A\), where \(A=2\operatorname{conv}_N(\Lambda,g)-\operatorname{conv}_N(g,g)\) and \(E=\operatorname{conv}_N(\Lambda-g,\Lambda-g)\). Equality at the threshold means zero prime-pair mass. |
| goldston_residual_implies_strong_goldbach_1plus1 | If \(A\ge S-e,\ E\ge-(1-\eta)S\), and \(P_N+e<\eta S\), there exist \(p,q\) prime with \(N=p+q\). Here \(S\) includes the factor \(N\). |
| truncated_goldston_cap_implies_strong_goldbach_1plus1 | Specializes the preceding certificate to the Möbius truncation and uses the proved numerical power cap in the error budget. |
| sub_two_majorant_implies_strong_goldbach_1plus1 | For \(0<k<2,\ S>0\), assume the mixed term is at least \(kS-u\) and the square is at most \(k^2S+v\). If \(2u+v+E_{\rm end}\) consumes at most a fraction \(\ell<1\) of \(k(2-k)S\), the resulting pair consists of two primes. |

The algebra and endpoint bounds are in [Basic.lean](TruncatedGoldston1Plus1/Basic.lean). The arithmetic definitions, exact equivalence and representation certificates are in [TruePrimes.lean](TruncatedGoldston1Plus1/TruePrimes.lean). The elementary count of proper prime powers and the specialization to the actual divisor truncation are in [PowerBound.lean](TruncatedGoldston1Plus1/PowerBound.lean).

## Analytic results and remaining hypothesis

The pointwise estimates and the GRH mean-square proof are mathematical derivations accompanying the package. The Lean theorems prove the finite implications unconditionally, taking the displayed inequalities as local hypotheses. They do not provide these analytic inequalities for all even integers.

For the unnormalized truncation the CRT square has leading term \(N\mathfrak S(N)\). The mixed convolution has the same leading term at the Bombieri–Vinogradov cutoff with \(B\) chosen for the desired logarithmic saving. Under Dirichlet GRH the two one-dimensional truncation errors cancel in \(A\), giving a pointwise \(O_\epsilon(N^{1-\delta+\epsilon})\) remainder at \(R=N^{1/2-\delta}\), \(0<\delta<1/4\). The RMS of \(E\) over a dyadic interval is \(O_\epsilon(X^{3/4+\epsilon})\) at both studied cutoffs. This is an average over targets. The fixed positive residual margin at **every** sufficiently large even target, or the required pointwise correlations for a sub-two majorant, remains the unproved input to a proof of strong binary Goldbach. [Pointwise and sieve derivations](../../tracks/wave6_1plus1_goldston_majorant/THEOREMS.md) · [GRH RMS proof](../../tracks/wave6_1plus1_goldston_majorant/RMS.md) · [Numerical lab](../../tracks/wave6_1plus1_goldston_majorant/goldston_majorant_lab.py) · [Dyadic results](../../tracks/wave6_1plus1_goldston_majorant/results.json)
