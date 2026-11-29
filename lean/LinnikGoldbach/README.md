# Linnik–Goldbach · finite second moments and the six-power deduction

The kernel proves the finite convolution criterion over `Rat`, checks the three numerical certificates below, and derives the following arithmetic theorem.

```lean
theorem linnik_goldbach_six_powers (inputs : AsymptoticMomentInputs) :
    ∃ N₀ : Nat, ∀ N ≥ N₀, N%2 = 0 → SixPowers N
```

`SixPowers N` supplies two odd primes and **exactly six positive integer exponents**, with repetitions allowed. The parameter has two quantified moment estimates for a concrete prime-plus-three count. Proving those estimates from analytic number theory is external to this package. In particular, the package has no import of a GRH development.

## Finite theorem

For arbitrary `r₁ r₂ : Fin M → Rat` and an involution `σ`, write $s_i=r_i-\mu_i$, $E_i=\sum s_i^2$, and $C=M\mu_1\mu_2+\mu_2\sum s_1+\mu_1\sum s_2$. The theorem `antipodal_expansion` gives the convolution as $C+\sum s_1(x)s_2(\sigma x)$. Summing the matrix with entries $1_{j=\sigma i}f(j)$ in both orders proves `total_involution`. Summing the squares $(u_i v_j-v_i u_j)^2$ proves squared Cauchy–Schwarz, including zero energies and the empty interval. Thus `convolution_positive` gives strict positivity whenever $C>0$ and $E_1E_2<C^2$. With nonnegative functions, `positive_antipodal_pair` produces a site where both factors are positive. [Finite proof](LinnikGoldbach/SecondMomentPositivity.lean)

## Rational certificates

The input envelopes are $A_3<0.013598$, $A_4<0.003992$, $C_2R_0<1.279$, and $\log 2<0.694$. The code evaluates $A+B b^{2k-2}$ with $B=((C_1-2)C_2R_0+(1-\theta)\log2)/2$. All displayed comparisons in the last column use `decide +kernel`.

| Regime | $C_1$ | $\theta$ | $b$ | Verified inequality |
| --- | ---: | ---: | ---: | --- |
| Historical unconditional, $4+4$ | 7.8342 | $4/9$ | 0.7894009 | $V_4<954/1000<1$ |
| Historical GRH, $4+3$ | 7.8342 | $1/2$ | 0.7163436 | $V_4V_3<(745/1000)^2<1$ |
| GRH and Lichtman, $3+3$ | 6.7814 | $1/2$ | 0.7163436 | $V_3<865/1000<1$ |

The first row uses the limiting value of the major-arc exponent. Strict slack permits the analytic exponent to approach it from below. The Track P computation independently encloses $C_2R_0$ between 1.27851366038 and 1.27884125139. This supports the input 1.279 and detects a discrepancy with a tighter value quoted in the literature. [Certificate definitions](LinnikGoldbach/Basic.lean) · [Kernel checks and deduction](LinnikGoldbach/PintzRuzsaCert.lean) · [Independent calculation](../../tracks/wave4_linnik_goldbach_push/THEOREMS.md)

## Arithmetic and analytic inputs

Put $N=2M$, $L=\lfloor\log_2 N\rfloor$, $\mu=2L^3$ and $m=2i+1$ for $i\in\mathrm{Fin}(M)$. The function `tripleCount` enumerates every ordered triple of exponents in $[1,L]$. It counts a term if the remainder is an odd prime. The theorem `prime_iff_divisors` identifies the executable bounded primality test with the usual divisor definition. Reflection is `Fin.rev`, so the two sites add to $N$.

For an entirely rational count $r$, the weight at a prime is $w(p)=\sum_{j=2}^p1/j$. Integral comparison gives $0\le w(p)\le\log p$ and $0\le\log p-w(p)\le1$. The first-moment change from logarithmic weights is at most $\pi(N)L^3=o(NL^3)$. The raw second moment can only decrease. Expanding $\sum(r-\mu)^2=\sum r^2-2\mu\sum r+M\mu^2$ then transfers the centered upper bound with $o(M\mu^2)$ loss. This transfer and the analytic estimates are mathematical justification for the inputs, outside the Lean proof. [Johnston–Trudgian, `3.1, Lemmas 1–2](https://arxiv.org/html/2605.17825v2#S3.SS1)

For every positive rational $\varepsilon$, the two fields of `AsymptoticMomentInputs` assert, for all sufficiently large $M$,

\[
 \sum (r-\mu)\ge-\varepsilon M\mu,\qquad
 E=\sum(r-\mu)^2\le(V_3+\varepsilon)M\mu^2 .
\]

The Lean proof chooses $\varepsilon=1/32$, joins the two thresholds, and obtains $E<C$ from $V_3+1/32<1-2/32$. It extracts both prime-plus-three witnesses from the positive terms in their defining sums.

## Build and independent replay

Run in this directory with Lean 4.36.0 and Lake 5.0.0. The manifest lists zero package dependencies.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean LinnikGoldbach/VerifyAxioms.lean
for module in LinnikGoldbach.Basic LinnikGoldbach.SecondMomentPositivity \
              LinnikGoldbach.PintzRuzsaCert LinnikGoldbach.VerifyAxioms LinnikGoldbach
do
  lake env leanchecker "$module" || exit 1
done
```

The build imports the audit. All 15 public theorems were checked with `#print axioms`. The union of reported dependencies is `propext`, `Classical.choice` and `Quot.sound`. All five modules passed individual `leanchecker` replay. The sources contain no `sorry`, custom axiom, or `native_decide`. [Axiom audit](LinnikGoldbach/VerifyAxioms.lean)
