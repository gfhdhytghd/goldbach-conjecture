# Track O · Selberg's Λ² sieve and unit-bounded Goldbach rigidity

This package proves the finite rational Selberg minimization theorem, the two-flag conditioning inequality, and Track G's quantitative preservation criterion. It uses Lean 4.36.0, Lake 5.0.0, and the bundled `Std`/`Init` libraries. The Lake manifest lists zero external packages.

## Squarefree divisors and optimal coefficients

A `Site` contains a prime and a rational density strictly between zero and one. A `Mask` selects coordinates from an ordered list of sites. For distinct prime labels, `divisor_bijection` proves that each natural divisor of the prime product occurs exactly once. The empty mask represents 1. The values of `meet` and `join` are the natural gcd and lcm. `incidence_flags` identifies mask inclusion in an integer's divisibility flags with ordinary divisibility. [Squarefree model](UnitBoundedRigidity/Squarefree.lean)

| Theorem | Kernel-checked conclusion |
| --- | --- |
| `mobius_inversion_g_h` | The submask sum of $1/h(j)$ is $1/g(k)$. |
| `selberg_quadratic_diagonalization` | For arbitrary rational coefficients the lcm quadratic form is $\sum_j y_j^2/h(j)$, and $\lambda_1=\sum_j\mu(j)y_j$. |
| `selberg_constrained_minimum` | For normalized coefficients supported at $d\le D$, with $D\ge1$, the excess over $1/G$ equals a nonnegative sum of squares. The constructed coefficients attain $1/G$. |
| `optimal_normalized`, `optimal_supported`, `optimal_coordinates` | The candidate is feasible and has coordinates $\mu(j)h(j)/G$ at $j\le D$, zero elsewhere. |
| `selberg_weight_formula_arithmetic`, `selberg_weights_le_one` | The coefficient has the stated Möbius sign, divisor factor, and complementary sum over $v\le\lfloor D/d\rfloor$ with $\gcd(v,d)=1$. Its absolute value is at most one for every mask. |
| `selberg_pointwise_sieve_bound`, `optimal_independent_mean` | The integer sieve is nonnegative everywhere and equals one at coprime inputs. Its flag version has optimal independent mean $1/G$. |

`squareRemainder` weights each square by $h(j)1_{j\le D}$. This cutoff is necessary because $G$ uses the same truncated set. For the coefficient bound the unsigned numerator is
$$
  \sum_k h(k)\,1_{\operatorname{lcm}(d,k)\le D}.
$$
Splitting the bits of $k$ inside and outside $d$ counts each pair $(b,v)$ exactly once. Every counted $k$ satisfies $k\le D$, so its mass is included in $G$. [Selberg proofs](UnitBoundedRigidity/SelbergLambda2.lean)

## Correlated two-sieve law

`TwoFlag.local_conditioning` proves both single-flag formulas and the zero-flag formula for rational $t\ge3$, with $g=1/(t-1)$. `TwoFlag.finite_prime_conditioning` proves the law of every pair of flag vectors on a finite list of odd primes. A simultaneous hit has mass zero. Every compatible vector has independent mass multiplied by $C=\prod_t(1-g_t^2)^{-1}$. `TwoFlag.residueMass_total` proves that the masses sum to one.

`TwoFlag.finite_conditioned_expectation` bounds the expectation of every nonnegative observable. For two nonnegative sieve weights, `TwoFlag.correlated_two_sieve_bound` gives $C\,\mathbb E_{\rm ind}A\,\mathbb E_{\rm ind}B$. `TwoFlag.correlated_optimal_sieves` evaluates both independent means. [Conditioning proofs](UnitBoundedRigidity/CorrelatedTwoSieve.lean)

## Goldbach bounds

All interval sums use $1\le n<N$. Reflection $n\mapsto N-n$ preserves this interval, including the midpoint. `representations` counts ordered pairs. The reference weight $\theta$ and the test weights take rational values.

* `endpoint_l1_rigidity` proves (3)–(4) for any $0\le F\le\theta\le L$ on the interval and $L\ge0$. A total deficit at most $E$ bounds its absolute sum by $E$ and the representation loss by $2LE$.
* `principal_char_composite_divisibility` proves (7) from the two principal-character tests, prime support of $\theta$, and the cap at $\ell$. The proof counts the exceptional term at $\ell$ only when $\ell<N$.
* `unit_bounded_goldbach_loss_bound` proves (11) and its ordered-pair consequence. Its hypotheses include $F\ge0$, $F(1)=0$, prime support of $\theta$, and $F(p)\le\theta(p)\le L$ at primes. The source's logarithmic cap gives the value at one. Assume $B\ge0$, $B(q)=1$ at primes $q>w$, and absolute weighted test error at most $D_2E$. Set

  $$
  U=wL+D_2E+\sum_{\substack{1<m<N\\m\ {\rm composite}}}F(m)B(N-m).
  $$

  The paired prime deficit is at most $U$. The theorem gives $0\le R_\theta-R_{F_{\mathbb P}}\le2LU$ and $R_{F_{\mathbb P}}\le R_F$. Thus $R_\theta>2LU$ implies $R_{F_{\mathbb P}}>0$ and $R_F>0$.
* `goldbach_with_principal_test` combines (7) and (11). If $B(N-m)\le M$ on composite multiples of $\ell$, their contribution is at most $M(2E+L)$. The remaining composite sum stays explicit. `optimal_sieve_goldbach_preservation` applies the criterion to the actual optimal Selberg sieve.

The formal G1c statement is the requested finite implication. Deriving the source's asymptotic $O(N^2/(\varphi(N)\log\log N))$ additionally requires analytic estimates for the weighted test and composite sum. [Rigidity proofs](UnitBoundedRigidity/UnitBoundedGoldbach.lean) · [Reflection and interval sums](UnitBoundedRigidity/Interval.lean)

## Verification

Run from this directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean UnitBoundedRigidity/VerifyAxioms.lean
for source in UnitBoundedRigidity/*.lean; do
  name=${source##*/}
  lake env leanchecker "UnitBoundedRigidity.${name%.lean}" || exit 1
done
LEAN_NUM_THREADS=1 lake env leanchecker --fresh --verbose UnitBoundedRigidity
```

The default build imports the audit of all 84 explicitly declared public theorems. Their combined transitive axiom dependencies are exactly `propext`, `Classical.choice`, and `Quot.sound`. All seven package submodules passed separate `leanchecker` replays. The root module and its imports also passed replay from an empty kernel environment with `--fresh`. On this toolchain the unqualified prefix command `lake env leanchecker UnitBoundedRigidity` exited with signal 11. The commands above reproduce the successful checks. [Theorem-by-theorem audit](UnitBoundedRigidity/VerifyAxioms.lean)
