# ShortGap1Plus1RH

We seek the least single coefficient \(C\) such that every real \(x\ge2\) has an **even sum of two primes** in \((x,x+C\log^2 x]\). The manuscript derives \(C_* = 2/\log^2 2\) under RH and the published verification of even Goldbach through \(4\cdot10^{18}\). This package checks the deduction from explicit inequalities for the first and second moments of a prime score. **Deriving those inequalities from RH remains open in Lean.** [Manuscript, proof and primary sources](../../tracks/wave5_1plus1_short_gap_rh/THEOREMS.md)

## The interval and the optimal coefficient

The paper obtains \(C=4\) for every real \(x\ge2^{60}\). Below that threshold the next even integer lies in \((x,x+2]\) and is within the verified range. The lower endpoint \(x=2\) forces the global answer: the first sum is \(4=2+2\), so \(C\log^2 2\ge2\). The closed right endpoint admits equality. The resulting rigorous decimal enclosure is \([4.162737962011,4.162737962012]\).

In the large range, a positive score at \(y\) detects an odd prime in \((y,(1+\delta)y)\). Reflection gives the second interval at \(x-y\). With \(\delta=H/x\), the two upper endpoints sum to \(x+H\). If the desired Goldbach number is absent, the paired scores have product zero. The first moment then forces the weighted variance above \(0.3297120625\). The explicit formula, including higher-prime-power removal and cross terms between different zeros, gives the strict upper bound \(V<0.328329\). The detailed inequalities and the directions of rounding are in §§4–7 of the manuscript.

## What the Lean theorem assumes

The main proved declaration has the following type in the `ShortGap1Plus1RH` namespace.

```lean
every_short_interval_contains_1plus1_goldbach_of_moments
  (verified : VerifiedThrough limit)
  (analytic : ∀ n, analyticStart ≤ n → FinitePrimeMoments n)
  (x : RealPoint) (hx : 2 ≤ x.floor) :
  ∃ g, Goldbach g ∧ x.upper g ∧ WithinSharpWidth x g
```

* `VerifiedThrough limit` states that every even integer from 4 through \(4\cdot10^{18}\) is a sum of two primes. The project takes this published computation as a hypothesis. [Oliveira e Silva, Herzog and Pardi](https://sweet.ua.pt/tos/bib/4.12.html)
* `FinitePrimeMoments n` states that a common rational mesh refinement and logarithm approximation order give first moment at least \(Q-10^{-5}\) and variance at most \(329/1000\), with \(Q=211017/640000\). The score sums over integers passing the divisor definition of an odd prime. The mesh covers 56 left-hand cells and their reflections. Its mass is exactly \(Q\) at every refinement. [Moment definitions and theorem](ShortGap1Plus1RH/Moments.lean)
* `RealPoint` encodes a nonnegative real by its rounded rational upper cut and integer floor. Thus `x.upper g` means \(x<g\). The closed upper endpoint `WithinSharpWidth x g` encodes \(g\le x+2(\log_2x)^2\). Rational upper bounds \(u/v\ge x\) and \(p/b\ge\log_2(u/v)\) express it through integer-power comparisons. Density gives the usual real inequality. [Endpoint definitions](ShortGap1Plus1RH/Basic.lean)

For an integer \(n\ge2^{60}\), Lean uses the stronger width \(2\lfloor\log_2 n\rfloor^2\). A witness greater than \(n=\lfloor x\rfloor\) is also greater than \(x\), since the witness is an integer. The theorem `sharp_scaled_iff_of_moments` characterizes every nonnegative rational multiplier of \((\log_2x)^2\). The least such multiplier is 2. Its necessity proof at \(x=2\) uses neither analytic estimates nor finite verification.

The precise outstanding implication is

```lean
VonKochRH → ∀ n, analyticStart ≤ n → FinitePrimeMoments n
```

`VonKochRH` uses the classical arithmetic criterion \(\psi(x)-x=O(\sqrt{x}\log^2 x)\). The definition uses convergent rational approximations to \(\psi(n)\). The manuscript explains the equivalence to the usual RH in §9. The Lean declaration `RHShortIntervalGoal` is the proposition requested for the end-to-end theorem. Its proof still requires the explicit zeta estimates for real zero ordinates, the integrated explicit formula, Schoenfeld’s estimate and the continuous-to-discrete passage. [Target statement](ShortGap1Plus1RH/Target.lean) · [Analytic derivation](../../tracks/wave5_1plus1_short_gap_rh/THEOREMS.md)

## Kernel-checked components

| File | Main content |
| --- | --- |
| [Basic.lean](ShortGap1Plus1RH/Basic.lean) | Decidable primality and its divisor specification, mirror-window endpoints, the finite bridge, upper cuts, and the elementary obstruction at 2. |
| [Weights.lean](ShortGap1Plus1RH/Weights.lean) | The strict half-mass pigeonhole principle for an invariant measure, its finite weighted Goldbach instance, the paired variance inequality, the finite Schur bound, and weighted second-moment bounds. |
| [Certificates.lean](ShortGap1Plus1RH/Certificates.lean) | Exact quadrature weights, rational series budgets, uniform dyadic range estimates, zero-density budget arithmetic, and a spacing bound for distinct bases with the same exponent. |
| [Spectral.lean](ShortGap1Plus1RH/Spectral.lean) | A uniform rational Euler-quadrature error bound for the Poisson transform, Fejér frequency-box overlap and support, and the finite zero-sum energy bound conditional on explicit row and counting estimates. |
| [Moments.lean](ShortGap1Plus1RH/Moments.lean) | The compact trapezoid and its support, the actual weighted prime score, the reflected grid and its exact mass, the all-real theorem from finite moments, and optimality in base-2 units. |
| [Assembly.lean](ShortGap1Plus1RH/Assembly.lean) | Reconstruction of the first moment from symmetric layers, and the variance bound from spectral, remainder, and higher-power components on the prime grid. |
| [VerifyAxioms.lean](VerifyAxioms.lean) | Concrete endpoint, primality, score and kernel checks. It prints the goal and the proved theorem’s hypotheses, then audits transitive axiom dependencies of package theorems. |

The frequency cutoff \(2^{22}\) belongs to the averaging weight in the logarithmic variable. The trapezoid of relative shoulder \(1/128\) belongs to the prime score. The finite Gram bound retains pairs of distinct frequencies. Explicit two-frequency examples in the package exhibit their contribution.

## Reproduce the checks

Run from this package directory. The toolchain file pins Lean 4.36.0. The Lake manifest has no external package dependencies.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh ShortGap1Plus1RH
python3 ../../tracks/wave5_1plus1_short_gap_rh/optimize_short_gap.py --check
```

On the final source tree the clean build completed without warnings. The audit covered 267 theorem declarations, including generated lemmas. The fresh checker exited with status 0.

The axiom audit rejects package axioms and any theorem dependency outside `propext`, `Classical.choice` and `Quot.sound`. Closed rational certificates use `decide +kernel`. The fresh checker validates the compiled library through the root module. The Python command uses the standard library to repeat the rational optimization and compare the complete output with the saved certificate. [Optimizer](../../tracks/wave5_1plus1_short_gap_rh/optimize_short_gap.py) · [Exact results](../../tracks/wave5_1plus1_short_gap_rh/results.json)
