# GuthMaynardShort1Plus1

Lean 4.36.0 checks the rational density envelope and the deductions from circle-method estimates to sums of **two primes**. The analytic estimates at the two proposed thresholds are explicit hypotheses. The [research manuscript](../../tracks/wave8_1plus1_guth_maynard_short/THEOREMS.md) derives the small-modulus density estimate, identifies the missing minor-arc estimates, and gives the unconditional results supported by the cited papers.

## Results

| Declaration | Statement checked by the kernel |
|---|---|
| `gm_maximum`, `ih_maximum` | On the full rational interval from \(1/2\) to \(1\), the two envelopes attain their unique maxima \(30/13\) at \(7/10\) and \(12/5\) at \(3/4\). |
| `threshold_arithmetic`, `localized_scale_feasible` | The prime-interval thresholds are \(17/30\) and \(7/12\). For \(0<\nu,\theta<1\) and \(a<1\), there is a scale \(\max(a,\theta)<y<1\) with \(\nu y<\theta\) precisely when \(a\nu<\theta\). The restricted counts give the products \(7/36,17/90,68/495\). |
| `finite_bessel`, `local_mass_bound`, `mean_square` | Finite Bessel bounds a sum of squared projections. Monotonicity of integration and a uniform local mass bound control the localized Poisson estimate. Major and minor errors give a squared bound on the actual Mangoldt convolution. |
| `prime_pair_weight_formula`, `prime_power_stripping` | Selected prime pairs have weight \(\log p\log q\). Removing proper powers costs at most \(2(\lfloor\sqrt n\rfloor+1)(\lfloor\log_2 n\rfloor+1)(\log n)^2\) per integer \(n\). |
| `strip_and_count`, `centered_short_goldbach` | Outside an explicitly filtered exceptional set, positivity produces two natural numbers satisfying the divisor definition of primality. For \(17/30<\theta<1\), the centered conclusion follows from the supplied arc estimates. Each witness lies within \(h\) of the **target's own** midpoint. |
| `unrestricted_short_goldbach`, `unrestricted_candidate` | A full-convolution local mass estimate at a supplied threshold yields the full two-prime asymptotic there. The specialization to \(17/90<\theta<1\) takes that estimate as an argument. |

The analytic meaning of \(17/90\) depends on the count. With one prime in \((Y,2Y]\), the manuscript obtains a main term \(Y\mathfrak S(n)\) and this exponent unconditionally. For the full convolution, the main term is \(n\mathfrak S(n)\). Its localized estimate at \(17/90\) remains an input. For centered representations, the manuscript obtains the required narrow minor-arc bound in the range \(\theta>3/5\) from an unconditional 2026 preprint.

## Interpreting the inputs

- [Density.lean](GuthMaynardShort1Plus1/Density.lean) uses exact rationals. The real version of the maximum follows from the same monotonicities in §1 of the manuscript.
- [Fourier.lean](GuthMaynardShort1Plus1/Fourier.lean) proves Bessel by subtracting one orthogonal projection at a time. Use the real inner product \(\Re\int v\overline w\) on complex-valued Fourier functions. Symmetric arcs give real coefficients. The unrestricted estimate uses the localized Poisson inequality from §4 of the manuscript.
- [Primes.lean](GuthMaynardShort1Plus1/Primes.lean) defines the Mangoldt and prime-only convolutions as finite sums indexed by the first summand. It enumerates a cover of every proper power and its reflection. The proof permits repeated prime factors in \(p+p\). For the centered sum it uses the common interval \([x/2-h,x/2+h]\).
- [Windows.lean](GuthMaynardShort1Plus1/Windows.lean) takes the real logarithm, the floor law for \(h=\lfloor x^\theta\rfloor\) and the singular series through an ordered-field interface. The centered model uses the exact integer overlap. The unrestricted model uses \(n\). Both models use the even singular series with lower bound \(1\).
- [Asymptotic.lean](GuthMaynardShort1Plus1/Asymptotic.lean) gives the quantifiers and hypotheses. `ScaleGrowth` contains only elementary numerical growth facts. For standard real functions these follow from \(\log n\le \lfloor\log_2 n\rfloor+1\) for \(n\ge1\), and \(\sqrt{x}(\log x)^k=o(x^t)\) for each \(t>1/2\). Set \(\log 0=0\). The conversion of these numerical facts into a bound for stripping is proved in `powerBudget_scaled` and `ScaleGrowth.eventually_large`.

Let \(L=(\log x)^a\), with \(a\) a positive integer. Let \(U=h\) for the centered problem and \(U=x\) for the unrestricted problem. `InghamGuthMaynardMajorArc` controls the sum of squared major-coefficient errors on the target window by \(ChU^2/L^3\). `ShortMinorArcBound` requires a Fourier certificate with the same budget. In the centered case its inputs identify the actual minor coefficients as projections, then bound the fourth moment using the squared peak and the second moment. In the unrestricted case its inputs give the Poisson kernel inequality, a global mass bound, and a local spectral mass bound on intervals of length \(1/h\). Each certificate concerns the residual of the same Mangoldt convolution after subtracting its major coefficient.

`ShortIntervalConclusion` quantifies over every sufficiently large integer start \(x\) and the distinct even integers \(4\le n\) in \((x,x+h]\). It returns an exceptional set \(E\) with \(\#E\le C'h/L\). For every \(n\) outside \(E\) it gives prime witnesses and an error at most \(2U/L\) for the weighted prime-only convolution. Taking the ceiling of a requested real logarithmic exponent gives the usual conclusion for every \(A>0\).

## Verification

The clean build completed without compiler warnings. The axiom audit checked 350 declarations. The fresh kernel checker exited successfully. Run the checks from this directory. Lake needs only the pinned Lean toolchain.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh GuthMaynardShort1Plus1
~~~

[VerifyAxioms.lean](VerifyAxioms.lean) traverses every declaration attributed to a package module, including private and generated declarations, and checks its transitive axioms. Its allowlist consists of the standard foundations `propext`, `Classical.choice` and `Quot.sound`. The [Python lab](../../tracks/wave8_1plus1_guth_maynard_short/guth_maynard_short_lab.py) independently verifies the rational arithmetic and finite census against the [saved certificate](../../tracks/wave8_1plus1_guth_maynard_short/results.json).
