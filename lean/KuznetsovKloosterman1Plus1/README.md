# KuznetsovKloosterman1Plus1

Standalone Lean 4.36.0 proofs of the finite arithmetic in Track AA1. The last theorem deduces two divisor-definition primes summing to every even \(N\ge4\) **under explicit analytic and finite-range hypotheses**. All unconditional algebra and inequalities are universal in their stated data. [Mathematical statements, exponent audit and numerical evidence](../../tracks/wave7_1plus1_kuznetsov_kloosterman/THEOREMS.md)

## Proof map

| Result | Lean declarations |
|---|---|
| Primitive additive sum, Möbius formula, positive kernel and complementary divisors for signed \(k\) | [Kernel.lean](KuznetsovKloosterman1Plus1/Kernel.lean) · **ramanujan_mobius**, **complementary_divisors**, **complementary_split** |
| Unnormalized physical identity \(Z_QR=\mathrm{circlePlus}-\mathrm{progressionOff}\) for independent endpoint arrays | [Kernel.lean](KuznetsovKloosterman1Plus1/Kernel.lean) · **circle_minus_off** |
| Vanishing of every reverse sample on the critical range, exact independence of the normalized kernel, and the narrow-width off term | [Kernel.lean](KuznetsovKloosterman1Plus1/Kernel.lean) · **critical_reverse**, **critical_h_minus_signed**, **critical_kernel**, **no_off_small_shift** |
| Exact weighted complex Cauchy in \(m\) alone, with the expanded signed double modulus sum | [CrossDispersion.lean](KuznetsovKloosterman1Plus1/CrossDispersion.lean) · **complex_cauchy**, **cross_energy_identity**, **m_only_dispersion** |
| Literal correlation on \(\mathrm{Fin}(\mathrm{lcm}(p,r))\), the unit fibre and finite-window Fourier completion | [Completion.lean](KuznetsovKloosterman1Plus1/Completion.lean) · **completion**, **lcm_completion**, **window_completion** |
| Product of restricted local sums under **Nat.Coprime**, including composite moduli, and zero frequency on a unit slope | [Completion.lean](KuznetsovKloosterman1Plus1/Completion.lean) · **coprime_factorization**, **coprime_unit_zero** |
| Support bound, decoupled physical Vaughan rows, \(m\)-window estimate, strict prime-pair implication | [Goldbach.lean](KuznetsovKloosterman1Plus1/Goldbach.lean) · **support_shift**, **critical_as_rows**, **critical_window_bound**, **criterion_implies_centered**, **strong_binary_goldbach_of_cross** |

The declarations in the table use namespace **AA1**. **plus** sums over \(v=qj\) and has the units \(h_+/Q\). With \(W(v)=\omega(v/Q)\), **sampled** uses \(\omega((|k|/v)/Q)\) for the reverse term. The finite cutoff \(T\) is arbitrary. Choosing \(T=N\) covers all nonzero samples in the physical calculation for \(N\ge4\) and \(|k|\le N\). **complementary_split** includes the factor \(Q\); dividing **circle_minus_off** by \(Z_Q=\sum_v W(v)\ne0\) gives the manuscript normalization. The lower-support assumption on **Bump** is exactly what the critical-range argument uses. The finite sum does not require a smoothness assumption.

**lcm_completion** uses one additive phase of order \(L=[p,r]\) and derives both lower-order phases by restriction. This fixes their compatibility on shared prime powers. Its fibre uses direct unit representatives \(x,y\) and their modular inverses. Replacing them by \(u=\bar x,v=\bar y\) gives (A7). The second phase has both signs reversed for complex conjugation. A concrete characteristic-zero cyclotomic phase is available for every positive modulus. The coprime theorem takes the order \(pr\), which equals \(L\) by **Nat.lcm_eq_mul_iff**. The Fourier theorem is finite and exact for arbitrary sampled windows. The smooth Poisson formula over all integer frequencies, Dirichlet zeros, Bessel transforms, DI inequalities, and analytic exponent estimates are proved or referenced in the manuscript.

## Conditional conclusion

**strong_binary_goldbach_of_cross** concludes
\[
 \forall N,\quad 4\le N\ \longrightarrow\ \mathrm{Even}(N)
 \ \longrightarrow\ \exists p,q,\
     \mathrm{Prime}(p)\land\mathrm{Prime}(q)\land p+q=N .
\]
**Even** is divisibility by two and **even_iff_double** gives the usual doubling formulation. **TrackQ.Prime** requires \(p\ge2\) and every divisor strictly below \(p\) to equal 1. The von Mangoldt function uses exactly prime-power bases. The stripping proof explicitly counts proper powers and uses the cap \(2W^2\lfloor\sqrt N\rfloor(\log N)^2\). The ordered-field presentation uses the **PrimeLog** interface for the logarithm. [Divisor-definition primes](KuznetsovKloosterman1Plus1/Foundation/PrimePowers.lean) · [Stripping](KuznetsovKloosterman1Plus1/Foundation/Stripping.lean)

The inputs are the following.

- **finite** supplies prime pairs for \(4\le N\le4\cdot10^{18}\), \(N\) even. The package kernel checks an independent finite predicate through 64. The larger published computation is an external premise. [Published enumeration](https://sweet.ua.pt/tos/bib/4.12.html)
- **geom** supplies \(Q>0,\ Q^2=N\), the sampled bump, endpoint support of width \(\eta\), and the critical block tags. The kernel separation and row identity follow in Lean.
- **smallAndOther** supplies the pole estimate, normalized weights, the small centered block identity and its mixed/double-zero/local bounds, and the critical Type I allowance. **margin** requires the sum of the allowances and stripping cap to be strictly below the singular-series lower main term at every even target above the finite limit. [Definitions of Upstream and EffectiveMargin](KuznetsovKloosterman1Plus1/Foundation/Master.lean)
- **cross** bounds products of the actual Vaughan coefficient energy and the signed cross energy of the decoupled physical rows. The nonnegative \(m\)-windows partition unity. The block radii and both pole signs give the centered estimate. Each row contains the full \(s\)-sum, represented by its faithful cyclotomic integer contraction, the second von Mangoldt endpoint, and the positive-kernel weight independent of both endpoints. [Physical contraction](KuznetsovKloosterman1Plus1/Foundation/KloostermanBlock.lean) · [Criterion](KuznetsovKloosterman1Plus1/Goldbach.lean)

The package does not certify the effective analytic inputs or replay the published enumeration. A power-saving asymptotic with unknown constants alone supplies no finite overlap.

## Build and audit

The Lake manifest contains no dependency packages. The 23 source modules under **Foundation** are the import closure used here from this workspace's **GaussKloostermanDuality** and **SpectralDispersion1Plus1**, with imports redirected inside this package. Lake needs only this directory and the pinned toolchain. **warningAsError** applies to the library build. [Lake configuration](lakefile.toml) · [Manifest](lake-manifest.json)

Run from the directory containing this README.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh KuznetsovKloosterman1Plus1
~~~

The audit checks the transitive axiom dependencies of all theorem declarations in **AA1**, **TrackQ** and **Dispersion**, including private and generated lemmas. It rejects package axiom declarations and any dependency outside **propext**, **Classical.choice** and **Quot.sound**. Fresh replay checks the imported declarations and the root in an empty kernel environment. The separate Python verifier reproduces the numerical experiments and exact residue polynomials. [Axiom audit](VerifyAxioms.lean) · [Python verifier](../../tracks/wave7_1plus1_kuznetsov_kloosterman/cross_modulus_lab.py)
