# RamanujanFourier1Plus1

This self-contained Lean 4.36.0 package proves exact discrete Fourier identities for two summands. The character, convolution and denominator identities are unconditional. The prime-existence theorem proves an implication for an individual target whose Fourier numerator exceeds its exact higher-prime-power contribution.

For $S_f(k/M)=\sum_{1\le n<N}f(n)e_M(kn)$, the single-grid formula is
$$
 M R_f(N)=\sum_{q\mid M}\sum_{a\bmod q}^{*} S_f(a/q)^2e_q(-Na).
$$
Here $R_f(N)=\sum_{u+v=N}f(u)f(v)$ on the same window. `interior` enforces the support at both endpoints for arbitrary functions `Nat → R`. The proof permits $M\ge N-1$ and a positive modulus. The root namespace is `TrackY5`.

| Theorem | Proved statement |
|---|---|
| `no_wraparound_convolution` | Bilinear ordinary and cyclic convolution coincide on this window, even at $M=N-1$. |
| `grid_convolution`, `denominator_partition`, `discrete_circle_goldbach_identity` | Fourier inversion at the target, exact-denominator grouping of *any* function on the grid, and the grouped square formula. The restricted $q$-phase at $da$ uses $d=M/q$. |
| `shifted_modulus_phase_reciprocity`, `shifted_grid` | For $M=N+r$, the signed twist equals $e_M(rk)$ and the shifted grid recovers the same count. |
| `primitive_block_eq_kernel`, `grid_block_eq_kernel` | The primitive Fourier block equals the convolution weighted by the canonical integer Ramanujan sum $c_q(u+v-N)$. |
| `shifted_modulus_averaged_identity`, `cyclotomic_shifted_average` | Exact average over every $0\le r\le H$, with the positive twist at each modulus. The second theorem supplies a concrete ring and compatible phases for the entire finite family. |
| `shifted_major_minor_identity` | Exact split for any node mask and its complement. Both terms retain the shifted target phase and the ordinary square. |
| `modulusWeight_floor`, `weighted_denominator_average`, `wide_interval_goldbach_identity` | The block multiplicity is $\lfloor(N+H)/q\rfloor-\lfloor(N-1)/q\rfloor$. For $H=N$ the mass is $3N(N+1)/2$. |
| `translated_fejer_grid_mass` | A translated Fejér kernel at every rational center has total mass $MN$ on every $M$-grid with $M\ge N$, including centers between nodes. |
| `strict_power_of_nonprime_weight`, `exact_power_stripping` | Every nonzero nonprime von Mangoldt weight comes from a prime to exponent at least two. Subtracting the union of contaminated ordered pairs leaves precisely the prime-only convolution. |
| `true_prime_1plus1_of_discrete_circle_positivity` | Strict excess of the *denominator sum* over mass times contamination gives `∃ p₁ p₂ : Nat, Prime p₁ ∧ Prime p₂ ∧ N = p₁+p₂`. |
| `true_prime_1plus1_of_cyclotomic_trace` | For integer weights, the original cyclotomic Fourier sum itself gives a certificate. Its trace at zero compares to $M\varphi(M)D(N)$. |

[Grid and convolution](RamanujanFourier1Plus1/Basic.lean) · [Shifted averages](RamanujanFourier1Plus1/Average.lean) · [Fejér mass](RamanujanFourier1Plus1/Fejer.lean) · [Prime stripping](RamanujanFourier1Plus1/TruePrimes.lean)

## Coefficients and positivity

The fundamental identities use `Lean.Grind.CommRing`. The local `Foundation` sources reproduce the transitive dependencies of Track Q's cyclotomic construction, with package and namespace renaming. Its ring is the image of integral cyclic translation operators on the integer trace $c_M(j)$. The embedding of the integers is injective, and translation by one has exact order $M$. Finite sums, orthogonality and Kluyver's formula have proofs in the package. [Concrete phase and characteristic zero](RamanujanFourier1Plus1/Foundation/CyclotomicPhase.lean) · [Divisor trace identity](RamanujanFourier1Plus1/Foundation/CyclotomicTrace.lean)

For different moduli, `cyclotomic_shifted_average` restricts the phase at $\prod_{r=0}^{H}(N+r)$. The scalar version alternatively evaluates each block by its integer kernel before summing. This second construction makes sense over any coefficient ring. `mass` is an integer. No division by the mass or order on the cyclotomic ring is needed.

`vonMangoldt w` takes the value `w p` at each positive power of a prime `p`, and zero elsewhere. `primeWeight w` keeps that weight only at the prime itself. `Prime p` means $p\ge2$ and every divisor strictly below $p$ equals one. A strict inequality on the scalar Fourier sum of `vonMangoldt w` is the hypothesis of the existence theorem. The proof works with any commutative ring having an irreflexive strict comparison. Integer weights $w(p)=1$ certify ordinary prime counts. The generic algebra permits log weights in an appropriate coefficient ring. Real logarithms, Dirichlet $L$-functions and analytic remainder estimates are developed in the accompanying mathematics document. [Theory and numerical evidence](../../tracks/wave5_1plus1_ramanujan_circle/THEOREMS.md)

## Reproduction and trust

Run from this directory. The manifest lists zero package dependencies.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake clean
lake build
lake env lean -DwarningAsError=true RamanujanFourier1Plus1/VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh RamanujanFourier1Plus1
```

The clean build completed with zero warnings. The fresh kernel replay exited with status 0. The audit prints the dependencies of 25 named declarations, including the characteristic-zero construction, the concrete shifted average and both positivity certificates. The full union is `propext`, `Classical.choice` and `Quot.sound`. Source checks found zero `sorry`, zero custom axiom declarations and zero `native_decide`. [Axiom audit](RamanujanFourier1Plus1/VerifyAxioms.lean)
