# SpectralDispersion1Plus1

Pure Lean 4.36.0, Lake 5.0.0. This package proves finite identities and two conditional reductions to **two true primes**. The master theorem takes an effective Type II estimate, the other analytic estimates, and the published finite interval as hypotheses. Its conclusion is the strong binary Goldbach statement.

## Reading the proof

| Result | Main declarations | Content |
|---|---|---|
| Exact prime-power census | `proper_iff`, `proper_fibre_exact`, `proper_census`, `proper_integer_count` | A divisor definition of primality; positive prime powers have exponent at least 1, proper powers at least 2. Each proper power has a unique base and exponent. The integer census counts the exact finite rectangle with the cutoff \(p^{j+2}\le N\). |
| Strip all proper powers | `badMass_is_proper_mass`, `badMass_bound`, `real_sqrt_stripping`, `vonMangoldt_to_true_primes_1plus1`, `vonMangoldt_to_true_primes_real_sqrt` | Nonnegative sampled weights \(w(a)\le W\). The ordered bad mass is at most \(2W^2\lfloor\sqrt N\rfloor L(N)^2\). For even \(N\ge6\), strictly exceeding the cap gives two **odd** primes, including equal primes when appropriate. |
| Smooth divisor delta and Vaughan | `ramanujan_partition`, `smooth_delta`, `delta_representation`, `split_lambda`, `physical_vaughan`, `master_identity` | Finite sampled and normalized Heath-Brown divisor identity. Exact four-term Vaughan decomposition, both Type I terms, the short term and Type II. The physical block keeps both endpoint weights. |
| Fourier and dispersion | `paired_kloosterman_completion`, `conjugate_kl`, `poisson_paired_window`, `dispersion_cauchy_schwarz`, `packet_shifted_correlation` | Every positive modulus, arbitrary signed parameters, arbitrary finite windows, moving intercept, joint coefficient and the signed shift \(t-\ell\). The complex Cauchy inequality takes real and imaginary parts of the inner sum. |
| Prime diagonal examples | `diagonal_five`, `diagonal_seven` | Projective constant phases at \((p,N)=(5,12),(7,14)\), giving \(20,42\). Both the fibre counts and the phase certificates use `decide +kernel`. |
| Arithmetic Type II block | `contract_kloosterman`, `klCoefficient_eq`, `physical_klTypeII`, `centered_kloosterman`, `representation_with_kl` | Exact reconstruction of the physical Type II block from Kloosterman products in a faithful cyclotomic ring. Includes both zero and nonunit residues, the smoothed kernel and the negative pole. |
| Cauchy on the actual block | `block_as_rows`, `block_dispersion_weighted`, `block_dispersion`, `dispersion_implies_M22` | Rows are \((q,m)\) from the Vaughan summand. The positive measure can contain the smooth modulus and \(m\)-windows. The counting-measure version discards zero rows in the outer coefficient norm. |
| Singular series | `twin_partial_lower`, `twin_constant_lower`, `singular_series_positive` | Comparison with the telescoping product proves \(C_2\ge1/2\) for the scalar defined by the greatest-lower-bound property. Each correction at an odd prime dividing \(N\) is at least 1. |
| Master reductions | `signed_threshold`, `tail_strips`, `typeII_kloosterman_bound_implies_strong_goldbach_1plus1`, `dispersion_bound_implies_strong_goldbach_1plus1` | The first equivalence gives the exact one-sided threshold for the stripping test. The two master implications accept effective centered (M22) or a stronger second-moment certificate. |

Every declaration in the table has namespace `Dispersion`. The divisor/Vaughan proofs and the concrete cyclotomic ring use Track Q's existing source. Lake compiles these read-only sources directly into *this* package's `.lake` directory. The manifest has zero external packages. No Mathlib, precompiled sibling object, network fetch or copied proof archive is required. Keep the sibling `../GaussKloostermanDuality` at its workspace location. [Track Q](../GaussKloostermanDuality/README.md)

## What the symbols mean

- `TruePrime p` means \(p\ge2\) and every divisor strictly less than \(p\) is 1. `PrimePower` includes primes. `ProperPower` means \(p^{j+2}\).
- `PrimeLog` supplies a completely additive log on positive integers, monotone there. The theorem works over any appropriate ordered scalar ring with these operations. For the classical instance take \(L(n)=\log n\) for \(n>0\); \(L(0)\) is irrelevant. The algebra does not axiomatize counts, support of \(\Lambda\), or a bound for the bad mass. `TrackQ.vonMangoldt` is the actual finite prime-power sum with coefficient \(L(p)\).
- The weight argument is the sampled function \(a\mapsto w(a/N)\). The proof covers arbitrary nonnegative bounded samples. `Nat.sqrt` is the computed floor root. The real-root statement takes any \(\rho\ge0\) satisfying \(\rho^2=N\) and proves the displayed real-root threshold from the sharper integer bound.
- For even \(N\), `singularSeries` is \(2C_2\prod_{p\mid N,\,p>2}(1+1/(p-2))\). `TwinProduct` specifies the infinite constant by the greatest lower bound of its finite products. Existence of this real scalar and the real logarithm are standard interpretations of the scalar interfaces. The package builds the finite inequalities in Std.
- `DeltaProfile` holds the forward samples \(\omega(v/Q)\) and the reverse samples \(\omega(|k|/(vQ))\) with \(v=qj\). On a divisor \(v\mid |k|\), the reverse sample equals the forward sample at \(|k|/v\); at shift zero it vanishes. Samples at nondivisors remain in each individual modulus. The proof of `smooth_delta` uses the Ramanujan partition and complementary divisors; it assumes only nonzero normalization and a finite cutoff at least the shift. For \(N\ge4,\ |k|\le N,\ Q=\sqrt N\), all physical samples with \(v>N\) vanish by the standard support condition on \(\omega\).
- `paired_kloosterman_completion` uses the positive Fourier twist. Negating both arguments of the second sum implements conjugation. `conjugate_kl` proves this under the usual additive conjugation laws. `poisson_paired_window` gives both sides of exact finite completion without dividing by \(q\). `invRep` is executable and provably agrees with Track Q's abstract modular inverse.
- `klTypeII` uses the equivalent all-modulus re-completion \(q^{-1}\sum_s S(-b,-s;q)S(s,N-a;q)=c_q(N-a-b)\). The integer projection in the concrete ring divides its trace by \(q\varphi(q)\), provably exactly. This gives the geometric value \(\mathcal S_J+\mathcal E_J\) at the aggregate level of Track M. The individual Bessel transforms and archimedean Poisson decay are analytic arguments in the accompanying derivation.

## The conditional boundary

For a target \(N\), `TailData` specifies cutoffs, weights, pole values, disjoint block tags and allowances. Tag 0 holds the small-modulus range (and any padding at which the physical and pole weights vanish). The other tags refer to the critical blocks. In the intended application use Track M's cutoffs and its actual pole and kernel. `M22` bounds the explicit finite centered Kloosterman sum in a block by \(\epsilon Q\,\#J\) on both sides. `signed_threshold` permits cancellation across all blocks.

The master theorem has four mathematical inputs:

1. A prime-pair verification for every even \(4\le N\le4\cdot10^{18}\). The published computation is an external hypothesis, not a computation replayed in Lean. [Oliveira e Silva, Herzog and Pardi](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)
2. `Upstream` at each even \(N\) above that cutoff. It supplies the pole error; the small-block identity \(Z_2-2 Z_1+\mathrm{local}\) and its separate one-sided bounds; the critical short/Type I allowance; normalization and bounds for the weights. The treatment of the small-modulus double-zero term in Track M uses Dirichlet GRH.
3. `EffectiveMargin` on precisely that tail. The stripping cap plus the pole, mixed, double-zero, local, Type I and Type II allowances must be strictly below \(2C_2 N I_w\). This is an inequality among budgets. A qualitative \(o(N)\) gives no effective overlap with the finite verification.
4. `M22` on that same tail, or `DispersionEstimate` for the stronger Cauchy-based implication. Neither input is obtained from the prime-field Weil estimate alone.

The master identity itself is proved from the finite delta, Vaughan and Kloosterman formulae. In particular there is no premise asserting that a quantity named “main plus error” equals the Goldbach mass. The remaining analytic estimate and its effective constants are open in this work. [Derivation and explicit exponent table](../../tracks/wave5_1plus1_dispersion_deligne/THEOREMS.md)

## Build and trust check

Run in this directory from the supplied workspace.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
lake clean
lake build
lake env lean -DwarningAsError=true SpectralDispersion1Plus1/VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh SpectralDispersion1Plus1
~~~

The default root imports the audit. The audit prints the dependencies of all 64 named public Y1 theorems and three imported Track Q theorems. Their union is `propext`, `Classical.choice`, and `Quot.sound`. The source has zero proof placeholders, zero custom axiom declarations, and zero native decision proofs. [Audit](SpectralDispersion1Plus1/VerifyAxioms.lean)

