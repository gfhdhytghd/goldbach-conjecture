# Track L · Rigidity and variational bounds

This stand-alone package proves the Selberg coefficient identities, the finite rational two-fiber inequality, the degree-12 Rayleigh bracket, the Type-II gap criterion, and the antipodal and cross-term identities. The degree-12 bounds apply to **all 91 monomial coefficients**. The build uses Lean 4.36.0, Lake 5.0.0, and the bundled Lean libraries. The Lake manifest has no package dependencies.

## Build and trust boundary

Run these commands in this directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean RigidityAndVariational/VerifyAxioms.lean
```

The default build imports the audit. It runs `#print axioms` for all 104 public theorems. Across those declarations the complete set of reported dependencies is `propext`, `Classical.choice`, and `Quot.sound`. The numerical checks use `decide +kernel`. A first build evaluates the full matrix certificates and can take several minutes. Lake caches the results. [Complete theorem-by-theorem audit](RigidityAndVariational/VerifyAxioms.lean)

The additional `leanchecker` replay passed for all 17 source modules when each module ran in a separate process. On this toolchain, a single prefix-wide replay exited with signal 11 while loading imports. To reproduce the successful replay, run this loop from the package directory.

```sh
for source in RigidityAndVariational/*.lean; do
  name=${source##*/}
  lake env leanchecker "RigidityAndVariational.${name%.lean}" || exit 1
done
```

## G3 · Selberg rigidity

| Theorem | Kernel-verified statement |
| --- | --- |
| `moebius_mul_one` | The integer Möbius function defined by its proper-divisor recurrence satisfies $\mu *_D 1=\delta_1$ on positive integers. The cast identity holds in every commutative ring. |
| `vonMangoldt_prime_power`, `vonMangoldt_off_powers` | $\Lambda_L(p^{k+1})=L(p)$ for every prime $p$. All other coefficients vanish. |
| `vonMangoldt_mul_one` | $1 *_D \Lambda_L=L$ on positive integers. |
| `selberg_symmetry_identity` | $\Lambda_L(n)L(n)+(\Lambda_L *_D\Lambda_L)(n)=(\mu *_D L^2)(n)$ for every $n\ge1$. |
| `selberg_uniqueness` | Over a field, $a(1)=0$ and the tests at $2\le n<X$ determine every coefficient at $1\le n<X$. |
| `doubled_semiprime_residual` | At distinct primes $p,q$, the residual at $pq$ is $2(c_pc_q-1)L(p)L(q)$ for arbitrary scalar multipliers and $a(pq)=0$. |

The arithmetic proofs establish convolution associativity and the unit formula by finite divisor sums. Prime induction proves that the sum of prime weights with multiplicity is completely additive. Taking every prime weight equal to one yields the explicit rational log `omegaLog`, with $L(n)=\Omega(n)>0$ for $n\ge2$. The theorem `omega_selberg_symmetry` requires only a positive integer as input. [Dirichlet algebra](RigidityAndVariational/Dirichlet.lean) · [Prime powers and factor weights](RigidityAndVariational/PrimePowers.lean) · [Selberg proofs](RigidityAndVariational/SelbergRigidity.lean)

**Index zero.** G3 concerns arithmetic functions on positive integers. For a function on Lean's `Nat`, the positive tests leave $a(0)$ free, even if every test is imposed. The theorem `zero_index_counterexample` proves this with $a(0)=1$. With the zero-extension convention $a(0)=0$, `selberg_uniqueness_nat` proves equality at every natural index below $X$. [Boundary statements](RigidityAndVariational/SelbergRigidity.lean)

## E · The two-fiber ceiling and the Type-II criterion

For a finite rational quadrature, $m_i$ is the point mass. Each axis labels points by the coordinate held fixed. Its operator sums the function on that fiber with the inner quadrature weights. The theorem `J_as_fiber_squares` identifies the quadratic form with the weighted sum of squared fiber integrals.

* `fiber_square_identity` proves (18) for every vector $F$ when $u_i>0$ and $(A_1+A_2)u=\lambda u$. It gives the exact weighted squared differences of $F_i/u_i$. The two nonnegativity theorems prove that each fiber direction has nonnegative remainder.
* `fiber_energy_bound` gives $J_i\le I$ for slices of length at most one. The theorem `two_dimensional_ceiling` constructs both axes from the row and column labels and rational slice lengths in $[0,1]$. It gives $M_2(F)\le2$ for every vector. Lean's total division also assigns zero to the zero-mass quotient.
* `typeII_schur_gap` proves both directions of $\exists x,y\in\mathbb Q:\ (x,y)^\mathsf{T}D(x,y)>0\iff D_{11}-D_{01}^2/D_{00}>0$ for symmetric $D$ with $D_{00}<0$. The reverse implication uses $(x,y)=(-D_{01}/D_{00},1)$.

Part A concerns finite rational fiber sums. The polynomial certificate below uses the exact simplex moments from (19). [Fiber and Schur proofs](RigidityAndVariational/FiberSquares.lean)

## E · Exact degree-12 certificate

`degree12_rational_bracket` proves

$$
\frac{785386182008103349201439}{566683977944357425643520}
\le \lambda_{12} <
\frac{1570772364016206698402879}{1133367955888714851287040}.
$$

Here `lambda12` is the open lower cut of Rayleigh quotients of the full pencil. The theorem `lambda12_is_supremum` proves its least-upper-bound property. The kernel also transports the bounds to coefficient vectors in **every linearly ordered field**, so real polynomial coefficients satisfy them as well. [Bracket and supremum](RigidityAndVariational/MaynardTaoCeiling.lean) · [Ordered-field proof](RigidityAndVariational/RitzOrderedField.lean)

1. **Original pencil.** The monomials are $x^a y^b$ with $a+b\le12$, in total-degree order. The kernel checks both factorial moment formulas at all $91^2=8{,}281$ index pairs. It proves the resulting Gram identities for arbitrary vectors. [Moments and entry checks](RigidityAndVariational/RitzCheck.lean) · [Gram identities](RigidityAndVariational/RitzGram.lean)
2. **Change of basis.** Both inverse matrix products equal the identity after rescaling. In the first 13 synthesis columns the coefficients are symmetric under exchange. In the next 12 they are antisymmetric. All 25 columns have zero mixed coefficients. The mass is diagonal and positive. The energy is tridiagonal in each of the two sectors, with zero coupling between them. The remaining 66 coordinates contribute zero energy. [Basis checks](RigidityAndVariational/RitzBasisChecks.lean) · [Reconstruction](RigidityAndVariational/RitzBasis.lean) · [Full-space block decomposition](RigidityAndVariational/MaynardTaoCeiling.lean)
3. **Upper endpoint.** The kernel verifies the positive pivots and every bidiagonal $LDL^\mathsf T$ relation at $t=1047181576010804465601919/755578637259143234191360$. The theorem `ldl_congruence` expresses the full scaled gap $tB-A$ as a sum of squares. The uniform bound $t$ is below the printed upper endpoint by exactly $1/2266735911777429702574080$. This margin gives strictness at the supremum.
4. **Lower endpoint.** The explicit 91-component integer vector `Data.test` is in the original monomial basis. The kernel checks its positive mass and the integer cross-product inequality for its quotient. [Pivot and vector checks](RigidityAndVariational/RitzLDLChecks.lean) · [Explicit witnesses](RigidityAndVariational/RitzData.lean)

The optional standard-library Python generator reconstructs the witness tables with exact fractions. The Lean build reads the checked-in tables directly. [Generator](generate_certificate.py)

## D6 and A1 · Antipodal weights and cross terms

* `antipodal_pair_zero` proves $F_\epsilon(n)F_\epsilon(N-n)=0$ for every sign assignment on $0\le n\le N$. Thus `antipodal_convolution_zero` gives the vanishing additive convolution at $N$. The sign is shared by both members of each pair. An unpaired support point retains its original weight. A midpoint has weight zero.
* `antipodal_pointwise_mean` takes the uniform mean on the full Boolean sign cube. It gives $\mathbb E F_\epsilon(n)=w_n$ whenever $2n\ne N$, for arbitrary rational weights.
* `dot_cross_expansion` and `dot_cauchy` prove the dot-product identity and Cauchy–Schwarz in every finite rational dimension. The theorem `inner_product_cross_term` bounds $|\|S-M\|^2-\|S\|^2|$ by $2sm+m^2$ for lengths $s,m$. The theorem `hilbert_cross_term` also derives that estimate from the metric triangle inequality. The scalar case $M=-cS$, $c\ge0$, attains the bound exactly in `negative_multiple_sharp`. [Antipodal and sharpness proofs](RigidityAndVariational/AntipodalObstruction.lean)

The shared finite-sum and quadratic-form lemmas justify sum exchange, scalar extraction, diagonal and rectangular Gram forms, and the bidiagonal square expansion. [Finite sums](RigidityAndVariational/FiniteSum.lean) · [Quadratic forms](RigidityAndVariational/QuadraticForms.lean)
