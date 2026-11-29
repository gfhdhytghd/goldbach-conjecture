# KroneckerAntipodal1Plus1

Lean 4.36.0 formalization of the **Odd Kronecker–Jacobi Multiplicative Antipodal Obstruction** $F_D = (\chi_{0,D} + \chi_D)\Lambda$ at $N = 2D$ ($D \equiv 3 \pmod 4$ squarefree odd) and the **Low-Conductor Spectral Separation Bridge** for `1+1` Strong Binary Goldbach.

See [`tracks/wave7_1plus1_kronecker_antipodal/THEOREMS.md`](../../tracks/wave7_1plus1_kronecker_antipodal/THEOREMS.md) for the complete mathematical derivation, Ford reallocation + GRH proof that $\sum_{q\le\sqrt{N}} Z_1^F(q) = o(N)$, and relative-density-1 proof of the coherent pure double-zero cancellation $-\mathfrak{S}(N)I_w N$.

## Kernel-Verified Components

- [`KroneckerAntipodal1Plus1/Characters.lean`](KroneckerAntipodal1Plus1/Characters.lean): Converse multiplicative-antipodal rigidity theorem (`multiplicative_antipodal_rigidity`), mod-14 partial-support counterexample (`weak_support_counterexample`), and impossibility of odd characters when $-1$ is a quadratic residue (`square_minus_one_excludes_odd`).
- [`KroneckerAntipodal1Plus1/Conductors.lean`](KroneckerAntipodal1Plus1/Conductors.lean): Coprime product conductor theorem (`coprime_product_conductor`) and primitive composite-midpoint Jacobi witness (`jacobi15_primitive`, $D = 15 = 3 \times 5$, $N = 30$).
- [`KroneckerAntipodal1Plus1/Convolution.lean`](KroneckerAntipodal1Plus1/Convolution.lean): Exact binary annihilation (`true_prime_model_annihilation`), exact pairwise vanishing of the mixed convolution (`mixed_convolution_zero`), and exact negation of coprime representations by the twisted square (`twisted_square`).
- [`KroneckerAntipodal1Plus1/Goldbach.lean`](KroneckerAntipodal1Plus1/Goldbach.lean): Selector threshold (`half_selector_threshold`) and `1+1` Strong Binary Goldbach separation bridge (`low_conductor_bound_implies_strong_binary_goldbach`).
- [`VerifyAxioms.lean`](VerifyAxioms.lean): Transitive axiom audit across all 283 package declarations (`0` `sorry`, `0` custom `axiom`, `0` `native_decide`; only `[propext, Classical.choice, Quot.sound]`).

## Verification

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean VerifyAxioms.lean
LEAN_NUM_THREADS=1 lake env leanchecker --fresh KroneckerAntipodal1Plus1
python3 ../../tracks/wave7_1plus1_kronecker_antipodal/kronecker_antipodal_lab.py --verify
```
