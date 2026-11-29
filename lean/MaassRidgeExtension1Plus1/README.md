# MaassRidgeExtension1Plus1

Standalone Lean 4.36.0 package for the Wave 9 AC1 track on representations \(N=p_1+p_2\) by two primes. The package uses Lean's standard library, with no Lake dependencies.

## Kernel theorems

| Module | What the kernel checks |
|---|---|
| [Exponents](MaassRidgeExtension1Plus1/Exponents.lean) | The two affine branches of the unit-edge spectral bound, individual versus summed levels, the maximum over all level exponents, the split crossover, the geometric bound including aliasing above \(\sqrt N\), and exact rational examples. |
| [MeanSquare](MaassRidgeExtension1Plus1/MeanSquare.lean) | Bilinear Parseval for a finite cyclic additive phase, the Gram identity for a finite target matrix, diagonal Parseval, a Schur/Bessel bound, counting large errors on consecutive even targets, and the conversion from a total square budget \(C Y^{5/2}\) to a count \(C Y^{1/2}/\varepsilon^2\). |
| [Goldbach](MaassRidgeExtension1Plus1/Goldbach.lean) | The physical comparison \(s d u\le D N^{7/64}\), its exact complementary ridge, and the near-ridge allowance at \(N^{127/128}\). An effective reserve bounds missing two-prime targets by the large-error count. Pointwise top budgets and a finite-range hypothesis imply two genuine primes for every even \(N\ge4\). |

With \(v=1/4-\delta_0/2\), the spectral-only level-one thresholds in the supplied bounds are \(p<v/3\) on ordinary RH and \(p<v/2\) with cuspidal GRH. The geometric calculation also reaches \(p<v/2\) on ordinary RH. At \(v=15/64\) the concrete speed cutoff is \(7/64\). The threshold and budget are encoded using \(x=N^{1/512}\). The theorem `AC1.physical_scales` verifies the powers exactly.

The [Base](MaassRidgeExtension1Plus1/Base) modules are local copies of the AB1 proof dependencies, with local imports. They supply the sampled physical sum, Vaughan split, spectral row partition, effective budgets and prime-power stripping. The predicate `TrackQ.Prime` requires an integer at least two whose only proper positive divisor is one.

The [manuscript](../../tracks/wave9_1plus1_maass_ridge_extension/THEOREMS.md) proves the analytic estimates on paper using named analytic inputs. Lean checks the finite algebra and the implications from the stated estimates. In particular, the incomplete Farey sum uses a Bessel bound. The exact orthogonal Parseval theorem has a separate hypothesis. The all-even implication takes a pointwise one-sided estimate at every large even target. The finite check through \(4\cdot10^{18}\) is also a hypothesis. The exceptional-count theorem keeps a reserve for all other costs.

## Verification

Run in this directory with the pinned toolchain installed.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh MaassRidgeExtension1Plus1
~~~

[VerifyAxioms](VerifyAxioms.lean) selects declarations by their declaring module, including generated and private names. It rejects primitive assumptions in project modules and checks the transitive axiom closure of every selected declaration. The allowed Lean foundations are `propext`, `Classical.choice` and `Quot.sound`.
