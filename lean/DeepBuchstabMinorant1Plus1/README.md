# DeepBuchstabMinorant1Plus1

Standalone Lean 4.36.0 package for the [AE4 common-arc minorant](../../tracks/wave11_1plus1_centered_minorant_frontier/THEOREMS.md). The Lake manifest has zero external packages.

At the certificate exponent \(337/600\), the upper loss is \(990505402340/10^{12}\). The remaining prime-normalized density budget is \(474729883/50000000000\). The gap to \(9/16\) is \(1/1200\). All strict tests have slack at the certificate exponent.

| Module | Formal statement |
|---|---|
| [Arithmetic](DeepBuchstabMinorant1Plus1/Arithmetic.lean) | Least-prime Buchstab identity and signed lower inequalities, including repeated prime factors. |
| [Grid](DeepBuchstabMinorant1Plus1/Grid.lean) and [Certificate](DeepBuchstabMinorant1Plus1/Certificate.lean) | Complete quadtree on the exponent square, signs and coverage of every negative slab, outward density charges and inward credits. The 45 tile modules encode the same tree as the JSON. |
| [Polytope](DeepBuchstabMinorant1Plus1/Polytope.lean) | Mask bounds on the simplex, narrow and far inequalities, Jutila's rational exponent test, crossing margins, coverage of all four correction slabs and a concrete long-prefix witness. |
| [Darboux](DeepBuchstabMinorant1Plus1/Darboux.lean) | Outward rounding, rational endpoint inequalities, differences of the tail primitive and the exact positive budget. |
| [Goldbach](DeepBuchstabMinorant1Plus1/Goldbach.lean) | The actual table-selected integer weight is at most the ordinary prime indicator everywhere. Positivity of its mixed coefficient produces two centered primes. Two explicit arc-error estimates imply a log-saving exceptional count with the actual integer floor of the requested power. |
| [Bessel](DeepBuchstabMinorant1Plus1/Bessel.lean) | Localizing the output rows of an orthonormal Fourier synthesis gives the direct Bessel bound using the wide input's full energy. |
| [Packet](DeepBuchstabMinorant1Plus1/Packet.lean) | Exact interval overlap and reflected radius, Rudin–Shapiro energy at every unit phase, positive-spectrum count, block Fourier lift, and localized cyclic packet energy. The packet uses its own frequency mask. |
| [Cyclic](DeepBuchstabMinorant1Plus1/Cyclic.lean) | Character orthogonality from a geometric sum, the exact frequency mask applied to the signed spectrum, the block lift and the local energy computed from the filtered signal. |

The manuscript derives the two estimates for the minorant using published analytic results. Its binary theorem also assumes a major-arc approximation for the raw primes. Lean checks the deduction from the two arc-error budgets on the actual arithmetic coefficient. The analytic prime-distribution and Mellin estimates are outside the formal package.

Lean 4.36.0 completed all 114 build jobs. The audit checked 2,498 declarations in 55 modules and found only `propext`, `Classical.choice` and `Quot.sound` in their transitive dependencies. The fresh kernel check exited with status zero.

## Reproduce

Run from this directory. The audit traverses the transitive dependencies of **every** declaration belonging to every imported package module, including tile data and implementation-generated declarations. An unexpected foundation or unaudited substantive module fails the audit.

```sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh DeepBuchstabMinorant1Plus1
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python -B ../../tracks/wave11_1plus1_centered_minorant_frontier/centered_minorant_frontier_lab.py --verify
```

The Python lab requires NumPy. Replay checks each rational charge and witness, the pointwise census, a full cyclic DFT at five sizes, two exploratory lower-exponent meshes, and every generated Lean source byte. Use `--regenerate` in place of `--verify` to repeat the mesh search and generate the JSON and tile modules. To run just one exploratory mesh, use `--probe-lower 14/25` or `--probe-lower near-5/9`. Those options write their results to standard output. The proof terms use kernel reduction. The allowed foundations are `propext`, `Classical.choice` and `Quot.sound`.
