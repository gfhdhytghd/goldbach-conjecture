# Character conductors and the two-prime Goldbach exceptional set

Standalone Lean 4.36.0 package with no Lake dependencies. The target counts even \(n\ge4\) that have no representation as a sum of two primes. The primes may coincide, so \(4=2+2\) is represented.

| Module | Main declarations | Kernel result |
|---|---|---|
| Residues | `sum_unit_permutation` | Finite summation on residues, signed congruences and permutation by a unit. |
| Orthogonality | `gauss_parseval`, `gauss_orthogonality` | Complete-period Gram entry equals \(q\varphi(q)\) on the diagonal and zero elsewhere. |
| Orthogonality | `weighted_gauss_cross`, `weighted_major_energy` | Exact expansion over numerators and frequency differences with arbitrary integer-dependent scalar weights, mixed moduli and nonconstant kernels. |
| Conductors | `Character.primitive_product_iff`, `Character.product_conductor_dvd_lcm` | For primitive inducing characters, principal product iff their conductors agree and their original values are complex conjugates. The inducing product conductor divides the lcm. <code>Character.gauss_support</code> proves the conductor restriction on each nonzero induced Gauss sum. |
| PrimePairs | `exceptional_iff`, `convolution_eq_powerMass` | The executable exception predicate matches the existential definition. On a missing integer every nonzero convolution term has a proper prime power if the weight is supported on prime powers. |
| JointTransfer | `joint_bessel`, `joint_goldbach_transfer`, `from_eventual_blocks` | Two real error energies and an arithmetic discard bound the exact count. The dyadic bound covers every integer cutoff, including the finite initial range. |
| Schedule | `joint_all_cutoffs`, `cutoff_feasible`, `cutoff_necessary`, `schedule_ceiling` | Transfer from actual block data and exact rational optimization of the two conductor cases. |

The unit group is represented by signed integers prime to the positive modulus, identified by congruence. The complete residue index `ZMod q` is `Fin q`. A character is a normalized multiplicative periodic function, zero off the units and unitary on the units. Its primitive conductor is the least divisor on whose reduction fibers it is constant. The package proves existence of the minimum, compatibility of two congruences, surjectivity of unit lifts and preservation of a primitive character's conductor under induction. Conjugation is abstracted as a field involution. The additive phase is a homomorphism with kernel \(q\mathbb Z\) on which the involution acts by negating the frequency. The geometric-sum and character-orthogonality identities are theorems. This represents the usual complex model without an external complex-analysis library.

The <code>ArcBlock</code> structure contains the Fourier split, a lower bound after prime-power stripping, an arithmetic discard and a bound on twice the sum of the regular-major and minor energies. With period \(d\), saving numerator \(s\), effective starting index \(k_0\) and count constants \(C,D\), the kernel proves

\[
 E(Y)^d\le \big[d(C+D+(2^{k_0})^s)2^d2^{d-s}\big]^dY^{d-s},\qquad Y\ge4.
\]

The specializations `effective_957_transfer`, `effective_942_transfer` and `seven_tenths_transfer` keep the block hypotheses. The <code>rational_schedules</code> theorem verifies the exponent comparisons. The numerical witnesses use <code>decide +kernel</code>. The Dirichlet zero estimates, their effectivity, the infinite Euler product and their application to Goldbach are treated in the [manuscript](../../tracks/wave9_1plus1_character_quotient_exceptional/THEOREMS.md). The effective argument there absorbs the estimated regular error into the main term before charging the minor energy. The \(7/10\) comparison uses Zhao's stated ineffective result.

Run in this package directory.

```sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh CharacterQuotientExceptional1Plus1
```

The audit checks the transitive dependencies of every declaration from a package module and rejects any dependency outside the standard Lean axioms <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>. The local finite summation and prime-pair foundations adapt [Track Q](../GaussKloostermanDuality/) and [AB2](../TwoZoneZeroDensity1Plus1/).
