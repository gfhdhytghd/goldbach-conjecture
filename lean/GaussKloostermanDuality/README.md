# Wave 4 · Track Q · Gauss–Kloosterman duality

This package proves Vaughan's exact identity, Kluyver's formula, the squarefree singular-series divisor identity, the Gauss factorizations F4 and F13–F14, the non-unit lift M5, inverse reciprocity M15, and finite Kloosterman completion. All moduli are positive. Signed arguments use `Int`. All sums are finite.

## Results

| Statement | Lean theorem | Scope |
| --- | --- | --- |
| Vaughan M3 | `vaughan_identity`, `vaughan_above_cutoff` | Every commutative ring, completely additive log on positive integers, positive index, and natural cutoffs, including zero. The short term vanishes above the cutoff. |
| Primitive phase | `Cyclotomic.exists_faithful_phase`, `Cyclotomic.integer_injective` | An explicit characteristic-zero ring and a phase of exact order $q$ for every $q\ge1$. |
| Kluyver | `kluyver_integer`, `kluyver_ramanujan_eq` | The sum over units equals the canonical image of the integer $\sum_{d\mid(q,k)}d\mu(q/d)$ in every phase ring. |
| Ramanujan special values and product | `ramanujan_one`, `ramanujan_zero`, `ramanujan_mul_coprime` | Values at 1 and 0 are $\mu(q)$ and $\varphi(q)$. Multiplicativity permits independently chosen phases at the three moduli. |
| Track F divisor identity | `trackF_singular_divisor_identity` | The exact rational equality from line 70 for every squarefree modulus and every integer $N$. |
| CRT | `DirichletChar.crt_components`, `gauss_crt_character`, `tau_crt` | Every character of a coprime product decomposes into local characters. The Gauss factors retain both character values at the complementary modulus. |
| Track F | `trackF_F4`, `trackF_F13`, `trackF_F14` | Normalized coefficients use the original three Gauss sums. F13 allows any common multiple of the two conductor moduli. F14 allows arbitrary signed twists and shared prime factors. |
| Vanishing and sign | `bad_conductor_endpoint`, `trackF_F13_vanishing`, `trackF_principal_vanishing`, `coefficient_512_1_3` | The proofs cover both bad-modulus obstructions. At $N=512,d=1,\ell=3$ the original principal coefficient is exactly $-1/4$. |
| Track M | `unitLift_residues`, `non_unit_lift`, `bezout_reciprocity`, `kloosterman_completion` | M5 includes $r=1$, the divisibility test $t\mid L$, and the positive sign in the surviving phase. Completion holds for every signed $T$ and every unit $v_0$. |

All theorem names in the table have the prefix `TrackQ.`. [Vaughan](GaussKloostermanDuality/VaughanIdentity.lean) · [Ramanujan](GaussKloostermanDuality/RamanujanSums.lean) · [Gauss coefficients](GaussKloostermanDuality/GaussAndKloosterman.lean) · [Non-unit lift](GaussKloostermanDuality/NonUnitLift.lean) · [Fourier completion](GaussKloostermanDuality/Fourier.lean)

## Arithmetic and phases

The arithmetic foundation adapts Track L's finite-sum, Dirichlet convolution, and prime-power proofs as local source. The Möbius divisor recurrence proves $\mu*1=\delta_1$. Summing the prime-power coefficients proves $1*\Lambda_L=L$. The general theorem `vaughan_of_convolutions` also accepts any arithmetic sequences satisfying those two convolution identities. [Arithmetic](GaussKloostermanDuality/Arithmetic.lean) · [Prime powers](GaussKloostermanDuality/PrimePowers.lean)

The concrete phase ring is the image of the integral cyclic group ring acting on the integer function $C_q(y)=\sum_{d\mid(q,y)}d\mu(q/d)$. An element records the trace at every translate. Ring multiplication composes translation operators. Translation by $a$ gives $e_q(a)$. To prove orthogonality, `trace_partition` first sums $C_d(y)$ over all conductors $d\mid q$. Counting solutions of a linear congruence then yields the subgroup average. Finally, $C_q(0)=\varphi(q)>0$ proves injectivity of integer scalars, and orthogonality gives the exact order of the phase. [Trace identity](GaussKloostermanDuality/CyclotomicTrace.lean) · [Concrete ring and phase](GaussKloostermanDuality/CyclotomicPhase.lean)

The conductor and normalized-coefficient theorems use field arithmetic where cancellation or division occurs. The primitive-character condition tests the kernel of reduction to each proper divisor. The proofs derive both the non-unit twist vanishing and the product $\tau(\chi)\tau(\bar\chi)=\chi(-1)d$ from that criterion. Restriction of the ambient phase fixes the compatible local phases in F4 and F13–F14. The rational sign check takes the three original transforms in the concrete ring and recovers the integer numerator from its trace at zero. [CRT](GaussKloostermanDuality/CRT.lean) · [Primitive Gauss identities](GaussKloostermanDuality/PrimitiveGauss.lean) · [Induced twists](GaussKloostermanDuality/InducedGauss.lean)

## Build and trust audit

Run from this package directory with Lean 4.36.0 and Lake 5.0.0. The manifest contains zero package dependencies.

```sh
export PATH="$HOME/.elan/bin:$PATH"
lake clean
lake build
lake env lean -DwarningAsError=true GaussKloostermanDuality/VerifyAxioms.lean
```

The clean build produced zero warnings. The default target imports the audit. Its 221 commands cover all 219 public theorem declarations in the `TrackQ` namespace, including compiler-generated public declarations, plus the concrete ring instance and phase definition. The union of all reported axioms is `propext`, `Classical.choice`, and `Quot.sound`. The numerical sign check uses `decide +kernel`. [Full audit](GaussKloostermanDuality/VerifyAxioms.lean)

All 24 source modules passed kernel replay. The loop starts a separate checker process for each of the 23 named submodules. The final invocation selects the root module with `--fresh` and also replays its imports into an empty environment.

```sh
for source in GaussKloostermanDuality/*.lean; do
  file=${source##*/}
  lake env leanchecker -v "GaussKloostermanDuality.${file%.lean}" || exit 1
done
LEAN_NUM_THREADS=1 lake env leanchecker --fresh -v GaussKloostermanDuality
```
