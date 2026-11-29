# BuchstabCenteredShort1Plus1

This standalone Lean 4.36.0 package verifies the two- and four-step Buchstab lower weight used in the [AD4 manuscript](../../tracks/wave10_1plus1_centered_buchstab_17over30/THEOREMS.md). It depends on Lean's standard distribution. The resulting binary representations contain two primes of size at least two.

## Formal results

| Module | Kernel-checked result |
|---|---|
| [Arithmetic](BuchstabCenteredShort1Plus1/Arithmetic.lean) | The exact least-prime divisor identity, with squares included. Iterated positive recoveries can be lowered independently. Deleting a subtracted term fails on 15. |
| [Grid](BuchstabCenteredShort1Plus1/Grid.lean) | A recursive checker of partitions, signs, closed exponent intervals, disjoint factor groupings and outward rational loss budgets. Negative slabs must cover their entire specified range. |
| [Certificate](BuchstabCenteredShort1Plus1/Certificate.lean) | The concrete 8,113-leaf cover. Its 9,834 common-arc witnesses pass strict tests at \(17/30\) and weak endpoint tests at \(11333/20000\). Its upper charge is \(987016240712/10^{12}\). |
| [Polytope](BuchstabCenteredShort1Plus1/Polytope.lean) | The endpoint tests imply both strict sets of inequalities at every rational point of the factor box on the simplex for every rational window exponent above \(11333/20000\). The limiting corner fails at equality. Complements use the sum of all exponents. The base cutoff has strict slack. |
| [Darboux](BuchstabCenteredShort1Plus1/Darboux.lean) | Upper rounding of integer charges, the inverse-square upper sum on arbitrary fine rational partitions, the four-step tail numerator bound, and the exact remaining budget \(1622969911/125000000000>1/80\). |
| [Goldbach](BuchstabCenteredShort1Plus1/Goldbach.lean) | Separate major and minor error estimates combine by the squared triangle inequality. The actual arithmetic weight satisfies `weight_le_prime` for every upper endpoint and argument. Positivity of its actual mixed coefficient implies a centered two-prime representation. `centered_goldbach_of_energy` gives the quantified exceptional set under an explicit mean-square hypothesis on that coefficient. |

The manuscript proves the asymptotic identification of the Buchstab integrals, the shifted mean-value estimates, the two arc bounds, and the resulting centered theorem for \(17/30<\theta<1\) using published analytic inputs. The analytic derivation of `EnergyBound` is outside the present Lean proof. The finite certificate's threshold refers to the stored boxes and factor groupings.

## Verification

The clean build and fresh kernel check passed with Lean 4.36.0. The transitive audit covered 872 package declarations and reported exactly the three permitted foundations.

From this directory run the following commands in sequence. The audit visits every declaration belonging to the package, including implementation-generated declarations, and checks its transitive dependencies. It requires each substantive module to occur in the audit. The allowed foundations are `propext`, `Classical.choice` and `Quot.sound`.

```sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh BuchstabCenteredShort1Plus1
```

To replay the separate Python certificate and exhaustive arithmetic census, run this command from the same directory. Python uses NumPy for the optional vectorized search. Replay checks the exact rational budget, every exponent threshold, the stored censuses and the Lean export. The larger census evaluates every integer in every overlapping window with right endpoint from 2 to 100,000. It covers 43,437,070 endpoint–integer pairs.

```sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python ../../tracks/wave10_1plus1_centered_buchstab_17over30/centered_buchstab_lab.py --verify
```

The [result file](../../tracks/wave10_1plus1_centered_buchstab_17over30/results.json) includes the full certificate. Changing the final argument to `--regenerate` reruns the search and writes both that file and the generated Lean certificate.
