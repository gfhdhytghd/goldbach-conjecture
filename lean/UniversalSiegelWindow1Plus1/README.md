# UniversalSiegelWindow1Plus1

Standalone Lean 4.36.0 package for Track AD1. It uses mathlib at the matching release commit. The arithmetic uses ordinary natural-number primality, real logarithms, Dirichlet convolution and mathlib's von Mangoldt function. A Goldbach witness consists of two natural numbers \(p,q\), proofs of `p.Prime` and `q.Prime`, and \(N=p+q\). [Analytic theorem, literature audit and finite experiments](../../tracks/wave10_1plus1_universal_siegel_window/THEOREMS.md)

## What the kernel checks

| Module | Declarations and content |
|---|---|
| [Weights](UniversalSiegelWindow1Plus1/Weights.lean) | \(\lambda=1*\chi\) is multiplicative and nonnegative. \(\chi*\log=\lambda*\Lambda\) gives the full divisor expansion and domination of \(\Lambda\). Separate formulas cover primes, prime squares, and distinct semiprimes. |
| [Rough](UniversalSiegelWindow1Plus1/Rough.lean) | \(N<z^3\) bounds the length of the actual prime factorization. `parity_lock_multiplicity` gives split occurrences = 1 + number of composite endpoints when the weights are positive, the signs are opposite and both endpoints are nonsquares. `prime_square_count` bounds the cardinality by \(\lfloor\sqrt N\rfloor\). |
| [Congruence](UniversalSiegelWindow1Plus1/Congruence.lean) | Computes the signed local ratio, the congruence test, the \(2/3\) exterior margin and the even-character criterion with conductor coprime to six. The empty missing-prime set means every conductor prime \(p\ge5\) divides \(N\). |
| [PrimeMass](UniversalSiegelWindow1Plus1/PrimeMass.lean) | Strips both orientations of proper prime powers from the actual additive \(\Lambda\) correlation, bounds the loss by \(4\sqrt N\log^2N\), and converts positive weighted prime mass to witnesses. |
| [Residues](UniversalSiegelWindow1Plus1/Residues.lean) | A normalized complete character sum equal to \(-1\) forces opposite signs at each admissible pair, including the two rough endpoints of a target in the cancellation class. |
| [Extraction](UniversalSiegelWindow1Plus1/Extraction.lean) | Proves `roughMass = roughPrimeMass + multiMass + squareMass`, bounds the last term by \(8\lfloor\sqrt N\rfloor\log^2 N\), and proves a necessary and sufficient strict extraction inequality. The quadratic upper and linear lower estimates give an explicit positive mass. |
| [Window](UniversalSiegelWindow1Plus1/Window.lean) | Proves that the upper exponent tends to infinity and that the sum of all three real error terms fits the budget uniformly. `expanding_siegel_window` gives the lower bound for the ordered true-prime count and witnesses outside cancellation. `even_coprime_six` covers all even targets under the stated parity and conductor conditions. |
| [Universal](UniversalSiegelWindow1Plus1/Universal.lean) | Constructs the integer cutoff, proves the square cost is uniformly negligible relative to \(V/H\), and derives `universal_expanding_window` and `universal_longer_window` under the hypotheses below. |

## Analytic interfaces

Write \(V=\log N/\log r\), \(t=V/H\), \(M_N=N S(N)\). The filter `atTop` on \(H\) means the result holds for every sufficiently large \(H\), uniformly in the subsequently quantified \(r,N\).

* `MMEstimate` requires a normalized, pointwise error inequality for the actual additive Mangoldt sum. Its constant \(M>0\) includes the constant of Matomäki–Merikoski Theorem 1.4 divided by \(C_2\). With \(d=3/5-\xi>0\), \(S=\mathfrak S\), \(S(N)\ge1\), and \(H\le B r\) from their (6), the package derives \(\varepsilon_0=1/(18M)\) and \(R_{1,1}\ge M_N/(3\log^2N)\) on the entire exterior window from \(r^{20}\) to \(r^{\varepsilon_0H/\log^6H}\).
* `ResidueData` states periodicity, nonvanishing on units, and the complete finite sum identity. Its evaluation is MM (16), (18), Lemma 2.5 in arXiv v2 and Lemma 2.6 in the journal. The kernel derives the pointwise sign lock from these data.
* `RoughEstimates` asks only on the cancellation class for \(T_z\ge c t M_N\) and \(B_z\le L t^2 M_N\). Both sides use actual finite sums with \(z=\max(r+1,\lceil N^{3/8}\rceil)\). `multiMass` selects nonsquare pairs with at least two split occurrences. On this class it equals the sum of the three composite rows in the manuscript. Deriving both analytic inequalities from the exceptional zero remains open in this track.
* `universal_longer_window` uses the exterior estimate \(G(N)\ge M_N/5\) on \(C_1\log H\le V\le\varepsilon H\). Manuscript section 2 derives it for sufficiently small fixed \(\varepsilon\) from the intermediate smooth estimates. `LongerWindow` retains \(r^{20}\le N\), automatic for fixed \(C_1>0\) and sufficiently large \(H\). The extraction requires \(L\varepsilon\le c/4\).

The analytic interfaces are theorem parameters. The cited papers and manuscript supply the analytic steps outside Lean. No Goldbach witness is an input. [Matomäki–Merikoski, Theorem 1.4 and sections 2–7](https://arxiv.org/pdf/2112.11412v2)

## Reproduce

The Lean 4.36.0 build, the axiom audit of 177 declarations in eight modules, and the fresh kernel replay passed. The Python lab reproduced its certificate for 20 discriminants and 6,199 cancellation targets.

Run from this package directory. Lake resolves all imports using the version in `lean-toolchain` and the pinned dependencies in `lake-manifest.json`. All package sources are local to this directory.

~~~sh
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
systemd-run --user --scope -p MemoryMax=12G lake build
systemd-run --user --scope -p MemoryMax=12G lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G lake env leanchecker --fresh UniversalSiegelWindow1Plus1
systemd-run --user --scope -p MemoryMax=12G python3 -B ../../tracks/wave10_1plus1_universal_siegel_window/universal_siegel_lab.py --verify
~~~

[VerifyAxioms.lean](VerifyAxioms.lean) audits the transitive dependencies of every library declaration, including private helpers. The allowlist is `propext`, `Classical.choice` and `Quot.sound`. The audit checks that every proof module participates. The fresh kernel replay checks the root module and its imported environment. The Python verifier recomputes the finite identities and thinning experiments and compares the complete serialization with [results.json](../../tracks/wave10_1plus1_universal_siegel_window/results.json).

