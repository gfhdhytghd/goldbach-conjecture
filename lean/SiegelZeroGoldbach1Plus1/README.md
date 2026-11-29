# SiegelZeroGoldbach1Plus1

Lean 4.36.0, standard library only. The package proves which even targets retain a positive main term in the Matomäki–Merikoski Goldbach formula. Given its pointwise error bound, it extracts two natural numbers \(p,q\), proves both prime by the divisor definition, and proves \(N=p+q\). [Theorem, proof and analytic references](../../tracks/wave9_1plus1_siegel_zero_goldbach/THEOREMS.md)

Write \(r=t s\) with \(t=1,4,8\) and \(s\) odd squarefree. Let \(r^*\) contain all conductor primes at least 5, each once. Put \(u=\varphi(t)\). The leading term cancels exactly when \(r^*\mid N,\ u\mid N\), and
\[
 \mathbf1_{\chi(-1)=-1}+\mathbf1_{3\mid r,\ 3\nmid N}+N/u
 \quad\text{is odd.}
\]
At \(D=28,\ N=14\) the even character cancels. At \(D=-20,\ N=10\) the odd character doubles the leading term. The direct residue sums in the package certify both signs. For an even character the theorem covers the whole power window exactly when neither 2 nor 3 divides the conductor, in the sense of a uniform positive leading coefficient.

## Theorems

| Lean declaration | Statement |
|---|---|
| `negative_rough` | If \(z^3>N\), each composite negative-character rough endpoint has a split prime and an inert prime as its two factors. |
| `ramanujan_product_eq_ratio` | The product of the normalized finite local Ramanujan factors and the global sign equals the signed ratio used by the analytic bridge. |
| `complete_signed_series` | The leading coefficient is zero exactly on the congruences above. It is at least \(2/3\) exactly on their complement. |
| `zero_class`, `doubling_class`, `full_multiple` | Classify zero correction, doubled main term, and the two parities on conductor multiples. |
| `even_whole_window_iff` | An even character has the uniform margin at every even target in \([r^{200},r^{300}]\) exactly when the factor at 2 is 1 and the factor at 3 is absent. |
| `mangoldt_prime_power`, `primePowerStripping` | The weight at \(p^j\) uses the logarithm of its unique prime base. The convolution splits exactly into true-prime pairs and pairs with a proper prime power. |
| `mangoldt_power_mass` | Both orientations of proper powers together contribute at most \(N/6\) for \(N\ge2^{128}\). |
| `true_prime_mass_lower` | Outside cancellation, a relative error at most \(1/6\) gives true-prime mass at least \(N\mathfrak S(N)/3\). |
| `prime_pair_outside_congruences` | For every admissible even target in the power window, extracts two primes whose sum is the target. |
| `even_coprime_six_window` | Covers every even target in the window for the even character unramified at 2 and 3. |

The package models fundamental conductors by factorization data and accepts either formal parity. Its algebra therefore applies to each primitive quadratic character with the specified data. The universal primitive Gauss-sum evaluation and the passage from the infinite series to the finite factors are proved in the manuscript. The lab independently checks the Gauss square in an exact cyclotomic quotient. [Local factors](SiegelZeroGoldbach1Plus1/LocalFactors.lean) · [Congruences](SiegelZeroGoldbach1Plus1/Congruences.lean) · [Whole-window theorem](SiegelZeroGoldbach1Plus1/WholeWindow.lean) · [Counterexamples](SiegelZeroGoldbach1Plus1/Examples.lean)

## Analytic interface

Use an ordered field \(R\), with \(R=\mathbb R\) in the application. `PrimeLogWeight` takes the function \(p\mapsto\log p\) and its elementary bounds \(0\le\log p\le\lfloor\log_2p\rfloor+1\). `vonMangoldt` constructs its values on all natural numbers. `HeathBrownSiegelApproximation` takes a window, a singular-series function \(S\), and a relative error \(\epsilon\). Its fields require \(S(N)\ge1\) and
\[
 \left|\sum_{a+b=N}\Lambda(a)\Lambda(b)-N S(N)(1+K(N))\right|
       \le \epsilon(N)N S(N).
\]
The published Theorem 1.4 gives this estimate from a sufficiently close exceptional zero. The analytic proof and the uniform choice \(\epsilon(N)\le1/6\) are external to Lean. The package derives the prime-power budget internally. A stronger error \(C\eta_1^c\le1/6\) can instantiate the same interface. [Finite proof](SiegelZeroGoldbach1Plus1/Pointwise.lean) · [Matomäki–Merikoski, Theorem 1.4](https://arxiv.org/pdf/2112.11412)

The rough factorization and finite stripping arguments adapt the standalone proofs from AB4 and AA2. All imports resolve within this package or the Lean distribution. [AB4](../RoughChowlaGoldbach1Plus1/README.md) · [AA2](../MontgomeryVaughan1Plus1/README.md)

## Reproduction

From this directory, run the following commands. The audit checks the transitive dependencies of all 510 package declarations, including private declarations. Its allowlist is `propext`, `Classical.choice` and `Quot.sound`. The direct residue counterexample theorem has an empty axiom list.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
export LEAN_NUM_THREADS=1
systemd-run --user --scope -p MemoryMax=12G lake build
systemd-run --user --scope -p MemoryMax=12G lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G lake env leanchecker --fresh SiegelZeroGoldbach1Plus1
systemd-run --user --scope -p MemoryMax=12G python3 -B ../../tracks/wave9_1plus1_siegel_zero_goldbach/siegel_goldbach_lab.py --verify
~~~

The Python verifier reads [results.json](../../tracks/wave9_1plus1_siegel_zero_goldbach/results.json) and recomputes every row. Use `--write` to regenerate the certificate.
