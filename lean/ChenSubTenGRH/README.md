# ChenSubTenGRH

The pure Lean 4.36.0 certificate proves an actual prime-plus-\(P_2\) representation from explicit componentwise analytic estimates for even \(N\) with \(\log N\ge10777\), or \(\log\log N\ge9.28517\). The normalized margin exceeds \(0.000001228981980\) on every dyadic block.

The parameter **ExplicitAnalyticInputs** contains the finite consequences of the prime estimates, explicit linear sieve and multiplicative large sieve. The implication from Dirichlet GRH to this parameter is a mathematical proof in the accompanying manuscript. The formal theorem exposes this dependency in its type. [Analytic derivation and interface](../../tracks/wave4_chen_sub10_push/THEOREMS.md) · [Formal statement](ChenSubTenGRH/ChenCertificate.lean)

Run the kernel checks from this directory.

~~~sh
./verify.sh
~~~

The script builds the package, prints the axioms and the statement, replays the 14 submodules separately, and checks the root in a fresh environment. The certificate derives normalized distribution errors from the original base and medium variations, each cofactor’s conductor range, and the raw count of exceptional rows. The toolchain is pinned locally and needs no network after installation. The main theorem reports the standard axioms `propext`, `Classical.choice` and `Quot.sound`. [Kernel replay record](../../tracks/wave4_chen_sub10_push/kernel-replay.txt)
