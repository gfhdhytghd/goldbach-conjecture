# Centered critical tail for two primes

This standalone Lean 4.36.0 package proves finite arithmetic identities and a conditional all-even theorem for Wave 11 AE3. Both endpoints in the conclusion are genuine primes at least two. The current analytic estimates leave a signed large-target margin open. [Mathematical report](../../tracks/wave11_1plus1_centered_tail_cancellation/THEOREMS.md)

| Source | Kernel-checked statement |
| --- | --- |
| [SmoothDivisors.lean](CenteredTailCancellation1Plus1/SmoothDivisors.lean) | The restricted Möbius divisor sum is the indicator that every prime of the folded integer divides the modulus. A nonsquarefree modulus annihilates branch A. The disjoint exceptional branch has exactly the smooth indicator minus its actual truncated divisor sum, even when the exceptional prime divides its cofactor. |
| [PrimeDecomposition.lean](CenteredTailCancellation1Plus1/PrimeDecomposition.lean) | For the original signed Vaughan coefficient at a prime multiple, the regular folded coefficient splits into the Mangoldt term and the truncated Möbius term. The weighted centered row records the prime-sum error, continuous truncated Möbius term, grid error, all exceptional multiples, and exact totient correction. |
| [Transfer.lean](CenteredTailCancellation1Plus1/Transfer.lean) | The scalar pole transfer, the two-endpoint formula with its right correction, the symmetric factorization, componentwise energy and Cauchy bounds, the physical centered-column identity, and the all-even theorem from direct Type I and an effective signed margin. |

The formal arithmetic uses the divisor-recurrence Möbius function and the von Mangoldt function defined on powers of actual primes. The finite Fourier, delta, Vaughan, prime-power stripping and row modules are local copies of the AD2 dependencies; the squarefree arithmetic comes from the workspace's earlier standard-library proof. The mathematical imports outside this package belong to Std or Init. The audit uses the Lean distribution's reflection API. The Lake manifest has an empty package list.

The principal theorem is **AE3.strong_binary_goldbach_of_centered_tail**. Its effective inputs are the finite Goldbach computation through \(4\cdot10^{18}\), the explicitly stated single-target estimates and matching data, and a strictly positive signed margin at each larger even target. The margin includes both the centered large-gcd column and the correction from the right endpoint. The scalar field can be any linearly ordered field of characteristic zero satisfying the displayed instances. The analytic bounds for genuine prime sums, their dependence on ordinary or Dirichlet RH, and the treatment of composite completion frequencies are in the report.

## Verification

From this directory, run each command inside the specified memory scope.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh CenteredTailCancellation1Plus1
~~~

The audit enumerates all source modules under the library root, requires every one to be imported, and checks each owned declaration's transitive axioms. It rejects package-defined primitive assumptions. Only **propext**, **Classical.choice**, and **Quot.sound** are allowed. The audit checked 32 modules, 1,334 declarations and 867 theorems. The fresh kernel check exited with code 0. [Audit code](VerifyAxioms.lean) · [Finite numerical checks](../../tracks/wave11_1plus1_centered_tail_cancellation/results.json)
