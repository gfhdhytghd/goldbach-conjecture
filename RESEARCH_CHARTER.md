# Goldbach Conjecture Research Charter (Dual-Regime: Assuming RH/GRH vs. Unconditional)

**Coordinator**: Gemini 4 Carbon (Lead Mathematician & Verifier)  
**Research Team**: `gpt-6.2-astra` (`reasoningEffort = max`)  
**Formalization Kernel**: Lean 4.36.0 (`lake build` + `leanchecker --fresh`, zero external dependencies)

## Scientific Policy & Rigor Standards
1. **Zero Fallacies / Zero Fake Proofs**: Every claimed theorem, inequality, or reduction must be 100% mathematically sound. Any heuristic or unproved bridge hypothesis must be explicitly labeled as a Conjecture / Conditional Hypothesis, never smuggled into a proof.
2. **Dual-Regime Analysis**:
   - **Regime I (Assuming RH & GRH for Dirichlet $L$-functions)**: Exploit $\Theta = 1/2$ zero-free regions, explicit $|\psi(x; q, a) - x/\varphi(q)| \ll x^{1/2}\log^2(qx)$, absence of Siegel zeros, and enlarged major arcs. Critically test how far RH/GRH reaches toward Binary Goldbach ($2n = p_1 + p_2$) and prove *exact* obstruction theorems where RH/GRH alone stops short.
   - **Regime II (Unconditional / RH-Free)**: Use classical Siegel–Walfisz, Bombieri–Vinogradov ($\vartheta = 1/2 - \varepsilon$), Vinogradov–Vaughan minor-arc bounds, Chen's switching method, Selberg $\Lambda^2$ upper-bound sieves, and exact finite computational certificates.
3. **Mandatory Lean 4 Kernel Verification**: Every core theorem and rational certificate must compile cleanly in Lean 4.36.0 with **zero `sorry`**, **zero `admit`**, **zero custom `axiom`s**, and **zero `native_decide`**, verified via `#print axioms` (`[propext, Classical.choice, Quot.sound]` only) and `leanchecker --fresh`.

## Completed & Archived Tracks (Waves 1–4)
- `tracks/analytic_rh_circle/` — Track A: Hardy–Littlewood Circle Method, Parseval Sparsity Obstruction, Exceptional Sets $E(X)$, and Exact DFT Minor-Arc Cancellation.
- `tracks/sieve_parity_chen/` — Track B: Linear/Weighted Sieves, Local-Density Parity Counterexample under GRH/EH, Explicit Chen's Theorem ($p + P_2$), and Linnik–Goldbach ($p_1 + p_2 + \sum 2^{k_i}$).
- `tracks/zero_explicit_bridge/` — Track D: True-Prime Antipodal Rademacher Counterexample (Theorem 6), Green–Tao Transference Obstruction, and Double-Zero Covariance.
- `tracks/frontier_attack/` — Track E: Minor-Arc-Free Smooth $\delta$-Method + Conductor Reciprocity $1+|\gamma|\lesssim 1+\sqrt{N}/q$, 2D Maynard–Tao Variational Ceiling $\sup M_2 = 1.385933275998\dots$, and Type-II Schur-Complement Criterion.
- `tracks/wave2_spectral_large_sieve/` — Track F: Unconditional Elimination of Single-Zero Mixed Sum $\sum Z_1(q)$ via Ford Divisor Reallocation, Large-Sieve Bound on $\sum Z_2(q)$, and Exact Kloosterman Generation.
- `tracks/wave2_true_prime_rigidity/` — Track G: Unit-Bounded Roughness Phase Transition (Theorem G1c) & Selberg Multiplicative Symmetry Uniqueness.
- `tracks/wave2_explicit_grh_bounds/` — Track H: Explicit Post-GRH Exceptional Set Framework & Bonferroni Pre-Sieved GRH Chen Optimization.
- `tracks/wave2_harman_lp_duality/` — Track I: Harman Vector-Sieve Primal–Dual LP Certificate ($\liminf D_{1,2}(N)/K_N \ge 0.7357783007$) & Narrow-Window Critical Bilinear Thresholds.
- `lean/ChenBonferroniGRH/` & `tracks/wave3_chen_further_push/` — Track J: Lean 4.36.0 Formalization & Push of Explicit GRH Chen Threshold to $\log N \ge 50{,}000$ ($\log\log N \ge 10.82$).
- `lean/ExceptionalSetGRH/` — Track K: Lean 4.36.0 Formalization & 449,474× Sharpening of All-$X$ GRH Exceptional Set Bound $E_{\mathbb{P}}(X) \le 4.859\sqrt{X}(\log X)^3$ ($\forall X \ge 4$).
- `lean/RigidityAndVariational/` — Track L: Unconditional Lean 4.36.0 Proofs of Selberg Uniqueness, 91D Rational $LDL^{\mathsf T}$ Certificate, Schur Gap, and Rademacher Annihilation (104 theorems).
- `tracks/wave3_kloosterman_gl2_attack/` — Track M: $GL(2)$ Kuznetsov / Deshouillers–Iwaniec Spectral Attack & Critical-Block Vaughan Type-I Elimination.
- `lean/UnitBoundedRigidity/` — Track O: Unconditional Lean 4.36.0 Proof of Selberg $\Lambda^2$ Sieve Minimum $1/G$, $|\lambda_d^*|\le 1$, and Theorem G1c (84 theorems).
- `lean/LinnikGoldbach/` & `tracks/wave4_linnik_goldbach_push/` — Track P: Lean 4.36.0 Proof of `linnik_goldbach_six_powers`, Correction of Platt–Trudgian (2014) $C_2 R_0$ Constant, and Signed 5-Power Ratio $< 0.983669$ (15 theorems).
- `lean/GaussKloostermanDuality/` — Track Q: Unconditional Lean 4.36.0 Proofs of Cyclotomic Phase Ring, Vaughan's Identity, Kluyver–Ramanujan, Gauss `(F4)/(F13)/(F14)`, and Kloosterman `(M5)/(M15)` & Completion (219 theorems).
- `lean/HarmanSieveLP/` & `tracks/wave3_critical_bilinear_threshold/` — Track N: Critical Bilinear Exponent Bracket $\frac{119}{262} \le a_* \le \frac{58}{127}$ & Unconditional Lean 4.36.0 Proofs of Weak LP Duality, Bidirectional Joint Parity Witness, and Chen Constant Certificate (16 theorems).
- `lean/ShortIntervalGoldbach/` — Track R: Lean 4.36.0 Formalization of Explicit Centered Short-Interval Goldbach Bound $E(X; H) \le \frac{243}{10} X^{3/2}(\log X)^3 / H$ via Block-Averaged Divisor Tail Absorption (30 theorems).
- `lean/ChenSubTenGRH/` & `tracks/wave4_chen_sub10_push/` — Track S: Breaking Below $\log\log N = 10$ to $\log N \ge 10{,}777$ ($\log\log N \ge 9.28517$) with Lean 4.36.0 Formalization (35 theorems).
- `lean/MixedTermFordGRH/` & `tracks/wave5_z1_ford_grh_push/` — Track T: Unconditional Sharp Endpoint Bound $|\sum Z_1(q)| \ll N \frac{N}{\varphi(N)} (\log N)^{-\delta_0}(\log\log N)^{\delta_0-1}$ + GRH Root-Mean-Square $O(X^{3/4}\log^2 X)$ + Pure-Std Dedekind-Complete Real Saddle-Point Proof in Lean 4.36.0 (77 declarations).

## Wave 5 Strategic Focus: 100% Pure `1+1` Strong Binary Goldbach ($N = p_1 + p_2$)
All active research from Wave 5 onward targets **exclusively** the $1+1$ Strong Binary Goldbach Conjecture ($N = p_1 + p_2$, two true primes, zero almost-prime or power-of-2 surrogates).
