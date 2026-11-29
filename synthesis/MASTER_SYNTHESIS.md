# 二元哥德巴赫猜想多波次前沿攻关总报告（双体制：GRH 体制 vs. 无条件体制）

**研究总指挥**：Gemini 4 Carbon  
**核心推演与形式化引擎**：`gpt-6.2-astra` (`reasoningEffort = max`)  
**形式化验证工具链**：Lean 4.36.0 + `leanchecker --fresh`（零外部依赖、零 `sorry`、零自定义 `axiom`、零 `native_decide`）

---

## 一、 核心结论总览

1. **为什么单凭 RH + 全模数 Dirichlet GRH 仍不足以直接推出二元哥德巴赫猜想？**
   - **定理 6（[zero_explicit_bridge/THEOREMS.md](../tracks/zero_explicit_bridge/THEOREMS.md)）**：在**纯真素数支撑**上构造对偶 Rademacher 补偿权 $0 \le F_N \le 2\vartheta_0$，使目标偶数 $N$ 处卷积 $(F_N * F_N)(N) = 0$，但同时在**全体模数 $q \ge 1$ 算术级数、全体 Dirichlet 特征**上服从亚 GRH 误差界，并在**任意有限阶 Gowers $U^s$ 范数**下与素数不可区分。
   - **定理 G1c（[wave2_true_prime_rigidity/THEOREMS.md](../tracks/wave2_true_prime_rigidity/THEOREMS.md)，Lean 形式化于 [`UnitBoundedRigidity`](../lean/UnitBoundedRigidity/)）**：无条件证明上述因子 $2$ 严格不可压缩——一旦限制 $0 \le F(n) \le \log n$ 并通过 $\le \sqrt{N}$ 的非本原特征检验，Selberg $\Lambda^2$ 二次型强制 $0 \le R_{\mathbb{P}}(N) - R_{F_{\mathbb{P}}}(N) \ll \frac{\mathfrak{S}(N)N}{\log\log N}$。

2. **GRH 体制下的显式定量纪录与 Lean 4 证明**：
   - **全区间与中心短区间例外集上界**：证明对一切实数 $X \ge 4$，不可表偶数个数满足
     $$E_{\mathbb{P}}(X) \le 4.859\,\sqrt{X}(\log X)^3$$
     （较初版显式常数缩小 **449,474 倍**，形式化于 [`ExceptionalSetGRH`](../lean/ExceptionalSetGRH/)）；对中心短区间 $|p_i - n| \le H$（$X\ge 4\times 10^{18},\;\sqrt{X}\log^3 X \le H \le X/4$），证明
     $$E(X; H) \le \frac{243}{10}\,\frac{X^{3/2}(\log X)^3}{H}$$
     （块内约数尾项零损失吸收，形式化于 [`ShortIntervalGoldbach`](../lean/ShortIntervalGoldbach/)）。
   - **显式陈氏定理（$N = p + P_2$）**：将 Bordignon–Starichkova (2024) 的 GRH 充分条件 $\log\log N \ge 14$ 先后推进至 $\log N \ge 50{,}000$（[`ChenBonferroniGRH`](../lean/ChenBonferroniGRH/)）与 **$\log N \ge 10{,}777$（$\log\log N \ge 9.28517 < 10$）**（形式化于 [`ChenSubTenGRH`](../lean/ChenSubTenGRH/)）。
   - **Linnik–Goldbach 二次幂补项**：在 [`LinnikGoldbach`](../lean/LinnikGoldbach/) 中完成 $r=6$ 归约定理 `linnik_goldbach_six_powers` 的 Lean 4 证明；发现并严格修正 Platt–Trudgian (2014, p. 55) 所引常数 $C_2 R_0 = 1.2784421041$ 偏小的误差（真实区间 $[1.27851366,\,1.27884126]$）；结合带符号联合小弧估计给出五幂判据比值 **$< 0.983669 < 1$**（[wave4_linnik_goldbach_push/THEOREMS.md](../tracks/wave4_linnik_goldbach_push/THEOREMS.md)）。

3. **无条件谱分析、Kloosterman 对偶与变分/线性规划对偶**：
   - **平滑 $\delta$-展开与单零点项消去**：无条件证明 $|\sum_{q\le\sqrt{N}} Z_1(q)| \ll N(\log N)^{-\delta}$（$\delta < 0.0860713\dots$），并在临界模数块 $q\sim\sqrt{N}$ 上消去两项 Vaughan Type-I 贡献至 $O_A(N^{-A})$（[wave2_spectral_large_sieve](../tracks/wave2_spectral_large_sieve/THEOREMS.md)、[wave3_kloosterman_gl2_attack](../tracks/wave3_kloosterman_gl2_attack/THEOREMS.md)）。
   - **Gauss–Kloosterman 对偶全套无条件形式化**：在 [`GaussKloostermanDuality`](../lean/GaussKloostermanDuality/)（219 条定理）中构造特征零具体分圆相位环，证明 Vaughan 恒等式、Kluyver–Ramanujan 公式、Gauss 分解 `(F4)/(F13)/(F14)` 及 Kloosterman 完成公式。
   - **二维耦合 Maynard–Tao 变分极限与 Harman 线性规划对偶**：证明 $\sup M_2(F) = \frac{1}{1-W_L(1/e)} = 1.385933275998\dots$ 及 91 维有理 $LDL^{\mathsf T}$ 核证书（[`RigidityAndVariational`](../lean/RigidityAndVariational/)，104 条定理）；证明无条件陈氏表示下界常数 $\liminf_{2\mid N} D_{1,2}(N)/K_N \ge 0.7357783007$ 并将窄窗口双线性临界指数夹在 $\frac{119}{262} \le a_* \le \frac{58}{127}$（[`HarmanSieveLP`](../lean/HarmanSieveLP/)，16 条定理）。

---

## 二、 Waves 1–4 战线与 Lean 4 包完整索引

| 战线 | 数学文稿 | 计算脚本与证书 | 对应 Lean 4 包（公开定理数） |
|---|---|---|---|
| **Track A** | [THEOREMS.md](../tracks/analytic_rh_circle/THEOREMS.md) | [circle_experiment.py](../tracks/analytic_rh_circle/circle_experiment.py) · [results.json](../tracks/analytic_rh_circle/results.json) | — |
| **Track B** | [THEOREMS.md](../tracks/sieve_parity_chen/THEOREMS.md) | [sieve_experiment.py](../tracks/sieve_parity_chen/sieve_experiment.py) · [results.json](../tracks/sieve_parity_chen/results.json) | — |
| **Track D** | [THEOREMS.md](../tracks/zero_explicit_bridge/THEOREMS.md) | [zero_bridge.py](../tracks/zero_explicit_bridge/zero_bridge.py) · [results.json](../tracks/zero_explicit_bridge/results.json) | [`RigidityAndVariational`](../lean/RigidityAndVariational/)（104） |
| **Track E** | [THEOREMS.md](../tracks/frontier_attack/THEOREMS.md) | [frontier_lab.py](../tracks/frontier_attack/frontier_lab.py) · [results.json](../tracks/frontier_attack/results.json) | [`RigidityAndVariational`](../lean/RigidityAndVariational/)（104） |
| **Track F / T** | [Wave 5](../tracks/wave5_z1_ford_grh_push/THEOREMS.md) · [Wave 2](../tracks/wave2_spectral_large_sieve/THEOREMS.md) | [z1_ford_lab.py](../tracks/wave5_z1_ford_grh_push/z1_ford_lab.py) · [results.json](../tracks/wave5_z1_ford_grh_push/results.json) | [`MixedTermFordGRH`](../lean/MixedTermFordGRH/)（77） · [`GaussKloostermanDuality`](../lean/GaussKloostermanDuality/)（219） |
| **Track G** | [THEOREMS.md](../tracks/wave2_true_prime_rigidity/THEOREMS.md) | [rigidity_lab.py](../tracks/wave2_true_prime_rigidity/rigidity_lab.py) · [results.json](../tracks/wave2_true_prime_rigidity/results.json) | [`UnitBoundedRigidity`](../lean/UnitBoundedRigidity/)（84） |
| **Track H / K** | [SHARPENED_H1.md](../lean/ExceptionalSetGRH/SHARPENED_H1.md) · [THEOREMS.md](../tracks/wave2_explicit_grh_bounds/THEOREMS.md) | [optimize_h1.py](../lean/ExceptionalSetGRH/optimize_h1.py) · [results.json](../lean/ExceptionalSetGRH/results.json) | [`ExceptionalSetGRH`](../lean/ExceptionalSetGRH/)（19） |
| **Track I / N** | [THEOREMS.md](../tracks/wave3_critical_bilinear_threshold/THEOREMS.md) · [Wave 2](../tracks/wave2_harman_lp_duality/THEOREMS.md) | [critical_threshold.py](../tracks/wave3_critical_bilinear_threshold/critical_threshold.py) · [results.json](../tracks/wave3_critical_bilinear_threshold/results.json) | [`HarmanSieveLP`](../lean/HarmanSieveLP/)（16） |
| **Track J / S** | [Sub-10](../tracks/wave4_chen_sub10_push/THEOREMS.md) · [Sub-11](../tracks/wave3_chen_further_push/THEOREMS.md) | [sub10_chen.py](../tracks/wave4_chen_sub10_push/sub10_chen.py) · [results.json](../tracks/wave4_chen_sub10_push/results.json) | [`ChenSubTenGRH`](../lean/ChenSubTenGRH/)（35） · [`ChenBonferroniGRH`](../lean/ChenBonferroniGRH/)（28） |
| **Track M / Q** | [THEOREMS.md](../tracks/wave3_kloosterman_gl2_attack/THEOREMS.md) | [kloosterman_lab.py](../tracks/wave3_kloosterman_gl2_attack/kloosterman_lab.py) · [results.json](../tracks/wave3_kloosterman_gl2_attack/results.json) | [`GaussKloostermanDuality`](../lean/GaussKloostermanDuality/)（219） |
| **Track P** | [THEOREMS.md](../tracks/wave4_linnik_goldbach_push/THEOREMS.md) | [linnik_push.py](../tracks/wave4_linnik_goldbach_push/linnik_push.py) · [results.json](../tracks/wave4_linnik_goldbach_push/results.json) | [`LinnikGoldbach`](../lean/LinnikGoldbach/)（15） |
| **Track R** | [SHORT_INTERVAL_GRH.md](../lean/ShortIntervalGoldbach/SHORT_INTERVAL_GRH.md) | [optimize_short.py](../lean/ShortIntervalGoldbach/optimize_short.py) · [results.json](../lean/ShortIntervalGoldbach/results.json) | [`ShortIntervalGoldbach`](../lean/ShortIntervalGoldbach/)（30） |
