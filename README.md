<p align="center">
  <img src="assets/icon.svg" width="72" height="72" alt="Goldbach Conjecture Frontier">
</p>

<h1 align="center">Goldbach's Conjecture — Frontier Analytic, Sieve & Lean 4 Formalization</h1>

<p align="center">
  <strong>双体制哥德巴赫猜想前沿研究与零 <code>sorry</code> Lean 4.36.0 形式化证明仓库</strong><br>
  <em>Regime I: Conditional on RH + Dirichlet GRH · Regime II: Unconditional (RH-Free)</em>
</p>

---

## Overview / 项目概览

本仓库汇集了对**二元哥德巴赫猜想**（每个偶数 $N \ge 4$ 可表为两素数之和 $N = p_1 + p_2$）在**广义黎曼猜想（Dirichlet GRH）体制**与**完全无条件体制**下的系统性解析数论、筛法对偶、真素数刚性反例与 **Lean 4.36.0 纯内核形式化证明**。

所有形式化包均在 **Lean 4.36.0（仅依赖 `Std`/`Init`，个别包绑定同版本 `Mathlib v4.36.0`）** 下构建，并满足最高可信度审计标准：
- **`0` `sorry`、`0` `admit`、`0` 自定义 `axiom`、`0` `native_decide`**；
- 每个包均配备自动公理审计模块 `VerifyAxioms.lean`（所有公开定理仅依赖 Lean 标准内核公理 `[propext, Classical.choice, Quot.sound]`）；
- 全部模块均通过独立内核重放校验器 `lake env leanchecker --fresh` 复核。

---

## Key Mathematical Results / 核心数学成果

### 1. 显式 GRH 定理与世界纪录推进（Regime I: Under Dirichlet GRH）

| 问题与定理 | 先前文献基准 | 本仓库推进结果 | 论文级推导与证书 | Lean 4 形式化包 |
|---|---|---|---|---|
| **全区间 1+1 素数和短间隙锐常数** $(x, x + C_*(\ln x)^2] \cap (\mathbb{P}+\mathbb{P}) \ne \emptyset$ | RH 下渐近 $O((\log x)^2)$（Kaniecki / Dudek–Gourdon，无全范围最优常数） | **全局精确最优常数 $C_* = \frac{2}{(\ln 2)^2} \in [4.162737962011,\,4.162737962012]$**（$\forall x\ge 2^{60}$ 达 $C=4$；结合 $4\times 10^{18}$ 有限验证在 $x=2$ 处取到下界 $4=2+2$） | [THEOREMS.md](tracks/wave5_1plus1_short_gap_rh/THEOREMS.md) · [optimize_short_gap.py](tracks/wave5_1plus1_short_gap_rh/optimize_short_gap.py) | [`lean/ShortGap1Plus1RH`](lean/ShortGap1Plus1RH/)（133 条声明 / 267 条内核审计定理） |
| **零点对相关显式对数幂 1+1 例外集** $E_{\mathbb{P}}(Y)$（GRH + $\mathrm{DPC}_4(1)$） | Languasco–Perelli 定性 $O_\varepsilon(X^\varepsilon)$ 及无显式常数的对数幂陈述 | **$E_{\mathbb{P}}(2X)-E_{\mathbb{P}}(X) \le \frac{7143424}{9}(\log X)^9,\quad E_{\mathbb{P}}(Y) \le \frac{14286848}{9}(\log Y)^{10}$**（保留跨特征零点交叉项，修正文献天真对角近似） | [THEOREMS.md](tracks/wave5_1plus1_zero_correlations/THEOREMS.md) · [zero_correlation_lab.py](tracks/wave5_1plus1_zero_correlations/zero_correlation_lab.py) | [`lean/ZeroCorrelation1Plus1`](lean/ZeroCorrelation1Plus1/)（38 条声明） |
| **全区间例外集上界** $E_{\mathbb{P}}(X)$（$\forall X \ge 4$，仅用 GRH） | 渐近 $O(\sqrt{X}\log^3 X)$；本项目的初版显式常数 $2{,}183{,}995$ | **$E_{\mathbb{P}}(X) \le 4.859\,\sqrt{X}(\log X)^3$**（缩小 **449,474 倍**，结合 $4\times 10^{18}$ 有限验证覆盖全体实数 $X\ge 4$） | [SHARPENED_H1.md](lean/ExceptionalSetGRH/SHARPENED_H1.md) · [optimize_h1.py](lean/ExceptionalSetGRH/optimize_h1.py) | [`lean/ExceptionalSetGRH`](lean/ExceptionalSetGRH/)（19 条定理） |
| **中心短区间例外集上界** $E(X; H)$（$|p_i - n| \le H$） | 仅渐近 $O(X^{3/2}(\log X)^3 / H)$，无显式常数 | **$E(X; H) \le \frac{243}{10}\,\frac{X^{3/2}(\log X)^3}{H}$**（$\forall X\ge 4\times 10^{18},\;\sqrt{X}\log^3 X \le H \le X/4$，块内平均约数尾项 $(7+10\log T)\tau(2n)/T$ 零损失吸收） | [SHORT_INTERVAL_GRH.md](lean/ShortIntervalGoldbach/SHORT_INTERVAL_GRH.md) · [optimize_short.py](lean/ShortIntervalGoldbach/optimize_short.py) | [`lean/ShortIntervalGoldbach`](lean/ShortIntervalGoldbach/)（30 条定理） |
| **显式 GRH 陈氏定理**（$N = p + P_2$）充分阈值 | Bordignon–Starichkova (2024)：$\log\log N \ge 14$（约 $5.22\times 10^5$ 位十进制数） | **$\log N \ge 10{,}777$**（即 **$\log\log N \ge 9.28517 < 10$**，约 $4{,}681$ 位十进制数；纯 Schoenfeld 界亦达 $\log N \ge 15{,}262$） | [THEOREMS.md](tracks/wave4_chen_sub10_push/THEOREMS.md) · [sub10_chen.py](tracks/wave4_chen_sub10_push/sub10_chen.py) | [`lean/ChenSubTenGRH`](lean/ChenSubTenGRH/)（35 条定理） · [`lean/ChenBonferroniGRH`](lean/ChenBonferroniGRH/)（28 条定理） |
| **Linnik–Goldbach 定理**（$N = p_1 + p_2 + \sum_{i=1}^r 2^{\nu_i}$） | GRH 下 $r=7$（Pintz–Ruzsa / Platt–Trudgian）；Li–Liu (2026) $r=5$ | **Lean 4 完整证明 $r=6$ 归约定理**；给出带符号联合小弧五幂判据比值 **$< 0.983669 < 1$**；**发现并修正 Platt–Trudgian (2014, p. 55) 常数误差**（原文 $C_2 R_0 = 1.2784421041$ 严格小于正项部分和，真实区间 $[1.27851366,\,1.27884126]$） | [THEOREMS.md](tracks/wave4_linnik_goldbach_push/THEOREMS.md) · [linnik_push.py](tracks/wave4_linnik_goldbach_push/linnik_push.py) | [`lean/LinnikGoldbach`](lean/LinnikGoldbach/)（15 条定理） |

### 2. 无条件结构刚性、障碍反例与变分/谱理论（Regime II: Unconditional）

1. **真素数支撑 Rademacher 对偶湮灭反例（定理 6）与 1-有界刚性相变（定理 G1c）**：
   - 在**严格真素数支撑**上构造非负权 $0 \le F_N \le 2\vartheta_0$，使目标偶数处卷积恒为零 $(F_N * F_N)(N) = 0$，但同时在**全体模数 $q\ge 1$ 算术级数、全体 Dirichlet 特征和**上服从亚 GRH 误差界，并在**任意有限阶 Gowers $U^s$ 范数**下与素数不可区分（解释了为何单凭 GRH 平方根误差黑箱 + Green–Tao 转移原理无法直接推出二元哥德巴赫）。
   - **定理 G1c** 无条件证明反例中的因子 $2$ 不可压缩：一旦恢复自然素数上界 $0 \le F(n) \le \log n$ 并检验 $\le \sqrt{N}$ 的非本原特征，Selberg $\Lambda^2$ 上界筛强制 $0 \le R_{\mathbb{P}}(N) - R_{F_{\mathbb{P}}}(N) \ll \frac{\mathfrak{S}(N)N}{\log\log N}$（见 [`lean/UnitBoundedRigidity`](lean/UnitBoundedRigidity/)，84 条定理）。
   - **奇 Kronecker–Jacobi 乘法对径模型（Track AA3）**：对 $N = 2D$（$D \equiv 3 \pmod 4$ 无平方因子奇数，含素数中点与 $D = 3r$ 合数中点），由真实 $GL(1)$ 特征构造真素数支撑模型 $F_D = (\chi_{0,D} + \chi_D)\Lambda$，严格证明 $(F_D * F_D)(2D) \equiv 0$、混合卷积 $(\Lambda * (\chi_D\Lambda))(2D) \equiv 0$；在 GRH 下其对全部 $q \le \sqrt{N}$ 服从完全相同的逐模上界 $|Z_2^F(q)| \ll \sqrt{N}\log^2 N$ 且 $\sum_{q\le\sqrt{N}} Z_1^F(q) = o(N)$，但纯双零点项跨模数相干累加出负主项 $-\mathfrak{S}(N)I_w N$——严格证明跨模数平方根抵消必须依赖 **1-有界性**或**低导子 $d_\chi \le \sqrt{N}$ 谱纯度**（见 [THEOREMS.md](tracks/wave7_1plus1_kronecker_antipodal/THEOREMS.md) 与 [`lean/KroneckerAntipodal1Plus1`](lean/KroneckerAntipodal1Plus1/)，76 条声明 / 283 条内核审计定理）。
   - **Siegel 零点下的逐点 `1+1` 强哥德巴赫定理与精确消去同余类（Track AC2 & Track AD1）**：完整刻画任意基本判别式 $D$（$r=|D|$）下异常平方奇异级数比 $K(N;\chi) = -1$ 的充要同余条件 $r^*\mid N,\;u\mid N,\;\delta + e_3 + N/u \equiv 1 \pmod 2$（发现偶特征在 $D=28,N=14$ 与 $D=21,N=14$ 处亦消去主项、奇特征在 $D=-20,N=10$ 处反而加倍主项的精确现象，证明偶特征覆盖全区间当且仅当 $\gcd(r,6)=1$）；在 [Track AD1](tracks/wave10_1plus1_universal_siegel_window/THEOREMS.md) 与 [`lean/UniversalSiegelWindow1Plus1`](lean/UniversalSiegelWindow1Plus1/)（82 条声明 / 177 条内核审计定理）中将逐点下界 $R_{1,1}(N) \ge \frac{N\mathfrak{S}(N)}{3\log^2 N} > 0$ 从固定幂窗口扩展至**指数发散窗口 $[r^{20}, r^{\varepsilon_0 H/\log^6 H}]$**（固定筛参数后正性更延伸至 $r^{\varepsilon_* H}$），并在消去类 `(1)` 上证明立方根粗糙代换 $(\chi*\log)$ 的**精确分裂素因子重数公式 $= 1 + \text{合数端点数}$**（剔除平方与零权对后，重数 $=1$ 当且仅当两端皆为真素数；参见 [`lean/SiegelZeroGoldbach1Plus1`](lean/SiegelZeroGoldbach1Plus1/)，80 条声明 / 510 条内核审计定理）。
2. **二维耦合 Maynard–Tao 变分极限与 Selberg 乘法对称唯一性**：
   - 严格证明二维耦合二次筛变分泛函的连续上确界 $\sup M_2(F) = \frac{1}{1 - W_L(1/e)} = 1.385933275998194\dots$（GRH 下双素数指标上限 $0.346483 < 1$），并在 Lean 4 中完成 12 次多项式 **91 维有理 $L D L^{\mathsf T}$ 核证书**、Type-II 双线性增广 Schur 补判据及 Selberg 对称唯一性的无条件证明（见 [`lean/RigidityAndVariational`](lean/RigidityAndVariational/)，104 条定理）。
3. **无次弧平滑 $\delta$-展开、混合项 $Z_1(q)$ 无条件消去与 Gauss–Kloosterman 对偶**：
   - 建立 $Q=\sqrt{N}$ 处无次弧平滑 $\delta$-展开与导子互反律 $1+|\gamma| \lesssim 1+\sqrt{N}/q$；利用 Ford 除数重分配**无条件证明**单零点混合项
     $$\left|\sum_{q\le\sqrt{N}} Z_1(q)\right| \ll N \cdot \frac{N}{\varphi(N)} (\log N)^{-\delta_0} (\log\log N)^{\delta_0-1} \qquad (\delta_0 = 1 - \tfrac{1+\ln\ln 2}{\ln 2} = 0.086071332\dots),$$
     对全体偶数一致为 $O(N(\frac{\log\log N}{\log N})^{\delta_0})$，且在 $N \in (X, 2X]$ 均方根意义下于 GRH 下降至 $O(X^{3/4}\log^2 X)$（见 [`lean/MixedTermFordGRH`](lean/MixedTermFordGRH/)，77 条声明，自建 Cauchy 实数完备有序域与自然对数证明连续鞍点最优性与 $\delta_0$ 精度界；[THEOREMS.md](tracks/wave5_z1_ford_grh_push/THEOREMS.md)）；
   - 在 [`lean/GaussKloostermanDuality`](lean/GaussKloostermanDuality/)（219 条定理）中构造特征零具体分圆相位环，无条件形式化证明 Vaughan 恒等式、Kluyver–Ramanujan 公式、三 Gauss 和坍缩 `(F4)/(F13)/(F14)`（含 $N=512,d=1,\ell=3 \implies -1/4$ 内核符号验证）以及 Kloosterman 非单位提升 `(M5)` 与完成公式；
   - 在 [Track M](tracks/wave3_kloosterman_gl2_attack/THEOREMS.md) 中消去临界模数块 $q\sim\sqrt{N}$ 上的两项 Vaughan Type-I 贡献至 $O_A(N^{-A})$，并结合 $GL(2)$ Kuznetsov 迹公式排除小参数 Kim–Sarnak 损失；
   - 在 [Track Y1](tracks/wave5_1plus1_dispersion_deligne/THEOREMS.md) 与 [`lean/SpectralDispersion1Plus1`](lean/SpectralDispersion1Plus1/)（113 条声明）中完成无互素限制 Kloosterman 重组 `(Y1)`、BFI 弥散 + Poisson 完全三变量相关和 $\mathcal{K}_q$ 的精确穿孔射影直线 Weil/Deligne 界 $4p^{3/2}$ 与退化纤维分类，建立从双线性 Kloosterman 弥散判据直达 **1+1 强二元哥德巴赫猜想**的端到端形式化桥；
   - 在 [Track AA1](tracks/wave7_1plus1_kuznetsov_kloosterman/THEOREMS.md) 与 [`lean/KuznetsovKloosterman1Plus1`](lean/KuznetsovKloosterman1Plus1/)（265 条声明 / 784 条内核审计定理）中证明临界模数 $q \ge 2\eta\sqrt{N}$ 上 DFI 负支核 $h_- \equiv 0$（精确 $\beta=0$ 分离与互补因子分解 $R_w = \mathcal{L}_+ - \mathcal{C}_{\mathrm{off}}$），并通过仅对 $m$ 作保符号跨模数弥散将均衡块自配对对角指数从 $1$ 压降至 $3/4$（互素异模零频严格为零、可逆非零频率归一化幅值恒为 $1$；高水平 $b_1\ge N^\delta$ 谱大筛指数降至 $1-\delta/2$）；
   - 在 [Track AB1](tracks/wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md) 与 [`lean/LowFreqKuznetsovRH1Plus1`](lean/LowFreqKuznetsovRH1Plus1/)（227 条声明 / 614 条内核审计定理）中结合高水平 $b_1 \ge N^{59/256}$ 无条件谱大筛与低水平 $u$ 先行分离，在**普通 $\zeta$-RH** 下证明整个低频 Kuznetsov 切片（$g \le N^{1/256},\;|s|db/Q \le N^{1/256}$）取得显式幂次节省 **$O_\varepsilon(N^{231/256+\varepsilon})$（$\kappa = 25/256$）**；同时证明高频区 $P \gg Z$ 全纯谱快速衰减，并将全部剩余振荡精确定位到实 Maaß 驻相脊 $2|\tau_f| = y\sqrt{(2\pi P)^2 \mp Z^2}$；
   - 在 [Track AC1](tracks/wave9_1plus1_maass_ridge_extension/THEOREMS.md) 与 [`lean/MaassRidgeExtension1Plus1`](lean/MaassRidgeExtension1Plus1/)（250 条声明 / 980 条内核审计定理）中通过驻相后精确乘法扭转分离与几何重求和，在**仅假设普通 $\zeta$-RH**（或 $\zeta$-RH + 尖点 $GL(2)$-GRH 谱侧估计，完整处理旧形式与 Eisenstein 极点余项）下将 Maaß 脊逐点幂次节省从 $N^{1/256}$ 推进至 **$P = |s|du/D \le N^{1/8 - \eta}$**（$p < v/2$）；并证明固定尺度中心临界顶块与高速脊投影在目标区间均方根（RMS）意义下于 Dirichlet GRH（或次弧四阶矩假设）下坍缩至 **$O_\varepsilon(Y^{3/4+\varepsilon})$**（单位边 $u\asymp\sqrt{Y}$ 处**无条件**达 $O_\varepsilon(Y^{1/2+\varepsilon})$）；
   - 在 [Track AD2](tracks/wave10_1plus1_topedge_duality/THEOREMS.md) 与 [`lean/TopEdgeAdditiveDuality1Plus1`](lean/TopEdgeAdditiveDuality1Plus1/)（**326 条声明 / 1,242 条内核审计声明，782 条定理**）中构造顶块素数模 $q\mid u$ 处未中心化左端平方范数下界 $\gg N^2/\log N$（证否简单二进求和 $1/(gb)$ 得 $G^{-1}$ 的猜想），同时**无条件逐点消去**小公因子区补全零频 $s=0$ 至 $O(N\exp(-c(\log N)^{3/5}(\log\log N)^{-1/5}))$（$\zeta$-RH 下达显式幂次节省 $O_\varepsilon(N^{453/512+\varepsilon})$）、**无条件消去** $v'$ 的全部高次素数幂贡献至 $O_\varepsilon(N^{1+\varepsilon}V^{-1/4})$、证明大素数 $v'>q$ 强制水平整除 $gk\mid a$ 并将 $\zeta$-RH 速度窗口扩大至 $p < \alpha/2$，以及无条件消去大公因子尾项的右端主特征投影至 $O_\varepsilon(N^{1+\varepsilon}/G)$；
   - 在 [Track AE3](tracks/wave11_1plus1_centered_tail_cancellation/THEOREMS.md) 与 [`lean/CenteredTailCancellation1Plus1`](lean/CenteredTailCancellation1Plus1/)（**347 条声明 / 1,334 条内核审计声明，867 条定理**）中将临界块直接 Type-I 无条件消去至 $O_A(N^{-A})$ 后把奇异级数极点 $M_q = \frac{\mu(q)}{\varphi(q)}NJ$ 精确转移至大公因子尾项 $F_q - M_q$：**彻底消除 `AD2` 素数模范数下界障碍**，证明临界**素数模**带符号中心尾项在**仅假设普通 $\zeta$-RH** 下逐点取得幂次节省 **$O_\varepsilon(N^{1-v/2+\varepsilon}) = O_\varepsilon(N^{113/128+\varepsilon})$**（**无条件**对任意 $B>2$ 达 $O_B(N/\log^B N) = o(N/\log^2 N)$）；在**合数模** $q=kp$ 上证否 $k>U$ 非零主项猜想（$N=24576,q=143$ 处精确为 $0$，全支无条件 $O_\varepsilon(N^\varepsilon)$），发现 $G<k\le U$ 处 $r=1$ 异常项与 $g=k,r=p$ 补全零频 $s=0$ 主项**精确反号抵消**，并在 Dirichlet GRH 下将全部中心大公因子尾项逐点压缩至 **$O_\varepsilon(N^{1-v/4+\varepsilon}) = O_\varepsilon(N^{241/256+\varepsilon})$**；
   - 在 [Track AF2](tracks/wave12_1plus1_grand_kuznetsov_reduction/THEOREMS.md) 与 [`lean/GrandKuznetsovGoldbach1Plus1`](lean/GrandKuznetsovGoldbach1Plus1/)（**283 条声明 / 1,120 条内核审计声明，768 条定理**）中完成**战线 I 跨模数拼接与单一驻相脊归约**：通过精确非对称/对称重组恒等式 $2\psi_q m_q + (1-\psi_q)m_q = m_q + \psi_q m_q$ **闭合 `AE3` 右端极点修正**（无权全范围混合项直接对接 `Track T` 无条件界，小模数项与双零点项无需全局核傅里叶分离即达 $O(N/\log^2 N)$）；证明十二项分解账本中除高速实驻相谱和 $R_{\mathrm{all}}(N)$ 外的全部十一项在 Dirichlet GRH 下逐点为 $o(\mathfrak{S}(N)I_w N)$（幂次行联合节省上确界精确为 $29/1280$，同时定出展开高层带 $177/128$ 上包络障碍），从而将全部充分大偶数的 `1+1` 强哥德巴赫猜想归约为单一单侧下界 $R_{\mathrm{all}}(N) \ge -(1-\kappa)\mathfrak{S}(N)I_w N$（违反该下界的例外偶数个数不超过 $O_{w,\varepsilon}((1-\kappa)^{-2}Y^{1/2+\varepsilon})$）；
   - 在 [Track AH1](tracks/wave14_1plus1_retained_level_reduction/THEOREMS.md) 与 [`lean/RetainedLevelGoldbach1Plus1`](lean/RetainedLevelGoldbach1Plus1/)（**311 条声明 / 1,149 条内核审计声明，27 个模块，741 条定理**）中**彻底攻克 `AF2` 遗留的高层快速谱脊逐点与均方根分离难题**：改用保留外部单位 $(hd,r)=1$ 的水平展开 $\sum_{k\mid(r,b)}\mu(k)$，发现**非单位补全傅里叶湮灭恒等式**——对一切 $k>1,\;k\mid(b,r)$，同余 $v_0\equiv db\pmod r$ 无单位解，从而完整速度求和严格恒为零，使完整快速高层脊精确化归为自身零频与慢频之和的负值！在 $\beta_*=3/8,\;p_*=7/64$ 下**无条件证明**
     $$|R_{\ge}^{\mathrm{ret}}(N)| \ll_\varepsilon N^{87/128+\varepsilon},\qquad \sum_{\substack{Y\le N\le 2Y\\2\mid N}}|R_{\ge}^{\mathrm{ret}}(N)|^2 \ll_\varepsilon Y^{47/32+\varepsilon},$$
     即快速高层对固定主项余量**零例外消去**；同时在单速度区间上由长素数 $gk\mid a$ 消除 `AF2` 的 $177/128$ 见证（降至 $21/16$，且全体 $p_s < z_\ell+1/4$ 即达 $N^{5/8-\eta}$ 获无条件逐点幂次节省），并在 Dirichlet GRH 下补齐低层独立二阶矩 $\sum_{N\in[Y,2Y]}|R_<^{\mathrm{ret}}(N)|^2 \ll_\varepsilon Y^{5/2+\varepsilon}$，**将全部充分大偶数的 `1+1` 强哥德巴赫猜想完全归约为纯低层（$k < N^{3/8}$）驻相谱脊单侧下界 $R_<^{\mathrm{ret}}(N) \ge -(1-\kappa)\mathfrak{S}(N)I_w N$**；
   - 在 [Track AA2](tracks/wave7_1plus1_montgomery_vaughan/THEOREMS.md) 与 [`lean/MontgomeryVaughan1Plus1`](lean/MontgomeryVaughan1Plus1/)（86 条声明 / 611 条内核审计定理）中建立**完全无条件且可有效计算**的 Montgomery–Vaughan 真素数 `1+1` 例外集幂次节省 $E_{\mathbb{P}}(X) \ll_{\mathrm{eff}} X^{45347/45348}$（$\varpi = 1/15116,\;\eta = 1/30232,\;\delta = 1/45348$），内核验证导子整除 $24$ 的全部 7 个实本原特征在 $[1/2,1]$ 正值证书、奇异级数 $2/3$ 均匀余量（含 $8\mid r,\,n\equiv 2\pmod 4$ 处精确归零）与有效 Page–Deuring–Heilbronn 三分支聚合；
   - 在 [Track AB2](tracks/wave8_1plus1_twozone_zerodensity/THEOREMS.md) 与 [`lean/TwoZoneZeroDensity1Plus1`](lean/TwoZoneZeroDensity1Plus1/)（113 条声明 / 664 条内核审计定理）中通过导子相关高度截断将主弧宽度提升近 $3$ 倍至 $\varpi = 1/5275$，将**无条件可有效计算**的真素数 `1+1` 例外集上界推进至 **$E_{\mathbb{P}}(X) \ll_{\mathrm{eff}} X^{10550/10551}$**（配合 Siegel 定理为 $X^{5275/5276}$），并构造近 $1$ 零点质量反例严格证明无约束全族绝对求和在宽主弧下无法单凭密度指数突破 $O(1)$ 余量；
   - 在 [Track AC3](tracks/wave9_1plus1_character_quotient_exceptional/THEOREMS.md) 与 [`lean/CharacterQuotientExceptional1Plus1`](lean/CharacterQuotientExceptional1Plus1/)（113 条声明 / 378 条内核审计定理）中结合 Pintz 显式公式导子分组、Maynard 单模数有效零点和界与 Jutila 有效零点排斥估计，将**无条件且有效可计算**的真素数 `1+1` 例外集上界一举推进至 **$E_{\mathbb{P}}(X) \ll_{\varepsilon,\mathrm{eff}} X^{16/17 + \varepsilon}$（具体固定有效指数 $0.942$）**；同时逐引理审计证明 Li (2000) 的 $0.914$ 证明在内部引理 2 与式 (5.14) 已依赖无效 Siegel 零点间隙而无法仅在末步替换，并给出全周期角色商 Gram 正交恒等式（对角元 $q\varphi(q)$、非对角元 $0$）及模 $3$ 带权窗口 $O(X)$ 交叉项反例；
   - 在 [Track AE1](tracks/wave11_1plus1_effective_sub092/THEOREMS.md) 与 [`lean/ConductorWeightedEffective1Plus1`](lean/ConductorWeightedEffective1Plus1/)（76 条声明 / 277 条内核审计定理）中同时开发奇异级数导子比 $[r,d]/(r,d)$ 的双重增益（以 $d/(r,d)$ 压制大导子零点密度计数、以 $r/(r,d)$ 抵消提升至公模数的 Jutila 排斥损耗，并结合正则交叉项 $W^2$ 平方收益），将**无条件且有效可计算**的真素数 `1+1` 例外集上界进一步推进至 **$E_{\mathbb{P}}(X) \ll_{\varepsilon,\mathrm{eff}} X^{12/13 + \varepsilon}$（具体固定有效指数 $231/250 = 0.924$）**；
   - 在 [Track AF4](tracks/wave12_1plus1_effective_sub0914/THEOREMS.md) 与 [`lean/SubLiEffectiveGoldbach1Plus1`](lean/SubLiEffectiveGoldbach1Plus1/)（79 条声明 / 278 条内核审计声明）中构造 Jordan 欧拉函数 $\ell^2$ 单位向量 Gram 嵌入 $\langle e_d,e_h\rangle = m(h,d)^{-t}$，对两项实槽线性误差实施 $|\xi|\le P^s/Y$（$|\gamma|\le 16P^s$）高度截断，结合 Pintz 零点密度与 $K(\theta)=3(2+3\theta)/8$ 有效排斥并完整补证 $k\mid q$ 受限特征族在 $\operatorname{Re}\rho=4/5$ 端点的无对数密度引理，将**无条件且有效可计算**的真素数 `1+1` 例外集推进至 **$E_{\mathbb{P}}(Z) \ll_{\varepsilon,\mathrm{eff}} Z^{129713/146881 + \varepsilon}$（固定有效指数 $221/250 = 0.884$）**，有效超越洪泽（Li 2000）的 $0.914$ 无效纪录；
   - 在 [Track AG4](tracks/wave13_1plus1_effective_sub0879/THEOREMS.md) 与 [`lean/SubLuEffectiveGoldbach1Plus1`](lean/SubLuEffectiveGoldbach1Plus1/)（**116 条声明 / 352 条内核审计声明，9 个模块**）中建立基于逐模特征列正交性的正则平方对角估计 $\sqrt{F(v)I(v)}$（在 Pintz 密度带精确抵消导子箱指数 $\alpha$ 给出 $C_P(v)=\frac{3}{2(1-4v)}$，将近零点分支宽度需求压降至 $800/207 < 387/100$），并以阻尼常数 **$M = 31/4 = 7.75$** 重新严格区间复算 Maynard 固定模数矩形零点和（23 个区间最大有理上界 `996629/1000000 < 1`），从而在**完全不使用无效 Siegel 定理**的前提下证出**无条件固定有效指数上界**
     $$E_{\mathbb{P}}(Z) \le C\, Z^{27/31} \qquad \left(\frac{27}{31} = 0.87096774\dots < 0.879\right),$$
     **正式以纯有效常数超越卢文超（Lu 2010, *J. Number Theory* 130）著名的 $0.879$ 无效纪录**，同时将高 $\theta$ 短区间有效幂次节省扩展至全部 $\theta > 287/387 \approx 0.7416$（如 $E(X,\lfloor X^{3/4}\rfloor)\ll_{\mathrm{eff}} X^{373/500}$）；
   - 在 [Track AE2](tracks/wave11_1plus1_powersaving_short/THEOREMS.md) 与 [`lean/PowerSavingShort1Plus1`](lean/PowerSavingShort1Plus1/)（68 条声明 / 282 条内核审计声明）中**严格证出窄弧原始素数和幂次节省与准黎曼猜想的逆向等价障碍**（利用 Thorner–Zaman 零点探测器证明：在窄多项式模弧 $\|\beta-a/q\|\le P/(qY)$ 外对原始短素数和建立一致幂次节省将直接推出 $\zeta(s)$ 存在固定宽度无零带 $\operatorname{Re}s > 1-\eta'$）；同时由 Chen–Gupta–Li 混合 $30/13$ 零点密度界证明 $\theta=19/100<1/5$ 处紧带多项式导子零点和达 $O(X^{-1/12000})$，并通过显式算术级数局部化覆盖给出**无条件有效短区间幂次节省 $E(X, X^\theta) \ll_{\theta,\mathrm{eff}} X^{\theta - (\theta-5/6)/16}$**（$\theta=9/10$ 时达 $O_{\mathrm{eff}}(X^{43/48})$）及异常导子块上界 $24HX^{-a}+1$；
   - 在 [Track AF3](tracks/wave12_1plus1_widearc_powersaving_short/THEOREMS.md) 与 [`lean/WideArcPowerSaving1Plus1`](lean/WideArcPowerSaving1Plus1/)（110 条声明 / 471 条内核审计声明）中采用宽频小分母主弧 $\|\alpha-a/q\|\le 1/(qQ_0)$ 彻底绕开 `AE2` 零点探测器障碍，建立三档**显式可计算的无条件有效短区间 `1+1` 幂次节省率**，将 `AE2` 的 $5/6$ 门槛一路压降至 **$\theta > 1/3$**（$\theta>4/5$ 由 `AE1` 精确局部化达 $\min\{2(5\theta-4)/25,(4\theta-3)/13\}$；$\theta>1/2$ 由纯初等 Vaughan 短窗估计达 $\min\{(\theta-1/2)/2,1/48000\}$；$\theta>1/3$ 结合外环带符号傅里叶二阶导数抵消与 Mikawa 局部均方估计达 $\min\{(\theta-1/3)/2,1/96000\}$），并合流 Pintz 定理给出带线性排斥因子 $(1-\beta_1)\log(QT)$ 的有效零点密度指数 **$189/88+\varepsilon$**；
   - 在 [Track AG3](tracks/wave13_1plus1_twoscale_subquarter_short/THEOREMS.md) 与 [`lean/TwoScaleSubQuarter1Plus1`](lean/TwoScaleSubQuarter1Plus1/)（66 条声明 / 240 条内核审计声明）中引入不等尺度双素数和（$Y=X^y,\;y=3/4+3a/2$ 与平移长加数槽），在外围弧上结合空间卷积曲率下界 $|\phi''|\gg\Xi/Y$、参数依赖内缘截断 $u_1\le\omega/100$ 与 Montgomery 条带精确非正平方恒等式，**将显式可计算的无条件有效短区间真素数 `1+1` 幂次节省进一步从 $1/3$ 压破至 $\theta > 1/4$**（$E(X,\lfloor X^\theta\rfloor)\ll_{a,\mathrm{eff}} X^{\theta - a/160000000000}$，$a=\min(\theta-1/4,1/12)$；如 $\theta=13/50=0.26 < 7/24$），**正式超越 Languasco (2004) 已发表的 $7/24+7d_0$ 有效门槛**，并严格证明临界线 $u_2=1/2$ 处 $1-\theta < y < 3\theta$ 定出双尺度曲率 + Mikawa 方法的精确边界 $\theta = 1/4$；
   - 在 [Track AB3](tracks/wave8_1plus1_guth_maynard_short/THEOREMS.md) 与 [`lean/GuthMaynardShort1Plus1`](lean/GuthMaynardShort1Plus1/)（63 条声明 / 350 条内核审计定理）中将 Guth–Maynard (2024) $30/13$ 零点密度界推广至多对数导子特征族 $q \le (\log X)^B$：**无条件**将受限加数短区间 `1+1` 渐近公式门槛从 Perelli–Pintz 的 $7/36$ 先压降至 **$17/90$**，再结合 Matomäki–Radziwiłł–Tao 局部次弧估计一举压降至 **$\theta > 68/495 = 0.13737\dots$**（中心短加数主弧门槛达 $17/30$，配合 2026 次弧界无条件覆盖 $\theta > 3/5$）；
   - 在 [Track AC4](tracks/wave9_1plus1_asymmetric_harman_short/THEOREMS.md) 与 [`lean/AsymmetricHarmanShort1Plus1`](lean/AsymmetricHarmanShort1Plus1/)（82 条声明 / 318 条内核审计定理）中通过单侧负筛权与非负真素数权的非对称 Bessel–Parseval 耦合（严格避免对称 $(\rho^-*\rho^-)$ 在 $N=770,[380,388]$ 处将两合数误计为正的反例），结合 Alweiss–Luo 定理 2.3 与 MRT 命题 3.4 **无条件**将受限二进加数短区间真素数 `1+1` 存在门槛从 $68/495$ 进一步推进至 **$\theta > 7/55 = 0.12727\dots$**（无加数位置限制时 Grimmelt 已达 $7/120$）；同时将中心短加数覆盖至 $\theta \ge 4/7$，并在 Lean 内核中证出 Baker–Harman 原始三因子分解在一切 $1/2 \le t < 4/7$（如 $71/125 > 17/30$）处的六子积越界障碍；
   - 在 [Track AD4](tracks/wave10_1plus1_centered_buchstab_17over30/THEOREMS.md) 与 [`lean/BuchstabCenteredShort1Plus1`](lean/BuchstabCenteredShort1Plus1/)（**380 条声明 / 872 条内核审计定理**）中构造**同时满足远小弧与小分母窄中间弧段估计的单一统一四步 Buchstab 下筛权**（含 8,113 个树节点、9,834 个联合弧见证与有理密度正性下界证书 $\ge \frac{1622969911}{125000000000} > \frac{1}{80}$、门槛低至 $11333/20000 < 17/30$），结合 Guth–Maynard 主弧渐近式**无条件突破 Baker–Harman (1998) 保持 28 年的 $\theta \ge 4/7 = 0.5714\dots$ 中心短加数 `1+1` 纪录，推进至全部 $\theta > 17/30 = 0.5666\dots$**（$|p-N/2|,\,|q-N/2|\le \lfloor X^\theta\rfloor$）；
   - 在 [Track AE4](tracks/wave11_1plus1_centered_minorant_frontier/THEOREMS.md) 与 [`lean/DeepBuchstabMinorant1Plus1`](lean/DeepBuchstabMinorant1Plus1/)（**1,248 条声明 / 2,498 条内核审计声明，55 个模块**）中引入 Jutila 移位四阶矩自由变量检验（实际激活 620 个微观筛项，且在 Lean 内核中穷举证出显式盒上全部 4,096 种普通分组均失效），将**统一共弧 Buchstab 下筛权突破 $9/16 = 0.5625$ 压降至 $s_0 = 337/600 = 9/16 - 1/1200$**（28,567 个叶节点、66,590 个见证、正主弧系数 $c_* = 474729883/10^{11}$）；同时在有限循环群上用 Rudin–Shapiro 包构造达到不等宽全局 Bessel 损失 $(H_2/H_1)L^{2-2J}$ 的锐利见证，并反向证明实际多对数 Goldbach 主弧投影核排除多项式宽度比下的同阶爆炸；
   - 在 [Track AG1](tracks/wave13_1plus1_unconditional_sub916_centered/THEOREMS.md) 与 [`lean/UnconditionalSub916Centered1Plus1`](lean/UnconditionalSub916Centered1Plus1/)（**1,432 条声明 / 3,015 条内核审计声明，112 个模块**）中将 83,146 叶深层 Buchstab 下筛权证书（根损失 `0.995556184977 < 1`，主弧系数 $c_1 = 4443815023 / (2\times 10^{12})$）与 Alweiss–Luo (2018) / Grimmelt (2022) 单侧短区间算术级数下界（$21/40 = 0.525$）及 $W$-trick 偶阶矩集中不等式融合，彻底绕开 $17/30$ 原始素数主弧零点密度墙，**完全无条件突破 $9/16 = 0.5625$ 壁垒至一切 $8419/15000 \le \theta < 1$（$8419/15000 = 0.561266\dots = 337/600 - 1/2500$，含两个端点 $8419/15000$ 与 $9/16$），证明每个窗口 $(X, X+\lfloor X^\theta\rfloor]$ 内除 $O_{A,\theta}(H/\log^A X)$ 个偶数外，其余偶数均拥有 $\gg_\theta H/\log^2 X$ 个距 $N/2$ 不超过 $H$ 的有序真素数 `1+1` 表示**；
   - 在 [Track AF1](tracks/wave12_1plus1_vector_sieve_short/THEOREMS.md) 与 [`lean/VectorSieveShort1Plus1`](lean/VectorSieveShort1Plus1/)（**111 条声明 / 497 条内核审计声明**）中建立素数平方稀疏扰动四权向量筛分解 $l*s - u*t = a*\nu - e*(s+t)$（密度余量 $\ge 51/2000000$，在 $N=770$ 反例处精确给 $-5 < 0$）以及基于 $W$-trick 与高阶矩单素数消去的**单侧算术级数传递引理**，**无条件证明在已发表输入下 $\theta > 7/120$（结合 Li 预印本定理 3 达 $\theta > 13/225 = 0.05777\dots$）的短窗口 $(X, X+X^\theta]$ 内几乎全部偶数在公共小加数区间 $(Y,2Y]$ 上拥有 $\gg Y/\log^2 X$ 个真素数 `1+1` 表示**；
   - 在 [Track Y5](tracks/wave5_1plus1_ramanujan_circle/THEOREMS.md) 与 [`lean/RamanujanFourier1Plus1`](lean/RamanujanFourier1Plus1/)（168 条声明）中建立精确分圆环离散圆法恒等式、分母加权 Ramanujan–Fourier 平均与高次素数幂精确剥离，给出无连续分析截断的真素数 `1+1` 存在判据；
   - 在 [Track Z1](tracks/wave6_1plus1_goldston_majorant/THEOREMS.md)（及 [RMS.md](tracks/wave6_1plus1_goldston_majorant/RMS.md)）与 [`lean/TruncatedGoldston1Plus1`](lean/TruncatedGoldston1Plus1/)（36 条声明）中证明逐点截断除数等价定理 $N = p + q \iff E_R(N) > P_N - A_R(N)$，发现 $A_R = 2(\Lambda*\Lambda_R) - (\Lambda_R*\Lambda_R)$ 中两项一维截断误差在 GRH 下精确抵消至 $O_\varepsilon(N^{1-\delta+\varepsilon})$，并给出上筛系数 $\kappa(2-\kappa)$ 在 $\kappa=2$ 处的精确零点；
   - 在 [Track Z2](tracks/wave6_1plus1_transference_obstruction/THEOREMS.md) 与 [`lean/TransferenceThreshold1Plus1`](lean/TransferenceThreshold1Plus1/)（73 条声明）中构造反射对径反例族（去中点精确半密度 $1/2$、满足一切 $p>2$ 傅里叶限制估计但二元表示恒为零；含中点且前 $W$ 阶原特征傅里叶系数归零时极小值精确为 $(1-\frac{1}{2W})^2$），并证明逐点混合卷积超半阈值定理 $(f*f)(N) \ge 2(f*\nu)(N) - (\nu*\nu)(N)$ 与真素数 `1+1` 转移充分判据。
4. **Harman 向量筛线性规划对偶证书与窄窗口双线性临界指数**：
   - 利用线性规划对偶证书与 Runbo Li 的十条向量筛输入，无条件证明陈氏表示下界常数 $\liminf_{2\mid N} D_{1,2}(N)/K_N \ge 0.7357783007$（有理证书 $7357783/10000000$）；
   - 对 $\vartheta_I = 1/2$ 下的窄窗口 $[a, 1/2]$ Type-II 双线性判据，通过分片对偶价格 + 四因子保素数搬运将临界相变点严格夹在 **$\frac{119}{262} \le a_* \le \frac{58}{127}$**（即 $[0.45419847,\,0.45669291]$，区间宽度缩小 **92.46%**）；并在 [`lean/HarmanSieveLP`](lean/HarmanSieveLP/)（16 条定理）中完成有限弱对偶、双向联合奇偶见证 $J_{\lambda\kappa}$ 与陈氏常数证书的形式化证明（[THEOREMS.md](tracks/wave3_critical_bilinear_threshold/THEOREMS.md)）；
   - 在 [Track Y3](tracks/wave5_1plus1_bilinear_phase_diagram/THEOREMS.md) 与 [`lean/BilinearParityBreak1Plus1`](lean/BilinearParityBreak1Plus1/)（179 条声明）中完成十格双线性相图与真素数 `1+1` 算术归约，**推翻“一维与二维双线性破奇偶阈值普遍等价”的猜想**：证明在 $\vartheta_I = 4/7$、窗口 $[29/100, 31/100]$ 处一维极小值为 $0$，而双向条件耦合二维 `1+1` 极小值严格为正 $\frac{54439}{102400} > 0$，并给出十格模型下等价成立的充要条件；
   - 在 [Track AA4](tracks/wave7_1plus1_buchstab_switching/THEOREMS.md) 与 [`lean/BuchstabSwitching1Plus1`](lean/BuchstabSwitching1Plus1/)（57 条声明 / 150 条内核审计定理）中建立 $z > N^{1/3}$ 处精确两步粗数/半素数分解与双换筛恒等式 $(a*a)(N) = (a*r)(N) - (r*b)(N) + (b*b)(N) = (r*r)(N) - 2(r*b)(N) + (b*b)(N)$，证明在 GEH 极限下连续区间 $1/3 < \gamma < 1/2$ 上两筛界精确同为 $2I(\gamma) = 2\ln\frac{1-\gamma}{\gamma}$（净差恒为零），从而将 `1+1` 强哥德巴赫猜想归约为半素数对下界 $\mathcal{Q}_{2,2} \ge c_0 W_N$ 或粗数对下界 $(r*r)(N) \ge (4I + \eta) W_N$（启发式余量精确为正平方 $(1-I)^2 \ge (1-\ln 2)^2 \approx 0.094159$）；
   - 在 [Track AB4](tracks/wave8_1plus1_rough_chowla_duality/THEOREMS.md) 与 [`lean/RoughChowlaGoldbach1Plus1`](lean/RoughChowlaGoldbach1Plus1/)（59 条声明 / 174 条内核审计定理）中引入粗数 Liouville 函数 $\lambda r = -a + b$，证明精确主恒等式 $4(a*a)(N) = 2((a*r)-(r*b)) + (r*r)(N) + ((\lambda r)*(\lambda r))(N)$：利用 Motohashi 无条件双线性卷积筛界 $r*b \le (4I + o(1))W_N$，证明无需 GEH/RH，在临界指数 $\gamma > \frac{1}{1+e^{2-\sqrt{3}}} = 0.4334106344\dots$（$I < 2-\sqrt{3}$）上仅凭 $rr + ss > 8IW_N$ 即可提取两真素数，并证明若两渐近式的例外集提升至 $O(X^{1-\delta})$ 将直接排除任意高质量 Siegel 零点；
   - 在 [Track AD3](tracks/wave10_1plus1_golden_rough_chowla/THEOREMS.md) 与 [`lean/GoldenRoughChowla1Plus1`](lean/GoldenRoughChowla1Plus1/)（115 条声明 / 294 条内核审计定理）中建立**对任意截断 $z \ge 2$ 成立的全阶奇偶分裂 Rough–Chowla 恒等式** $4(a*a) = 3(r*r) + (s*s) - 4(r*B_{\mathrm{even}}) - 8(r*B_{\mathrm{odd}}) + 8(B_{\mathrm{even}}*B_{\mathrm{odd}}) + 4(B_{\mathrm{odd}}*B_{\mathrm{odd}})$，证明三类对称锥线性规划极值可达性，将无条件 Motohashi BV 门槛从 `AB4` 的 $2-\sqrt{3}$ 大幅推进至**黄金比例平方根 $I_2(\gamma) < \frac{3-\sqrt{5}}{2} = \phi^{-2}$（即 $\gamma > \gamma_\phi = \frac{1}{1+e^{(3-\sqrt{5})/2}} = 0.4056528067\dots$）**；同时证明三素因子积的无条件 $\vartheta=1/2$ 分布界 $r*b_3 \le (4I_3+o(1))W_N$，揭示全阶奇偶粗数质量满足 Rosser–Iwaniec 线性筛微分差分方程，并定出全模型相变下限 $\gamma_0 = 1/u_0 = 0.2115592060\dots$；
   - 在 [Track AG2](tracks/wave13_1plus1_subgolden_rough_chowla/THEOREMS.md) 与 [`lean/SubGoldenRoughChowla1Plus1`](lean/SubGoldenRoughChowla1Plus1/)（**163 条声明 / 495 条内核审计声明**）中突破 $\vartheta=1/2$ 平方根分布壁垒，严格审计文献中对移动余数 $a=N$ 一致成立的双线性弥散输入：**仅用 Maynard (2025) 已发表命题 5.3** 即无条件将 Rough–Chowla 门槛压破 $0.4$ 至 **$(0.3995915010887,\,0.3995915010888)$**；直接应用 Lichtman 预印本命题 5.2 推进至 **$(0.3854165758129,\,0.3854165758130)$**；再对特定上筛权支撑证明一致有效水平 **$5/9$** 后进一步压降至 **$(0.3784387898592,\,0.3784387898593) < 11/29$**（$\gamma=11/29$ 处正余量 $>0.005327$），同时证明 $b_2*b_2$ 无条件有限换筛积分界及四次根区间 $[1/4,1/3]$ 在 $3/5$ 水平下无正余量的精确边界。

---

## Verified Lean 4.36.0 Packages / 已验证形式化包索引（46 包 · 8,151 Source Declarations）

每个包均为独立 Lake 工程（`leanprover/lean4:v4.36.0`）：

| Lean 4 包路径 | 源码声明数 | 核心形式化定理 | `sorry` / 自定义 `axiom` / `native_decide` |
|---|---:|---|---|
| [`lean/UnconditionalSub916Centered1Plus1`](lean/UnconditionalSub916Centered1Plus1/) | **1,432** | 83,146 叶深层 Buchstab 下筛权核校验（$\theta\ge 8419/15000 < 9/16$）、$W$-trick 偶阶矩欧拉积集中界与无条件亚 $9/16$ 中心真素数 `1+1` 重数定理 | `0 / 0 / 0` |
| [`lean/DeepBuchstabMinorant1Plus1`](lean/DeepBuchstabMinorant1Plus1/) | **1,248** | 突破 $9/16$ 统一 Buchstab 下筛权（$s_0=337/600$，28,567 叶/66,590 见证）、4,096 普通分组失效核证明、Rudin–Shapiro 不等宽包锐见证与多对数弧投影上界 | `0 / 0 / 0` |
| [`lean/BuchstabCenteredShort1Plus1`](lean/BuchstabCenteredShort1Plus1/) | **380** | 四步 Buchstab 下筛权逐点不等式、8,113 叶/9,834 联合弧见证核校验器、有理密度下界 $>1/80$（门槛 $11333/20000<17/30$）与中心 `1+1` 提取定理 | `0 / 0 / 0` |
| [`lean/CenteredTailCancellation1Plus1`](lean/CenteredTailCancellation1Plus1/) | **347** | 受限光滑除数指示与非无平方因子归零、素数模折叠分解与极点转移双恒等式、中心尾项预算及全偶数 `1+1` 强哥德巴赫定理 | `0 / 0 / 0` |
| [`lean/TopEdgeAdditiveDuality1Plus1`](lean/TopEdgeAdditiveDuality1Plus1/) | **326** | 单位纤维精确计数、素数模未中心化下界反例、长素因子水平约束 $gk\mid a$、$s=0$ 与高次幂剥离及双路径 `1+1` 强哥德巴赫定理 | `0 / 0 / 0` |
| [`lean/RetainedLevelGoldbach1Plus1`](lean/RetainedLevelGoldbach1Plus1/) | **311** | 保留单位水平重组与非单位补全傅里叶湮灭（快速高层无条件 $N^{87/128+\varepsilon}$ / 均方 $Y^{47/32+\varepsilon}$）、单带 $21/16$ 锐角及纯低层脊 `1+1` 强哥德巴赫归约 | `0 / 0 / 0` |
| [`lean/GrandKuznetsovGoldbach1Plus1`](lean/GrandKuznetsovGoldbach1Plus1/) | **283** | 小/临界模数非对称极点拼接闭合恒等式、十二行物理分解账本、有理线性规划锐上确界 $29/1280$ 与单一驻相脊 `1+1` 强哥德巴赫归约及例外集定理 | `0 / 0 / 0` |
| [`lean/KuznetsovKloosterman1Plus1`](lean/KuznetsovKloosterman1Plus1/) | **265** | DFI 临界模数负支核归零与互补因子恒等式、保符号跨模数最小公倍数补全 $\mathcal{K}_{p,r}$、互素单相位分解与 `1+1` 强哥德巴赫形式化桥 | `0 / 0 / 0` |
| [`lean/MaassRidgeExtension1Plus1`](lean/MaassRidgeExtension1Plus1/) | **250** | 驻相后单位边与几何重求和水平曲面（推进至 $P\le N^{1/8-\eta}$）、有限目标 Gram/Bessel 均方根坍缩与 `1+1` 强哥德巴赫余脊桥 | `0 / 0 / 0` |
| [`lean/LowFreqKuznetsovRH1Plus1`](lean/LowFreqKuznetsovRH1Plus1/) | **227** | 同时互素 Möbius 掩码消去、$\zeta$-RH 低频 Kuznetsov 幂次节省证书（$\kappa=25/256$）、高频全纯谱衰减与实 Maaß 驻相脊 `1+1` 归约 | `0 / 0 / 0` |
| [`lean/GaussKloostermanDuality`](lean/GaussKloostermanDuality/) | **219** | 特征零分圆相位环 `exists_faithful_phase`、Vaughan 恒等式、`kluyver_ramanujan_eq`、Gauss 分解 `trackF_F4`/`F13`/`F14`、Kloosterman 完成公式 | `0 / 0 / 0` |
| [`lean/BilinearParityBreak1Plus1`](lean/BilinearParityBreak1Plus1/) | **179** | 十格双线性相图充要判据、$\vartheta_I=4/7$ 一维 $0$ vs 二维 $\frac{54439}{102400}$ 严格分离证书与真素数 `1+1` 算术归约 | `0 / 0 / 0` |
| [`lean/RamanujanFourier1Plus1`](lean/RamanujanFourier1Plus1/) | **168** | 分圆迹精确离散圆法恒等式、Ramanujan–Fourier 分母加权平均、`true_prime_1plus1_of_discrete_circle_positivity` | `0 / 0 / 0` |
| [`lean/SubGoldenRoughChowla1Plus1`](lean/SubGoldenRoughChowla1Plus1/) | **163** | 移动余数 $a=N$ 双线性弥散水平剖面、有理 Darboux 求积严格隔离（推进至 $0.39959$ 与 $0.37844 < 11/29$）及真素数 `1+1` 提取定理 | `0 / 0 / 0` |
| [`lean/ShortGap1Plus1RH`](lean/ShortGap1Plus1RH/) | **133** | 素数矩配对方差不等式、56 格对称有理网格证书、$x=2$ 最优性下界与 `every_short_interval_contains_1plus1_goldbach_of_moments`（$C_* = 2/(\ln 2)^2$） | `0 / 0 / 0` |
| [`lean/SubLuEffectiveGoldbach1Plus1`](lean/SubLuEffectiveGoldbach1Plus1/) | **116** | 特征列正交对角不等式、$M=31/4$ 二十三格有理指数零点和证书、无条件固定有效例外集 $E_{\mathbb{P}}(Z)\le CZ^{27/31}$（$0.870967\dots$，超越 Lu $0.879$）与 $\theta>287/387$ 短区间传递定理 | `0 / 0 / 0` |
| [`lean/GoldenRoughChowla1Plus1`](lean/GoldenRoughChowla1Plus1/) | **115** | 任意截断全阶奇偶分裂 Rough–Chowla 恒等式 `all_order_identity`、三类锥极值见证、黄金比例阈值严格有理隔离与 `1+1` 提取定理 | `0 / 0 / 0` |
| [`lean/SpectralDispersion1Plus1`](lean/SpectralDispersion1Plus1/) | **113** | Kloosterman 重组 `(Y1)`、有限弥散与移位相关恒等式 `(Y6)`、素数幂剥离与 `typeII_kloosterman_bound_implies_strong_goldbach_1plus1` | `0 / 0 / 0` |
| [`lean/CharacterQuotientExceptional1Plus1`](lean/CharacterQuotientExceptional1Plus1/) | **113** | 全周期角色商正交定理 `gauss_orthogonality`、本原乘积导子判据、双误差转移与无条件有效例外集证书 $E_{\mathbb{P}}(Y)\ll_{\mathrm{eff}} Y^{0.942}$（渐近 $16/17+\varepsilon$） | `0 / 0 / 0` |
| [`lean/TwoZoneZeroDensity1Plus1`](lean/TwoZoneZeroDensity1Plus1/) | **113** | 导子相关三区零点密度预算、`joint_box_certificate`（最小整数 $5275$）与无条件有效上界 $E_{\mathbb{P}}(X)\ll_{\mathrm{eff}} X^{10550/10551}$ | `0 / 0 / 0` |
| [`lean/VectorSieveShort1Plus1`](lean/VectorSieveShort1Plus1/) | **111** | 四权向量筛恒等式与 $N=770$ 反例核证明、双项局部 Bessel–Parseval 界、高阶矩单素数关联倾斜界及 $\theta>7/120$（及 $13/225$）二进重数真素数 `1+1` 定理 | `0 / 0 / 0` |
| [`lean/WideArcPowerSaving1Plus1`](lean/WideArcPowerSaving1Plus1/) | **110** | 宽弧 Farey 不交与分母二分、有限滑窗 Parseval 不等式、线性排斥因子比较及 $\theta>1/3,1/2,4/5$ 三档显式有效短区间 `1+1` 幂次节省定理 | `0 / 0 / 0` |
| [`lean/RigidityAndVariational`](lean/RigidityAndVariational/) | **104** | Selberg 对称唯一性、91 维有理 $LDL^{\mathsf T}$ 变分上界证书、Type-II Schur 补判据、Rademacher 对偶湮灭 | `0 / 0 / 0` |
| [`lean/MontgomeryVaughan1Plus1`](lean/MontgomeryVaughan1Plus1/) | **86** | 导子 $\mid 24$ 实特征正值证书、奇异级数 $2/3$ 均匀余量、有效三分支二分与无条件幂次节省 $E_{\mathbb{P}}(X)\ll_{\mathrm{eff}} X^{45347/45348}$ | `0 / 0 / 0` |
| [`lean/UnitBoundedRigidity`](lean/UnitBoundedRigidity/) | **84** | Selberg $\Lambda^2$ 二次型精确极小值 $1/G$ 与 $|\lambda_d^*|\le 1$、双筛条件概率、定理 G1c `optimal_sieve_goldbach_preservation` | `0 / 0 / 0` |
| [`lean/AsymmetricHarmanShort1Plus1`](lean/AsymmetricHarmanShort1Plus1/) | **82** | 非对称筛权传递与对称平方反例、局部化非对称 Bessel–Parseval 界、Baker–Harman 六子积越界障碍证书与 $\theta > 7/55$ 无条件短区间真素数 `1+1` 定理 | `0 / 0 / 0` |
| [`lean/UniversalSiegelWindow1Plus1`](lean/UniversalSiegelWindow1Plus1/) | **82** | 发散 Siegel 窗口 $[r^{20}, r^{\varepsilon_0 H/\log^6 H}]$ 逐点真素数 `1+1` 定理、消去类分裂素因子重数公式 `parity_lock_multiplicity` 与全窗口条件提取定理 | `0 / 0 / 0` |
| [`lean/SiegelZeroGoldbach1Plus1`](lean/SiegelZeroGoldbach1Plus1/) | **80** | 带符号奇异级数完整消去同余判据（含 $D=28,-20$ 反例）、$\gcd(r,6)=1$ 全区间覆盖充要定理与 Siegel 零点下逐点 `1+1` 强哥德巴赫定理 | `0 / 0 / 0` |
| [`lean/SubLiEffectiveGoldbach1Plus1`](lean/SubLiEffectiveGoldbach1Plus1/) | **79** | 互素分组导子 $\gcd$ 恒等式、双区向量混合不等式、受限检测器端点证书与无条件有效例外集 $E_{\mathbb{P}}(Z)\ll_{\mathrm{eff}} Z^{221/250}$（渐近 $129713/146881+\varepsilon < 0.884$，超越 Li $0.914$） | `0 / 0 / 0` |
| [`lean/MixedTermFordGRH`](lean/MixedTermFordGRH/) | **77** | 光滑/粗糙唯一分解、除数重排 `F7` 与居中 Ramanujan 恒等式 `F5`、完备 Cauchy 实数上 Ford 连续鞍点最优性与 $0.0860713<\delta_0<0.0860714$ | `0 / 0 / 0` |
| [`lean/ConductorWeightedEffective1Plus1`](lean/ConductorWeightedEffective1Plus1/) | **76** | 素数幂单位约化核嵌套导子整除、$[r,d]/(r,d)$ 双因子加权调度与无条件有效例外集证书 $E_{\mathbb{P}}(Y)\ll_{\mathrm{eff}} Y^{231/250}$（$0.924$，渐近 $12/13+\varepsilon$） | `0 / 0 / 0` |
| [`lean/KroneckerAntipodal1Plus1`](lean/KroneckerAntipodal1Plus1/) | **76** | 乘法对径特征逆刚性定理与模 14 反例、奇 Jacobi 模型零二元卷积与混合项归零、低导子谱下界推 `1+1` 强哥德巴赫桥 | `0 / 0 / 0` |
| [`lean/TransferenceThreshold1Plus1`](lean/TransferenceThreshold1Plus1/) | **73** | 对径半密度反例、Rudin–Shapiro/Walsh 傅里叶平坦模型、混合卷积下界 $(f*f)\ge 2(f*\nu)-(\nu*\nu)$ 与超半密度真素数 `1+1` 定理 | `0 / 0 / 0` |
| [`lean/PowerSavingShort1Plus1`](lean/PowerSavingShort1Plus1/) | **68** | 精确窗口倍数计数与端点余量、对称局部傅里叶 Bessel 界、显式算术级数局部化覆盖（$\theta=9/10$ 达 $X^{43/48}$）与探测器尺度证书 | `0 / 0 / 0` |
| [`lean/TwoScaleSubQuarter1Plus1`](lean/TwoScaleSubQuarter1Plus1/) | **66** | 双尺度实零点正性下界、Montgomery 条带精确平方恒等式、临界线 $1/4$ 紧边界证书与 $\theta>1/4$（破 $7/24$）显式有效短区间 `1+1` 幂次节省定理 | `0 / 0 / 0` |
| [`lean/GuthMaynardShort1Plus1`](lean/GuthMaynardShort1Plus1/) | **63** | Ingham–Guth–Maynard $30/13$ 上确界证书、$17/30$ 中心短加数与 **$68/495$** 受限短区间无条件真素数 `1+1` 定理 | `0 / 0 / 0` |
| [`lean/RoughChowlaGoldbach1Plus1`](lean/RoughChowlaGoldbach1Plus1/) | **59** | 粗数 Liouville 主恒等式 $4aa = 2(ar-rb) + rr + ss$、无条件 $2-\sqrt{3}$ 二次阈值证书与几乎全部目标均方定理 | `0 / 0 / 0` |
| [`lean/BuchstabSwitching1Plus1`](lean/BuchstabSwitching1Plus1/) | **57** | 立方根粗数/半素数精确二分、双换筛恒等式、GEH 奇偶守恒与 $\mathcal{Q}_{2,2}$ / $(1-I)^2$ 两条 `1+1` 强哥德巴赫桥 | `0 / 0 / 0` |
| [`lean/ZeroCorrelation1Plus1`](lean/ZeroCorrelation1Plus1/) | **38** | 主次弧预算组合、素数幂剥离与显式对数十次幂 1+1 例外集上界（$\frac{14286848}{9}(\log Y)^{10}$） | `0 / 0 / 0` |
| [`lean/TruncatedGoldston1Plus1`](lean/TruncatedGoldston1Plus1/) | **36** | 残差自卷积恒等式 $R = A_R + E_R$、高次素数幂权重上界、真素数 `1+1` 逐点充要判据与 $\kappa(2-\kappa)$ 临界上筛不等式 | `0 / 0 / 0` |
| [`lean/ChenSubTenGRH`](lean/ChenSubTenGRH/) | **35** | 二倍区间归纳余量 `uniform_margin`、模数预算精确下限 `previous_level_fails`（$10776$ 失效）、`chen_theorem_sub_ten`（$\log N \ge 10{,}777$，$\log\log N \ge 9.28517$） | `0 / 0 / 0` |
| [`lean/ShortIntervalGoldbach`](lean/ShortIntervalGoldbach/) | **30** | 块覆盖聚合、块内约数和 `block_divisor_mass`、显式中心短区间上界 `short_goldbach_explicit`（$\frac{243}{10}X^{3/2}L^3/H$） | `0 / 0 / 0` |
| [`lean/ChenBonferroniGRH`](lean/ChenBonferroniGRH/) | **28** | Bonferroni 乘积余项界与反例、预筛误差转移、有理中点求积、`chen_theorem_above_threshold`（覆盖 $\log\log N \ge 10.82$） | `0 / 0 / 0` |
| [`lean/ExceptionalSetGRH`](lean/ExceptionalSetGRH/) | **19** | 有限例外集 Bessel 归约、任意实数几何步比求和、`goldbach_exceptional_set_explicit`（$4.859\sqrt{X}\log^3 X$） | `0 / 0 / 0` |
| [`lean/HarmanSieveLP`](lean/HarmanSieveLP/) | **16** | 有限线性规划弱对偶、任意 $L$ 双向联合奇偶见证 `Parity.bidirectional`、陈氏常数证书 `Chen.chen_lower`（$0.7357783$） | `0 / 0 / 0` |
| [`lean/LinnikGoldbach`](lean/LinnikGoldbach/) | **15** | 对合 Cauchy 二阶矩正性、`eight`/`seven`/`six_certificate`、`linnik_goldbach_six_powers` | `0 / 0 / 0` |
| **合计（已归档 46 包）** | **8,151** | 全部仅依赖 `[propext, Classical.choice, Quot.sound]` | **`0 / 0 / 0`** |

### One-Command Verification / 一键编译与独立内核复核

安装 [`elan`](https://github.com/leanprover/elan) 后（自动读取各包 `lean-toolchain` 中的 `leanprover/lean4:v4.36.0`），可在仓库根目录执行：

```bash
for pkg in UnconditionalSub916Centered1Plus1 DeepBuchstabMinorant1Plus1 BuchstabCenteredShort1Plus1 CenteredTailCancellation1Plus1 TopEdgeAdditiveDuality1Plus1 RetainedLevelGoldbach1Plus1 GrandKuznetsovGoldbach1Plus1 KuznetsovKloosterman1Plus1 MaassRidgeExtension1Plus1 LowFreqKuznetsovRH1Plus1 GaussKloostermanDuality BilinearParityBreak1Plus1 RamanujanFourier1Plus1 SubGoldenRoughChowla1Plus1 ShortGap1Plus1RH SubLuEffectiveGoldbach1Plus1 GoldenRoughChowla1Plus1 SpectralDispersion1Plus1 CharacterQuotientExceptional1Plus1 TwoZoneZeroDensity1Plus1 VectorSieveShort1Plus1 WideArcPowerSaving1Plus1 RigidityAndVariational MontgomeryVaughan1Plus1 UnitBoundedRigidity AsymmetricHarmanShort1Plus1 UniversalSiegelWindow1Plus1 SiegelZeroGoldbach1Plus1 SubLiEffectiveGoldbach1Plus1 MixedTermFordGRH ConductorWeightedEffective1Plus1 KroneckerAntipodal1Plus1 TransferenceThreshold1Plus1 PowerSavingShort1Plus1 TwoScaleSubQuarter1Plus1 GuthMaynardShort1Plus1 RoughChowlaGoldbach1Plus1 BuchstabSwitching1Plus1 ZeroCorrelation1Plus1 TruncatedGoldston1Plus1 ChenSubTenGRH ShortIntervalGoldbach ChenBonferroniGRH ExceptionalSetGRH HarmanSieveLP LinnikGoldbach; do
  echo "=== Verifying $pkg ==="
  (cd "lean/$pkg" && lake build && lake env leanchecker --fresh "$pkg")
done
```

---

## Repository Structure / 目录结构

- [`RESEARCH_CHARTER.md`](RESEARCH_CHARTER.md) — 双体制研究宪章与科学审计准则
- [`synthesis/MASTER_SYNTHESIS.md`](synthesis/MASTER_SYNTHESIS.md) — 跨战线总报告与核心数学判词
- [`synthesis/frontier_charts.html`](synthesis/frontier_charts.html) — 前沿结果可视化对比图表
- [`lean/`](lean/) — 自包含零 `sorry` Lean 4.36.0 形式化证明包
- [`tracks/`](tracks/) — 各专题完整数学推导（`THEOREMS.md`）、可复现实验/证书生成脚本（`*.py`）与机器校验输出（`results.json`）：
  - [`tracks/analytic_rh_circle/`](tracks/analytic_rh_circle/) — 圆法 Parseval 稀疏性障碍、扩展主弧能量与短区间 Goldbach
  - [`tracks/sieve_parity_chen/`](tracks/sieve_parity_chen/) — 局部欧拉密度修正奇偶反例、陈氏换筛与 Linnik–Goldbach
  - [`tracks/zero_explicit_bridge/`](tracks/zero_explicit_bridge/) — 真素数支撑 Rademacher 对偶反例（定理 6）与双零点协方差
  - [`tracks/frontier_attack/`](tracks/frontier_attack/) — 无次弧平滑 $\delta$-展开、导子互反律与二维 Maynard–Tao 变分筛
  - [`tracks/wave2_spectral_large_sieve/`](tracks/wave2_spectral_large_sieve/) — $Z_1(q)$ 无条件消去、大筛法 $Z_2(q)$ 压缩与精确 Kloosterman 和生成
  - [`tracks/wave2_true_prime_rigidity/`](tracks/wave2_true_prime_rigidity/) — 1-有界粗糙度相变（定理 G1c）与 Selberg 对称唯一性
  - [`tracks/wave2_explicit_grh_bounds/`](tracks/wave2_explicit_grh_bounds/) — 显式 GRH 例外集初版界与 Bonferroni 陈氏预筛框架
  - [`tracks/wave2_harman_lp_duality/`](tracks/wave2_harman_lp_duality/) — Harman 筛线性规划对偶证书（$0.735778$）与窄窗口双线性临界分析
  - [`tracks/wave3_chen_further_push/`](tracks/wave3_chen_further_push/) — 显式 GRH 陈氏定理推进至 $\log N \ge 50{,}000$（$\log\log N \ge 10.82$）
  - [`tracks/wave3_kloosterman_gl2_attack/`](tracks/wave3_kloosterman_gl2_attack/) — $GL(2)$ Kuznetsov 谱分析与临界模数块 Type-I 消去
  - [`tracks/wave4_linnik_goldbach_push/`](tracks/wave4_linnik_goldbach_push/) — Linnik–Goldbach 六幂/五幂证书与 $C_2 R_0$ 文献常数修正
  - [`tracks/wave4_chen_sub10_push/`](tracks/wave4_chen_sub10_push/) — 显式 GRH 陈氏定理突破 $\log\log N < 10$（$\log N \ge 10{,}777$）
  - [`tracks/wave5_z1_ford_grh_push/`](tracks/wave5_z1_ford_grh_push/) — 单零点混合项 $Z_1(q)$ 的 Ford 连续鞍点最优性与无条件上界
  - [`tracks/wave5_1plus1_dispersion_deligne/`](tracks/wave5_1plus1_dispersion_deligne/) — 1+1 Kloosterman 重组、BFI 弥散与穿孔射影直线 Weil/Deligne 界
  - [`tracks/wave5_1plus1_short_gap_rh/`](tracks/wave5_1plus1_short_gap_rh/) — RH 下全范围 1+1 短间隙最优常数 $C_* = 2/(\ln 2)^2$
  - [`tracks/wave5_1plus1_bilinear_phase_diagram/`](tracks/wave5_1plus1_bilinear_phase_diagram/) — 十格双线性相图、一维与二维破奇偶阈值严格分离与真素数 1+1 归约
  - [`tracks/wave5_1plus1_zero_correlations/`](tracks/wave5_1plus1_zero_correlations/) — 跨特征零点对相关与显式 $(\log Y)^{10}$ 真素数 1+1 例外集
  - [`tracks/wave5_1plus1_ramanujan_circle/`](tracks/wave5_1plus1_ramanujan_circle/) — 分圆环离散圆法恒等式与 Ramanujan–Fourier 真素数 1+1 判据
  - [`tracks/wave6_1plus1_goldston_majorant/`](tracks/wave6_1plus1_goldston_majorant/) — Goldston–Pintz 截断除数逼近、一维截断抵消与真素数 1+1 逐点等价判据
  - [`tracks/wave6_1plus1_transference_obstruction/`](tracks/wave6_1plus1_transference_obstruction/) — 二元转移原理的对径 $\alpha=1/2$ 障碍、中点极值与逐点混合卷积超半定理
  - [`tracks/wave7_1plus1_kuznetsov_kloosterman/`](tracks/wave7_1plus1_kuznetsov_kloosterman/) — DFI 临界模数核解耦与保符号跨模数 Kloosterman 弥散
  - [`tracks/wave7_1plus1_montgomery_vaughan/`](tracks/wave7_1plus1_montgomery_vaughan/) — 无条件有效 Montgomery–Vaughan 真素数 1+1 例外集幂次节省 $X^{45347/45348}$
  - [`tracks/wave7_1plus1_kronecker_antipodal/`](tracks/wave7_1plus1_kronecker_antipodal/) — 奇 Kronecker–Jacobi 乘法对径障碍、混合项归零与低导子谱分离
  - [`tracks/wave7_1plus1_buchstab_switching/`](tracks/wave7_1plus1_buchstab_switching/) — 立方根两步 Buchstab 换筛恒等式、GEH 奇偶守恒与粗数/半素数对 1+1 桥
  - [`tracks/wave8_1plus1_lowfreq_kuznetsov_rh/`](tracks/wave8_1plus1_lowfreq_kuznetsov_rh/) — $\zeta$-RH 低频 Kuznetsov 幂次节省 $\kappa=25/256$ 与高频实 Maaß 驻相脊归约
  - [`tracks/wave8_1plus1_twozone_zerodensity/`](tracks/wave8_1plus1_twozone_zerodensity/) — 导子相关三区零点密度与无条件有效例外集 $X^{10550/10551}$
  - [`tracks/wave8_1plus1_guth_maynard_short/`](tracks/wave8_1plus1_guth_maynard_short/) — Guth–Maynard 2024 无条件短区间 1+1 渐近式推进至 $\theta > 68/495$
  - [`tracks/wave8_1plus1_rough_chowla_duality/`](tracks/wave8_1plus1_rough_chowla_duality/) — 粗数 Liouville 主恒等式、无条件 $2-\sqrt{3}$ 阈值与 Siegel 零点渐近障碍
  - [`tracks/wave9_1plus1_maass_ridge_extension/`](tracks/wave9_1plus1_maass_ridge_extension/) — 驻相后 Maaß 脊扩展至 $P \le N^{1/8-\eta}$ 与临界顶块均方根坍缩
  - [`tracks/wave9_1plus1_siegel_zero_goldbach/`](tracks/wave9_1plus1_siegel_zero_goldbach/) — Siegel 零点下逐点 1+1 强哥德巴赫定理与完整消去同余判据
  - [`tracks/wave9_1plus1_character_quotient_exceptional/`](tracks/wave9_1plus1_character_quotient_exceptional/) — 无条件有效 1+1 例外集推进至 $X^{16/17+\varepsilon}$（$0.942$）、Li 证明有效化审计与角色商正交性
  - [`tracks/wave9_1plus1_asymmetric_harman_short/`](tracks/wave9_1plus1_asymmetric_harman_short/) — 非对称 Harman 下筛耦合推进无条件短区间 1+1 至 $\theta > 7/55$ 与中心 $4/7$ 子积障碍
  - [`tracks/wave10_1plus1_universal_siegel_window/`](tracks/wave10_1plus1_universal_siegel_window/) — 发散 Siegel 窗口 $[r^{20}, r^{\varepsilon_0 H/\log^6 H}]$ 逐点 1+1 定理与消去类分裂素因子重数二分
  - [`tracks/wave10_1plus1_topedge_duality/`](tracks/wave10_1plus1_topedge_duality/) — 临界边逐点加性对偶、素数模未中心化反例、零频/素数幂消去与三因子收缩
  - [`tracks/wave10_1plus1_golden_rough_chowla/`](tracks/wave10_1plus1_golden_rough_chowla/) — 全阶奇偶分裂 Rough–Chowla 恒等式、无条件黄金比例阈值 $\gamma_\phi = 0.40565\dots$ 与四次方根相图
  - [`tracks/wave10_1plus1_centered_buchstab_17over30/`](tracks/wave10_1plus1_centered_buchstab_17over30/) — 统一四步 Buchstab 下筛权突破 Baker–Harman $4/7$ 纪录至无条件中心短加数 $\theta > 17/30$
  - [`tracks/wave11_1plus1_effective_sub092/`](tracks/wave11_1plus1_effective_sub092/) — 导子双因子加权奇异级数推进无条件有效 1+1 例外集至 $X^{12/13+\varepsilon}$（$0.924$）
  - [`tracks/wave11_1plus1_powersaving_short/`](tracks/wave11_1plus1_powersaving_short/) — 窄弧原始素数和幂次节省的准黎曼猜想逆向等价障碍、$19/100$ 紧带零点节省与有效短区间幂次节省 $X^{\theta-(\theta-5/6)/16}$
  - [`tracks/wave11_1plus1_centered_tail_cancellation/`](tracks/wave11_1plus1_centered_tail_cancellation/) — 奇异级数极点转移消除素数模下界障碍、临界素数模 $\zeta$-RH 下 $N^{113/128+\varepsilon}$ 节省与合数模 $s=0$ 主项精确抵消
  - [`tracks/wave11_1plus1_centered_minorant_frontier/`](tracks/wave11_1plus1_centered_minorant_frontier/) — Jutila 四阶矩驱动突破 $9/16$ 统一共弧 Buchstab 下筛权（$s_0=337/600$，28,567 叶）与不等宽窗口投影二分
  - [`tracks/wave12_1plus1_vector_sieve_short/`](tracks/wave12_1plus1_vector_sieve_short/) — 四权向量筛与 $W$-trick 高阶矩级数传递推进无条件短区间 1+1 至 $\theta > 7/120$（及 $13/225$）并给出 $\gg Y/\log^2 X$ 重数
  - [`tracks/wave12_1plus1_grand_kuznetsov_reduction/`](tracks/wave12_1plus1_grand_kuznetsov_reduction/) — 战线 I 小/临界模数极点拼接闭合、十二项账本联合优化（$29/1280$）与单一高速驻相脊 1+1 强哥德巴赫归约
  - [`tracks/wave12_1plus1_widearc_powersaving_short/`](tracks/wave12_1plus1_widearc_powersaving_short/) — 宽频主弧与外环带符号抵消推进无条件有效短区间 1+1 幂次节省至 $\theta > 1/3$ 及 $189/88$ 有效线性排斥零点密度界
  - [`tracks/wave12_1plus1_effective_sub0914/`](tracks/wave12_1plus1_effective_sub0914/) — Jordan 欧拉函数 Gram 嵌入与双实槽截断推进无条件有效 1+1 例外集至 $Z^{129713/146881+\varepsilon}$（固定有效指数 $0.884 < 0.914$，有效超越 Li 2000 纪录）
  - [`tracks/wave13_1plus1_subgolden_rough_chowla/`](tracks/wave13_1plus1_subgolden_rough_chowla/) — 移动余数 $a=N$ 双线性弥散与 $5/9$ 上筛权分解突破黄金比例阈值至 $0.39959$（已发表输入）与 $0.37844 < 11/29$
  - [`tracks/wave13_1plus1_twoscale_subquarter_short/`](tracks/wave13_1plus1_twoscale_subquarter_short/) — 不等尺度外围弧曲率抵消推进无条件有效短区间 1+1 幂次节省至 $\theta > 1/4$（超越 Languasco $7/24$ 有效纪录）并定出临界线 $1/4$ 紧边界
  - [`tracks/wave13_1plus1_unconditional_sub916_centered/`](tracks/wave13_1plus1_unconditional_sub916_centered/) — 83,146 叶 Buchstab 下筛权与单侧 $W$-trick 偶阶矩转移无条件突破 $9/16$ 至中心短加数 $\theta \ge 8419/15000 = 0.561266\dots$
  - [`tracks/wave13_1plus1_effective_sub0879/`](tracks/wave13_1plus1_effective_sub0879/) — 特征列正交对角估计与 $M=31/4$ 固定模数零点和推进无条件固定有效 1+1 例外集至 $Z^{27/31}$（$0.870967\dots < 0.879$，有效超越 Lu 2010 纪录）
  - [`tracks/wave14_1plus1_retained_level_reduction/`](tracks/wave14_1plus1_retained_level_reduction/) — 保留单位水平非单位补全湮灭无条件消去完整快速高层至 $N^{87/128+\varepsilon}$（均方 $Y^{47/32+\varepsilon}$）并实现纯低层驻相脊 1+1 强哥德巴赫归约
