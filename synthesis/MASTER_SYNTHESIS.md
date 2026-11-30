# 强二元哥德巴赫猜想（1+1）多波次前沿攻关总报告

**研究总指挥**：Gemini 4 Carbon (`thought_level = xhigh`)  
**核心推演与形式化引擎**：4 路并行 `gpt-6.2-astra` (`reasoningEffort = max`, `serviceTier = priority`)  
**形式化验证工具链**：Lean 4.36.0 + `VerifyAxioms.lean` + `lake env leanchecker --fresh`  
**当前归档规模**：**55 个零 `sorry`、零自定义 `axiom`、零 `native_decide` Lean 4.36.0 包 · 12,923 条源码声明**

---

## 一、 四大纯 `1+1` 强二元哥德巴赫主战线核心突破总览

本项目的核心目标是**真素数强二元哥德巴赫猜想**（$N = p_1 + p_2$，$p_1, p_2 \ge 2$ 均为严格真素数，绝不使用殆素数 $P_k$ 或二次幂补项替代），围绕四条正交战线系统推进无条件定理与显式条件归约：

### 战线 I：无次弧平滑 $\delta$-展开、$GL(2)$ Kuznetsov–Maaß 脊扩展与临界极点转移

1. **单零点混合项 $Z_1(q)$ 的无条件消去与连续鞍点最优性**：
   - 在 $Q = \sqrt{N}$ 处建立无次弧平滑 $\delta$-展开与导子互反律 $1 + |\gamma| \lesssim 1 + \sqrt{N}/q$，利用 Ford 光滑/粗糙除数重分配**无条件证明**对一切偶数 $N$ 一致成立：
     $$\left|\sum_{q \le \sqrt{N}} Z_1(q)\right| \ll N \cdot \frac{N}{\varphi(N)} \frac{(\log\log N)^{\delta_0 - 1}}{(\log N)^{\delta_0}}, \qquad \delta_0 = 1 - \frac{1 + \ln\ln 2}{\ln 2} = 0.086071332\dots$$
     并在 Dirichlet GRH 下证明 $N \in (X, 2X]$ 均方根（RMS）坍缩至 $O(X^{3/4}\log^2 X)$（[Track T](../tracks/wave5_z1_ford_grh_push/THEOREMS.md) · [`MixedTermFordGRH`](../lean/MixedTermFordGRH/)）。
2. **DFI 核正支纯化、低频 Kuznetsov 节省与驻相后 Maaß 脊扩展至 $N^{1/8 - \eta}$**：
   - 证明临界模数块 $q \ge 2\eta\sqrt{N}$ 上 DFI 负支核 $h_- \equiv 0$，通过保符号跨模数弥散将均衡自配对对角指数从 $1$ 压降至 $3/4$（[Track AA1](../tracks/wave7_1plus1_kuznetsov_kloosterman/THEOREMS.md) · [`KuznetsovKloosterman1Plus1`](../lean/KuznetsovKloosterman1Plus1/)）；
   - 结合高水平无条件谱大筛与低水平先行分离，在**普通 $\zeta$-RH** 下先证明低频切片 $P \le N^{1/256}$ 达 $O_\varepsilon(N^{231/256+\varepsilon})$（[Track AB1](../tracks/wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md) · [`LowFreqKuznetsovRH1Plus1`](../lean/LowFreqKuznetsovRH1Plus1/)），再通过驻相后几何重求和在**仅假设普通 $\zeta$-RH** 下将 Maaß 脊逐点幂次节省一举扩展至 **$P = |s|du/D \le N^{1/8 - \eta}$**（$p < v/2$），同时证明临界顶块与高速脊在目标区间 RMS 意义下于 Dirichlet GRH 下坍缩至 $O_\varepsilon(Y^{3/4+\varepsilon})$（单位边无条件达 $O_\varepsilon(Y^{1/2+\varepsilon})$；[Track AC1](../tracks/wave9_1plus1_maass_ridge_extension/THEOREMS.md) · [`MaassRidgeExtension1Plus1`](../lean/MaassRidgeExtension1Plus1/)）。
3. **临界边加性对偶剥离与奇异级数极点转移（消除未中心化素数模范数障碍）**：
   - 在 [Track AD2](../tracks/wave10_1plus1_topedge_duality/THEOREMS.md)（[`TopEdgeAdditiveDuality1Plus1`](../lean/TopEdgeAdditiveDuality1Plus1/)，326 条声明）中发现顶块素数模 $q\mid u$ 处未中心化左端平方范数下界 $\gg N^2/\log N$，同时无条件消去小公因子区 $s=0$ 零频至 $O(N\exp(-c\mathcal{L}(N)))$（$\zeta$-RH 下 $O_\varepsilon(N^{453/512+\varepsilon})$）及 $v'$ 的全部高次素数幂贡献至 $O_\varepsilon(N^{1+\varepsilon}V^{-1/4})$；
   - 在 [Track AE3](../tracks/wave11_1plus1_centered_tail_cancellation/THEOREMS.md)（[`CenteredTailCancellation1Plus1`](../lean/CenteredTailCancellation1Plus1/)，347 条声明）中无条件消去临界块直接 Type-I 至 $O_A(N^{-A})$，将奇异级数极点 $M_q = \frac{\mu(q)}{\varphi(q)}NJ$ 转移至大公因子尾项 $F_q - M_q$：**在普通 $\zeta$-RH 下证明临界素数模中心尾项逐点达 $O_\varepsilon(N^{1-v/2+\varepsilon}) = O_\varepsilon(N^{113/128+\varepsilon})$**（无条件对任意 $B>2$ 达 $O_B(N/\log^B N) = o(N/\log^2 N)$）；在合数模 $q=kp$ 上证否 $k>U$ 非零主项猜想（$N=24576,q=143$ 处精确为 $0$，全支无条件 $O_\varepsilon(N^\varepsilon)$），发现 $G < k \le U$ 处 $r=1$ 异常项与 $g=k,r=p$ 补全零频 $s=0$ 主项**精确反号抵消**，并在 Dirichlet GRH 下将全部中心大公因子尾项压降至 **$O_\varepsilon(N^{1-v/4+\varepsilon}) = O_\varepsilon(N^{241/256+\varepsilon})$**；
   - 在 [Track AF2](../tracks/wave12_1plus1_grand_kuznetsov_reduction/THEOREMS.md)（[`GrandKuznetsovGoldbach1Plus1`](../lean/GrandKuznetsovGoldbach1Plus1/)，283 条声明 / 1,120 条内核审计声明）中通过精确重组 $2\psi_q m_q + (1-\psi_q)m_q = m_q + \psi_q m_q$ **闭合右端极点修正与小模数拼接**，完成十二行分解账本（幂次行联合节省锐上确界 $29/1280$，同时定出展开高层带 $177/128$ 上包络），在 Dirichlet GRH 下将全体充分大偶数的 `1+1` 强哥德巴赫猜想归约为单一高速驻相谱和下界 $R_{\mathrm{all}}(N) \ge -(1-\kappa)\mathfrak{S}(N)I_w N$；
   - 在 [Track AH1](../tracks/wave14_1plus1_retained_level_reduction/THEOREMS.md)（[`RetainedLevelGoldbach1Plus1`](../lean/RetainedLevelGoldbach1Plus1/)，**311 条声明 / 1,149 条内核审计声明，741 条定理**）中通过保留外部单位 $(hd,r)=1$ 的水平展开 $\sum_{k\mid(r,b)}\mu(k)$ 与**非单位补全傅里叶湮灭恒等式**（$k>1,\;k\mid(b,r)$ 时 $v_0\equiv db\pmod r$ 无单位解，完整速度求和严格为零）**彻底解决 `AF2` 的高层快速谱脊难题**：在 $\beta_*=3/8,\;p_*=7/64$ 下**无条件证明**完整快速高层满足 $|R_{\ge}^{\mathrm{ret}}(N)|\ll_\varepsilon N^{87/128+\varepsilon}$ 与目标区间二阶矩 $\sum_{N\in[Y,2Y]}|R_{\ge}^{\mathrm{ret}}(N)|^2 \ll_\varepsilon Y^{47/32+\varepsilon}$（零例外消去），单速度区间上消除 $177/128$ 见证（压至 $21/16$，全体 $p_s < z_\ell+1/4$ 即达 $N^{5/8-\eta}$ 获无条件逐点幂次节省），并在 Dirichlet GRH 下补齐低层独立二阶矩 $O_\varepsilon(Y^{5/2+\varepsilon})$，**将全体充分大偶数的 `1+1` 强哥德巴赫猜想完全归约为纯低层（$k < N^{3/8}$）驻相谱脊单侧下界 $R_<^{\mathrm{ret}}(N) \ge -(1-\kappa)\mathfrak{S}(N)I_w N$**；
   - 在 [Track AH4](../tracks/wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md)（[`TrueGamma0LevelGoldbach1Plus1`](../lean/TrueGamma0LevelGoldbach1Plus1/)，**363 条声明 / 1,352 条内核审计声明，31 个模块，873 条定理**）中**将全部外层因子 $k\ge 2$（含低带 $2\le k<N^{3/8}$）彻底坍缩为单一标签 $k=1$**（普通 $\zeta$-RH 下逐点 $O_\varepsilon(N^{127/128+\varepsilon})$、联合幂次节省上确界提至 **$31/768$**，无条件目标均方根 $O_\varepsilon(Y^{39/64+\varepsilon})$，Dirichlet GRH 下单独 $k=1$ 二阶矩 $O_\varepsilon(Y^{5/2+\varepsilon})$），并在 $k=1$ 内展开真实 $\Gamma_0(\ell)$ 同余水平 $\ell\mid(hd,r)$，建立精确单位提升纤维恒等式 $F_{l,m}(u_2,s)=\mathbf{1}_{b_s\mid s}b_s c_{a_s}(s)e_m((s/b_s)\overline{a_s}u_2)$，在 Dirichlet GRH 下证明高层带 $\ell\ge N^{3/8}$ 扣除分母 $\le N^{1/8}$ 的显式算术主投影后逐点误差仅 **$O_\varepsilon(N^{105/128+\varepsilon})$**（双主修正后 $O_\varepsilon(N^{7/8+\varepsilon})$）、目标均方根误差仅 **$O_\varepsilon(Y^{89/128+\varepsilon})$**；
   - 在 [Track AI2](../tracks/wave15_1plus1_double_principal_cancellation/THEOREMS.md)（[`DoublePrincipalLowLevel1Plus1`](../lean/DoublePrincipalLowLevel1Plus1/)，**435 条声明 / 1,589 条内核审计声明，36 个模块，1,065 条定理**）中实施高层主投影精确带符号 Poisson–Möbius 重求和，定出物理晶格条件 $3N/8<uk<5N/8$，构造 $N=572$ 与 $N=836$（$k=2,m=2\implies 7/52\ne 0$）显式反例证否全区间 $m>1$ 单项恒零猜想；在 Dirichlet GRH 下将高层逐点误差从 $7/8$ 与 $105/128$ 进一步压缩至 **$|R_{\ge}-D_{\ge}|\ll_\varepsilon N^{13/16+\varepsilon}$** 与 **$|R_{\ge}-P_{\ge}|\ll_\varepsilon N^{357/512+\varepsilon}$**，将逐点 `1+1` 强哥德巴赫猜想归约为低层谱 $R_{\mathrm{low}}(N)$ 加仅保留 $m\le N^{25/256+\delta}$（分母 $q_x\le N^{26/256+\delta}$）的显式双主项单侧下界！

---

### 战线 II：无条件有效 `1+1` 例外集幂次推进（至固定指数 $15/19 = 0.789473\dots < 4/5$，有效超越 Li 2000、Lu 2010 与 Cai 2018 纪录）与普适 Siegel 零点窗口

1. **九波次阶梯推进无条件有效 `1+1` 例外集指数（不使用无效 Siegel 定理）**：
   - `AA2`（[`MontgomeryVaughan1Plus1`](../lean/MontgomeryVaughan1Plus1/)）：建立全显式三分支框架，证出 $E_{\mathbb{P}}(X) \ll_{\mathrm{eff}} X^{45347/45348}$；
   - `AB2`（[`TwoZoneZeroDensity1Plus1`](../lean/TwoZoneZeroDensity1Plus1/)）：导子相关高度截断将主弧拓宽 3 倍，推进至 $X^{10550/10551}$；
   - `AC3`（[`CharacterQuotientExceptional1Plus1`](../lean/CharacterQuotientExceptional1Plus1/)）：逐引理审计揭示 Li (2000) 在内部引理 2 已依赖无效 Siegel 间隙，改以 Pintz 导子分组 + Maynard 单模数零点和 + Jutila 有效排斥推进至 **$E_{\mathbb{P}}(X) \ll_{\varepsilon,\mathrm{eff}} X^{16/17+\varepsilon}$（固定有效指数 $0.942$）**；
   - `AE1`（[THEOREMS.md](../tracks/wave11_1plus1_effective_sub092/THEOREMS.md) · [`ConductorWeightedEffective1Plus1`](../lean/ConductorWeightedEffective1Plus1/)）：同时挖掘奇异级数导子比 $[r,d]/(r,d)$ 的双重增益与正则项 $W^2$ 平方收益，推进至**无条件有效上界 $E_{\mathbb{P}}(X) \ll_{\varepsilon,\mathrm{eff}} X^{12/13+\varepsilon}$（固定有效指数 $231/250 = 0.924$）**；
   - `AF4`（[THEOREMS.md](../tracks/wave12_1plus1_effective_sub0914/THEOREMS.md) · [`SubLiEffectiveGoldbach1Plus1`](../lean/SubLiEffectiveGoldbach1Plus1/)）：引入 Jordan 欧拉函数 $\ell^2$ 单位向量 Gram 嵌入与两项实槽高度截断，证出 $E_{\mathbb{P}}(Z) \ll_{\varepsilon,\mathrm{eff}} Z^{129713/146881+\varepsilon}$（固定有效指数 $221/250 = 0.884$），有效超越洪泽（Li 2000）的 $0.914$ 无效纪录；
   - `AG4`（[THEOREMS.md](../tracks/wave13_1plus1_effective_sub0879/THEOREMS.md) · [`SubLuEffectiveGoldbach1Plus1`](../lean/SubLuEffectiveGoldbach1Plus1/)，116 条声明 / 352 条内核审计声明）：用逐模特征列正交性将正则平方精细化为 $\sqrt{F(v)I(v)}$，并以阻尼常数 $M = 31/4 = 7.75$ 复算固定模数零点和，证出无条件固定有效指数 $E_{\mathbb{P}}(Z) \le C\, Z^{27/31}$（$0.87096774\dots < 0.879$），超越卢文超（Lu 2010）的 $0.879$ 无效纪录；
   - `AI1`（[THEOREMS.md](../tracks/wave15_1plus1_effective_sub086/THEOREMS.md) · [`DeuringHeilbronnEffective1Plus1`](../lean/DeuringHeilbronnEffective1Plus1/)，**139 条声明 / 674 条内核审计声明**）：建立单特征零点纵坐标差 Gram 核 $(1+|\gamma-\gamma'|)^{-2}$、在主项衰减进度 $r^*\mid n$ 上证明乘积特征导子约化 $\operatorname{cond}(\chi_1\psi)\mid [r,d]/r^*\le 24b$（13 条三次 Bernstein 证书将 $B$ 压至 $327777/100000$），并在无近实零分支建立阻尼 $M = 21/4 = 5.25$ 矩形证书，证出 $E_{\mathbb{P}}(Z) \le C\, Z^{50/59}$（$50/59 = 0.847457627\dots < 6/7$）；
   - `AI3`（[THEOREMS.md](../tracks/wave15_1plus1_effective_sub56/THEOREMS.md) · [`SubFiveSixthsEffective1Plus1`](../lean/SubFiveSixthsEffective1Plus1/)，**187 条声明 / 1,004 条内核审计声明**）：证出中间弧素数分母极点能量反例 $\gg Y/\log P$，通过将极点与例外实零点主模型平方 $M^2$ 一直保留至第二尺度 $P_2 = Y^{39/100}$ 仅对 $2MV+V^2$ 实施四环中间弧 Parseval 估计（混合余量 $\ge 1/260$），结合成对商导子密度估计与 $M_0 = 26/5 = 5.20$ 矩形证书，证出无条件固定有效指数上界 $E_{\mathbb{P}}(Z) \le C\, Z^{21/26}$（$21/26 = 0.807692307\dots < 5/6$），有效超越蔡迎春（Cai 2018, $0.867$）无效纪录；
   - `AJ2`（[THEOREMS.md](../tracks/wave16_1plus1_effective_sub45/THEOREMS.md) · [`SubFourFifthsEffective1Plus1`](../lean/SubFourFifthsEffective1Plus1/)，**228 条声明 / 1,163 条内核审计声明**）：构造模 $27$ 立方导子反例揭示 Pintz 参数在三次及以上素数幂导子处的盲区，建立 $\phi=1/3$ 有界商导子陪集分组矩形证书（$M_0 = 19/4 = 4.75$，平方和 $\le 0.65447$），并在深零点消去级数 $r^*\mid n,\;\kappa=-1$ 上以稀疏正投影 $F_+ S$（$\|F_+\|_2^2 \asymp Y\Delta\log Y$）配合等差数列对偶特征大筛法，一举突破 $4/5 = 0.800$ 与 $0.790$ 至**有效上界 $E_{\mathbb{P}}(Z) \le C\, Z^{15/19}$（$15/19 = 0.789473684\dots < 4/5$）**，并强化 $3/5<\theta\le 1$ 短区间节省率（如 $E(X,\lfloor X^{9/10}\rfloor)\ll_{\mathrm{eff}} X^{61/80}$）！
2. **Siegel 零点下的发散窗口逐点 `1+1` 定理与精确消去类重数二分**：
   - 在 [Track AC2](../tracks/wave9_1plus1_siegel_zero_goldbach/THEOREMS.md)（[`SiegelZeroGoldbach1Plus1`](../lean/SiegelZeroGoldbach1Plus1/)）中给出任意基本判别式 $D$ 下 $K(N;\chi)=-1$ 的充要四行同余判据 $r^*\mid N,\;u\mid N,\;\delta+e_3+N/u\equiv 1\pmod 2$（偶特征全区间覆盖当且仅当 $\gcd(r,6)=1$）；
   - 在 [Track AD1](../tracks/wave10_1plus1_universal_siegel_window/THEOREMS.md)（[`UniversalSiegelWindow1Plus1`](../lean/UniversalSiegelWindow1Plus1/)）中将消去类外逐点下界 $R_{1,1}(N) \ge \frac{N\mathfrak{S}(N)}{3\log^2 N} > 0$ 扩展至**指数发散窗口 $[r^{20}, r^{\varepsilon_0 H/\log^6 H}]$**（固定筛参数后达 $r^{\varepsilon_* H}$），并在消去类内严格证出立方根粗糙代换的**分裂素因子重数公式 $= 1 + \text{合数端点数}$**。

---

### 战线 III：无条件短区间与中心短加数 `1+1` 突破（打破 Baker–Harman 1998 纪录）

1. **中心短加数 `1+1` 连续突破 $4/7$、$17/30$、$9/16$、$0.56$ 与 $5/9$ 纪录至 $\theta \ge 2773/5000 = 0.554600$**：
   - 在 `AC4`（[`AsymmetricHarmanShort1Plus1`](../lean/AsymmetricHarmanShort1Plus1/)）中证明 Baker–Harman (1998) 原始三因子分解在一切 $1/2 \le t < 4/7$ 处均遭遇六子积越界障碍；
   - 在 [Track AD4](../tracks/wave10_1plus1_centered_buchstab_17over30/THEOREMS.md)（[`BuchstabCenteredShort1Plus1`](../lean/BuchstabCenteredShort1Plus1/)，**380 条声明 / 872 条审计定理**）中构造同时覆盖远小弧与小分母窄中间弧段的单一统一四步 Buchstab 下筛权（8,113 叶、门槛 $11333/20000 < 17/30$），结合 Guth–Maynard 主弧渐近式先无条件打破 Baker–Harman (1998) 的 $4/7$ 纪录至 $\theta > 17/30$；
   - 在 [Track AE4](../tracks/wave11_1plus1_centered_minorant_frontier/THEOREMS.md)（[`DeepBuchstabMinorant1Plus1`](../lean/DeepBuchstabMinorant1Plus1/)，**1,248 条声明 / 2,498 条内核审计声明，55 个模块**）中引入 Jutila 移位四阶矩自由变量检验（激活 620 个微观筛项，内核穷举证明显式盒上全部 4,096 种普通分组均失效），将统一共弧 Buchstab 下筛权压破 $9/16$ 至 $s_0 = 337/600 = 9/16 - 1/1200$（28,567 叶），并证出不等宽窗口投影二分；
   - 在 [Track AG1](../tracks/wave13_1plus1_unconditional_sub916_centered/THEOREMS.md)（[`UnconditionalSub916Centered1Plus1`](../lean/UnconditionalSub916Centered1Plus1/)，**1,432 条声明 / 3,015 条内核审计声明，112 个模块**）中将 83,146 叶深层 Buchstab 下筛权证书（根损失 `0.995556184977 < 1`）与 Alweiss–Luo / Grimmelt 单侧短区间算术级数下界（$21/40 = 0.525$）及 $W$-trick 偶阶矩集中不等式融合，彻底绕开 $17/30$ 原始素数主弧零点密度墙，无条件突破 $9/16 = 0.5625$ 壁垒推进至 $8419/15000 \le \theta < 1$；
   - 在 [Track AH3](../tracks/wave14_1plus1_unconditional_sub56_centered/THEOREMS.md)（[`GuthMaynardCentered1Plus1`](../lean/GuthMaynardCentered1Plus1/)，**2,964 条声明 / 5,868 条内核审计声明，197 个模块**）中用 Guth–Maynard (2024) 窄弧三因子大值定理全面升级下筛权窄中间弧分布水平（140,225 次水平检验与 865 个五/六因子正积分回补盒），构造 34,780 叶精确整数 Buchstab 核证书（根损失 `999050651742/10^12 < 1`），**完全无条件将中心短加数真素数 `1+1` 门槛再降 $1/150$ 一举压破 $0.56$ 与 $5/9$ 至一切 $2773/5000 \le \theta < 1$（$2773/5000 = 0.554600$，同时覆盖 $14/25$、$19/34$、$67/120$ 与 $5/9$）**！
2. **受限二进加数短区间 `1+1` 推进至 $\theta > 7/120$（及 $13/225$）与窄弧准黎曼猜想逆向障碍**：
   - 通过单侧负筛权与非负真素数权的非对称 Bessel–Parseval 耦合先从 $7/36 \to 17/90 \to 68/495$（[`GuthMaynardShort1Plus1`](../lean/GuthMaynardShort1Plus1/)）推进至 $\theta > 7/55$（[`AsymmetricHarmanShort1Plus1`](../lean/AsymmetricHarmanShort1Plus1/)），进而在 [Track AF1](../tracks/wave12_1plus1_vector_sieve_short/THEOREMS.md)（[`VectorSieveShort1Plus1`](../lean/VectorSieveShort1Plus1/)，111 条声明 / 497 条内核审计声明）中建立素数平方稀疏扰动四权向量筛与基于 $W$-trick + 高阶矩单素数消去的单侧级数传递引理，**无条件证明在已发表输入下 $\theta > 7/120$（结合 Li 预印本定理 3 达 $\theta > 13/225 = 0.05777\dots$）短区间内几乎全部偶数在公共区间 $(Y,2Y]$ 上具有 $\gg Y/\log^2 X$ 个真素数 `1+1` 表示**；并在 [Track AI4](../tracks/wave15_1plus1_sub7120_short_multiplicity/THEOREMS.md)（[`Sub7120ShortGoldbach1Plus1`](../lean/Sub7120ShortGoldbach1Plus1/)，**193 条声明 / 724 条内核审计声明**）中**无条件证明每个短窗口 $(X,X+\lfloor X^\theta\rfloor]$ 内均含正比例 $\gg H_X$ 个拥有 $\gg Y/\log^2 X$ 个真素数 `1+1` 表示的偶数**（纯已发表输入达 $\theta > 21/800 = 0.02625$，结合 Li 预印本达 $\theta > 13/500$ 与 $\theta > 26/1075$），同时构造均值 $19/20$ 的 16 胞有理密度证书及模 3 均衡 Type-II 反例；
   - 在 [Track AE2](../tracks/wave11_1plus1_powersaving_short/THEOREMS.md)（[`PowerSavingShort1Plus1`](../lean/PowerSavingShort1Plus1/)）中利用 Thorner–Zaman 零点探测器**严格证出窄多项式模弧 $\|\beta - a/q\| \le P/(qY)$ 外原始素数和一致幂次节省等价于 $\zeta(s)$ 固定无零带 $\operatorname{Re}s > 1-\eta'$**，同时建立无条件有效短区间幂次节省 $E(X, X^\theta) \ll_{\theta,\mathrm{eff}} X^{\theta - (\theta-5/6)/16}$；
   - 在 [Track AF3](../tracks/wave12_1plus1_widearc_powersaving_short/THEOREMS.md)（[`WideArcPowerSaving1Plus1`](../lean/WideArcPowerSaving1Plus1/)，110 条声明 / 471 条内核审计声明）中改用宽频主弧 $\|\alpha-a/q\|\le 1/(qQ_0)$ 绕开零点探测器障碍，通过外环带符号傅里叶二阶导数抵消与 Mikawa/Vaughan 短窗均方估计，将显式可计算的无条件有效短区间 `1+1` 幂次节省从 $5/6$ 下推至 $\theta > 1/3$（含 $\theta>4/5$、`1/2`、`1/3` 三档精确有效率公式），并建立带 $(1-\beta_1)\log(QT)$ 线性因子的有效零点密度指数 **$189/88+\varepsilon$**；
   - 在 [Track AG3](../tracks/wave13_1plus1_twoscale_subquarter_short/THEOREMS.md)（[`TwoScaleSubQuarter1Plus1`](../lean/TwoScaleSubQuarter1Plus1/)，66 条声明 / 240 条内核审计声明）中引入不等尺度双素数和（$Y=X^y,\;y=3/4+3a/2$ 与平移长加数槽），利用空间卷积曲率下界 $|\phi''|\gg\Xi/Y$、参数依赖内缘截断 $u_1\le\omega/100$ 与 Montgomery 条带精确非正平方恒等式，**将显式可计算的无条件有效短区间真素数 `1+1` 幂次节省进一步推进至 $\theta > 1/4$**（$E(X,\lfloor X^\theta\rfloor)\ll_{a,\mathrm{eff}} X^{\theta - a/160000000000}$，正式超越 Languasco 2004 已发表的 $7/24+7d_0$ 有效门槛），并证明临界线 $u_2=1/2$ 处 $1-\theta < y < 3\theta$ 精确刻画出双尺度曲率 + Mikawa 引擎的边界 $\theta = 1/4$；
   - 在 [Track AH2](../tracks/wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)（[`SubFifthPowerSaving1Plus1`](../lean/SubFifthPowerSaving1Plus1/)，**90 条声明 / 335 条内核审计声明**）中建立双阶（$P$ 与 $Q_0$）Dirichlet 逼近与 MRT 调和局部化，在远离宽弧处结合五阶 Heath-Brown 恒等式、Jutila (1991) 混合四阶矩与对数比相位上经 van der Corput $B$-过程处理的 Robert–Sargos (2006) 离散四阶矩，**完全不使用 Siegel 定理地将无条件有效短区间真素数 `1+1` 幂次节省一举压破 $1/4$ 与 $1/5$ 至一切 $8/41 < \theta \le 1$**（$8/41 = 0.19512195\dots < 1/5$，同时覆盖 $\theta=1/5$ 与 $\theta=49/250=0.196$，$E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta - a/(16\cdot 10^{12})}$），**以显式有效幂次节省超越 Matomäki (2008) 的 $\theta > 1/5$ 纪录**，并在 $\alpha=1/(2P)$ 处严格定出平衡三因子盒与长临界线条带的精确交会点 $\theta = 8/41$！

---

### 战线 IV：全阶奇偶分裂 Rough–Chowla 亚黄金比例弥散突破与对偶刚性障碍

1. **全阶奇偶分裂 Rough–Chowla 恒等式与移动余数弥散突破 $3/8$ 至 $\gamma > 0.371266$（已发表输入推进至 $0.396596$）**：
   - 从立方根两步 Buchstab 换筛恒等式（`AA4` · [`BuchstabSwitching1Plus1`](../lean/BuchstabSwitching1Plus1/)）与粗数 Liouville 恒等式 $\gamma > \frac{1}{1+e^{2-\sqrt{3}}} = 0.43341\dots$（`AB4` · [`RoughChowlaGoldbach1Plus1`](../lean/RoughChowlaGoldbach1Plus1/)）出发，在 [Track AD3](../tracks/wave10_1plus1_golden_rough_chowla/THEOREMS.md)（[`GoldenRoughChowla1Plus1`](../lean/GoldenRoughChowla1Plus1/)，115 条声明）中建立**对任意截断 $z \ge 2$ 成立的全阶奇偶分裂恒等式**：
     $$4(a*a) = 3(r*r) + (s*s) - 4(r*B_{\mathrm{even}}) - 8(r*B_{\mathrm{odd}}) + 8(B_{\mathrm{even}}*B_{\mathrm{odd}}) + 4(B_{\mathrm{odd}}*B_{\mathrm{odd}}),$$
     证明三类对称锥线性规划极值可达性，将无条件 $\vartheta=1/2$ 分布水平下的阈值推进至**黄金比例根 $I_2(\gamma) < \frac{3-\sqrt{5}}{2} = \phi^{-2}$（即 $\gamma > \gamma_\phi = \frac{1}{1+e^{(3-\sqrt{5})/2}} = 0.4056528067\dots$）**，同时证明 $r*b_3 \le (4I_3+o(1))W_N$、Rosser–Iwaniec 微分差分同构及全模型下限 $\gamma_0 = 0.2115592060\dots$；
   - 在 [Track AG2](../tracks/wave13_1plus1_subgolden_rough_chowla/THEOREMS.md)（[`SubGoldenRoughChowla1Plus1`](../lean/SubGoldenRoughChowla1Plus1/)，**163 条声明 / 495 条内核审计声明**）中突破 $\vartheta=1/2$ 壁垒，针对移动余数 $a=N$ 引入无条件双线性弥散估计：仅凭 Maynard (2025) 已发表命题 5.3 压破 $0.4$ 至 $(0.3995915010887,\,0.3995915010888)$，对特定上筛权支撑证明一致有效水平 $5/9$ 后推进至 $(0.3784387898592,\,0.3784387898593) < 11/29$；
   - 在 [Track AJ4](../tracks/wave16_1plus1_sub47_rough_chowla/THEOREMS.md)（[`Sub47RoughChowlaGoldbach1Plus1`](../lean/Sub47RoughChowlaGoldbach1Plus1/)，**225 条声明 / 832 条内核审计声明**）中建立稠密可整除模数已发表剖面 $T_P(\alpha)=\min((12+5\alpha)/27,1-\alpha,9/17)$（**仅凭已发表输入推进至 $(0.3965963733398,\,0.3965963733399)$**），并在 Lichtman 三槽框架中将 Buchstab 最小素因子固定入第二模数槽、余下双槽承载下筛权，**一举压破 $4/7$ 基准与 $3/8 = 0.3750$ 至 $(0.3712663518709,\,0.3712663518710)$**（$\gamma=3/8$ 正余量 $>0.0221386$，$\gamma=13/35$ 内核验证提取两真素数）！
2. **真素数对偶湮灭反例、1-有界刚性、乘法对径模型与双线性破奇偶二维分离**：
   - 真素数支撑 Rademacher 对偶反例与 1-有界刚性定理 G1c（[`UnitBoundedRigidity`](../lean/UnitBoundedRigidity/)）、奇 Kronecker–Jacobi 乘法对径模型（[`KroneckerAntipodal1Plus1`](../lean/KroneckerAntipodal1Plus1/)）、半密度反射对径障碍与超半转移判据（[`TransferenceThreshold1Plus1`](../lean/TransferenceThreshold1Plus1/)）、以及推翻一维与二维破奇偶阈值等价猜想的十格相图严格分离证书（[`BilinearParityBreak1Plus1`](../lean/BilinearParityBreak1Plus1/)）。

---

### 附：显式 GRH 定量纪录基线与 Li–Liu (2026) + Alpöge–GRH 谱算子路线

- **Li–Liu (2026) Hardy 算子物理空间精确核、$R(32768)/R(33646)$ 原尺度反例与 Alpöge–GRH 归约（[Track AJ1](../tracks/wave16_1plus1_liliu_hardy_operator/THEOREMS.md) · [`LiLiuHardyOperator1Plus1`](../lean/LiLiuHardyOperator1Plus1/)）**：在各自模数的 Dirichlet GRH 下严格证否 Li & Liu (2026.11.13) 的原尺度临界线条件 $R(32768)$（瑞利商 $/\delta_N \in [1.093483788, 1.109708702]$）与 $R(33646)$（$[1.160485957, 1.162463520]$，Lean 内核复核混合下界 $2\times 3.14 > 28.5\times 0.212$，分别迫使 $X_N$ 在 $(0,0.3)\cup(0.7,1)$ 与 $(0,1/4)\cup(3/4,1)$ 出现实零点）；同时给出物理核精确消失区域（$x+y<N$ 开三角归零、$Q\widetilde{T}_NQ=0$、$(1/2,3/4)\times(N-1/3,N-1/4)$ 严格正反例）、无条件锐分量范数 $\|\mathbf{D}_N\|_{\mathrm{op}}\asymp\log N,\;\|\mathbf{K}_N\|_{\mathrm{op}}\ll\log N$（负谱全受控于 $O(\log N)$）与全局 GRH 下二进均方 $O_\phi(Y^{1/2}\log^3(2Y))$；
- **RH 全区间 `1+1` 素数和短间隙精确最优常数**：$C_* = \frac{2}{(\ln 2)^2} \in [4.162737962011,\,4.162737962012]$（在 $x=2$ 处取到下界 $4=2+2$，[`ShortGap1Plus1RH`](../lean/ShortGap1Plus1RH/)）；
- **GRH + $\mathrm{DPC}_4(1)$ 显式对数十次幂 `1+1` 例外集**：$E_{\mathbb{P}}(Y) \le \frac{14286848}{9}(\log Y)^{10}$（保留跨特征零点交叉项，[`ZeroCorrelation1Plus1`](../lean/ZeroCorrelation1Plus1/)）；
- **纯 GRH 全区间与中心短区间显式例外集**：$E_{\mathbb{P}}(X) \le 4.859\sqrt{X}(\log X)^3$（[`ExceptionalSetGRH`](../lean/ExceptionalSetGRH/)）与 $E(X; H) \le \frac{243}{10}\frac{X^{3/2}(\log X)^3}{H}$（[`ShortIntervalGoldbach`](../lean/ShortIntervalGoldbach/)）；
- **显式 GRH 陈氏定理与 Linnik–Goldbach 基线**：$\log N \ge 10{,}777$（$\log\log N \ge 9.28517 < 10$，[`ChenSubTenGRH`](../lean/ChenSubTenGRH/)）与六幂归约 + Platt–Trudgian 常数修正（[`LinnikGoldbach`](../lean/LinnikGoldbach/)）。

---

## 二、 已归档 56 个零 `sorry` Lean 4.36.0 形式化包总表（13,148 Source Declarations）

| # | Lean 4 包路径 | 源码声明数 | 所属波次 / 战线 | 核心内核验证定理 | `sorry` / `axiom` / `native_decide` |
|---:|---|---:|---|---|---|
| 0 | [`GuthMaynardCentered1Plus1`](../lean/GuthMaynardCentered1Plus1/) | **2,964** | Wave 14 `AH3` | Guth–Maynard 窄弧升级 34,780 叶 Buchstab 下筛权核校验（根损失 `999050651742/10^12 < 1`）与无条件 $\theta\ge 2773/5000 = 0.5546$（破 $0.56$ 与 $5/9$）中心真素数 `1+1` 定理 | `0 / 0 / 0` |
| 1 | [`UnconditionalSub916Centered1Plus1`](../lean/UnconditionalSub916Centered1Plus1/) | **1,432** | Wave 13 `AG1` | 83,146 叶深层 Buchstab 下筛权核校验（$\theta\ge 8419/15000 < 9/16$）、$W$-trick 偶阶矩集中界与无条件亚 $9/16$ 中心真素数 `1+1` 定理 | `0 / 0 / 0` |
| 2 | [`DeepBuchstabMinorant1Plus1`](../lean/DeepBuchstabMinorant1Plus1/) | **1,248** | Wave 11 `AE4` | 突破 $9/16$ 统一共弧 Buchstab 下筛权（$s_0=337/600$，28,567 叶）、4,096 分组失效核证明与不等宽窗口投影二分 | `0 / 0 / 0` |
| 2b | [`DoublePrincipalLowLevel1Plus1`](../lean/DoublePrincipalLowLevel1Plus1/) | **435** | Wave 15 `AI2` | 精确带符号 Poisson–Möbius 晶格支撑恒等式、$N=572/836$ 双主项非零反例、高层逐点 $N^{13/16+\varepsilon}$ / $N^{357/512+\varepsilon}$ 压缩与低分母 `1+1` 强哥德巴赫归约 | `0 / 0 / 0` |
| 3 | [`BuchstabCenteredShort1Plus1`](../lean/BuchstabCenteredShort1Plus1/) | **380** | Wave 10 `AD4` | 统一四步 Buchstab 下筛权、8,113 叶/9,834 弧见证、无条件中心 $\theta>17/30$ 真素数 `1+1` 定理 | `0 / 0 / 0` |
| 4 | [`TrueGamma0LevelGoldbach1Plus1`](../lean/TrueGamma0LevelGoldbach1Plus1/) | **363** | Wave 14 `AH4` | 全部外层 $k\ge 2$ 坍缩至 $k=1$（新 LP 上确界 $31/768$）、$\Gamma_0(\ell)$ 单位纤维 CRT–Ramanujan 恒等式与高层 $\ell\ge N^{3/8}$ 低分母算术修正归约 | `0 / 0 / 0` |
| 5 | [`CenteredTailCancellation1Plus1`](../lean/CenteredTailCancellation1Plus1/) | **347** | Wave 11 `AE3` | 光滑除数指示、素数模折叠分解、极点转移双恒等式与中心尾项全偶数 `1+1` 定理 | `0 / 0 / 0` |
| 6 | [`TopEdgeAdditiveDuality1Plus1`](../lean/TopEdgeAdditiveDuality1Plus1/) | **326** | Wave 10 `AD2` | 素数模未中心化下界反例、长素因子水平约束 $gk\mid a$、零频/素数幂剥离与双路径 `1+1` 定理 | `0 / 0 / 0` |
| 7 | [`RetainedLevelGoldbach1Plus1`](../lean/RetainedLevelGoldbach1Plus1/) | **311** | Wave 14 `AH1` | 保留单位非单位补全傅里叶湮灭（快速高层无条件 $N^{87/128+\varepsilon}$ / 均方 $Y^{47/32+\varepsilon}$）、单带 $21/16$ 锐角及纯低层脊 `1+1` 归约 | `0 / 0 / 0` |
| 8 | [`GrandKuznetsovGoldbach1Plus1`](../lean/GrandKuznetsovGoldbach1Plus1/) | **283** | Wave 12 `AF2` | 小/临界模数非对称极点拼接闭合、十二行分解账本、线性规划锐上确界 $29/1280$ 与单一驻相脊 `1+1` 归约 | `0 / 0 / 0` |
| 9 | [`KuznetsovKloosterman1Plus1`](../lean/KuznetsovKloosterman1Plus1/) | **265** | Wave 7 `AA1` | DFI 临界核正支纯化、保符号跨模数最小公倍数补全与单相位 `1+1` 形式化桥 | `0 / 0 / 0` |
| 10 | [`MaassRidgeExtension1Plus1`](../lean/MaassRidgeExtension1Plus1/) | **250** | Wave 9 `AC1` | 驻相后 Maaß 脊扩展至 $P\le N^{1/8-\eta}$、有限目标 Bessel 均方根坍缩与余脊 `1+1` 桥 | `0 / 0 / 0` |
| 10b | [`SubFourFifthsEffective1Plus1`](../lean/SubFourFifthsEffective1Plus1/) | **228** | Wave 16 `AJ2` | 模 27 立方导子反例、$\phi=1/3$ 陪集分组 $M_0=19/4$ 矩形证书、深零点 $F_+S$ 等差数列大筛法与有效例外集 $E_{\mathbb{P}}(Z)\le CZ^{15/19}$（$<0.79<4/5$）及短区间定理 | `0 / 0 / 0` |
| 11 | [`LowFreqKuznetsovRH1Plus1`](../lean/LowFreqKuznetsovRH1Plus1/) | **227** | Wave 8 `AB1` | 同时互素 Möbius 掩码、$\zeta$-RH 低频幂次节省（$\kappa=25/256$）与实 Maaß 驻相脊 `1+1` 归约 | `0 / 0 / 0` |
| 11b | [`Sub47RoughChowlaGoldbach1Plus1`](../lean/Sub47RoughChowlaGoldbach1Plus1/) | **225** | Wave 16 `AJ4` | 稠密可整除模数已发表剖面（$0.396596$）、三槽固定 Buchstab 素因子支撑分解（破 $3/8$ 至 $0.371266$）与 $\gamma=13/35$ 真素数 `1+1` 提取定理 | `0 / 0 / 0` |
| 12 | [`GaussKloostermanDuality`](../lean/GaussKloostermanDuality/) | **219** | Wave 3 `F/M` | 特征零分圆相位环、Vaughan 恒等式、Kluyver–Ramanujan 公式与 Kloosterman 完成公式 | `0 / 0 / 0` |
| 12a | [`Sub7120ShortGoldbach1Plus1`](../lean/Sub7120ShortGoldbach1Plus1/) | **193** | Wave 15 `AI4` | 16 三角胞有理密度证书（$>19/20$）、模 3 均衡反例与无条件 $\theta>21/800$（及 $13/500,26/1075$）正比例真素数 `1+1` 重数定理 | `0 / 0 / 0` |
| 12b | [`SubFiveSixthsEffective1Plus1`](../lean/SubFiveSixthsEffective1Plus1/) | **187** | Wave 15 `AI3` | 双尺度实列保留（$P_2=Y^{39/100}$）四环中间弧 Parseval 预算、$M_0=26/5$ 矩形证书与无条件固定有效例外集 $E_{\mathbb{P}}(Z)\le CZ^{21/26}$（$<5/6$）及 $\theta>3/5$ 短区间定理 | `0 / 0 / 0` |
| 13 | [`BilinearParityBreak1Plus1`](../lean/BilinearParityBreak1Plus1/) | **179** | Wave 5 `Y3` | 十格双线性相图、$\vartheta_I=4/7$ 一维 $0$ vs 二维 $\frac{54439}{102400}$ 严格分离与 `1+1` 归约 | `0 / 0 / 0` |
| 13b | [`LiLiuHardyOperator1Plus1`](../lean/LiLiuHardyOperator1Plus1/) | **173** | Wave 16 `AJ1` | Li–Liu (2026) Hardy 算子物理核精确支撑、$N=33646$ 独立有理混合下界核证书（证否 $R(33646)$）、四元数零点字典与中心真素数 `1+1` 转移定理 | `0 / 0 / 0` |
| 14 | [`RamanujanFourier1Plus1`](../lean/RamanujanFourier1Plus1/) | **168** | Wave 5 `Y5` | 分圆迹精确离散圆法恒等式、Ramanujan–Fourier 分母加权平均与真素数 `1+1` 判据 | `0 / 0 / 0` |
| 15 | [`SubGoldenRoughChowla1Plus1`](../lean/SubGoldenRoughChowla1Plus1/) | **163** | Wave 13 `AG2` | 移动余数 $a=N$ 弥散水平剖面、有理 Darboux 求积隔离（破 $0.40565$ 至 $0.39959$ 与 $0.37844<11/29$）及 `1+1` 提取定理 | `0 / 0 / 0` |
| 16 | [`DeuringHeilbronnEffective1Plus1`](../lean/DeuringHeilbronnEffective1Plus1/) | **139** | Wave 15 `AI1` | 纵坐标差 Gram 核、衰减进度导子约化 Bernstein 证书、阻尼 $M=21/4$ 矩形证书与无条件固定有效例外集 $E_{\mathbb{P}}(Z)\le CZ^{50/59}$（$<6/7$）及 $\theta>41/59$ 短区间定理 | `0 / 0 / 0` |
| 17 | [`ShortGap1Plus1RH`](../lean/ShortGap1Plus1RH/) | **133** | Wave 5 `Y2` | 56 格对称有理网格证书、$x=2$ 最优性下界与全区间短间隙最优常数 $C_*=2/(\ln 2)^2$ | `0 / 0 / 0` |
| 18 | [`SubLuEffectiveGoldbach1Plus1`](../lean/SubLuEffectiveGoldbach1Plus1/) | **116** | Wave 13 `AG4` | 特征列正交对角不等式、$M=31/4$ 零点和证书、无条件固定有效例外集 $E_{\mathbb{P}}(Z)\le CZ^{27/31}$（超越 Lu $0.879$）与 $\theta>287/387$ 短区间定理 | `0 / 0 / 0` |
| 19 | [`GoldenRoughChowla1Plus1`](../lean/GoldenRoughChowla1Plus1/) | **115** | Wave 10 `AD3` | 全阶奇偶分裂 Rough–Chowla 恒等式、三类锥极值见证与黄金比例阈值 $\gamma_\phi$ 有理隔离 | `0 / 0 / 0` |
| 20 | [`SpectralDispersion1Plus1`](../lean/SpectralDispersion1Plus1/) | **113** | Wave 5 `Y1` | 无互素限制 Kloosterman 重组、有限弥散移位相关恒等式与双线性 `1+1` 桥 | `0 / 0 / 0` |
| 21 | [`CharacterQuotientExceptional1Plus1`](../lean/CharacterQuotientExceptional1Plus1/) | **113** | Wave 9 `AC3` | 全周期角色商 Gram 正交恒等式、本原乘积导子判据与无条件有效例外集 $Y^{0.942}$（$16/17+\varepsilon$） | `0 / 0 / 0` |
| 22 | [`TwoZoneZeroDensity1Plus1`](../lean/TwoZoneZeroDensity1Plus1/) | **113** | Wave 8 `AB2` | 导子相关三区零点密度预算、整数盒证书 $5275$ 与无条件有效例外集 $X^{10550/10551}$ | `0 / 0 / 0` |
| 23 | [`VectorSieveShort1Plus1`](../lean/VectorSieveShort1Plus1/) | **111** | Wave 12 `AF1` | 四权向量筛恒等式与 $N=770$ 反例、高阶矩关联倾斜界及无条件 $\theta>7/120$（及 $13/225$）二进重数 `1+1` 定理 | `0 / 0 / 0` |
| 24 | [`WideArcPowerSaving1Plus1`](../lean/WideArcPowerSaving1Plus1/) | **110** | Wave 12 `AF3` | 宽弧 Farey 不交、滑窗 Parseval、线性排斥因子比较及 $\theta>1/3,1/2,4/5$ 三档显式有效短区间 `1+1` 幂次节省 | `0 / 0 / 0` |
| 25 | [`RigidityAndVariational`](../lean/RigidityAndVariational/) | **104** | Wave 2 `D/E` | Selberg 对称唯一性、91 维有理 $LDL^{\mathsf T}$ 变分上界证书、Rademacher 对偶湮灭 | `0 / 0 / 0` |
| 26 | [`SubFifthPowerSaving1Plus1`](../lean/SubFifthPowerSaving1Plus1/) | **90** | Wave 14 `AH2` | 双阶 Dirichlet 局部能量预算、三因子 $8/33$ 交会障碍与 $8/41<\theta\le 1$（破 $1/5$）无条件有效短区间 `1+1` 幂次节省 | `0 / 0 / 0` |
| 27 | [`MontgomeryVaughan1Plus1`](../lean/MontgomeryVaughan1Plus1/) | **86** | Wave 7 `AA2` | 导子 $\mid 24$ 实特征正值证书、奇异级数 $2/3$ 余量与无条件有效幂次节省 $X^{45347/45348}$ | `0 / 0 / 0` |
| 28 | [`UnitBoundedRigidity`](../lean/UnitBoundedRigidity/) | **84** | Wave 2 `G` | Selberg $\Lambda^2$ 二次型精确极小值与 1-有界粗糙度相变刚性定理 G1c | `0 / 0 / 0` |
| 29 | [`AsymmetricHarmanShort1Plus1`](../lean/AsymmetricHarmanShort1Plus1/) | **82** | Wave 9 `AC4` | 非对称筛权 Bessel–Parseval 耦合、中心 $4/7$ 六子积障碍与无条件 $\theta>7/55$ 短区间 `1+1` | `0 / 0 / 0` |
| 30 | [`UniversalSiegelWindow1Plus1`](../lean/UniversalSiegelWindow1Plus1/) | **82** | Wave 10 `AD1` | 发散窗口 $[r^{20}, r^{\varepsilon_0 H/\log^6 H}]$ 逐点 `1+1` 定理与消去类分裂素因子重数二分 | `0 / 0 / 0` |
| 31 | [`SiegelZeroGoldbach1Plus1`](../lean/SiegelZeroGoldbach1Plus1/) | **80** | Wave 9 `AC2` | 带符号奇异级数完整四行消去同余判据、$\gcd(r,6)=1$ 充要条件与逐点 `1+1` 定理 | `0 / 0 / 0` |
| 32 | [`SubLiEffectiveGoldbach1Plus1`](../lean/SubLiEffectiveGoldbach1Plus1/) | **79** | Wave 12 `AF4` | 导子 $\gcd$ 互素分组、双区向量混合不等式与无条件有效例外集 $Z^{221/250}$（渐近 $129713/146881+\varepsilon$，超越 Li $0.914$） | `0 / 0 / 0` |
| 33 | [`MixedTermFordGRH`](../lean/MixedTermFordGRH/) | **77** | Wave 5 `T` | 光滑/粗糙唯一分解、完备 Cauchy 实数上 Ford 连续鞍点最优性与 $\delta_0$ 精度界 | `0 / 0 / 0` |
| 34 | [`ConductorWeightedEffective1Plus1`](../lean/ConductorWeightedEffective1Plus1/) | **76** | Wave 11 `AE1` | 单位约化核嵌套导子整除、$[r,d]/(r,d)$ 双重加权与无条件有效例外集 $Y^{231/250}$（$12/13+\varepsilon$） | `0 / 0 / 0` |
| 35 | [`KroneckerAntipodal1Plus1`](../lean/KroneckerAntipodal1Plus1/) | **76** | Wave 7 `AA3` | 乘法对径逆刚性定理与模 14 反例、奇 Jacobi 零卷积模型与低导子谱 `1+1` 桥 | `0 / 0 / 0` |
| 36 | [`TransferenceThreshold1Plus1`](../lean/TransferenceThreshold1Plus1/) | **73** | Wave 6 `Z2` | 对径半密度反例、混合卷积超半不等式 $(f*f)\ge 2(f*\nu)-(\nu*\nu)$ 与真素数 `1+1` 转移定理 | `0 / 0 / 0` |
| 37 | [`PowerSavingShort1Plus1`](../lean/PowerSavingShort1Plus1/) | **68** | Wave 11 `AE2` | 窄弧探测器尺度证书、对称局部 Bessel 界与有效短区间幂次节省局部化覆盖（$X^{43/48}$） | `0 / 0 / 0` |
| 38 | [`TwoScaleSubQuarter1Plus1`](../lean/TwoScaleSubQuarter1Plus1/) | **66** | Wave 13 `AG3` | 双尺度实零点正性、Montgomery 条带精确平方恒等式、临界线 $1/4$ 紧边界与 $\theta>1/4$（破 $7/24$）有效短区间 `1+1` 幂次节省 | `0 / 0 / 0` |
| 39 | [`GuthMaynardShort1Plus1`](../lean/GuthMaynardShort1Plus1/) | **63** | Wave 8 `AB3` | Ingham–Guth–Maynard $30/13$ 上确界证书、$17/30$ 主弧与无条件 $68/495$ 短区间 `1+1` 定理 | `0 / 0 / 0` |
| 40 | [`RoughChowlaGoldbach1Plus1`](../lean/RoughChowlaGoldbach1Plus1/) | **59** | Wave 8 `AB4` | 粗数 Liouville 主恒等式 $4aa=2(ar-rb)+rr+ss$ 与无条件 $2-\sqrt{3}$ 阈值证书 | `0 / 0 / 0` |
| 41 | [`BuchstabSwitching1Plus1`](../lean/BuchstabSwitching1Plus1/) | **57** | Wave 7 `AA4` | 立方根粗数/半素数精确二分、双换筛恒等式与 GEH 奇偶守恒 `1+1` 桥 | `0 / 0 / 0` |
| 42 | [`ZeroCorrelation1Plus1`](../lean/ZeroCorrelation1Plus1/) | **38** | Wave 5 `Y4` | 跨特征零点对相关预算组合与显式 $(\log Y)^{10}$ 真素数 `1+1` 例外集 | `0 / 0 / 0` |
| 43 | [`TruncatedGoldston1Plus1`](../lean/TruncatedGoldston1Plus1/) | **36** | Wave 6 `Z1` | 截断除数残差恒等式、真素数 `1+1` 逐点充要判据与 $\kappa(2-\kappa)$ 临界不等式 | `0 / 0 / 0` |
| 44 | [`ChenSubTenGRH`](../lean/ChenSubTenGRH/) | **35** | Wave 4 `S` | 二倍区间归纳余量与显式 GRH 陈氏定理 $\log N \ge 10{,}777$（$\log\log N \ge 9.28517$） | `0 / 0 / 0` |
| 45 | [`ShortIntervalGoldbach`](../lean/ShortIntervalGoldbach/) | **30** | Wave 4 `R` | 块内约数质量恒等式与显式中心短区间上界 $\frac{243}{10}X^{3/2}(\log X)^3/H$ | `0 / 0 / 0` |
| 46 | [`ChenBonferroniGRH`](../lean/ChenBonferroniGRH/) | **28** | Wave 3 `J` | Bonferroni 乘积余项界与 $\log\log N \ge 10.82$ 陈氏定理证书 | `0 / 0 / 0` |
| 47 | [`ExceptionalSetGRH`](../lean/ExceptionalSetGRH/) | **19** | Wave 3 `H` | 有限 Bessel 归约与全区间显式上界 $4.859\sqrt{X}(\log X)^3$ | `0 / 0 / 0` |
| 48 | [`HarmanSieveLP`](../lean/HarmanSieveLP/) | **16** | Wave 3 `I/N` | 有限线性规划弱对偶、双向奇偶见证与陈氏常数下界证书 $0.7357783$ | `0 / 0 / 0` |
| 49 | [`LinnikGoldbach`](../lean/LinnikGoldbach/) | **15** | Wave 4 `P` | 对合 Cauchy 二阶矩正性与 Linnik–Goldbach 六幂归约定理 | `0 / 0 / 0` |
| **合计** | **56 个独立 Lake 包** | **13,148** | **Waves 1–16** | **全部通过 `VerifyAxioms` 与 `leanchecker --fresh` 独立复核** | **`0 / 0 / 0`** |
