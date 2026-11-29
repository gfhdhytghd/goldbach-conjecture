# 二元哥德巴赫问题的圆法估计

设 $\mathbb T=\mathbb R/\mathbb Z$，取质量为 $1$ 的 Haar 测度。记 $e(t)=\exp(2\pi i t)$，$\Lambda(p^j)=\log p$（$j\ge1$），其余 $\Lambda(n)=0$。所有表示均计顺序。情形 I 假设黎曼猜想（RH）及狄利克雷 $L$ 函数的广义黎曼猜想（GRH）。情形 II 的推导不使用这两个假设。2026 年的形式化项目不充当本文的证明步骤。[Lean 项目](https://github.com/leanprover-community/riemann-hypothesis)

| 命题 | 结论 | 适用范围 |
|---|---|---|
| A1 | 全圆能量为 $(1+o(1))N\log N$。全圆能量为 $O(N)$ 的任意近似，至多改变它 $O(N\sqrt{\log N})$ | 两种情形；此误差阶可达到 |
| A2 | 两素数表示的例外数在 GRH 下为 $O(\sqrt X\log^3 X)$。无条件可用 Pintz 的 $O(X^{0.72})$ | 对目标偶数计数；文中另证限制两个加数位置的结论 |
| A3 | 在给定主弧下界后，一个带固定正余量的次弧傅里叶系数界足以推出两素数表示 | 主弧下界有无条件实例；逐个偶数的次弧假设仍待证明 |

## 1. 权、局部因子和例外集合

对 $N\in\mathbb N$ 设
$$
 S_N(\alpha)=\sum_{m\le N}\Lambda(m)e(m\alpha),\qquad
 R(N)=\sum_{u+v=N}\Lambda(u)\Lambda(v).
$$
由 $\int_{\mathbb T}e(j\alpha)\,d\alpha=\mathbf1_{j=0}$，
$$
 R(N)=\int_{\mathbb T}S_N(\alpha)^2e(-N\alpha)\,d\alpha.
 \tag{1}
$$
记 $R_{\mathbb P}(N)=\sum_{p+p'=N}\log p\log p'$，$D(N)=R(N)-R_{\mathbb P}(N)$。至多有 $\sqrt N+N^{1/3}\log_2 N=O(\sqrt N)$ 个不同的真素数幂 $p^j\le N$（$j\ge2$）。钉住其中一个加数及其位置，另一个加数即已确定。因此
$$
 0\le D(N)\ll \sqrt N\log^2(2N).
 \tag{2}
$$
有界非负权加在每个加数上时，上界乘以权的上确界的平方。题设的 $E(X)=\#\{2\le k\le X:2\mid k,\ R(k)=0\}$ 满足 $E(X)\le E_{\mathbb P}(X)$，后者以 $R_{\mathbb P}(k)=0$ 定义。约定从 $4$ 开始计数只改变常数项。

令 $\mu$ 为莫比乌斯函数，$\varphi$ 为欧拉函数。写 $c_q(k)=\sum_{a\bmod q}^{*}e(ak/q)$，星号限于既约剩余类。莫比乌斯反演给出 $c_q(k)=\sum_{d\mid(q,k)}d\mu(q/d)$。由中国剩余定理，$c_q(k)$ 对 $q$ 乘法。平方自由的 $q$ 满足 $|c_q(k)|\le(q,k)$，因为每个 $c_p(k)$ 在 $p\mid k$ 时为 $p-1$，其余为 $-1$。从而偶数 $k$ 的奇异级数为
$$
 \mathfrak S(k)=\sum_{q\ge1}\frac{\mu(q)^2 c_q(k)}{\varphi(q)^2}
 =2C_2\prod_{\substack{p\mid k\\p>2}}\frac{p-1}{p-2},\qquad
 C_2=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)>0 .
 \tag{3}
$$

下面两项估计也说明上述欧拉乘积收敛。由 $q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)$ 及 $\sum_d\mu^2(d)/(d\varphi(d))=\prod_p(1+1/(p(p-1)))<\infty$，有
$$
 \sum_{q\le U}\frac q{\varphi(q)}\ll U,\qquad
 \sum_{q\le U}\frac1{\varphi(q)}\ll\log(2U),\qquad
 q/\varphi(q)\ll\log(2q).
 \tag{4}
$$
第二式用分部求和，第三式用除数恒等式并扩大求和范围。对 $0<\epsilon<1$ 和 $k\ge1$，记 $\mathfrak S_U$ 为 (3) 中的前 $U$ 项，$\tau(k)$ 为除数个数。由 (4) 得 $\varphi(q)^{-2}\ll_\epsilon q^{-2+\epsilon}$。用 $(q,k)\le\sum_{d\mid(q,k)}d$ 得
$$
 |\mathfrak S(k)-\mathfrak S_U(k)|
 \ll_\epsilon \sum_{d\mid k}d^{-1+\epsilon}\sum_{j>U/d}j^{-2+\epsilon}
 \ll_\epsilon \tau(k)U^{-1+\epsilon}.
 \tag{5}
$$
这里对 $d\le U$ 用积分比较，对 $d>U$ 用整级数的和。特别地，对每个固定 $k$ 都有绝对收敛。后面还用到 $\tau(k)\ll_\epsilon k^\epsilon$：在 $\prod_{p^a\parallel k}(a+1)$ 中，大素数满足 $a+1\le2^a\le p^{\epsilon a}$，有限个小素数各自有界地损失一个常数。

偶数上的 $\inf\mathfrak S(k)=2C_2$，所有 $2$ 的幂均取到。还一致有 $\mathfrak S(k)\ll\log\log(3k)$。事实上，$(p-1)/(p-2)$ 与 $(1-1/p)^{-1}$ 的比为 $1+1/(p(p-2))$，这些比的乘积有界。对 $p\le \log(3k)$ 应用 Mertens 乘积上界。较大的素因子至多有 $\log k/\log 2$ 个，每项对乘积对数的贡献 $O(1/\log(3k))$。

## 2. 定理 A1　Parseval 障碍的适用范围

**定理。** 记 $P(N)=\|S_N\|_2^2$。在 RH 下有
$$
 P(N)=\sum_{m\le N}\Lambda(m)^2
 =N\log N-N+O(\sqrt N\log^3(2N)).
 \tag{6}
$$
无条件也有 $P(N)=N\log N-N+o(N)$。若 $\|M\|_2^2\le C N$，则
$$
 \|S_N-M\|_2^2=N\log N+O_C(N\sqrt{\log N}).
 \tag{7}
$$
若 $M=S_N\mathbf1_{\mathfrak M}$ 且 $\int_{\mathfrak M}|S_N|^2\le CN$，则
$$
 \int_{\mathfrak m}|S_N|^2=\|S_N-M\|_2^2=N\log N+O_C(N),
 \qquad \mathfrak m=\mathbb T\setminus\mathfrak M.
 \tag{8}
$$
此时更精确地等于 $N\log N-N-\int_{\mathfrak M}|S_N|^2+o(N)$。(7)、(8) 的左端与 $\mathfrak S(N)N$ 之比在偶数上均趋于无穷。

**证明。** 展开 $S_N\overline{S_N}$ 并积分即得 Parseval 等式。设 $\vartheta(x)=\sum_{p\le x}\log p$。真素数幂对 $P(N)$ 的贡献至多为 $\log N\cdot\vartheta(\sqrt N)\ll\sqrt N\log N$。对素数部分使用 Stieltjes 分部积分，
$$
 \sum_{p\le N}(\log p)^2=\vartheta(N)\log N-\int_2^N\vartheta(t)\frac{dt}{t}.
$$
RH 给出 $\vartheta(t)=t+O(\sqrt t\log^2(2t))$，代入即得 (6)。无条件代入经典素数定理的余项 $O(t\exp(-c\sqrt{\log t}))$ 即可。式 (7) 来自
$$
 \big|\|S_N-M\|_2^2-P(N)\big|
 \le 2\sqrt{P(N)}\|M\|_2+\|M\|_2^2 .
$$
式 (8) 来自不交支撑的正交性。最后应用 (3) 后的一致上界。$\square$

**题设中三个加强的检验。**

1. 只限制 $\int_{\mathfrak M}|M|^2$，甚至不能保证正的剩余能量。取 $M=S_N$，$\mathfrak M=\varnothing$ 即可。也可取使 $\int_{\mathfrak M}|S_N|^2\le1$ 的正测度短弧。
2. 即使在全圆上控制 $M$，(7) 一般也已经最优。取 $\mathfrak M=\mathbb T$，$M=S_N/\sqrt{\log N}$。此时 $\|M\|_2^2\sim N$，而 $\|S_N-M\|_2^2=N\log N-2N\sqrt{\log N}+O(N)$。将 $M$ 变号可取得反向偏差。一般正交投影若捕获 $O(N)$ 能量，也满足 (8) 的平方范数结论。
3. 题给 (6) 的 $O(\sqrt N\log^2 N)$ 少了一个由端点权 $\log N$ 引入的因子。若能证明该加强式，先减去真素数幂，再以 $1/\log t$ 分部积分，即得 $\vartheta(x)=x+O(\sqrt x\log x)$。具体地，设 $F(t)=\sum_{p\le t}\log^2p$，则 $\vartheta(x)=F(x)/\log x+\int_2^x F(t)\,dt/(t\log^2 t)$。主项的导数为 $\log t$，加强式的余项给上述更强的素数定理。本文只使用标准 RH 推论 (6)。[Schoenfeld，第 6 节](https://www.ams.org/mcom/1976-30-134/S0025-5718-1976-0457374-X/S0025-5718-1976-0457374-X.pdf)

大能量本身对单个傅里叶系数没有正下界。例如 $T(\alpha)=Ae(m\alpha)$，若 $2m\ne N$，则 $\|T\|_2^2=|A|^2$ 可以任意大，而 $\widehat{T^2}(N)=0$。A1 限制的是先取绝对值的估计方法。

### 2.1 Farey 覆盖与误差包络

取 $Q=\lfloor\sqrt N\rfloor$。Dirichlet 逼近给出 $(a,q)=1$，$q\le Q$，$\alpha=a/q+\beta$，$|\beta|\le1/(qQ)$。固定一个既约类 $b\bmod q$，令 $\Delta_b(t)=\psi(t;q,b)-t/\varphi(q)$。对该类作分部积分，取 $L=\log(2N)$，得到
$$
 \left|\int_{0^-}^{N}e(\beta t)\,d\Delta_b(t)\right|
 \le |\Delta_b(N)|+2\pi|\beta|\int_0^N|\Delta_b(t)|\,dt
 \ll \sqrt N L^2(1+N|\beta|)
 \ll \frac{N L^2}{q}.
 \tag{9}
$$
用到的 GRH 输入为 $|\Delta_b(t)|\ll\sqrt t\log^2(2qt)$（$t\ge2$）。这一步针对单个剩余类。用三角不等式对 $b$ 求和另有 $\varphi(q)$ 因子；非互素项只来自 $p\mid q$ 的幂，总权 $O(\omega(q)L)$。若从一开始对特征使用 GRH，特征系数的平均绝对值至多为 $\sqrt{\varphi(q)}$，仍有模数损失，详见 (14) 的证明。

即使暂时给整个加法和使用单类的乐观包络 $B(\beta)=\sqrt N L^2(1+N|\beta|)$，弧上平方预算仍为
$$
 \sum_{q\le Q}\sum_{a\bmod q}^{*}
 \int_{-1/(qQ)}^{1/(qQ)} B(\beta)^2\,d\beta
 \asymp N^{3/2}L^4.
 \tag{10}
$$
上界由 $N^2 L^4 Q^{-1}\sum_{q\le Q}\varphi(q)/q^3\ll N^2L^4/Q$ 得到。下界只需 $q=1$ 和 $1/(4Q)\le\beta\le1/(2Q)$。若将圆切成以相邻 Farey 分数的中介分数为端点的不交单元，每一侧半宽在 $[1/(2qQ),1/(qQ)]$，故量级相同。式 (10) 计算的是人为放大后的**上界函数**。实际误差的平方积分并无由此而来的下界。若将特征的 $\sqrt q$ 损失也计入 (9)，同一粗算至多再多一个 $\log(2Q)$。覆盖定理只保证某个近似分数存在，不能提供二元系数所需的相位抵消。

对一个具体模型还能给出相反方向的检验。在阶 $Q$ 的 Farey 单元上令 $M=\mu(q)V_N(\beta)/\varphi(q)$，其中 $V_N(\beta)=\int_0^N e(\beta t)\,dt$。由 $\int_{\mathbb R}|V_N|^2=N$ 及 (4)，$\|M\|_2^2\ll N\log(2Q)$，故**实际**的 $\|S_N-M\|_2^2\ll N\log N$。此外，$Q=\lfloor\sqrt N\rfloor$ 时，每个单元都包含 $|\beta|\le1/(4N)$，其上 $|V_N|\gg N$。于是 $\|M\|_2^2\gg N\sum_{q\le Q}\mu^2(q)/q\gg N\log(2Q)$。末步由平方自由数的正下密度及分部求和得到；至多 $y\sum_{d\ge2}d^{-2}<3y/4$ 个 $q\le y$ 带有平方因子。由此可见，常用的扩展主弧模型本身就可能超出 (7) 的 $O(N)$ 能量预算。

### 2.2 三元问题的额外因子

对奇数 $N$，$R_3(N)=\int_{\mathbb T} S_N^3 e(-N\alpha)\,d\alpha$。在适当的对数主弧外，
$$
 \left|\int_{\mathfrak m}S_N^3 e(-N\alpha)\,d\alpha\right|
 \le\sup_{\mathfrak m}|S_N|\cdot P(N)=o(N^2).
 \tag{11}
$$
例如取 $P=(\log N)^{14}$，用半宽约 $P/(qN)$、$q\le P$ 的主弧（可取 Dirichlet 阶 $T=\lfloor N/P\rfloor$，半宽 $1/(qT)$）。次弧上有 $P<q\le T$ 和 $|\alpha-a/q|\le q^{-2}$。Vinogradov–Vaughan 的无条件估计
$$
 |S_N(\alpha)|\ll
 (Nq^{-1/2}+N^{4/5}+\sqrt{Nq})\log^4(2N)
$$
给出 $\sup_{\mathfrak m}|S_N|\ll N/(\log N)^3$。三元主项为 $\tfrac12\mathfrak S_3(N)N^2$。在奇数上，$p=2$ 的因子为 $2$；奇素数因子为 $1-(p-1)^{-2}$（$p\mid N$）或 $1+(p-1)^{-3}$（$p\nmid N$）。因而主项一致地与 $N^2$ 同阶。这个渐近论证同时适用于两种情形。Helfgott 将三元结论推广到每个奇数 $N\ge7$，用到了显式常数、光滑权、大筛和有限验证。二元积分若取绝对值只剩 $\int_{\mathfrak m}|S_N|^2$；两者之差正是 (11) 中的上确界因子。[Vaughan，The Hardy–Littlewood Method，第 3 章](https://doi.org/10.1017/CBO9780511470929)；[Helfgott，次弧](https://arxiv.org/abs/1205.5252)；[Helfgott，三元定理](https://arxiv.org/abs/1312.7748)

## 3. 定理 A2　例外数和限制加数位置的短区间

**定理。** 对每个固定 $A>0$，写 $L=\log(2X)$，有下列结论。

* 在情形 I，$E(X)\le E_{\mathbb P}(X)\ll\sqrt X L^3$。
* 在情形 II，$E(X)\le E_{\mathbb P}(X)\ll X^{0.72}$。这里使用 Pintz 的零点估计。Montgomery–Vaughan 较早给出某个 $\delta>0$ 的 $O(X^{1-\delta})$ 界。
* 在情形 I，若 $H\ge\sqrt X L^{2A+10}$，则 $X\le 2n\le 2X$ 中，除 $O_A(XL^{-A})$ 个偶数外，均有 $p_1+p_2=2n$ 且 $|p_1-n|=|p_2-n|\le H$。特别地，每个固定 $\epsilon>0$ 都允许 $H=X^{1/2+\epsilon}$。这里给出充分的长度，未作最优化。
* 无条件时，Coppola–Laporta 的二次均值定理给出同一类短区间结论，长度可取 $H=X^{5/8+\epsilon}$；其定理 2 对存在性还给出 $7/12+\epsilon$。两条历史界均只作为明确的可用范围。

### 3.1 Bessel 不等式究竟给出什么

在一段目标区间内固定同一个 $S=S_X$ 和同一个可测集 $\mathfrak m$。写 $\widehat F(k)=\int_{\mathbb T} F(\alpha)e(-k\alpha)\,d\alpha$，$I_{\mathfrak m}(k)=\widehat{\mathbf1_{\mathfrak m}S^2}(k)$。对有限整数集 $K$，展开下式的平方得到
$$
 0\le\left\|F-\sum_{k\in K}\widehat F(k)e(k\,\cdot)\right\|_2^2
 =\|F\|_2^2-\sum_{k\in K}|\widehat F(k)|^2.
$$
取 $K=\{2n:2n\le X,\ n\ge1\}$ 即得
$$
 \sum_{2n\le X}|I_{\mathfrak m}(2n)|^2
 \le\int_{\mathfrak m}|S(\alpha)|^4\,d\alpha .
 \tag{12}
$$
例如在 $X/2<k\le X$，若除 $B$ 个偶数外 $\Re I_{\mathfrak M}(k)\ge bX$（$b>0$），则每个其余的两素数例外均满足 $|I_{\mathfrak m}(k)|\ge bX-D(k)\ge bX/2$。于是
$$
 E_{\mathbb P}(X)-E_{\mathbb P}(X/2)
 \le B+\frac4{b^2X^2}\int_{\mathfrak m}|S|^4.
 \tag{13}
$$
若只统计 $R(k)=0$ 的例外，可以直接以 $bX$ 替代 $bX/2$。若取 $\mathfrak m=\varnothing$，(12) 两端同为零，却不提供任何主弧下界。这说明 (12) 单独不能确定例外数的指数。以下在 GRH 下给出所需的估计，连同主弧近似的误差一起取 Bessel 均值。

### 3.2 GRH 下的局部指数和

固定实光滑函数 $0\le w\le1$，支撑于 $[-1,1]$，在 $[-1/2,1/2]$ 上等于 $1$。设 $x\asymp X$，$1\le h\le x/4$，$f(t)=w((t-x)/h)$。定义
$$
 S_f(\alpha)=\sum_{m\ge1}\Lambda(m)f(m)e(m\alpha),\qquad
 V(\beta)=\int_{\mathbb R} f(t)e(\beta t)\,dt .
$$
对 $1\le q\le X$，$(a,q)=1$，$|\beta|\le1$，有
$$
 S_f(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}V(\beta)
 +O_w\big((\sqrt{qX}+h\sqrt{q|\beta|})L\big).
 \tag{14}
$$
证明同时说明为何在 (9) 的三角不等式之外还可取得改进。指数平滑权的对应估计可参见 Languasco–Zaccagnini 引理 6；下面给出适合移动紧支撑权的论证。[Languasco–Zaccagnini](https://arxiv.org/pdf/1101.3489)

**证明。** 对本原特征 $\chi$（包括模 $1$ 的特征），用 $g(t)=f(t)e(\beta t)$，$\widetilde g(s)=\int g(t)t^{s-1}\,dt$。紧支撑显式公式给出
$$
 \sum_m\Lambda(m)\chi(m)g(m)
 =\mathbf1_{\chi\ {\rm principal}}\widetilde g(1)
 -\sum_{\rho}\widetilde g(\rho)+O_w(h/X).
 \tag{15}
$$
这里 $\rho$ 遍历非平凡零点，按重数计。为说明余项，将 $-(L'/L)(s,\chi)\widetilde g(s)$ 在 $\Re s=2$ 上的 Mellin 反演积分左移。极点 $1$ 和非平凡零点的留数给出前两项。平凡零点 $-j$ 的总贡献至多为 $\int |f(t)|\sum_{j\ge0}t^{-j-1}dt\ll h/X$。移线路径可取远离零点的横边，$\widetilde g$ 在每条固定竖带沿虚部任意次幂衰减。最后取左边 $\Re s=-m-1/2$ 趋向负无穷。由函数方程和右半平面的绝对收敛，左边的对数导数至多为 $O(\log(q(2+m+|\Im s|)))$；对 Mellin 核分部积分两次所得多项式因子被 $(x-h)^{-m}$ 吸收。此处先固定 $x,h,\beta$ 再移线，因此这一步不引入参数一致性的损失。[Helfgott，显式公式](https://webusers.imj-prg.fr/~harald.helfgott/anglais/PartIVapril1.pdf)

情形 I 下 $\rho=1/2+i\gamma$。每个单位高度区间的零点数为 $O(\log(2q(2+|t|)))$，其中 $t$ 为其左端点。可对完备 $L$ 函数取 Hadamard 对数导数的实部：在 $s=2+it$ 处，函数方程消去实常数，$\sum_\rho\Re(s-\rho)^{-1}$ 等于 $\tfrac12\log(q/\pi)+\tfrac12\Re(\Gamma'/\Gamma)((s+a_\chi)/2)+\Re (L'/L)(s,\chi)+O(1)$，其中 $a_\chi\in\{0,1\}$。用 Stirling 公式及绝对收敛的狄利克雷级数即得上界。$|\gamma-t|\le1$ 的每一项对左端有绝对正常数的贡献。

现证 $\sum_\rho|\widetilde g(\rho)|\ll_w(\sqrt X+h\sqrt{|\beta|})L$。令 $\delta=h/x$，$v=\log(t/x)$，$u=\gamma+2\pi\beta x$，并定义
$$
 F(v)=e^{v/2}w\!\left(\frac{x(e^v-1)}h\right)
       e\!\left(\beta x(e^v-1-v)\right),\qquad
 G(u)=\int_{\mathbb R}F(v)\exp(iuv)\,dv .
$$
于是 $|\widetilde g(1/2+i\gamma)|=\sqrt x\,|G(u)|$。置 $B=\delta^{-1}+|\beta|h\ge1$。在长度 $O(\delta)$ 的支撑上，$|F|\ll1$，$|F'|\ll_w B$，因为残余相位的导数为 $2\pi\beta x(e^v-1)$。Plancherel 公式分别用于 $F,F',vF,(vF)'$，给出
$$
 \int_{\mathbb R}(1+u^2/B^2)(|G(u)|^2+|G'(u)|^2)\,du\ll_w\delta.
$$
单位区间 $J$ 上有 $\sup_J|G|^2\ll\int_J(|G|^2+|G'|^2)$，由微积分基本定理及 Cauchy–Schwarz 即得。令 $b_j$ 为落入 $j\le u<j+1$ 的零点数。前述计数给出
$$
 \sum_{j\in\mathbb Z}\frac{b_j^2}{1+j^2/B^2}\ll B L^2.
$$
事实上 $b_j\ll\log(2q(2+|j|+2\pi|\beta|x))$；在 $|j|\le2B$ 上直接求和，对 $2^k B<|j|\le2^{k+1}B$ 求和使用 $\sum_{k\ge1}2^{-k}(L+k)^2\ll L^2$。对 $\sum_j b_j\sup_{[j,j+1]}|G|$ 用带权 Cauchy–Schwarz，得到 $O_w(\sqrt{\delta B}\,L)$。乘 $\sqrt x$ 即得所需的零点和估计。

若 $\chi\bmod q$ 非本原，替换为诱导它的本原特征，至多损失 $\sum_{p\mid q}\sum_{p^j\le x+h}\log p\ll L^2$。加法相位在单位群上的特征系数为
$$
 u_\chi=\frac{1}{\varphi(q)}\sum_{b\bmod q}^{*} e(ab/q)\overline{\chi(b)}.
$$
离散 Parseval 给出 $\sum_\chi|u_\chi|^2=1$，故 $\sum_\chi |u_\chi|\le\sqrt{\varphi(q)}$。主特征系数为 $\mu(q)/\varphi(q)$。加回非单位类上的素数幂同样只损失 $O(L^2)$。代入 (15) 后，$O(\sqrt q L^2)$ 被 $O(\sqrt{qX}L)$ 吸收，(14) 得证。$\square$

### 3.3 同一组弧上的主项和均方余项

取整数 $2\le T\le\sqrt X$。对每个既约 $a/q$，$q\le T$，取对称核弧 $|\beta|\le1/(2qT)$，弧的并为 $\mathfrak M$。弧内部不交，因为不同分数距离至少为 $1/(qq')$。在这些弧上定义 $B_T(\alpha)=\mu(q)V(\beta)/\varphi(q)$，在其补集 $\mathfrak m$ 上令 $B_T=0$。端点的选择不影响积分。设
$$
 U_T=(\sqrt{TX}+h/\sqrt T)L+T\log(2T).
$$
在主弧上，(14) 直接给出 $|S_f-B_T|\ll_w U_T$。在次弧上取阶 $T$ 的 Dirichlet 逼近，$1/(2qT)<|\beta|\le1/(qT)$。由分部积分 $|V(\beta)|\ll_w\min(h,|\beta|^{-1})$，故 $|\mu(q)V(\beta)/\varphi(q)|\ll_w T\log(2T)$，这里用了 (4)。所以
$$
 \|S_f-B_T\|_\infty\ll_w U_T,\qquad
 \|B_T\|_2^2\ll_w h\sum_{q\le T}\frac1{\varphi(q)}\ll_w hL.
$$
第二式对每个 $q$ 应用 $\int_{\mathbb R}|V|^2=\int |f|^2$。若 $h\ge\sqrt X L$，则 Parseval 及对 $w^2$ 使用 (14) 中的 $q=1,\beta=0$ 给出
$$
 \|S_f\|_2^2=\sum\Lambda(m)^2 f(m)^2\ll L\sum\Lambda(m)f(m)^2\ll_w hL.
$$
注意 $w^2$ 也满足引理的光滑性条件。Bessel 不等式现在同时控制两种误差：
$$
 \begin{aligned}
 \sum_{k\in\mathbb Z}\big|\widehat{S_f^2}(k)-\widehat{B_T^2}(k)\big|^2
 &\le \|S_f^2-B_T^2\|_2^2\\
 &\le \|S_f-B_T\|_\infty^2(\|S_f\|_2+\|B_T\|_2)^2
 \ll_w U_T^2 h L .
 \end{aligned}\tag{16}
$$
在 $\mathfrak m$ 上，右边所控制的积分正是 (12) 中的四次矩；在 $\mathfrak M$ 上，还有不可省略的 $\int|S_f^2-B_T^2|^2$。

由傅里叶反演，$\int_{\mathbb R}V(\beta)^2e(-k\beta)\,d\beta=(f*f)(k)$。将每条弧延长到实线，按分母分组，有
$$
 \widehat{B_T^2}(k)=(f*f)(k)\mathfrak S_T(k)+O_w(T^2).
 \tag{17}
$$
事实上每条弧缺少的积分绝对值至多为 $O_w(qT)$；乘 $\mu(q)^2/\varphi(q)^2$ 并对分子、分母求和，损失 $\ll_w T\sum_{q\le T}q/\varphi(q)\ll_w T^2$。若 $k=2n$ 且 $|n-x|\le h/4$，则 $(f*f)(k)\ge h-2|n-x|\ge h/2$，因为两个 $f=1$ 区间的交集具有这个长度。

### 3.4 全区间的 GRH 指数

在 $X\le k=2n\le2X$ 内取 $h=X/32$，用有限个 $|n-x|\le h/4$ 的区块覆盖所有中心。取 $T=\lfloor c\sqrt X\rfloor$，绝对常数 $c>0$ 待选。由 (5) 及 $\tau(k)\ll_\epsilon k^\epsilon$（例如两处均取 $\epsilon=1/10$），在该区间上一致有 $\mathfrak S_T(k)\ge C_2$，只须 $X$ 足够大。取 $c$ 足够小，使 (17) 的误差至多为 $C_2h/4$。于是 $\widehat{B_T^2}(k)\ge C_2h/4$。在一个两素数例外上，非负系数 $\widehat{S_f^2}(k)$ 至多为 (2) 的右端；它小于 $C_2h/8$。每个这类例外因而给 (16) 左端贡献 $\gg X^2$。又 $U_T\ll_c X^{3/4}L$，单个区块的例外数至多为
$$
 \ll X^{-2}\big(X^{3/4}L\big)^2 XL
 = X^{1/2}L^3 .
 \tag{18}
$$
对有限个区块求和，再在 $[1,X]$ 作二进分段；$\sum_{j\ge0}2^{-j/2}<\infty$。这给出定理中的全区间估计。Hardy–Littlewood 的历史形式为 $O_\epsilon(X^{1/2+\epsilon})$。Goldston 在 1989 年 Amalfi 会议论文（1992 年出版，115–155 页）中给出对数幂改进。上面的推导使用局部光滑权，直接得到幂 $3$。[Hardy–Littlewood 原文](https://doi.org/10.1112/plms/s2-22.1.46)；[Pintz 对历史结果的出处说明](https://arxiv.org/pdf/1804.09084)

### 3.5 中心附近的两个素数

这里 $H$ 限制的是加数的位置。单凭全区间例外界，即使已知某个 $2n$ 有表示，它的两个素数仍可能远离 $n$。下述论证在取傅里叶系数之前就限制两个加数。

令 $B=A+2$，$h=\min(H/2,X/32)$，$T=\lfloor L^{2B+4}\rfloor$。当 $H\ge\sqrt X L^{2A+10}$ 且 $X$ 足够大时，有 $h\gg\sqrt X L^{2B+6}$，故 $U_T\ll_A hL^{-B}$。用 $O(X/h)$ 个 $|n-x|\le h/4$ 的区块覆盖 $n\in[X/2,X]$。每个正权加数 $p$ 满足 $|p-n|\le5h/4\le H$。在每个区块内，
$$
 \sum_{k=2n,\ |n-x|\le h/4}\tau(k)
 \ll \sum_{d\le\sqrt{3X}} (h/d+1)\ll hL .
$$
第一步将每对因子按较小者计数，隐含常数吸收顺序。对 (5) 取 $\epsilon=1/2$，便知除 $O(hL/\sqrt T)$ 个目标外，$|\mathfrak S(k)-\mathfrak S_T(k)|\le C_2$。其余目标的 (17) 至少为 $C_2h/4$，因为 $T^2=o(h)$。若仍无要求的素数对，$\widehat{S_f^2}(k)\ll\sqrt X L^2=o(h)$。由 (16)，每块这种例外至多有 $O_A(h L^{1-2B})$ 个。合并两类例外得
$$
 \#\{X\le2n\le2X:\ \nexists\,p_1+p_2=2n,\ |p_1-n|\le H\}
 \ll_A X\big(L/\sqrt T+L^{1-2B}\big)\ll_A XL^{-A}.
 \tag{19}
$$
这也说明仅取得 $[n-H,n+H]$ 中一个素数的结论还缺少其关于 $n$ 的镜像同为素数的条件。

无条件的独立比较如下。Coppola–Laporta 定理 1 在本文使用的 $X^{5/8+\epsilon}\le H\le X/4$ 范围内给出 $\sum_{X<2n\le2X}|R_H(2n)-2H\mathfrak S(2n)|^2\ll_{A,\epsilon}XH^2 L^{-A}$，其中 $R_H$ 只计距 $n$ 小于 $H$ 的加数；更大的 $H$ 可用存在性的单调性处理。在无素数对的目标上用 (2)，每个目标消耗 $\gg H^2$ 的均方预算，故例外数 $\ll_{A,\epsilon}XL^{-A}$。其定理 2 取线性系数都是 $1$，给出 $H=X^{7/12+\epsilon}$ 量级的存在性结论。限制**目标**落在一个短区间是另一种问题，例如 Languasco–Perelli 在 RH 下证明每个充分大的 $[y,y+C\log^2 y]$ 含有一个可表示的偶数。量词与 (19) 不同。[Coppola–Laporta，定理 1、2](https://www.giovannicoppola.name/files/articoli/8_giovanni_coppola_number_theory_seminar_politecnico_torino_245.pdf)；[Languasco–Perelli](https://aif.centre-mersenne.org/item/AIF_1994__44_2_307_0/)

### 3.6 无条件例外指数中用到的外部定理

Montgomery–Vaughan 证明存在绝对 $\delta>0$ 使 $E_{\mathbb P}(X)\ll X^{1-\delta}$。Pintz 的 2018 年预印本，定理 1，给出充分大 $X$ 上的 $E_{\mathbb P}(X)<X^{0.72}$，起点无效。二者直接适用于第 1 节的 $E(X)$。为指明指数的来源，以下给出从分析输入到计数界的推导；Pintz 的零密度和零点排斥定理作为外部定理使用。[Montgomery–Vaughan 原文](https://doi.org/10.4064/aa-27-1-353-370)；[Pintz，第二部分](https://arxiv.org/pdf/1804.09084)

仅用 Siegel–Walfisz 和 (12) 已可得到一个完全不同精度的无条件推论。任给 $A>0$，取 $Y=(\log X)^{2A+24}$，半径 $Y/X$，分母 $q\le Y$。对 $S_X$ 逐类分部积分；Siegel–Walfisz 可任选对数节省，故每条弧的模型 $\mu(q)V_X(\beta)/\varphi(q)$ 与真和之差为 $O_A(X(\log X)^{-10A-130})$（在素数定理中取更大的固定对数幂）。弧不交，总测度 $O(Y^3/X)$。模型平方的第 $k$ 个系数为 $k\mathfrak S_Y(k)+O(X\log(2Y)/Y)$，因为 $X/2<k\le X$ 时区间卷积长为 $k$，延长每条弧的损失为 $O(X/Y)$。由 (5) 和 $\sum_{k\le X}\tau(k)\le X(1+\log X)$，除 $O(XL/\sqrt Y)$ 个目标外 $\mathfrak S_Y(k)\ge C_2$。这些目标的主弧项因此 $\gg X$。其次，阶 $\lfloor X/Y\rfloor$ 的 Dirichlet 逼近在次弧上给出 $q>Y$（取 $|\beta|\le1/(q(\lfloor X/Y\rfloor+1))$）。Vaughan 界给出 $\sup_{\mathfrak m}|S_X|\ll (X/\sqrt Y+X^{4/5})L^4$。代入 (13)，并用 $\|S_X\|_2^2\ll XL$，合计例外至多为
$$
 \ll_A XL/\sqrt Y + XL^9/Y+X^{3/5}L^9 \ll_A XL^{-A}.
$$
这个计算说明对数分母所给的节省。下面的幂次节省还用到模数为 $X$ 的幂时的主弧信息。

在 $X/2<k\le X$ 上用 Pintz 的纯素数和 $S^*(\alpha)=\sum_{X^{1-\epsilon_0}<p\le X}\log p\,e(p\alpha)$。取 $\theta=7/25$，$\epsilon>0$ 足够小，按其式 (2.22) 选 $X^{\theta+\epsilon}\le P\le X^{\theta+2\epsilon}\le X^{2/5}$。主弧半宽为 $P/(qX)$，$q\le P$。次弧上 Vinogradov–Vaughan 界和 (12) 给出
$$
 \#\{k: |I^*_{\mathfrak m}(k)|>X/\sqrt{\log X}\}
 \ll (X/P)(\log X)^{10}=o(X^{1-\theta}).
 \tag{20}
$$
具体地，Dirichlet 分母在 $P\ll q\ll X/P$ 之间，故 $|S^*|\ll (X/\sqrt P+X^{4/5})L^4\ll (X/\sqrt P)L^4$；截断的两个端点都满足此界（用同一分母估计前缀和，单独扣除真素数幂）。再用 $\int |S^*|^2\ll XL$，并除以 $(X/\sqrt{\log X})^2$。亦见 Pintz 式 (2.6)。

主弧的外部输入恰在这里。若有其定理 B 所规定的 Siegel 零点，则已得 $E_{\mathbb P}(X)\ll X^{3/5+0.001}$。在其余情形，定理 A 的显式公式及第 3–9 节的零点估计给出如下二择一：对 $k$ 有 $I^*_{\mathfrak M}(k)\gg_\epsilon \mathfrak S(k)k$，或 $k$ 落在有限个模数类族中。后者各由一个 $d>X^\theta$ 和条件 $d\mid C(\epsilon)k$ 控制。这里 $d$ 是与 $k$ 相容的异常特征的导子（即对应本原特征的模）的最小公倍数；类族数仅依赖 $\epsilon$。每族至多有 $1+C(\epsilon)X/d\ll_\epsilon X^{1-\theta}$ 个目标。式 (20) 和主弧下界同时成立时，两弧之和为正。两种例外合并后二进求和即得
$$
 E(X)\le E_{\mathbb P}(X)\ll X^{1-\theta}=X^{18/25}=X^{0.72}.
$$
主弧二择一使用零点离 $1$ 的距离、异常特征的模和零点密度；若仅保留 (12)，这项输入就会丢失。[Pintz，第一部分](https://arxiv.org/abs/1804.05561)；[Pintz，第二部分，式 (2.15)、(2.22)–(2.36) 及第 9 节](https://arxiv.org/pdf/1804.09084)

## 4. 定理 A3　使每个大偶数具有两素数表示的充分条件

设 $\mathfrak M_N$ 为给定主弧，$\mathfrak m_N$ 为其补集，$I_A(N)=\int_A S_N(\alpha)^2e(-N\alpha)\,d\alpha$。反射不变的弧给出实数系数；下述判据也适用于一般可测弧。

**定理。** 假设在充分大的偶数上一致有
$$
 \Re I_{\mathfrak M_N}(N)\ge (2C_2-r_N)N,\qquad r_N\to0.
 \tag{21}
$$
若存在固定 $0<\eta<2C_2$，使每个充分大的偶数均满足
$$
 |I_{\mathfrak m_N}(N)|\le (2C_2-\eta)N ,
 \tag{22}
$$
则每个充分大的偶数均为两个素数之和。(22) 可放宽为 $\Re I_{\mathfrak m_N}(N)\ge-(2C_2-\eta)N$。

**证明。** 由 (1)、(2)，两素数权满足
$$
 R_{\mathbb P}(N)=\Re I_{\mathfrak M_N}(N)+\Re I_{\mathfrak m_N}(N)-D(N)
 \ge(\eta-r_N)N-O(\sqrt N\log^2 N)>0.
$$
其中至少有一项来自一组素数。更精确地，给定目标和弧后，充要条件恰为
$$
 \Re I_{\mathfrak m_N}(N)>D(N)-\Re I_{\mathfrak M_N}(N).
 \tag{23}
$$
固定正余量方便同时吸收两项误差。有显式主弧误差时，也可使用随 $N$ 缩小、但仍超过误差与真素数幂贡献的余量。$\square$

**常数的意义。** 若主弧主项为 $\mathfrak S(N)N$，则 $2C_2$ 是其精确的一致下确界。沿 $N=2^j$ 主项恰为 $2C_2N$。因此只凭此主项、$o(N)$ 的双向误差以及大小上界，允许负次弧抵至 $-2C_2N$ 时，不能推出正性。这是由这些输入推出正性的临界值。真实次弧在某个目标上取正值时，(23) 允许其绝对值超过 (22)。改变分弧也会改变该系数。

### 4.1 情形 I 的完整奇异级数主弧

给出一组真正满足 (21) 的主弧。取 $P=\lfloor N^{1/16}\rfloor$，以所有 $q\le P$ 的既约 $a/q$ 为中心，统一半宽 $P/N$。大 $N$ 时 $2P^3<N$，故弧不交。令 $V_N(\beta)=\int_0^N e(\beta t)\,dt$。对 (9) 的各既约类求和，利用 $\sum_b^*e(ab/q)=\mu(q)$ 以及非单位类的素数幂界，得到弧上的一致估计
$$
 S_N(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}V_N(\beta)
 +O(\sqrt N\,P^2\log^2 N).
$$
两边主函数的大小都为 $O(N)$，这些弧的总测度为 $O(P^3/N)$，所以以模型平方替代 $S_N^2$ 的积分误差至多为 $O(\sqrt N P^5\log^2N)=o(N)$。又 $\int_{\mathbb R}V_N(\beta)^2e(-N\beta)\,d\beta=N$，因为区间 $[0,N]$ 的示性函数与自身的卷积在 $N$ 处为 $N$。每条弧延至实线的尾部至多 $O(N/P)$；计入模型系数，使用 (4)，总误差为 $O(N\log(2P)/P)$。最后 (5) 给出一致的 $\mathfrak S_P(N)=\mathfrak S(N)+o(1)$，例如取 $\epsilon=1/100$。从而
$$
 I_{\mathfrak M_N}(N)=N\mathfrak S(N)+o(N).
 \tag{24}
$$
这个主弧计算没有用 (22)。它把尚缺的逐点估计定位在其补集上。

### 4.2 情形 II 的一致主弧下界

取 $L=\log N$，$W$ 为不超过 $L$ 的最大初始素数连乘积。主弧取为所有 $q\mid W$ 的既约 $a/q$ 周围半宽 $L^4/N$ 的区间。不同中心至少相隔 $1/W$，共有 $\sum_{q\mid W}\varphi(q)=W$ 个。Siegel–Walfisz 定理对每个固定 $D>0$、$q\le L$ 和每个既约类一致给出 $\sup_{t\le N}|\Delta_b(t)|\ll_D NL^{-D}$。在 $t\ge\sqrt N$ 时可用 $q\le(\log t)^2$，在更小的 $t$ 上用平凡界。分部积分引入至多 $1+2\pi L^4$ 的因子。再对既约类求和，得到
$$
 S_N(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}V_N(\beta)+O_D(NL^{5-D})
$$
（非单位项吸收在余项中）。取 $D=30$。平方后积分的误差 $\ll NL^{10-D}$，因为总测度 $\ll L^5/N$。延长积分的总误差 $\ll (N/L^4)\sum_{q\mid W}\mu(q)^2/\varphi(q)\ll N/L^3$。由乘法性，
$$
 \frac{I_{\mathfrak M_N}(N)}{N}
 = \prod_{p\mid W}\left(1+\frac{c_p(N)}{(p-1)^2}\right)+o(1)
 \ \ge\ 2C_2-o(1)
 \qquad (2\mid N).
 \tag{25}
$$
理由是 $p=2$ 给出 $2$，其余每个局部因子至少为 $1-(p-1)^{-2}$。有限下乘积大于等于无限下乘积。沿 $N=2^j$，这些有限下乘积趋于 $2C_2$，(25) 的一致下界也渐近取到。这里不必把含有许多大素因子的 $N$ 的完整奇异级数作一致截断。(22) 对 (24) 和 (25) 各自对应的次弧都是独立的附加假设。

### 4.3 光滑权与卷积

取支撑于 $[0,1]$ 的固定非负有界变差函数 $w$，换用 $S_w(\alpha)=\sum_{m\le N}\Lambda(m)w(m/N)e(m\alpha)$。相同的主弧计算将阿基米德因子 $N$ 换成
$$
 NJ(w),\qquad J(w)=\int_0^1 w(t)w(1-t)\,dt .
$$
这是两项权的实卷积在目标处的值。具体地，对 $w(t/N)e(\beta t)$ 分部积分，总变差 $\ll_w1+N|\beta|$，模型傅里叶变换仍满足 $\ll_w\min(N,1/|\beta|)$。因此 (24)、(25) 中的绝对 $o(N)$ 误差仍成立。若 $J(w)>0$，充分条件的常数变成 $2C_2J(w)$，权的有界性保证 (2) 仍为 $o(N)$。

由 (6) 的无条件版本和分部积分，
$$
 \|S_w\|_2^2=N\log N\int_0^1w(t)^2dt+O_w(N),\qquad
 J(w)\le\int_0^1w(t)^2dt .
 \tag{26}
$$
第一式也可直接用对 $t\le N$ 一致成立的 $P(t)=t\log N+O(N)$。第二式为 Cauchy–Schwarz，在非零非负权下等号当且仅当 $w(t)=w(1-t)$ 几乎处处成立。若 $0\le w\le1$，还有 $J(w)\le1$。若权乘以常数，两边的主项和次弧系数都乘以其平方。因此单靠归一化或光滑化不能提高相对于 Parseval 能量的最佳常数。光滑性仍可改善估计方法，例如 (14) 控制了移动区间的相位。若再对目标 $N$ 作非负卷积，只得到邻近系数的加权和；这样的和即使为正，其中某一项仍可为零。

## 5. 离散傅里叶实验与连续积分

实验比较两种指定的分母截断，
$$
 Q_{\rm SW}=\max(2,\lfloor(\log N)^2/2\rfloor),\qquad
 Q_{\rm GRH}=\max(2,\lfloor\sqrt N/\log N\rfloor).
$$
半宽统一规定为 $Q/(qN)$。主弧是这些区间在圆周上的并，代码以有理数合并重叠部分。两种标签表示不同分弧；同一张 $\Lambda$ 表同时用于两者。第 4 节为无限范围证明另选了有证明的弧，因此这些有限实验也不充当 (22) 的检验标准。

设
$$
 F(\alpha)=S_N(\alpha)^2e(-N\alpha),\qquad G(\alpha)=|S_N(\alpha)|^2 .
$$
二者的频率均在 $[-N,N]$ 内。对 $M\ge2N+2$ 和 $U=F,G$，单位根正交性给出
$$
 u_h=\frac1M\sum_{j=0}^{M-1}U(j/M)e(-hj/M)\quad(|h|\le N),\qquad
 \int_{\mathbb T}U=u_0.
 \tag{27}
$$
式 (27) 在精确算术中为恒等式。$F$ 的常数项还由直接卷积独立给出。每行记录精确的整数索引集 $K_N=\{k\le N/2:\Lambda(k)\Lambda(N-k)>0\}$；若 $b(p^j)=p$，则符号值为
$$
 R(N)=\sum_{k\in K_N}\big(2-\mathbf1_{2k=N}\big)\log b(k)\log b(N-k).
 \tag{28}
$$
因此精确值无须用一个舍入后的小数表示。奇异主项也记录成 $C_2$ 的精确有理数倍，其小数采用标准 $C_2$ 值。截断至 $Y$ 的欧拉乘积与真值之差至多为 $\sum_{m>Y}(m-1)^{-2}\le1/(Y-1)$。[SageMath 常数表](https://doc.sagemath.org/pdf/en/reference/constants/constants.pdf)

**连续分弧。** 对弧并 $A$ 置 $w_h(A)=\int_A e(h\alpha)\,d\alpha$。这些弧关于原点对称，所以 $w_{-h}=w_h\in\mathbb R$。$w_0=|A|$，对 $h>0$，
$$
 w_h(A)=\sum_{[u,v]\subset A}
       \frac{\sin(2\pi h v)-\sin(2\pi h u)}{2\pi h},\qquad
 \int_A U=\sum_{h=-N}^{N}u_h w_h(A).
 \tag{29}
$$
端点和遍历合并后的全部区间。在弧内部不交时，按分母求和还得到 $w_h=\sum_{q\le Q}c_q(h)\sin(2\pi hQ/(qN))/(\pi h)$。补集的核为 $\mathbf1_{h=0}-w_h$。由 (27)、(29)，连续分弧积分同样没有求积误差。

**有限循环群分弧。** 在 $\mathbb Z/M\mathbb Z$ 上还独立计算 $M^{-1}\sum_{j/M\in A}U(j/M)$，含端点，补集取其余节点。两部分之和精确重建常数项。只在节点上乘示性函数会改变非平凡弧的连续积分，因为示性函数一般有无限多个频率。举例而言，$N=20000$、$Q=49$ 时，连续 $I_{\mathfrak m}=1150.995$，离散 $I_{\mathfrak m}=1195.792$；二者都重建同一个 $R(N)$。

### 5.1 结果与复现

在本目录运行 `python3 -B circle_experiment.py` 即重建 `results.json`。样本为 $512\le N\le20000$ 的 48 个按对数分层抽取的偶数和 12 个预设目标，去重后共 59 个。独立的满覆盖边界测试使用 $N=64$。下表给出 $N=20000$ 的连续积分，保留三位小数。两行的 $R(N)=36539.865$，$\mathfrak S(N)N=35208.630$。

| 分母截断 | $Q$ | $I_{\mathfrak M}$ | $I_{\mathfrak m}$ | $\int_{\mathfrak m}\lvert S_N\rvert^2$ |
|---|---:|---:|---:|---:|
| Siegel–Walfisz | 49 | 35388.870 | 1150.995 | 69582.592 |
| GRH | 14 | 37986.041 | −1446.175 | 99440.525 |

在全部 59 个目标上，连续次弧系数既有正值，也有负值。以 $\log|I_{\mathfrak m}|=\log c+\gamma\log N$ 作等权最小二乘拟合，得到：

| 分弧 | 连续 $\gamma$ | 连续拟合的 $R^2$ | 仅 48 个分层样本的连续 $\gamma$ | 有限循环群 $\gamma$ |
|---|---:|---:|---:|---:|
| Siegel–Walfisz | 0.8991 | 0.4412 | 0.8886 | 0.9169 |
| GRH | 0.4629 | 0.1736 | 0.3594 | 0.4663 |

所有样本都满足 $Q_{\rm GRH}<Q_{\rm SW}$。这段有限范围和给定弧宽决定了比较的含义。特别是第二个拟合对样本选择敏感，两个斜率都只描述本批数据。

**数值验证。** 试除法与筛法独立核对了 $0\le m\le20000$ 的全部素数幂底数。直接对数乘积和与 DFT 常数项的最大绝对差小于 $2.23\times10^{-11}$。连续积分在五个目标上改用最小网格 $M=2N+2$，最大绝对差小于 $8.01\times10^{-11}$。另在 $N=64,512,2048$ 用直接多项式乘法、直接自相关和弧端点公式复核连续主弧，最大绝对差小于 $1.01\times10^{-11}$。两种分弧均检查积分重组、虚部、每弧能量非负以及 $|I_A|\le\int_A|S_N|^2$。DFT 和三角函数使用双精度浮点运算；表中的误差为实测的舍入差。精确性属于 (27)–(29) 的代数和积分公式。

