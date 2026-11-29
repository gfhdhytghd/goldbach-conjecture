# Type I 水平与 Type II 窗口对两个真素数表示的影响

令 $\gamma=\vartheta_I$，$1/2\leq\gamma<1$，$\delta=1-\gamma$。Type II 窗口记为 $I=[a,b]$，宽度为 $w=b-a$。下文研究 $0<a<b\leq 1/2$。右端固定为 $1/2$ 时称为锚定窗口，两个端点均可选时称为浮动窗口。有限网格也允许 $a=b$。

**主要结论。** 十格分拆模型在整个参数域上有精确的正性相图。一维与双向条件二维模型的判定恰在两个网格情形不同，其中一个情形的两个最小值分别为 $0$ 与 $54439/102400$。在连续比较模型上，系数等于 $1$ 的相图有精确判据，系数严格为正的最窄窗口有上下界。对整数 $N$，若一份证书在实际移位素数上成立且预算严格为正，算术归约就给出 $N=p_1+p_2$，其中 $p_1,p_2$ 均为通常意义的素数。

## 1. 整数上的目标与条件归约

取整数 $X\leq N$，令 $S_X=\{n\in\mathbb N:X/2<n\leq X\}$，写 $c(n)=\mathbf1_{\mathbb P}(n)$、$s_N(n)=c(N-n)$。所要下界的量是

$$
G(N,X)=\sum_{n\in S_X}c(n)s_N(n).
$$

一条观测行 $r$ 给出函数 $f_r(n)$、有理误差 $e_r\geq0$ 和有限个带符号的因子系数 $\alpha_d$。Type I 行的每项为 $\mathbf1_{d\mid n}\alpha_d\mathbf1_{L_d\leq n/d\leq U_d}$，其中 $1\leq d\leq X^\gamma$。Type II 行的每项为 $\mathbf1_{d\mid n}\alpha_d\beta(n/d)$，其中 $(X/2)^a<d\leq X^b$。同一 Type II 行共用一个余因子函数 $\beta$。有理指数的比较由整数幂实现，保留二进区间左端的严格不等号。

**定理 1（有限算术归约）。** 设参照权重为 $b_n$。若对每一行有

$$
\left|\sum_{n\in S_X} f_r(n)(s_N(n)-b_n)\right|\leq e_r ,
\qquad
\sum_r f_r(n)\leq c(n)\quad(n\in S_X),
$$

其中第二个不等式对整个行族只要求一次，则

$$
B=\sum_r\left(\sum_{n\in S_X} f_r(n)b_n-e_r\right)\leq G(N,X).
$$

证明只用下侧误差界、有限求和换序和 $s_N(n)\geq0$。若 $B>0$，至少一项 $c(n)s_N(n)=1$。因 $n\leq X\leq N$，取 $p_1=n,p_2=N-n$ 即得表示。Lean 还证明 `Prime p` 等价于 $p\geq2$ 且每个自然数因子属于 $\{1,p\}$。例 $N=X=32$ 取 $(\gamma,a,b)=(4/7,9/20,1/2)$。Type I 单独的预算为 $0$，加入 Type II 后为 $1$，例如 $32=19+13$。[算术定理、预算和实例](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Arithmetic.lean)

若每个偶数 $N\geq4$ 都有上述证书，`strong_goldbach_of_certificates` 即给出强二元哥德巴赫陈述。由分拆模型中的一个最优值构造所有这些实际观测行，并证明其误差和逐点下界，仍是额外的算术任务。[全称条件定理](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Master.lean)

## 2. 十格模型的精确正性相图

### 2.1 分拆、原始问题与对偶问题

固定网格长度 $L$，把总和为 $L$ 的无序正整数分拆 $p$ 作为列。$[L]$ 表示单因子形状。设 $m_j(p)$ 为部件 $j$ 的重数，行 $e$ 遍历总和至多 $T=\lfloor L\gamma\rfloor$ 的分拆（含空分拆）。定义

$$
A_{e,p}=\prod_{j=1}^L {m_j(p)\choose m_j(e)},\qquad
r_p=\frac{L}{\prod_j j^{m_j(p)}m_j(p)!},\qquad c_p=\mathbf1_{p=[L]}.
$$

相同大小的部件在选子集时有不同标签。令 $l=\lceil La\rceil,\ u=\lfloor Lb\rfloor$。如果 $p$ 的某个子集的部件和落入整数区间 $[l,u]$，则 $p$ 属于冻结集 $F$。若 $l>u$，则 $F=\varnothing$。一维最小化问题及其对偶可行下界为

$$
\begin{aligned}
m_1&=\min\{c^\top x:x\geq0,\ Ax=Ar,\ x_F=r_F\},\\
D(y,h)&=y^\top Ar+h_F^\top r_F,\qquad
 A^\top y+\mathbf1_F h\leq c.
\end{aligned}
$$

对任一可行对，$D(y,h)=(A^\top y+\mathbf1_F h)^\top x\leq c^\top x$。给定 $d=x-r$，只须检查 $r+d\geq0$、$Ad=0$、$d_F=0$，以及对偶松弛量在 $x_p>0$ 的列上为零。冻结列可取 $h_p=c_p-(A^\top y)_p$。这同时证明最优值达到和全体可行解的下界。[`FiniteLP.weakDuality` 与 `minimum_of_slackness`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/FactorLP.lean)

### 2.2 正性边界

令 $L=10$，$W=[l,u]\cap\mathbb Z$。`Positive` 指存在一个严格为正的统一下界。二维模型的双向逐行、逐列约束见第 3 节。

**定理 2（全部有理端点）。** 对 $1/2\leq\gamma<1,\ 0<a\leq b\leq1/2$，下表穷尽两种模型的零区域。表外的格子均有严格正下界。

| $T=\lfloor10\gamma\rfloor$ | 一维目标可达到零的 $W$ | 双向条件二维目标可达到零的 $W$ |
|---|---|---|
| $5$ | $\varnothing,\ \{1\},\ \{3\}$ | $\varnothing$ |
| $6,7,8$ | $\varnothing$ | $\varnothing$ |
| $9$ | 无 | 无 |

等价地，一维正性成立恰当且仅当
$$
T=9\quad\lor\quad(T\geq6\ \land\ W\neq\varnothing)
\quad\lor\quad W\cap\{2,4,5\}\neq\varnothing .
$$
二维正性成立恰当且仅当 $T=9$ 或 $W\neq\varnothing$。因此，十格模型的所有锚定窗口都含格点 $5$，即使宽度趋于零也有正下界。固定 $\gamma<1$ 时，连续模型具有不同的最小宽度性质，见第 4 节。[`GridPhase.shape_phase`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/GridPhase.lean)

**证明。** 提高 $T$ 或扩大 $W$ 只会增加约束。$T=5$ 时，在单点 $1,2,3,4,5$ 上的一维最小值依次是 $0,13/18,0,1,55/288$。$T=6$ 时，单点 $1,3$ 的最小值分别为 $7/16,15/16$。空窗、$T=8$ 时，可取 $d_p=(-1)^{\#p}r_p$，其中 $\#p$ 为部件个数。该方向消去全部行矩，且 $d_{[10]}=-1$。空窗、$T=9$ 时，对偶行价格 $y_e=(-1)^{\#e}(1-\sum_{j\in e}j/10)$ 在每列恰好重建 $c_p$。将定价写成对有标签子集的和时，满集项权重为零。对至少两个部件，一次函数的二阶交替差为零。这些端点与单调性给出一维全表。二维所需的另外两个证书见下节。[边界证书与单调归约](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/GridPhase.lean)

### 2.3 有理原始证书和对偶证书

| $\gamma$ | 指数窗口 $I$ | $(T,W)$ | 一维精确最小值 | `Certificates` 定理 |
|---|---|---|---:|---|
| $4/7$ | $[29/100,31/100]$ | $(5,\{3\})$ | $0$ | `four_sevenths_shifted_zero` |
| $2/3$ | $[29/100,31/100]$ | $(6,\{3\})$ | $15/16$ | `two_thirds_shifted_positive` |
| $4/7$ | $[49/100,1/2]$ | $(5,\{5\})$ | $55/288$ | `four_sevenths_anchored_positive` |
| $2/3$ | $[49/100,1/2]$ | $(6,\{5\})$ | $95/144$ | `two_thirds_anchored_positive` |

前两行共用窗口。其原始扰动的全部非零项列于下表，$j^m$ 表示 $m$ 个大小为 $j$ 的部件。未列项取零。

| $p$ | $d_p$，$T=5$ | $d_p$，$T=6$ |
|---|---:|---:|
| $[1^2,4^2]$ | $15/128$ | $0$ |
| $[1^2,8]$ | $-15/128$ | $0$ |
| $[1,4,5]$ | $-15/32$ | $0$ |
| $[1,9]$ | $15/32$ | $0$ |
| $[2^5]$ | $7/192$ | $-1/384$ |
| $[2^3,4]$ | $-5/96$ | $5/192$ |
| $[2^2,6]$ | $-5/24$ | $-5/96$ |
| $[2,4^2]$ | $-5/32$ | $-5/128$ |
| $[2,8]$ | $35/64$ | $5/64$ |
| $[4,6]$ | $115/192$ | $5/96$ |
| $[5,5]$ | $15/64$ | $0$ |
| $[10]$ | $-1$ | $-1/16$ |

$T=5$ 的对偶取 $y=0$。$T=6$ 的非零行价格为

$$
\begin{array}{c|rrrrrrrrrrr}
 e & \varnothing &[1]&[1,1]&[2]&[2,2]&[4]&[1,4]&[5]&[1,5]&[2,4]&[6]\\
 \hline
 y_e&1&-1&1&-1&-2&-4&2&-1/2&5/2&4&3 .
\end{array}
$$

由于 $r_{[10]}=1$，最后一列的扰动给出原始目标 $0$ 和 $15/16$。代入第 2.1 节的互补松弛等式即得匹配下界。两个锚定情形同样有达到下界的原始解，四份完整向量都可逐项重算。[Lean 证书](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Certificates.lean) · [有理系数数据](results.json)

## 3. 两个条件方向改变了正性阈值

写 $K=\{v:Av=0,\ v_F=0\}$，$D=X-rr^\top$。二维可行性要求 $X_{ij}\geq0$，且 $D$ 的每一行和每一列都在 $K$ 中。目标为 $J(X)=c^\top Xc$。这些约束保留对侧因子形状的信息。

**定理 3（单向推论与等价成立的范围）。** 设 $r_i>0$、$c_i\geq0$。若所有一维可行解满足 $c^\top x\geq v$，则每个二维可行解满足 $J(X)\geq v\,c^\top r$。事实上，固定 $i$ 后，$X_{i,\cdot}/r_i$ 是一维可行解。对这些解的下界乘以 $c_i r_i$ 并求和即得结论。十格模型中 $c^\top r=1$。结合定理 2，正性等价成立的充要条件是
$$
\neg\bigl(T=5\ \land\ (W=\{1\}\ \lor\ W=\{3\})\bigr).
$$
[`FiniteLP.joint_row_primal` 与 `joint_lower_of_one_dimensional`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Joint.lean) · [`threshold_equivalence_iff`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Master.lean)

**精确反例。** 在 $T=5,W=\{3\}$，取行价格 $y_\varnothing=1,\ y_{[1]}=-1,\ y_{[1,1]}=1,\ y_{[2]}=-1,\ y_{[2,2]}=1$。在未冻结列上 $A^\top y=c+q$，其中 $q$ 仅在 $[2^5],[2^3,4],[4,6],[5,5]$ 上分别取 $6,1,1,1$。对 $v\in K$ 有 $c^\top v=-q^\top v$。分别作用于 $D$ 的行和列，得到 $c^\top Dc=q^\top Dq$。于是
$$
J(X)=(c^\top r)^2-(q^\top r)^2+q^\top Xq
\ \geq\ 1-\left(\frac{219}{320}\right)^2
=\frac{54439}{102400}.
$$
取证书中的方向 $d$，它满足 $d\in K,\ |d_p|\leq r_p,\ d_{[10]}=219/320$。矩阵 $X=rr^\top-dd^\top$ 非负，两个条件方向均可行，且达到上述下界。这与同一网格的一维最小值 $0$ 同时成立。另一个例外 $W=\{1\}$ 使用非负余量 $q^\top r=417/448$，给出 $26815/200704$ 的严格正下界。空窗、$T\leq8$ 时，使用第 2.2 节的奇偶方向构造同型矩阵，得到 $J(X)=0$。至此二维分类也得证。[`joint_lower` 与 `joint_witness`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Joint.lean) · [`Certificates.joint_minimum`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Certificates.lean) · [`GridPhase.joint5_1_positive`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/GridPhase.lean)

## 4. 连续比较模型

记 $C^-(\gamma,I)$、$C^+(\gamma,I)$ 为 Ford–Maynard 比较模型的最优下、上系数。比较的是满足原文 Type I、Type II 和参照序列条件的非负序列在素数上的质量。$C^->0$ 足以在正参照主项下检测素数。$C^-=C^+=1$ 给出更强的渐近式。$C^-=0$ 表示这些比较条件本身容许零下界。对指定的移位素数序列仍须验证第 1 节的算术输入。[Ford–Maynard，第 1、4 节](https://arxiv.org/abs/2407.14368)

### 4.1 系数等于一的精确判据

令 $m=\lfloor1/\delta\rfloor$，定义有限点集
$$
D_\delta=\{\min(h\delta,1-h\delta):h\in\mathbb N,\ 1\leq h,\ h\delta<1\},
\qquad E_n=\{j/n:1\leq j\leq\lfloor n/2\rfloor\}.
$$

**定理 4（Ford–Maynard 判据的窗口形式）。** 系数等于一恰当且仅当
$$
 I\cap D_\delta\ne\varnothing
 \qquad\text{且}\qquad
 I\cap E_n\ne\varnothing\quad\text{对所有 }n>m .
$$
第一项同时允许分拆的两个方向。第二项在 $nw\geq1$ 时自动成立，因为 $j=\lceil na\rceil$ 给出 $j/n\in I$。在 $a<\delta<b$ 的重叠区间，原文式 (4.4) 可将 $\gamma$ 降到 $1-b$。此时两种参数的第一项自动成立，新增的 $1/b<n\leq1/\delta$ 由 $1/n\in[\delta,b]$ 覆盖。因此同一判据适用于本节的整个域。[Ford–Maynard，定理 2.2、式 (4.4)](https://www.ford126.web.illinois.edu/wwwpapers/prime-producing-sieves.pdf)

若将域扩至 $a=0$，当 $1/\delta$ 为整数时须在 $D_\delta$ 中加入 $0$，对应补方向的 $h\delta=1$。这类左端为零的窗口仅由 $E_{m+1}$ 就要求 $b\geq1/(m+1)>\delta/2$，故不会改进下列最短宽度。十格程序在 $l=0$ 时接受空子集，每列都冻结；定理 2 明确采用 $a>0$。

对锚定窗口，最大的左端点由各点集中的最大值决定。设 $n_o$ 为严格大于 $1/\delta$ 的最小奇数。偶数分母可以取 $1/2$，奇数分母的最大点为 $1/2-1/(2n)$。故
$$
a_{=1}^{\rm anc}(\gamma)=
\min\left(\max D_\delta,\frac{n_o-1}{2n_o}\right),\qquad
w_{=1}^{\rm anc}=\frac12-a_{=1}^{\rm anc}.
$$

浮动窗口的最优宽度是同时与所有点集相交的最短闭区间长度。先取 $D_\delta,E_{m+1},\dots,E_K$。最短覆盖区间可以将左端移到所选代表点的最小值。逐个测试有限并集中的左端 $t$，每组都选不小于 $t$ 的最小点，再取所选点的最大值作为右端。若所得最小宽度 $w_K$ 满足 $(K+1)w_K\geq1$，所有后续分母自动命中，因此这是全局最小值。相邻分母的两个点集互不相交，故从 $K=m+2$ 起，有限问题有与后续 $K$ 无关的严格正宽度下界，停机条件终会满足。

| $\gamma$ | 最优锚定左端 | 锚定宽度 | 一个最优浮动窗口 | 浮动宽度 | $K$ |
|---:|---:|---:|---|---:|---:|
| $1/2$ | $1/3$ | $1/6$ | $[1/3,1/2]$ | $1/6$ | $5$ |
| $4/7$ | $1/3$ | $1/6$ | $[1/3,1/2]$ | $1/6$ | $5$ |
| $3/5$ | $1/3$ | $1/6$ | $[1/5,1/3]$ | $2/15$ | $7$ |
| $2/3$ | $1/3$ | $1/6$ | $[1/5,1/3]$ | $2/15$ | $7$ |
| $3/4$ | $2/5$ | $1/10$ | $[2/5,1/2]$ | $1/10$ | $9$ |
| $4/5$ | $2/5$ | $1/10$ | $[1/9,1/5]$ | $4/45$ | $11$ |
| $9/10$ | $5/11$ | $1/22$ | $[5/11,1/2]$ | $1/22$ | $21$ |

Lean 的 `WindowPhase.Optimal` 同时要求给定窗口命中全部分母、任何锚定左端都不能更大、任何浮动宽度都不能更小。七个 `optimal_*` 定理在有理数上证明表中三项要求。上述有限极值论证对实端点同样成立。[有理窗口最优性证明](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/WindowPhase.lean)

### 4.2 宽度趋零与固定水平的正宽障碍

考虑总质量为 $1$ 的基本单纯形，坐标 $0<x_i<\delta$。必有 $k\delta>1$。因此当 $\gamma\geq1-1/k$ 时，$k$ 个相等坐标的形状已经退出基本单纯形。依次累加坐标，首次达到或越过 $t=(1-\delta)/2$ 的部分和属于 $[t,t+\delta)$。该和与其补和中有一个属于 $[t,1/2]$，且两侧都非空。这给出一个宽度为 $\delta/2$ 的锚定窗口。也可直接在定理 4 中选最接近 $1/(2\delta)$ 的整数 $h$ 来命中 $D_\delta$，而每个 $E_n$ 的最大点至少为 $1/2-1/(2n)$。[`Geometry.anchored_half_gap`、`anchored_width_vanishes`、`arity_bound`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Geometry.lean)

分别用 $w_+^{\rm free},w_+^{\rm anc}$ 表示使 $C^->0$ 的浮动、锚定窗口宽度的下确界。提高 $\gamma$ 保留所有已有 Type I 行。由比较系数的单调性、固定水平的窄窗零定理及前段构造，有
$$
0<w_+^{\rm free}(\gamma)\ \leq\ w_+^{\rm anc}(\gamma)
\ \leq\ w_{=1}^{\rm anc}(\gamma)\ \leq\ \frac{1-\gamma}{2}.
$$
每个固定 $\gamma<1$ 都有正宽障碍，两种正性临界宽度却都在 $\gamma\to1^-$ 时趋于零。这里的极限由几何命中给出。第 5 节的循环消去解释固定水平上窄窗怎样保留奇偶反例。[Ford–Maynard，定理 2.1、命题 4.10](https://arxiv.org/abs/2407.14368)

### 4.3 正性临界宽度的有理界

令 $D=97678761040969493/50000048500000000000$。沿用 Track N 的端点证书，$\gamma=1/2$ 时，$[119/262,1/2]$ 有 $C^-\geq D>0$，而 $[58/127,1/2]$ 有 $C^-=0$。第一个证书随 $\gamma$ 增大仍有效。以下区间夹住下确界，表中两端之间的精确跳变点仍未确定。锚定临界左端 $a_*^{\rm anc}=1/2-w_+^{\rm anc}$ 的区间由两端反向相减得到。[Track N 端点数据](../wave3_critical_bilinear_threshold/results.json)

| $\gamma$ | $w_+^{\rm anc}$ 的区间 | $w_+^{\rm free}$ 的区间 | 第 5 节循环证书 $(k,h,e)$ |
|---:|---|---|---|
| $1/2$ | $[11/254,6/131]$ | $[43/2000,6/131]$ | $(3,8,11)$ |
| $4/7$ | $[2^{-17},6/131]$ | $[2^{-17},6/131]$ | $(9,12,17)$ |
| $3/5$ | $[2^{-19},6/131]$ | $[2^{-19},6/131]$ | $(11,12,19)$ |
| $2/3$ | $[2^{-29},6/131]$ | $[2^{-29},6/131]$ | $(19,16,29)$ |
| $3/4$ | $[2^{-49},6/131]$ | $[2^{-49},6/131]$ | $(36,21,49)$ |
| $4/5$ | $[2^{-73},6/131]$ | $[2^{-73},6/131]$ | $(56,28,73)$ |
| $9/10$ | $[2^{-257},1/22]$ | $[2^{-257},1/22]$ | $(224,55,257)$ |

Li 的定理 1.4 给出文献中的浮动窗口 $[28/87,31/87]$，宽度 $1/29$，水平 $59/87$。其结论针对满足丢番图逼近条件的素数。把该数值用作所有比较序列的上界，需要另外证明其分解和参照条件适用于整个序列类。`results.json` 将此窗口记为 `cited_application`。[Li，定理 1.1、1.4](https://arxiv.org/abs/2504.13195)

## 5. 窄窗零证书的构造

### 5.1 循环消去与 Type I 矩

在带标签的 $(n-1)$ 维单纯形 $\sum t_i=1$ 上取均匀概率测度。给定整数 $m\geq1$ 和对称截断 $H(t)\in[0,1]$，仅保留 $t_i<\delta/m$ 且所有非平凡子集和避开 $I$ 的点。对每个置换 $\pi\in S_n$，把同一循环中的坐标相加，形成一个分拆形状。将 $H$ 乘以 $(-m)^{\#\mathrm{cycles}(\pi)}/(n-1)!$ 后，将测度推到该形状，再对 $\pi$ 求和。记相对于各层参照测度 $d\beta_1\cdots d\beta_{\ell-1}/(\ell!\prod_i\beta_i)$ 的对称密度为 $F_{n,m,H}$。

在 Type I 矩中固定若干有标签的整循环，其总质量至多 $\gamma$。剩余质量至少为 $\delta$。由于每个小坐标严格小于 $\delta/m$，剩余标签个数 $r>m$。固定小坐标与已标记的循环后，截断与剩余置换无关。剩余权重和为
$$
Z_m(0)=1,\qquad Z_m(r+1)=(r-m)Z_m(r),\qquad Z_m(r)=0\quad(r>m).
$$
新标签可以自成一循环，也可以插入原置换的 $r$ 个位置。这证明递推式，并给出所有固定标记的零矩。积分表示中未标记循环的排列因子正由参照测度中的阶乘抵消。在 Type II 方向，任一粗化形状的子集和也是小坐标的子集和，故命中窗口的形状上密度为零。[`Simplex.cycle_cancels` 与 `marked_cycle_cancels`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Simplex.lean)

在有 $\ell$ 个部件的层上，$F_{n,m,H}=(-m)^\ell P_H(\beta)$。其中 $0\leq P_H(\beta)\leq P_{n,\ell}(\beta)$，后者是以概率 $\beta_1,\ldots,\beta_\ell$ 独立抽取 $n$ 次后每类都出现的概率。事实上，固定各循环大小 $n_i\geq1$ 后，标签分配数为 $n!/\prod n_i!$，循环数因子为 $\prod(n_i-1)!$。在每一组内部积分给出 $\beta_i^{n_i-1}/(n_i-1)!$。除以参照密度，未截断项正是多项分布概率。固定两个类别的总概率并将其均分，会提高两类均出现的概率，故均匀分配给出上界
$$
 O(n,\ell)=\ell^{-n}\sum_{i=0}^{\ell}(-1)^i\binom{\ell}{i}(\ell-i)^n.
$$
将若干类别合并到三类还给出 $P_{n,\ell}(\beta)\leq O(n,3)$（$\ell\geq3$）。

### 5.2 两个秩和一个标量判定

基项取 $F_{k,1,H_k}/B$，其中 $B=O(k,3)$、截断上限为 $\delta$。辅助项取 $(F_{h,1,H_h}-F_{h,2,H_h}/8)/A$，两部分共用上限 $\delta/2$ 和同一截断，其中
$$
 A=\max_{\substack{4\leq j\leq h\\j\ {\rm even}}}(2^{j-3}-1)O(h,j).
$$
在奇数层 $\ell\geq3$，基项下界为 $-1$，辅助项非负。在偶数层，基项非负，辅助项下界为 $-1$（$\ell=2$ 时它非负）。因此两项之和在每个合数层均至少为 $-1$。素数层 $\ell=1$ 的负贡献绝对值为 $\mathbb E[H_k]/B+3\mathbb E[H_h]/(4A)$。

用容斥计算所有坐标小于 $c$ 的体积分数，并记子集和的密度界为
$$
 V_n(c)=\sum_{j=0}^n(-1)^j\binom nj(1-jc)_+^{\,n-1},
 \qquad S_n=(n-1)\binom{n}{\lfloor n/2\rfloor}.
$$
大小为 $j$ 的子集和有 $\operatorname{Beta}(j,n-j)$ 密度。求和时用 $\binom nj\leq\binom n{\lfloor n/2\rfloor}$，余下的二项分布概率和为 $1$，故所有命中长度 $w$ 区间的点合计损失至多 $S_nw$。在坐标靠近零、靠近上限及子集和靠近窗口边缘时平滑截断。令截断在 $t_i\in[2\eta,c-\eta]$、所有子集和距 $I$ 至少 $\eta$ 时等于 $1$，在 $t_i\leq\eta$、$t_i\geq c-\eta/2$ 或有子集和距 $I$ 不超过 $\eta/2$ 时为零，在过渡带内作线性插值并取各限制的最小值。每个坐标的边缘密度至多 $n-1$，额外损失至多 $\eta L_n$，其中 $L_n=3n(n-1)+2S_n$。

取 $w=2^{-e}$，令
$$
 M=\frac{V_k(\delta)-S_kw}{B}
 +\frac{3[V_h(\delta/2)-S_hw]}{4A}-1,\qquad
 L=\frac{L_k}{B}+\frac{3L_h}{4A},\qquad
 \eta=\min\!\left(\frac{\delta}{8},\frac{M}{2L}\right).
$$
对第 4.3 节的七行，Lean 在有理数上验证 $B,A>0$、各偶数层容量界、$0<\eta<\delta$ 和 $M-\eta L>0$。因此素数层的负贡献绝对值 $D_0>1$。把整个扰动乘以 $1/D_0$，素数层的参照质量 $1$ 恰好降到 $0$，合数层的最终质量仍非负。[`CycleBounds.all_levels`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/CycleBounds.lean) · [有理缩放恒等式 `Simplex.corrected_prime_zero`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Simplex.lean)

应用到连续比较系数时还须验证函数类条件。对称截断的支集与禁区保持正距离。按各组的总质量 $\beta_i$ 缩放到固定的组内单位单纯形，推前密度是有限个多项式权重乘以截断的纤维积分。组内参数域固定，截断有界且 Lipschitz，所得函数在各层上有界且 Lipschitz。其支集属于允许基本形状的粗化，且所有部件至少为 $\eta$。第 5.1 节的标记消去给出定义 6.2(c) 的条件矩，固定标记质量后的纤维积分仍逐项消去。由 Ford–Maynard 定理 6.3(b)，这些窗口有 $C^-=0$。此处使用的实积分与序列构造属于论文论证，Lean 检查循环递推与标量证书。[Ford–Maynard，定义 6.2、定理 6.3](https://www.ford126.web.illinois.edu/wwwpapers/prime-producing-sieves.pdf)

### 5.3 水平 $1/2$ 的三坐标改进

只取 $x+y+z=1$、$x,y,z<1/2$ 的三坐标，按 $dx\,dy/(xyz)$ 在有序区域上积分。此处只有单坐标能命中 $I$。给每个有序三元组的置换赋权 $(-1)^{\#\mathrm{cycles}}$，恒等置换在三部件层给密度 $-1$，两部件层贡献非负，两个三循环在素数层共给出 $-2$ 倍保留质量。标记消去仍适用，因为剩余质量至少 $1/2$ 强迫剩余小坐标数大于一。

`triple_cover` 在 $H=2000$ 网格上取内接三角形。格子由 $i\leq j\leq k$、$H-i-j-k\in\{1,2\}$ 给出。未排序时投影面积为 $1/(2H^2)$，排序重数 $m$ 为 $1,2,6$。每格向下取整后的积分下界为
$$
10^{-14}\left\lfloor\frac{10^{14}H}{2m(i+1)(j+1)(k+1)}\right\rfloor.
$$
对每个左端格 $\lfloor Ha\rfloor$，扣除任一坐标格与扩张窗口相交的全部格子。重复命中的同一格只扣一次。用最不利的位置取界，宽度 $43/2000$ 时保留质量至少为 $51154186107823/10^{14}>1/2$。有限个格子的边界可向内收缩，严格余量仍为正，故上述缩放同样给出 $C^-=0$。这个网格和由 Python 整数运算复核。[`triple_cover`](phase_diagram_1plus1.py) · [`uniform_triple_zero_at_half` 数据](results.json)

同一宽度还有一个只需少量有理运算的独立证书。写 $w=43/2000$，$f=47/100,\ m=477/1000$，并设 $g(x)=-\log(1-2x)/(x(1-x))$。固定坐标 $x$，另一个坐标的积分范围是 $(1/2-x,1/2)$。把 $1/[y(1-x-y)]$ 拆为两个简单分式，可知不限制窗口时的总有序质量为
$$
 V=\frac13\int_0^{1/2}g(x)\,dx
 =\frac23\int_0^1\frac{-\log u}{1-u^2}\,du
 \ \geq\ V_0=\frac23\sum_{j=0}^{99}\frac{1}{(2j+1)^2}.
$$
单坐标命中的三项并集界之和为 $H(a)=\int_a^{a+w}g(x)\,dx$。由 $-\log(1-2x)/x$ 的正系数幂级数，$g$ 和 $H$ 均递增。若 $a\geq f$，三坐标不可能同时命中，而任意两坐标在 $I$ 中时第三坐标都属于 $(0,1/2)$（忽略零测边界）。容斥给出的两两重叠修正至少为
$$
 \frac12\int_{I^2}\frac{dx\,dy}{xy(1-x-y)}
 \ \geq\ J(a)=\frac{2w^2}{1-2a-w},
$$
其中使用 $xy\leq1/4$ 并对凸函数 $1/t$ 取平均。

令 $L_a$ 表示扣除两两重叠后的命中质量，$s=1/2-w$。下面每个右端都是有理数。

| 位置 | $L_a$ 的上界 |
|---|---|
| $a\leq f$ | $U_f=w(327/100+102/25)/(2f(1-f))$ |
| $f\leq a\leq m$ | $U_m=((1-2m)(1+77/25)-(1-2(m+w))(1+29/5))/(2m(1-m))-J(f)$ |
| $m\leq a\leq s$ | $U_s=w(1+63/20)/(s(1-s))-J(m)$ |

第一行用 $H(f)$，把积分等分两段，在各段右端给出对数上界。后两行分别用 $H(m)$ 和 $H(s)$。将分母 $x(1-x)$ 以区间左端的值控制，再直接积分 $-\log(1-2x)$。所需对数界依次为
$$
-\log(77/2000)<327/100,\quad -\log(17/1000)<102/25,\quad
-\log(23/500)<77/25,\quad -\log(3/1000)>29/5,\quad
-\log(43/1000)<63/20 .
$$
为核查这些界，取指数函数的 $24$ 次 Taylor 部分和 $P(t)$，正余项至多为 $t^{25}/(25!(1-t/26))$。以上五个比较及 $V_0-\max(U_f,U_m,U_s)>1/2$ 都由 Lean 内核做有理数运算。此证书复核网格结果所用的严格符号，网格本身给出更大的数值下界。[`CycleBounds.Triple.log_certificates`、`uniform_margin`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/CycleBounds.lean)

另一个局部有理对偶估计来自 $1/5\leq x,y,z\leq2/5$ 的有序三角形。在总质量为一时，四个至少 $1/5$ 的坐标必有一对落入 $[2/5,3/5]$。一个大于 $3/5$ 的坐标也不能与两个至少 $1/5$ 的坐标共存。在三坐标层，$1/(xyz)\leq125/4$。有序投影面积为 $(3\cdot2/5-1)^2/(2\cdot3!)=1/300$。所以对总体积至多 $1/300$ 的任意有限 Darboux 和，
$$
1-2\sum_C\frac{|C|}{x_Cy_Cz_C}\geq
1-2\frac{125}{4}\frac1{300}=\frac{19}{24}.
$$
`triple_dual` 的假设明确给出细胞体积上界。将这个三坐标层估计用于整个比较问题，还须控制其他层并给出全局可行的对偶价格。[`Simplex.four_rough_impossible`、`no_two_next_to_giant`、`triple_density`、`triple_dual`](../../lean/BilinearParityBreak1Plus1/BilinearParityBreak1Plus1/Simplex.lean)

## 6. 复算与证明范围

在本目录执行 `python3 phase_diagram_1plus1.py` 生成数据，执行 `python3 phase_diagram_1plus1.py --verify` 重新计算并与 JSON 对比。程序只读使用 Track N 的两个端点和 Wave 2 的分拆网格求解器。`coefficient_one_phase` 给出精确命中问题的最优解。`anchored_positive_width_bounds` 与 `free_positive_width_bounds` 给出严格正性宽度的夹逼。`finite_partition_models` 保存四组一维原始与对偶向量，以及二维反例的证书。

Lean 在 `Rat`、`Int`、`Nat` 上检查了有限网格的全域符号、两模型的等价范围、七组有理最优窗、七组循环不等式与真正的素数归约。网格积分枚举、Track N 的连续端点和文献中的比较定理各有独立的证据来源。工具链、模块索引和完整公理审计入口见 [Lean 包说明](../../lean/BilinearParityBreak1Plus1/README.md)。
