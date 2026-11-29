# Track M · 从 Vaughan 分解到二元 Goldbach 的 Kuznetsov 谱和

**结论。** 在临界模数上，选定幂次余量 \(\delta>0\) 后，可以让两项 Type I 的总贡献为 \(O_A(N^{-A})\)。原因是 Poisson 非零频率衰减，且在这个范围根本没有零频。极点对在每个临界块上另有 \(O_\epsilon(N^{1/2+\epsilon})\) 的界。对光滑模数权，式 (M21a) 排除了异常谱的一整片频率。剩余 Type II 的低频子区间在 Dirichlet GRH 下有幂次节省。对整个 Type II，下面的 Deshouillers–Iwaniec（DI）估计没有给出 \(O(N^{1-\eta})\)。本文给出保留非单位项的精确谱假设，以及物理对角项在无穷多个偶数上达到 \(\gg N\) 的证明。

令 \(N\) 为趋向无穷的偶数，\(Q=\sqrt N\)，\(L_0=Q/\log^4(2N)\)。临界块指 \(J=(D,2D]\subset[L_0,Q]\)，允许在分块端点截短。\(w,\omega\) 为 Track E 的固定光滑权，\(w\) 支集在 \([1/4,3/4]\)，于 \(1/2\) 为正。记 \(e(z)=\exp(2\pi iz)\)、\(e_q(z)=e(z/q)\)、\(c_q\) 为 Ramanujan 和、\(c_*=c_Q^*\) 为核归一化常数。用 \(K(x,y)\) 表示上游的 \(\delta\) 核 \(h(x,y)\)，从而字母 \(h\) 可以专指整数频率。\(H_x\) 为在 \(|y|\le1/2\) 与该核一致的光滑延拓的 Fourier 变换，变换取负号。以下所有无条件结论均不使用 Dirichlet GRH。[Track F，(F16)–(F19) 及第 315–338 行](../wave2_spectral_large_sieve/THEOREMS.md) · [Track E，式 (1)–(2)、(9)–(12)](../frontier_attack/THEOREMS.md)

本文估计的是 **(F18) 本身**。写 \(S(\alpha)=\sum_m\Lambda(m)w(m/N)e(m\alpha)\)，则
\[
 \mathcal B_J={c_*\over N}\sum_{q\in J}\int H_{q/Q}(\beta)e(-\beta)
       \sum_{a(q)}^* e_q(-Na)S(a/q+\beta/N)^2\,d\beta-\mathcal P_J ,
 \quad
 \mathcal P_J=c_*N\sum_{q\in J}{\mu(q)^2c_q(N)\over\varphi(q)^2}
       \iint w(z)w(y)K(q/Q,z+y-1)\,dz\,dy .                         \tag{M0}
\]
\(S\) 含全部素数幂。平方为普通平方，保留了符号。Track F 的无条件 (F1) 给出 \(\left|\sum_{q\le Q}Z_1(q)\right|\ll N/\log^{0.086}N\)。只保留临界块时，小模数的双零点项另需估计。本文使用上游 (9)–(10) 处理小模数的结论时，明确假设 Dirichlet GRH。

## M1. Fourier 尺度与 Vaughan 截断

### 1. 线性相位的中心和宽度

对乘子 \(\ell\le 3N/4\) 设 \(B=N/\ell\)，\(j=0,1\)，\(F_{\ell,\beta}^{(j)}(v)=(\log v)^j w(v/B)e(\beta v/B)\)，在 \(v\le0\) 取零。题中的 \(u=\ell,\ j=1\)。对任意 \(r\ge1\) 有
\[
 \widehat F_{\ell,\beta}^{(j)}(h/r)
 = B\int w(z)(\log B+\log z)^j e(-\Delta z)\,dz,\qquad
 \Delta={Nh\over\ell r}-\beta .                                      \tag{M1}
\]
对 \(j=1\)，这精确等于 \(B[(\log B)\widehat w(\Delta)+\widehat{w\log}(\Delta)]\)，其中 \((w\log)(z)=w(z)\log z\)。反复分部积分给出
\[
 |\widehat F_{\ell,\beta}^{(j)}(h/r)|
 \ll_{A,w} B(1+|\log B|)^j(1+|\Delta|)^{-A}.                          \tag{M2}
\]
导数在固定支集上有界，无边界项。相位导数为常数。它在 \(\Delta=0\) 时全段为零，因而没有孤立的二阶驻点或驻相平方根因子。**自然中心**为 \(h_0=\beta\ell r/N\)，**单位失配对应的宽度**为 \(\ell r/N\)。在 \(|h-h_0|\ge (\ell r/N)N^\epsilon\) 上，(M2) 给任意指定的 \(O_A(N^{-A})\)，常数依赖 \(\epsilon\)。这是快速衰减的窗口，边界没有严格的频率截断。

取 \(g=(\ell,q)\)、\(r=q/g\)、\(b=\ell/g\)。若 \(|\beta|\le C Q/q\)，则 \(|h_0|\le Cb/Q\)，且宽度 \(bq/N\le b/Q\)。故 \(|h|\gg_\epsilon (b/Q)N^\epsilon\) 的尾项为 \(O_A(N^{-A})\)。这在 \(g=1\) 给出题设的 \(u/\sqrt N\) 尺度。若使用真实的积分，\(|H_x(\beta)|\ll_j(1+x|\beta|)^{-j}\)。可先舍去 \(|\beta|>(Q/q)N^{\epsilon/2}\)，再使用同一结论，或直接用下文 (M6)。选分部积分阶数足够大，可以保留 \((1+|h|)^{-2}\) 并吸收所有有限求和的多项式因子。

**幂次余量不可省。** 令 \(Q=12k,\ N=Q^2,\ q=3Q/4,\ \ell=Q-1,\ h=1,\ \beta=Q/q\)。此时 \((\ell,q)=1\)，而 \(\Delta=(Q/q)/(Q-1)\to0\)。因为 \(w\ge0\)，\(\log (Bz)>0\) 对大 \(N\) 成立，由 \(|e(-\Delta z)-1|\le2\pi|\Delta z|\) 得
\[
 {|\widehat F_{\ell,\beta}^{(1)}(1/q)|\over \widehat F_{\ell,0}^{(1)}(0)}
 \longrightarrow 1 .
\]
因此任何针对全部 \(u<Q\) 的一致超多项式衰减命题都有反例。若 \(b\le QN^{-\delta}\)，对所有 \(h\ne0\) 则有真正的任意次幂衰减。

### 2. 完整的算术分解

记 \(*\) 为 Dirichlet 卷积，\(1\) 为恒一函数。对任意整数截断 \(U,V\ge1\)，
\[
 \Lambda=\Lambda_{\le V}+\mu_{\le U}*\log
       -(\mu_{\le U}*\Lambda_{\le V})*1
       +\mu_{>U}*(\Lambda_{>V}*1).                                    \tag{M3}
\]
证明用 \(\log=\Lambda*1,\ \mu*1=\mathbf1_{\{1\}}\)。先展开 \(\mu*\log\)，再在 \(\mu_{>U}*\Lambda_{\le V}*1\) 中写 \(\mu_{>U}=\mu-\mu_{\le U}\)。下表适用于 (M0) 左端的第一个 \(S\)，另一端仍为原来的素数幂多项式。

| 项 | 左端系数与自由变量 | 实际范围 |
|---|---|---|
| 短项 | \(\Lambda_{\le V}(m)\) | \(V<N/4\) 时在支集上恒零 |
| Type I，带对数 | \(m=\ell v,\ \alpha_\ell=\mu(\ell)\mathbf1_{\ell\le U},\ j=1\) | \(\ell\le U\) |
| Type I，修正项 | \(m=\ell v,\ \alpha_\ell=-(\mu_{\le U}*\Lambda_{\le V})(\ell),\ j=0\) | \(\ell\le UV\) |
| Type II | \(m=uv,\ \mu(u)\mathbf1_{u>U}\,B_V(v)\)，\(B_V(v)=\sum_{s\mid v,\ s>V}\Lambda(s)\) | \(U<u\le3N/(4(V+1)),\ v>V\) |

Type II 中的 \(B_V(v)\) 是算术权。直接以 (M2) 估计这个 \(v\) 和会遗漏它。需要自由变量时写 \(v=sk\)，并取
\[
 \ell=us,\quad \alpha_\ell=(\mu_{>U}*\Lambda_{>V})(\ell),\quad j=0,\quad
 m=\ell k .
\]
这时 Poisson 作用在 \(k\) 上。两种卷积系数均有 \(|\alpha_\ell|\le\sum_{s\mid\ell}\Lambda(s)=\log\ell\)。小 \(u\) 的衰减结论指**自由变量的乘子**，不能只看 Type II 未拆开时的第一个因子 \(u\)。

给定 \(0<\delta<1/2\)，置 \(Y=QN^{-\delta}\)。一种能消去全部 Type I 的选择为
\[
 U=V=\lfloor\sqrt Y\rfloor=\lfloor N^{1/4-\delta/2}\rfloor .           \tag{M4}
\]
在 \(UV\le Y\) 的整数约束下，该选择达到最大的 \(\min(U,V)\)，从而同时抬高 Type II 两个因子的下界。这是一个明确的优化目标。全问题尚缺 Type II 界，因而没有据此确定的全局最优指数。另一种选择 \(U=V=\lfloor N^{1/3}\rfloor\) 保留 \(Y<\ell\le UV\) 的 Type I 尾部（取 \(\delta<1/6\)）。尾部非零频率取 \(1\le |h|\ll_\epsilon (\ell/(gQ))N^\epsilon\)，且须满足精确的中心条件 (M1)。其中包含非单位项。

### 3. 非单位提升、零频和极点

固定第二端 \(n\)，写 \(L=N-n>0\)。在 \(v\) 的指数 \(e_q(a\ell v)\) 上用 Poisson，整数频率满足 \(h\equiv-ab\bmod r\)。故 \((h,r)=1\)。没有额外的 \(1/q\) 因子。若 \(g=1\)，相位为 \(e_q(hL\bar\ell)\)。一般情形下，对 \(a\) 求和等于
\[
 \mathcal L_{g,r,b}(h,L)
 =\sum_{\substack{d\mid g,\ (d,r)=1\\t=g/d,\ t\mid L}}
      \mu(d)t\,e_r\!\left(h(L/t)\overline{db}\right).                  \tag{M5}
\]
证明是在 \(a\equiv-h\bar b\bmod r\) 的提升中用 Möbius 反演排除非单位。与 \(r\) 有公因子的除数没有原像。其余写 \(a=d a'\)，对 \(a'\bmod tr\) 在一条模 \(r\) 的剩余类求和。几何级数给出 \(t\mathbf1_{t\mid L}\) 及 (M5) 的正号。模 1 的指数取 1。对于素数 \(n>N/4>q\)，若 \((t,N)>1\)，条件 \(t\mid L\) 使该项为空。

把 (M1) 代入 (M0) 并在 \(\beta\) 上反演。所有式子均先按自由整数变量至少为 1 截断到 \(\ell\le3N/4\)。每个 Poisson 项（记为 \(\mathcal T_J[\alpha,j]\)）精确等于
\[
 \begin{split}
 V_{\ell,g}^{(j)}(r,h,n)&=\int w(z)(\log(Nz/\ell))^j
             K(gr/Q,z+n/N-1)e(-Nh z/(\ell r))\,dz,\\
 \mathcal T_J[\alpha,j]&=c_*\sum_{q\in J}\sum_{\ell,n}
 {\alpha_\ell\over\ell}\Lambda(n)w(n/N)
 \sum_{(h,r)=1} V_{\ell,g}^{(j)}(r,h,n)\mathcal L_{g,r,b}(h,L),\\
 |V_{\ell,g}^{(j)}(r,h,n)|&\ll_{A,w,\omega}\log^j(2N)(1+Q|h|/b)^{-A}.
 \end{split}                                                           \tag{M6}
\]
这里及以下的频率和均遍历全部整数。最后一式利用 \(\|\partial_y^k K(x,\cdot)\|_{L^1(|y|\le1/2)}\ll_k x^{-k}\) 在 \(z\) 上分部积分。\(xNh/(\ell r)=Qh/b\)。各权紧支，绝对收敛允许先作有限频率截断再取极限。于是 \(b\le Y,\ h\ne0\) 的**总贡献**为 \(O_{A,\delta}(N^{-A})\)，包括 Type II 中重新展开后满足该条件的项。

零频 \(h=0\) 满足互素条件的充要条件为 \(r=1\)，等价于 \(q\mid\ell\)。此时 (M5) 为 \(c_q(L)\)，所有整数 \(h\) 均可取。当 \(q>1,\ (\ell,q)=1\) 时，零频不出现。在临界块上，\(\ell\le Y<q\) 对大 \(N\) 成立，故这个短段没有任何零频可与极点配对。例如在素模 \(q>1\) 和 \(\beta=0\)，(F18) 括号中的极点对为 \(c_q(N)(N\widehat w(0)/(q-1))^2\ne0\)。在同一模数取 \(\ell=1\)，Poisson 端仍排除 \(h=0\)。在 \(r=1\) 产生的 \(c_q(L)\) 依赖 \(n\) 和 \(\alpha_\ell\)，也不等于 (M0) 的极点对。

临界块的极点对本身有幂次节省。核的连续配对一致有界，\(|c_q(N)|\le(q,N)\)，且 \(\sum_{q\le2D}(q,N)\le2D\tau(N)\)。用 \(\varphi(q)\gg_\epsilon q^{1-\epsilon}\) 得
\[
 |\mathcal P_J|\le \sum_{q\in J}|\mathcal P_{\{q\}}|
       \ll_\epsilon N^{1+\epsilon}/D\ll_\epsilon N^{1/2+\epsilon}.      \tag{M7}
\]
已把固定对数损失吸收到 \(\epsilon\)。这一步只用于临界模数，全部模数的极点总和给出 \(NI_w\mathfrak S(N)\)。在 (M4) 下，(M6) 和 (M7) 将临界块归约为一个明确的 Type II 和。

## M2. DI 不等式的实参、所得指数与缺少的相关估计

### 4. 一个可直接代入的 DI 不等式

先给 \(q\) 乘一个支集在 \((D,2D)\) 的光滑权 \(\psi(q/D)\)，其固定阶导数有界。定理中的粗糙系数可同时依赖两个整数 \(m,y\)。在相位 \(e_c(\pm m\overline{yz})\) 中，\(c\asymp C,\ z\asymp E\) 是两个光滑变量，\(y\asymp R,\ 1\le m\le T,\ (yz,c)=1\)。对这种和，DI 定理 12 的一个形式给出 \((CERT)^\epsilon \mathcal D\|a_{m,y}\|_2\)，其中
\[
 \mathcal D^2=C(R+T)(C+ER)+C^2 E\sqrt{(R+T)R}+E^2TR .               \tag{M8}
\]
负号可用复共轭。取 \(E=3/4\)，在 \((3/4,3/2)\) 选取于 1 取值为 1 的光滑权，便精确选出 \(z=1\)。这样不必把任一个 Möbius 或素数权误当作第二个光滑变量。[Deshouillers–Iwaniec，定理 12](https://doi.org/10.1007/BF01390728) · [Harper，Number Theory Result 4，列出此特例及端点约定](https://arxiv.org/pdf/1108.3819) · [Drappeau，定理 2.1，含光滑变量上的同余限制](https://arxiv.org/pdf/1504.05549)

对 (M6) 中的任一种 \(\alpha\) 取 \(\ell\asymp X\)，固定 \(g,d,t=g/d,\ h\ne0\)，并只取 \(r>1\)。用 \(\sum_{\nu\mid(h,r)}\mu(\nu)\) 展开原来的 \((h,r)=1\)，置 \(r=\nu c\)。若 \((db,\nu)>1\)，相应项为空。其余的相位变成
\[
 e_c\!\left({h\over\nu}{L\over t}\overline{db}\right),\qquad
 C={D\over g\nu},\quad R={X\over t},\quad T={|h|N\over\nu t},\quad E=3/4 .
\]
\(y=db\) 只走 \(d\) 的倍数。\(m=|h|L/(\nu t)\) 只取由 \(n\) 给定的值。固定这些外参数后，\(m\) 唯一确定 \(n\)。只有 \(t\mid L\) 的 \(n\) 入和。由 (M8)，每个这样的子和（含 (M0) 的归一化）至多为
\[
 \ll_{A,\epsilon}
 {t\over X}\,N^\epsilon (1+|h|gQ/X)^{-A}\,
   \mathcal D(C,3/4,T,R)
   \sqrt{(1+X/g)(1+N/t)} .                                           \tag{M9}
\]
这里把 \(\mathcal D\) 的自变量依次记作 \(C,E,T,R\)。空区间跳过，非空时取等价的倍增尺度即可。证明中将 \(X/\ell\)、核 \(V\) 和各光滑截断放入权，将 \(\alpha_\ell,\Lambda(n)\) 和整除条件放入 \(a\)。其二次范数给根号因子和 \(N^\epsilon\)。允许 \(h<0\)。

为说明权的代价，可在 \(\ell/X,n/N\) 上作光滑延拓和 Mellin 分离，保留 \(c\) 为光滑变量。先在 (M6) 的 \(z\) 上分部积分。对 \(c/C,\ell/X,n/N\) 的任意固定阶导数所得上界为 \(\log^{O_{A,i,j,k}(1)}(2N)(1+|h|gQ/X)^{-A}\)。事实上临界块有 \(x=gr/Q\gg\log^{-4}(2N)\)。从 \(K\) 的定义对 \(x,y\) 微分只损失固定次幂的 \(1/x\)。微分指数产生的 \(Nh/(\ell r)\) 次幂用更多次 \(z\) 分部积分吸收。分离后的变换参数有任意次幂衰减，剩下的 \(c\) 权满足 (M8) 的导数条件，乘 \(N^{-\epsilon}\) 可吸收每个固定阶的对数损失。先用 (M6) 在 \(|h|\le N^2\) 截断，DI 中的算术尺度全为 \(N^{O(1)}\)。在整数上用固定光滑截断选出 \(r\ge2\)。\(r=1\) 单独使用 (M5) 的 Ramanujan 公式。硬端点 (M0) 的指示函数本身不满足固定导数条件。(M9) 的定量结论用于上述光滑块。第 7 节给出对硬块也精确的迹公式，且保留其权的导数代价。

**确有幂次节省的一组非单位项。** 取 \(\ell\asymp X\asymp gQ\)、\(g\le D/4\) 固定作一层，仍令 \(q\) 在整个光滑块上求和。这里的“固定”允许 \(g\) 随 \(N\) 增长。由 \(C\ll Q/g,\ R\asymp dQ\ll N/t,\ T\le |h|N/t\)，(M8) 的三个平方项均为 \(O((1+|h|)N^2/t^2)\)。例如第一项用 \(C+ER\ll dQ\) 和 \(Q^2d/g=N/t\)。在 (M9) 中求和 \(h,\nu\mid h,d\mid g\)，得到
\[
 |\mathcal T_{J;\,(\ell,q)=g,\ \ell\asymp gQ}|
       \ll_\epsilon {N^{5/4+\epsilon}\over g}.                        \tag{M10}
\]
每个 \(d\) 的界还含 \(t^{-1/2}\)。例如 \(g\asymp N^{1/3}\) 的**单层**为 \(O_\epsilon(N^{11/12+\epsilon})\)，覆盖该层全部活跃频率和全部素数幂 \(n\)。对 \(g\mid N,\ N^{1/4+\eta}\le g\le D/4\) 的这些层求和同样给 \(O_\epsilon(N^{1-\eta+\epsilon})\)，因为 \(N\) 的除数只有 \(N^{o(1)}\) 个。对所有 \(g\asymp G\) 则有 \(O(G)\) 层，(M10) 单独相加不能推出整个区间的节省。这是以 \(N\) 为基准的绝对指数。它不声称 DI 优于针对稀疏层的每一种初等估计。

**临界单位项的指数。** 取 \(g=d=\nu=h=1,\ X\asymp D\asymp Q\)，在内侧光滑块上 \(T\asymp N,\ R\asymp Q,\ C\asymp Q\)。第一平方项为 \(\asymp N^2\)，第二项为 \(\asymp N^{7/4}\)，第三项为 \(\asymp N^{3/2}\)。粗糙系数的范数上界为 \(N^{3/4+\epsilon}\)，(M0) 的净因子为 \(1/X\asymp N^{-1/2}\)。所以 (M9) 在这个块上给
\[
                      O_\epsilon(N^{5/4+\epsilon}).                  \tag{M11}
\]
这个大范数确实出现在 Vaughan 权中。在 (M4) 下取 \(\ell=p_1p_2\)，两个不同素数都在 \([1.05,1.2]\sqrt Q\)。Type II 系数为 \(-\log\ell\)。素数定理给出 \(\gg Q/\log^2 N\) 个不同的 \(\ell\)。在立方根截断下，同一集合的 Type I 修正系数为 \(+\log\ell\)。再在 \(w>0\) 的一个固定内区间取 \(n\) 为素数，就得到未经核权的系数范数 \(N^{3/4+o(1)}\)。对立方根截断的 Type II，取两个略大于 \(N^{1/3}\) 的素因子，\(X\asymp N^{2/3}\)。在 \(h=1\) 时第一项 \(\asymp DNX\)，乘 \(\sqrt{XN}/X\) 后仍为 \(N^{5/4+o(1)}\)。这些计算给出特定不等式右侧的尺度，不给出带符号和的下界。

在 \(X\asymp D\asymp Q,\ h=1\) 处，直接使用加性大筛反而给 \(O_\epsilon(N^{1+\epsilon})\)。固定 \(\beta\)，将 \(\ell\) 按模 \(q\) 的单位类分组。略去 \(N/X\) 后每类权为 \(O_\epsilon(N^\epsilon(1+X/q))\)，按 \(q\) 和类求平方和为 \(O_\epsilon(N^\epsilon(DX+X^2))\)。素数端在这些 Farey 分数上的平方和为 \(O((N+D^2)N\log N)\)。Cauchy 后除以 \(X\)，再积分 \(|H_x|\)，即得此界。更一般地 (F17) 的折叠积分与 Parseval 给出任一 Vaughan **整项** 的 \(O_\epsilon(N^{1+\epsilon})\) 界，因为左端系数为 \(O(\tau(m)\log N)\)。若仅保留右端 \(n=p^k,\ k\ge2\)，其 \(\ell^2\) 范数为 \(O_\epsilon(N^{1/4+\epsilon})\)，左端为 \(O_\epsilon(N^{1/2+\epsilon})\)。故这一完整稀疏部分为 \(O_\epsilon(N^{3/4+\epsilon})\)，硬块也成立。只在聚合成原来的单端多项式后使用此稀疏界。

### 5. Dirichlet GRH 下可控的低频子区间

下面给出临界单位区中一个真正的局部节省，并标明上限。设 \(\alpha_\ell=\pm\sum_{ab=\ell}\mu(a)\Lambda(b)\)，在 (M3) 指定的一侧取 \(a\asymp R_1,\ b\asymp S_1,\ X=R_1S_1\)。在本节 \(a,b\) 仅指两个卷积因子。保留 \((\ell,q)=1,\ 1\le |h|\le H\le X/Q\)，\(q\) 可取硬块。若 Dirichlet GRH 成立，则这部分的归一化总和满足
\[
 \ll_\epsilon {Q\over D}\,N^{1+\epsilon}H
            \left(\sqrt{D/X}+1/\sqrt{R_1}\right).                     \tag{M12}
\]
取 \(R_1,S_1\asymp N^{1/3}\) 且位于相应截断的同一侧。在 \(H\le N^{1/24}\) 时，(M12) 为 \(O_\epsilon(N^{23/24+\epsilon})\)，同时适用于 Type I 修正项和重新展开的 Type II。这个块的自然频率长度为 \(N^{1/6+o(1)}\)。

证明时固定 \(\beta,q,h\)，把 \(\widehat F(h/q)\) 中的 \(N/X\) 提出。留下的权在 \(a/R_1,b/S_1\) 上的固定阶导数至多为对数次幂，因为 \(N|h|/(XD)\le Q/D\)，且 \(e(\beta z)\) 与两个算术因子无关。对各单位类的和用乘性正交。因 \((h,q)=1\)，取逆元和乘 \(h\) 只是置换。所得平方能量为 \(\varphi(q)^{-1}\sum_\chi |A_\chi|^2\)，其中 \(A_\chi\) 是这个光滑双和乘 \(\chi(ab)\)。

在各因子的截短区间上做二维分部求和。GRH 给非主特征的 \(\Lambda\chi\) 部分和 \(O_\epsilon(\sqrt{S_1}N^\epsilon)\)，各特征的 \(\mu\chi\) 部分和 \(O_\epsilon(\sqrt{R_1}N^\epsilon)\)。前者用显式公式。后者可对 \(1/L(s,\chi)\) 用 Perron，在 \(\Re s=1/2+\epsilon'\) 用 GRH 的界 \(1/L(s,\chi)\ll_{\epsilon',\epsilon''}(q(2+|\Im s|))^{\epsilon''}\)，截在 \(N^{O(1)}\) 的高度并用半整数端点。非本原特征的有限 Euler 因子只损失 \(N^\epsilon\)。主特征的 \(\Lambda\) 端取平凡的 \(O(S_1\log N)\)。这给 \(|A_\chi|\ll_\epsilon N^\epsilon\sqrt X\)（非主），以及 \(O_\epsilon(N^\epsilon X/\sqrt{R_1})\)（主）。对照 GRH 下倒数 \(L\) 函数的估计可见 [Ye，第 4–5 节](https://arxiv.org/pdf/1406.7326)。

所有 \(q\) 的左端平方能量遂为 \(O_\epsilon(N^\epsilon(DX+X^2/R_1))\)。另一端用加性大筛。因 \(\beta\) 固定，移位 \(\beta/N\) 保持分数间距。除以 \(X\)，乘 \(\int(1+(D/Q)|\beta|)^{-2}d\beta\ll Q/D\)，再对 \(h\) 求和即得 (M12)。这项节省来自 Dirichlet GRH 和大筛。在 \(X\asymp D\asymp Q,\ H=1\) 处，\(\sqrt{D/X}\asymp1\)，这个论证停在 \(N^{1+o(1)}\)。

**Kim–Sarnak 的作用。** 对相应同余谱，异常 Maaß 参数满足 \(|\Im t_f|\le7/64\)，即非零异常特征值 \(\lambda_f\ge975/4096\)。在非分歧有限素点，相应 Satake 参数也有 \(p^{7/64}\) 的控制。这是参数与单个系数的界。它没有给出下文谱和中 \(\Lambda(n)\)、\(\mu(a)\)、谱系数和 Bessel 权的带符号平均。在 (M11) 的计算中，即使删掉 (M8) 的后两个正项，第一项和算术范数仍给出所列指数。在 (M12) 的临界例中甚至没有异常谱参数。这里没有证明所有运用 Kuznetsov 的方法都遇到同一个下界。[Kim–Sarnak，附录 2](https://doi.org/10.1090/S0894-0347-02-00410-1) · [Sarnak，定理 2](https://web.math.princeton.edu/sarnak/baltimore.pdf)

| (M0) 中的范围 | 归一化界 | 依据 |
|---|---|---|
| 短 \(\Lambda\) 与 (M4) 的两个 Type I | 分别为 \(0\) 和 \(O_A(N^{-A})\) | 支集与 (M2)、(M6) |
| 任一重新展开项，\(b\le Y,\ h\ne0\) | \(O_A(N^{-A})\) | (M6)，含非单位 |
| 临界块极点对与整项右端高次素数幂 | 分别为 \(O_\epsilon(N^{1/2+\epsilon})\) 和 \(O_\epsilon(N^{3/4+\epsilon})\) | (M7) 与 (F17) |
| \(\ell\asymp gQ,\ N^{1/4+\eta}\le g\le D/4\) 的单层 | \(O_\epsilon(N^{1-\eta+\epsilon})\) | 光滑模数上的 DI，(M10) |
| 单位区，\(H(\sqrt{D/X}+R_1^{-1/2})\le N^{-\eta}\) 且 \(H\le X/Q\) | \(O_\epsilon(N^{1-\eta+\epsilon})\) | Dirichlet GRH，(M12) |
| 满足 (M21a) 的全部异常 Maaß 项 | \(O_{A,\eta}(N^{-A})\) | 光滑模数块上的 Kuznetsov–Bessel 变换，第 7 节 |
| 常规截断剩余的 Type I 尾部、完整 Type II 及一般 \(r=1\) 和 Ramanujan 项 | 尚缺能控制全部剩余项的带符号估计 | (M5)、(M9)、(M11) 及第 7 节 |


### 6. 哪些相位精确共振

**原始加性相位。** 写 \(m=uv\)。对固定 \(q\)，每个单位 \(a\) 都有 \(e_q(a(uv+n-N))=1\) 的充要条件是 \(q\mid uv+n-N\)。对整段 \(q\asymp D\) 都成立，且 \(D\ge L_0\) 时，支集内的精确公共对角为
\[
                              uv+n=N .                                \tag{M13}
\]
事实上正常长度的倍增块含三个不同的 \(\asymp D\) 的素数，其积大于 \(N\)，而 \(|uv+n-N|\le N/2\)。对任意截短块，相应的精确条件始终是 \(\operatorname{lcm}_{q\in J}q\mid uv+n-N\)。

在顶块 \(J=(Q/2,Q]\)，把 Vaughan 各项加回 \(\Lambda(m)\) 后，(M13) 单独贡献
\[
 R_w(N)\,{c_*\over N}\sum_{q\in J}\varphi(q)K(q/Q,0)
                      \asymp_w R_w(N).                                \tag{M14}
\]
这里 \(K(x,0)=\omega(x)/x\) 对 \(1/2<x\le1\) 成立。权在内侧某个固定区间有正下界，而该区间的 \(\varphi(q)\) 和为 \(\asymp Q^2\)。上界只用 \(\varphi(q)\le q\)。无条件地，对无穷多个偶数 \(N\) 有 \(R_w(N)\gg_w N\)。证明是取足够小的固定 \(\kappa>0\)，将 \([P,(1+\kappa)P]\) 中所有有序素数对按和分类。两端的 \(w\) 都有正下界，按素数定理对数权总量为 \(\gg P^2\)，而候选和只有 \(O(P)\) 个。这给出 (M14) 沿子列的线性下界。若在对角和其余项之间取绝对值，这条障碍即使假设 GRH 或 Ramanujan 也存在。它没有给出居中和 \(\mathcal B_J\) 的线性下界，也不将障碍局限于 \(u\asymp v\)。对全体偶数，上游带符号总界还含可能无界的 \(\mathfrak S(N)\)。

**Poisson 之后的算术退化。** 单位部分的 \(L=N-n\) 在支集上不为零。因 \((h,q)=1\)，\(e_q(hL\bar u)=1\) 当且仅当 \(q\mid L\)。在完成和中 \(S(0,T;r)=c_r(T)\)，若 \(r\mid T\) 则 \(S(s,T;r)=c_r(s)\)，两项皆为零模 \(r\) 时得到 \(\varphi(r)\)。这些条件与 (M1) 的实频率失配相互独立。非单位时另有 (M5) 的 \(t\mid L\) 条件。

还能精确描述**固定** \(u,h,n\) 时跨 \(q\) 求和的退化。加性互反给
\[
 e_q(hL\bar u)=e\!\left({hL\over uq}\right)e_u(-hL\bar q),\qquad
 b_0={u\over(u,hL)},\quad a_0={hL\over(u,hL)} .                       \tag{M15}
\]
第二因子为 \(e_{b_0}(-a_0\bar q)\)。它恒为 1 的条件是 \(u\mid hL\)，即 \(b_0=1\)。当 \(b_0=2\) 时它恒为 \(-1\)。当 \(u\mid L\) 且 \(h=1\) 时，\(v=L/u\) 是真正的整数对角，剩下的相位为 \(e(v/q)\)。若 \(u\mid hL\) 但 \(u\nmid L\)，逆元仍会消失。一般的缓慢变化不推出 \(uv+n=N\)。

作为定量比较，若 \(u,|h|\le N^{O(1)}\) 且 \(h\ne0\)，对尖锐区间同样有
\[
 \left|\sum_{\substack{D<q\le2D\\(q,uh)=1}}e_q(hL\bar u)\right|
 \ll_\epsilon N^\epsilon
     \left(1+{|h|L\over uD}\right)\left({D\over b_0}+\sqrt{b_0}\right). \tag{M16}
\]
证明时对超出 \((q,b_0)=1\) 的互素条件做 Möbius 反演。对每个与 \(b_0\) 互素的除数 \(j\) 写 \(q=jk\)。在完整的模 \(b_0\) 周期上，逆元和为 \(c_{b_0}(a_0\bar j)\)，绝对值至多为 1。在剩余的不完整周期上，Fourier 完成和 Weil 界给 \(O(\tau(b_0)\sqrt{b_0}\log(2b_0))\)，因为第二指标与模数互素。最后对 (M15) 的实指数分部求和。除数数目为 \(N^{o(1)}\)。这说明在有效频率、临界块上，若 \(N^\eta\le b_0\le D^2N^{-2\eta}\)，则单个跨模数和相对 \(D\) 有幂次节省（取 \(|h|L/(uD)=N^{o(1)}\)）。将该界按全部 \(u,h,n\) 取绝对值仍缺少素数端的节省。[Weil，指数和界](https://pmc.ncbi.nlm.nih.gov/articles/PMC1079093/) · [Drappeau，复合模数形式](https://drappeau.perso.math.cnrs.fr/documents/hdr-eng.pdf)

**展开第二端。** 若两端自由变量分别为 \(v,z\)，乘子分别为 \(u,y\)，则原始 Ramanujan 参数为 \(uv+yz-N\)，四个因子都保留各自的 Vaughan 权。在 \((uy,q)=1\) 的部分对两个自由变量作 Poisson，精确得到
\[
 \sum_{\substack{h,k\in\mathbb Z\\(h,q)=1,\;ku\equiv hy\ (q)}}
 \widehat F_{u,\beta}(h/q)\widehat G_{y,\beta}(k/q)\,e_q(Nh\bar u).
                                                                         \tag{M17}
\]
两个同余式 \(h\equiv-au,\ k\equiv-ay\bmod q\) 唯一决定 \(a\)。这解释了行列式同余 \(q\mid ku-hy\)，其中整数等式 \(ku=hy\) 又是一个对偶对角。非单位沿两端的提升约束保留同一个 \(a\)。原始四变量卷积可以有多种 Kloosterman 表达。两次 Vaughan 不会自动产生一个标准四变量 Kloosterman 定理。把两端系数都换成 1 才在 \(m+n=N\) 上得到 \(d(m)d(N-m)\)。该替换删去了检测素数的符号。经典加性除数谱公式适用于其指定的除数权。[Motohashi，二元加性除数问题](https://www.numdam.org/item/?id=ASENS_1994_4_27_5_529_0)

### 7. 一个带完整权的 \(GL(2)\) 谱相关假设

这里给出可逐项定义的**充分条件**。选 (M4) 并取 \(\alpha=\mu_{>U}*\Lambda_{>V},\ j=0\)。全部退化项同样属于条件。记经典 Kloosterman 和为 \(S_{\rm Kl}(s,T;r)=\sum_{v(r)}^*e_r(sv+T\bar v)\)。对两个非零整数 \(s,T\) 和 \(\Phi\in C_c^\infty(0,\infty)\)，记 \(\operatorname{Kuz}_k(s,T;\Phi)\) 为 \(\Gamma_0(k)\) 从尖点 \(\infty\) 到自身的 Kuznetsov 公式的**谱侧**，归一化由其几何侧固定为
\[
 \sum_{\substack{r\ge1\\k\mid r}} {S_{\rm Kl}(s,T;r)\over r}
                      \Phi(4\pi\sqrt{|sT|}/r).                         \tag{M18}
\]
用 \(S_{\rm Kl}(-s,-T;r)=S_{\rm Kl}(s,T;r)\) 将第一个指标取正。同号时计入全纯、Maaß、Eisenstein 谱，异号时计入 Maaß 和 Eisenstein 谱。包含旧形式与异常谱。例如同号 Maaß 部分配对同一谱形式在 \(|s|\) 和 \(|h|(N-n)/t\) 的 Fourier 系数，并按该公式的共轭约定乘以 \(\widehat B_\Phi(t_f)/\cosh(\pi t_f)\)。各 Bessel 变换和谱测度均由同一求和公式给出。[Pascadi，Proposition E 和式 (3.18)、(3.24)–(3.27)](https://arxiv.org/pdf/2404.04239)

取 \(\xi\in C_c^\infty((-1,1))\) 满足 \(\sum_{j\in\mathbb Z}\xi(x+j)=1\)。取光滑紧支 \(W_J(y)\) 在正整数 \(y\) 上等于 \(\mathbf1_J(y)\)，另取光滑 \(\zeta(r)\) 于 \(r=1\) 取 0、于整数 \(r\ge2\) 取 1。若要测试光滑块，直接用实际的模数权作 \(W_J\)。对于硬块，可在首末整数的外侧用半整数宽度过渡，(M18) 仍然精确，但不得据此假设其尺度导数一致有界。

在 (M5) 中固定 \(\ell,n,g\mid\ell,d\mid g,t=g/d\mid L,h\ne0,s\ne0\)，置 \(b=\ell/g,\ T=hL/t\)。在变量 \(x>0\) 上以 \(r=4\pi\sqrt{|sT|}/x\) 定义
\[
 \Phi_{\ell,n,g,d,h,s}(x)=
  W_J(gr)\zeta(r)V_{\ell,g}^{(0)}(r,h,n)\xi(s/r)e(-sdb/r).
\]
令
\[
 \begin{split}
 \mathcal S_J = c_* \sum_{\ell,n}{\alpha_\ell\over\ell}\Lambda(n)w(n/N)
 \sum_{g\mid\ell}\sum_{\substack{d\mid g\\t=g/d,\ t\mid L}}\mu(d)t
 \sum_{h\ne0}\sum_{s\ne0}
 \sum_{k\mid |h|db}\mu(k)\,
     \operatorname{Kuz}_k(s,T;\Phi_{\ell,n,g,d,h,s}).                  \tag{M19}
 \end{split}
\]
对 \(r\ge2\) 的算术端，\((hdb,r)=1\) 由最后的除数和精确产生。完成单个逆元用
\[
 e_r(T\overline{db})=
 {1\over r}\sum_{s\in\mathbb Z}\xi(s/r)e(-sdb/r)S_{\rm Kl}(s,T;r)
 \qquad ((db,r)=1).
\]
保留 \(s\ne0\) 即得 (M19)。这个等式还解释了 Track F 的 \(A_{q,h,\beta}(s)\) 对 \(q\) 的依赖。即使模数块很光滑，\(e(-sdb/r)\) 的尺度导数也可达 \(|sdb|/r\)。在单位临界块 \(u\asymp q\) 时该量可达 \(\asymp q\)。固定 \(s,T\) 的无权模数平均漏掉了这项代价以及外层算术求和。按 \(|h|\le H\) 先作有限求和，再取 \(H\to\infty\)。在几何侧 (M6) 保证极限。每一固定截断下，只有有限个 \(s\) 和算术外指标。

为定出退化项 \(\mathcal E_J\)，保持 (M6) 的外系数 \(c_*(\alpha_\ell/\ell)\Lambda(n)w(n/N)\)，对 \(q\in J,\ell,n\) 加上下面的量。每个模数只取对应的一行。
\[
 \begin{cases}
 c_q(L)\sum_{h\in\mathbb Z}V_{\ell,g}^{(0)}(1,h,n),&r=1,\\[2mm]
 \displaystyle\sum_{(h,r)=1} V_{\ell,g}^{(0)}(r,h,n)
 \sum_{\substack{d\mid g,\ (d,r)=1\\t=g/d,\ t\mid L}}\mu(d)t\,c_r(hL/t)/r,
      &r\ge2 .
 \end{cases}                                                           \tag{M20}
\]
第二行是 \(s=0\)，\(\xi(0)=1\)。\(r\mid T\) 而 \(s\ne0\) 的模数仍在 (M19) 内。由 (M3)–(M6) 和有限 Fourier 反演得到，在临界块上
\[
       \mathcal B_J=\mathcal S_J+\mathcal E_J-\mathcal P_J
                                      +O_{A,\delta}(N^{-A}).           \tag{M21}
\]

**异常谱实际看到的尺度。** 在 (M18) 的非零指标支集上，\(L\ge N/4,\ t\le g,\ q\le Q\)。Bessel 自变量满足
\[
 {4\pi\sqrt{|sT|}\over r}
    ={4\pi g\over q}\sqrt{|sh|L/t}
    \ \ge\ 2\pi\sqrt{g|sh|}.
\]
因此通常来自小 Bessel 自变量的异常谱损失 \(\max(1,(r/\sqrt{|sT|})^{2\theta})\) 在这里一致有界。大自变量仍需处理权的振荡。对 **固定光滑模数权**，可以进一步剔除一个完整的谱范围。固定 \(\eta>0\)。若
\[
             {|s|g d\,(b/Q)^2\over |h|}\ \ge N^\eta ,                 \tag{M21a}
\]
则 (M19) 中这些指标的全部异常 Maaß 贡献为 \(O_{A,\eta}(N^{-A})\)。任意固定有界的实 Maaß 高度也满足同一结论。此结论适用于 (M6) 的各个 Vaughan 系数。

证明时令 \(y=D/(gr)\asymp1\)。Bessel 变换的积分变量为 \(x=Zy\)，其中 \(Z=4\pi g\sqrt{|sT|}/D\gg1\)。权里的显式指数为 \(e(-s d b g y/D)\)，其频率大小为 \(P=|s|dbg/D\)。有
\[
       (P/Z)^2={|s|gd\,b^2\over 16\pi^2 |h|L}
                      \asymp {|s|gd\,(b/Q)^2\over|h|}.
\]
其余权在 \(y\) 上的固定阶导数均为对数大小的固定次幂，由第 4 节对 \(V\) 的估计可见。对有界谱参数，\(J\) 核与 \(K\) 核在 \(x\gg1\) 上的任一固定阶普通导数一致有界。\(t_f\to0\) 处的 \(J\) 核差商取连续极限，可用 \(J_\nu,Y_\nu\) 的连接公式看出一致性。对指数分部积分 \(j\) 次，Bessel 变换为 \(O_j(\log^{C_j}(2N)((1+Z)/P)^j)\)。(M21a) 因此给出任意次幂衰减。对纤维内的正交基使用固定指标谱二次矩与 Cauchy，其余损失仅为 \(N^{O(1)}\)。这里各层 \(k\mid |h|db\)、两个谱指标及算术总项数在 \(|h|\le N^2\) 时均为多项式大小。更大的 \(h\) 由 (M6) 的任意阶衰减吸收，包括有界高度谱二次矩的多项式损失。[Pascadi，Proposition E、Lemma G](https://arxiv.org/pdf/2404.04239) · [NIST，\(J,Y\) 的导数展开](https://dlmf.nist.gov/10.17) · [NIST，\(K\) 的导数展开](https://dlmf.nist.gov/10.40)

这给出有界高度谱的必要窗口。固定任意小的 \(\sigma>0\)，只需保留 \(|h|\le (b/Q)N^\sigma\) 与 \(|s|gd(b/Q)^2\le |h|N^\sigma\) 同时成立的指标。故 \(N^{-\sigma}\le b/Q\le N^{2\sigma}\)，且 \(|s|gd,\ |h|\le N^{3\sigma}\)。这明确了异常谱可保留的区域。无界实谱高度、全纯谱、连续谱和 (M20) 的退化项仍受 (M22) 共同约束。

**谱相关假设。** 对趋向无穷的全部偶数，存在一致趋于 0 的函数 \(\varepsilon_0(N)\)，使每个临界块满足
\[
 \boxed{\quad
 |\mathcal S_J+\mathcal E_J-\mathcal P_J|
        \le \varepsilon_0(N)\, Q\,\#J .\quad}                          \tag{M22}
\]
这约束的是包含 \(\Lambda(n)\)、带符号 \(\alpha_\ell\) 和实际 Bessel 权的联合谱平均。它是对剩余问题的另一种精确表述，独立证明仍缺失。(M22) 与上游 Dirichlet GRH 小模数界给出
\(R_w(N)=NI_w\mathfrak S(N)+o(N)\)。理由是 \(\sum_J\#J\le Q\)。小模数 \(q\le L_0\) 的 \(Z_2-2Z_1\) 合计 \(O(N/\log^2 N)\)，局部与平凡修正合计 \(O_\epsilon(N^{1/2+\epsilon})\)。奇异级数在偶数上有一致正下界，全部高次素数幂对 \(R_w\) 的贡献为 \(O_w(\sqrt N\log^2 N)\)。故可推出所有**充分大**偶数的素数对表示。有限起始区间另计。此处没有把 (F1) 的无条件性扩展到 (M22) 或小模数双零点项。

更强的目标为 (F19) 的 \(Q\sqrt{\#J}\log^C N\)。若对**全部**倍增块的精确居中式成立，总误差为 \(O(N^{3/4}\log^C N)\)，因为 \(\sum_J\sqrt{\#J}\ll\sqrt Q\)。在非临界块使用 (M18) 时需加回 (M3) 的全部适用项。只在临界块证明这个强界并沿用现有小模数估计，只给上述 \(o(N)\) 结论。

## M3. 数值实验

[实验程序](kloosterman_lab.py) 与 [完整数据](results.json) 使用 Track F 的凸起权 \(b(t)=\exp(1-1/(1-t^2))\)（\(|t|<1\)，其余取零），\(w(z)=b(4z-2)\)，\(\omega(z)\) 为按积分归一化的 \(b(4z-3)\)。数据包括 \(N=256,512,1024,2046,2048,4096,8192,16384\)。每个目标均覆盖全部 \(q\le\sqrt N\) 和全部不重叠的倍增块，包含 \(q=1\)、非平方自由模数及平方端点的零核。

**Fourier 检查。** 对带 \(\log v\) 的真实振幅用两档中点求积。比值的分母始终是 \(\widehat F_{u,0}(0)>0\)。给定 \(h\) 时把中心 \(Nh/(uq)\) 投影到 \([-Q/q,Q/q]\)，记得到的 \(\beta\) 为 \(\beta_*\)。这里选的是最小失配，并未假设 Fourier 模长随失配单调。下表取 \(N=16384,\ Q=128,\ q=109,\ h=1\)。

| \(u\) | \(u/Q\) | \(\lvert Nh/(uq)-\beta_*\rvert\) | \(\beta=0\) 的比值 | \(\beta=\beta_*\) 的比值 |
|---:|---:|---:|---:|---:|
| 1 | 0.0078125 | 149.138 | \(1.72\,10^{-8}\) | \(1.06\,10^{-8}\) |
| 32 | 0.250 | 3.523 | 0.07675 | 0.05808 |
| 64 | 0.500 | 1.174 | 0.26539 | 0.75690 |
| 96 | 0.750 | 0.391 | 0.59863 | 0.97065 |
| 127 | 0.9921875 | 0.00925 | 0.75377 | **0.99998346** |
| 128 | 1 | 0 | 0.75725 | 1 |
| 256 | 2 | 0 | 0.93501 | 1 |

固定 \(u=128\) 并取 \(\beta_*\)，\(h=32,128,256\) 时比值分别为 \(3.82\,10^{-5},1.06\,10^{-8},4.22\,10^{-12}\)。\(h=512\) 的结果进入浮点精度范围。所有目标两档求积所得比值的最大绝对差为 \(5.33\,10^{-15}\) 以下。有限实验检验失配尺度。任意次幂衰减的证明是 (M2)。

**Vaughan 与居中块。** 对 \(U=V=1,\ldots,25\) 的每一个取值，对每个 \(1\le m\le16384\) 比较 (M3) 两侧每个 \(\log p\) 的整数系数。共 409600 次逐整数核对，差全部为零。这覆盖两种截断在整个输入范围中可能取到的每一个值。另一路数值实现对 Type II 使用 \(B_V\)。在八个目标分别取立方根截断和 (M4) 的 \(\delta=1/16\)，将 Type I 修正项按 \(\ell\le N^{7/16}\) 与其余部分拆开。

实空间中，对每个左端数组与 \(\Lambda(n)w(n/N)\) 作零填充线性卷积，再乘 \(c_*c_q(k)K(q/Q,k/N)/N\)，其中 \(k=m+n-N\)。参考端使用独立的素数幂筛和原始平方。连续极点对由两种方法求积。一种先令 \(y=(r/Q)t\)，再作分片 Gauss 求积。另一种在独立的等距网格上计算连续权卷积，每个最窄核尺度至少有 1024 个采样点。两种算法均保留 (M0) 的完整核，无需截断 \(\beta\)。

| 检查 | 覆盖 | 最大绝对差 |
|---|---|---:|
| 浮点 Vaughan 系数与独立 \(\Lambda(m)\) | 8 个目标，各 2 种截断 | \(8.22\,10^{-15}\) |
| 两种极点对求积 | 442 个模数行 | \(3.53\,10^{-11}\) |
| Vaughan 分项减极点与直接居中配对 | 442 个模数行，各 2 种截断 | \(6.10\,10^{-11}\) |
| 按整个倍增块重建 \(\mathcal B_J\) | 50 个块，各 2 种截断 | \(6.51\,10^{-11}\) |
| 独立枚举素数幂对与离散 FFT | 每个目标一个内侧模数 | \(8.32\,10^{-13}\) |
| 全部模数的未居中和与直接 \(R_w(N)\) | 8 个目标 | \(1.46\,10^{-11}\) |
| (M5) 与直接枚举单位提升 | 329 个频率剩余类与移位的组合 | \(2.60\,10^{-15}\) |
| (M19) 的几何侧加 (M20) 重建完整 Type II | 3 组目标与截断，共 27 个顶块模数行 | \(3.96\,10^{-14}\) |
| Poisson 的连续 Fourier 取样与原始离散和 | \(N=512\)，8 组 \((q,u,\beta)\)，含 \(r=1\) | \(2.27\,10^{-13}\) |

谱公式的有限复核对 \(h\bmod r\) 合并全部 Poisson 频率。由 Poisson 公式，同一类的 Fourier 和等于原始自由整数变量的有限 DFT。在每个类枚举 (M19) 的级别除数和与几何侧的 \(S_{\rm Kl}\)，分别累加 (M20) 的两项。在 \(N=512,\ U=V=3\) 的顶块，\(r=1\)、\(r\ge2\) 的 \(s=0\)、其余 \(s\) 三项依次为 \(22.229756,-7.212282,19.086439\)。直接的 Type II 为 \(34.103914\)。该检验重建了算术侧，未作谱特征值的数值截断。

在 \(N=16384,\ 65\le q\le128,\ U=V=25\) 的顶块，两种 Type I 修正部分分别为 \(13.120729\) 和 \(-118.241382\)。带对数的 Type I 为 \(2.860378\)，Type II 为 \(106.939774\)，短 \(\Lambda\) 为 0。原始配对为 \(4.679499\)，极点对为 \(7.688856\)，故 \(\mathcal B_J=-3.009357\)。同一块的物理对角 (M14) 单独为 \(3583.925361\)。这说明在该样本中保留对角与其余项的相对符号有实际影响。另用 Track F 已有数据中的原始配对减极点作独立复核。6 个共同目标的 39 个块，最大绝对差为 \(1.01\,10^{-10}\) 以下。

**固定频率的跨模数和。** 对每个指定 \(u,h\)，枚举 \(N/4<n<3N/4\) 内全部素数幂，计算 \(\left|\sum_{Q/2<q\le Q,\,(q,uh)=1}e_q(h(N-n)\bar u)\right|\) 除以合格模数个数。该统计按题设取无权模数和，因而包括平方端点。它与带全部权的 \(\mathcal B_J\) 分别计算。下表取 \(N=16384\)，\(b_0=u/(u,h(N-n))\)。

| \(u,h\) | 合格 \(q\) 数 | \(n\) 子集 | 个数 | 抵消比中位数 |
|---|---:|---|---:|---:|
| 251, 1 | 64 | \(b_0=1\) | 3 | 0.90321 |
| 251, 1 | 64 | \(b_0>2\) | 918 | 0.09785 |
| 254, 1 | 31 | \(b_0=2\) | 7 | 0.89530 |
| 254, 1 | 31 | \(b_0>2\) | 914 | 0.13544 |

例如 \(u=251,h=1,n=11113\) 给 \(N-n=251\cdot21\)。64 个模数相加的抵消比为 \(0.959974\)。互反式 (M15) 两侧各自完成模数求和后，所有样本的最大绝对差为 \(1.74\,10^{-14}\) 以下。这里没有用有限抵消比拟合渐近幂指数。

在本目录运行以下命令。第二条在新进程中重算全部内容，逐字节比较已有文件。整数系数验证是精确的。表中的实数误差是双精度复算的实测差值。

~~~sh
python3 -B kloosterman_lab.py
python3 -B kloosterman_lab.py --verify
~~~

本次环境为 Python 3.14.10、NumPy 2.5.5。复算所得 SHA-256 为
\( \texttt{c7e0c652bc3c154f1fb73812614c0878942b36190284c189b09d7fac5c3eb295} \)。
