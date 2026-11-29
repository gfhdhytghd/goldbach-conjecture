# Track F · 二元 Goldbach 的跨模数谱和

固定 Track E 的实权 \(w,\omega\)，\(Q=\sqrt N\)，\(N\) 趋向无穷且为偶数。\(Z_1=[P,Z]\)，\(Z_2=[Z,Z]\)，混合项在表示数中的系数为 \(-2\)。所有界对 \(N\) 一致，常数可以依赖这两个固定权。本文中 \(\theta(n)=\mathbf1_{n\ {\rm prime}}\log n\)，\(\Lambda\) 仍包括高次素数幂。

**结论。** 令
\[
 \delta_0=1-\frac{1+\log\log 2}{\log 2}=0.0860713320559\ldots .
\]
对于每个 \(0<\delta<\delta_0\)，有
\[
 \boxed{\left|\sum_{q\le Q} Z_1(q)\right|\ll_{w,\omega,\delta}
                    N(\log N)^{-\delta}.}                                      \tag{F1}
\]
这里保留了模数系数中的 Möbius 符号。在小模数上使用 Bombieri–Vinogradov，整个证明不依赖 GRH。若使用项目的 GRH 输入，小模数的证明更短。两种证明共用同一个端点估计。本文没有得到 \(N^{3/4}\log^B N\) 或 \(N^{1/2+\epsilon}\)，也没有证明 \(\delta_0\) 最优。

双零点项满足两种不同的界
\[
 \boxed{\sum_{q\le Q}|Z_2(q)|\ll_w N\log(2N),\qquad
       \left|\sum_{q\le Q}Z_2(q)\right|\ll_w N\mathfrak S(N)
                                    \ll_w N\log\log(3N).}                       \tag{F2}
\]
第一式来自全体 Farey 分数上的平方平均。第二式还用了二元素数筛上界和 (F1)。在奇异级数有界的子族上，第二式给出 \(O_w(N)\)。对所有偶数的一致 \(O_w(N)\) 以及单侧正余量仍待证明。更精确地，
\[
 R_w(N)=NI_w\mathfrak S(N)+\sum_{q\le Q}Z_2(q)
                       +O_{w,\omega,\delta}(N/\log^\delta N).                  \tag{F3}
\]
这里的定义和出发恒等式是 [Track E 第 2–4 节](../frontier_attack/THEOREMS.md)。项目总报告列出了两个研究体制。[总报告](../../synthesis/MASTER_SYNTHESIS.md)

## 1. 混合系数及素数侧的精确权

记 \(c=c_Q^*\)，\(e(t)=\exp(2\pi i t)\)。若 \(q\) 非平方自由，\(\tau_q(\bar\chi_0)=\mu(q)=0\)。若 \(q=d\ell\) 平方自由、\(\psi\) 由模 \(d\) 的本原特征 \(\psi^*\) 诱导，则
\[
 \boxed{C_{d\ell}(\chi_0,\psi)=
     \frac{\mu(d)d\,\overline{\psi^*}(N)}{\varphi(d)^2}
     \frac{c_\ell(-N)}{\varphi(\ell)^2}.}                                     \tag{F4}
\]
本原特征在非单位处取零。模 1 特征恒为 1。由 CRT，
\[
 \tau_q(\bar\psi)=\mu(\ell)\overline{\psi^*}(\ell)\tau_d(\overline{\psi^*}),
 \quad
 G_q(\psi;-N)=\psi^*(\ell)\overline{\psi^*}(-N)\tau_d(\psi^*)c_\ell(-N).
\]
再乘上 \(\mu(q)=\mu(d)\mu(\ell)\)，使用
\(\tau_d(\psi^*)\tau_d(\overline{\psi^*})=\psi^*(-1)d\)，得 (F4)。题给候选式多出 \(\mu(\ell)\)。例如 \(N=512,d=1,\ell=3\)，定义给出 \(-1/4\)，候选式给出 \(+1/4\)。这个检验只需要主特征。

定义
\[
 g_x(v)=w(v)\int w(u)h(x,u+v-1)\,du,\qquad g_0(v)=w(v)w(1-v).
\]
此族在 \(v\) 和 \(\log x\) 上的任意固定阶混合导数一致有界，\(g_x=0\) 对 \(x\ge1\) 成立。证明可直接利用核的定义。除去外层 \(w(v)\)，积分等于 \(\sum_{j\ge1}H_v(xj)\)，其中对 \(z>0\)
\[
 H_v(z)=\frac{\omega(z)}{z}\int w
   -\int_{1/2}^1\omega(t)\{w(1-v+zt)+w(1-v-zt)\}\,dt.
\]
对 \(v\in[1/4,3/4]\)，其偶延拓光滑且支集在 \([-1,1]\)，半轴积分为零。Poisson 求和给出主项 \(-H_v(0)/2=w(1-v)\) 及 \(O_A(x^A)\)。对 \(v,x\partial_x\) 微分后同样成立。因此
\[
 K_x(1,\tfrac12+i\eta)=\int g_0(v)v^{-1/2+i\eta}\,dv
                      +O_{A,B}(x^A(1+|\eta|)^{-B}).
\]
最后的高度衰减来自对 \(v\) 分部积分。大模数的 \(x\asymp1\) 区间仍保留实际权 \(g_x\)。

精确投影给出
\[
 [P,D]_q=c\,\frac{\mu(q)}{\varphi(q)}
       \sum_n b_q(n)\Lambda(n)c_q(n-N)g_{q/Q}(n/N),\quad
 [P,P]_q=cN\,\frac{\mu(q)^2c_q(N)}{\varphi(q)^2}\int g_{q/Q}.
\]
这里 \(b_q\) 是 Track E 式 (3) 的局部投影。由 \(Z=P-D-T\)，还要扣去 \([P,T]_q\)。由 Track E 式 (11)，\(|[P,T]_q|\ll_w1\)，因为每个相位和至多为 \(\varphi(q)\)。去掉 \(b_q-1\) 每模损失 \(O_w(\log(2q))\)，因为只有底数整除 \(q\) 的素数幂受影响。将 Ramanujan 和写作 \(\sum_{b\mid(q,n-N)} b\mu(q/b)\)。对每个平方自由 \(q\) 有
\[
 \frac{\mu(q)}{\varphi(q)}
  \sum_{\substack{b\mid q\\(b,N)=1}}\frac{b\mu(q/b)}{\varphi(b)}
  =\frac{\mu(q)^2c_q(N)}{\varphi(q)^2}.
\]
两端在 \(p\mid N\) 的局部因子为 \(1/(p-1)\)，在 \(p\nmid N\) 的局部因子为 \(-1/(p-1)^2\)。令
\[
 E_b(g)=\sum_{n\equiv N\bmod b}\theta(n)g(n/N)
       -\mathbf1_{(b,N)=1}\frac{N}{\varphi(b)}\int g .
\]
于是
\[
 \sum_{q\le Q}Z_1(q)=
 -c\sum_{\ell\le Q}\frac{\mu^2(\ell)}{\varphi(\ell)}
    \sum_{\substack{b\le Q/\ell\\(b,\ell)=1}}
       \mu(b)\frac b{\varphi(b)}\,E_b(g_{b\ell/Q})
       +O_{w,\epsilon}(N^{1/2+\epsilon}).                                     \tag{F5}
\]
这里 \(b\) 是同余条件的模数，不一定是特征的导子。由 \(N-n\asymp N\)，每个 \(n\) 的绝对除数权至多为
\(\sum_{b\mid N-n}(b/\varphi(b))\sum_{\ell\le Q/b}1/\varphi(\ell)\ll_\epsilon N^\epsilon\)。
高次素数幂的总质量为 \(O(\sqrt N\log^2 N)\)。这证明了 (F5) 中用 \(\theta\) 替换 \(\Lambda\) 的误差。若 \((b,N)>1\)，支集内的素数大于 \(b\)，实际素数项也为零。

**单点正交性的代价。** 全特征正交式在 \((nN,d)=1\) 时选出 \(n\equiv N\bmod d\)。只取本原特征时还要在 \(b\mid d\) 上以 \(\mu(d/b)\varphi(b)\) 作反演。在 \(b\asymp Q\) 时，这个剩余类仍有 \(\asymp N/b\) 个候选整数。逐类 GRH 误差 \(O(Q\log^2 N)\) 相加得不到 \(o(N)\)。对固定光滑素数多项式 \(A_\psi=\sum a_n\psi(n)\)，在 \(d\asymp D\) 上把 (F4) 的导子部分直接用 Cauchy 和乘性大筛控制，所得上界是
\[
 \left(\sum_{d\asymp D}\frac{\mu^2(d)d\,\varphi^*(d)}{\varphi(d)^3}\right)^{1/2}
 \left((N+O(D^2))\sum_n|a_n|^2\right)^{1/2}.
\]
\(\varphi^*(d)\) 计本原特征。第一因子为 \(O(1)\)，可用 \((d/\varphi(d))^2\) 的有界平均值。第二因子对素数权在顶块给出 \(O(N\sqrt{\log N})\)。加入 \((d,N\ell)=1\) 时，第一平方和只会减小。尺度 \(d/D\) 上的光滑权可用绝对可和的 Fourier 系数分离。(F1) 所用的额外信息是 (F5) 中可乘的带符号权。

另有一个只需绝对值的检查。以 \(B_0=Q/\log^B N\) 分割 (F5) 的除数 \(b\)。小 \(b\) 的最大误差用下节的短段估计。对于 \(b>B_0\)，Brun–Titchmarsh 给出 \(|E_b(g_x)|\ll_w N/\varphi(b)\)，因为 \(\log(N/b)\ge\tfrac12\log N\)。因此在各个 \(q\) 取绝对值也有
\[
 \sum_{q\le Q}|Z_1(q)|\ll_w N(1+\log(Q/B_0))^2\ll_w N(\log\log N)^2 .
\]
这里 \(\sum_{b\asymp D}b/\varphi(b)^2\ll1\)，而 \(\sum_{\ell\le Q/b}1/\varphi(\ell)\ll1+\log(Q/b)\)。前一估计来自 \((b/\varphi(b))^2\) 在每个倍增区间的有界平均。局部和平凡项的估计本来就可逐模取绝对值。这解释了只用逐类估计在最上面的模数段还能得到多少。

## 2. 临界模数的带符号除数估计

令 \(B_0=Q/(\log N)^B\)。用光滑权把 \(b\le B_0\) 与 \(b\ge2B_0\) 分开。短段由一致有界的 \(g_x\) 总变差和 GRH 得 \(O(QB_0\log^3 N\log\log N)\)。也可以用关于 \(y\le N\) 极大的 Bombieri–Vinogradov 估计，再乘 \(O(\log N\log\log N)\) 来覆盖 \(\ell\) 和 \(b/\varphi(b)\)。给定 \(A\)，取 \(B=B(A)\) 足够大，短段为 \(O_A(N/\log^A N)\)。这里没有将该定理延伸到 \(Q\)。[Bombieri–Vinogradov 定理及其经典范围](https://arxiv.org/pdf/2006.08250)

余下 \(b\) 作光滑倍增分割。块尺度 \(D\) 在 \(B_0/2\) 与 \(2Q\) 之间，\(\ell\ll(\log N)^B\)，总块数 \(O_B(\log\log N)\)。记 \(U=\log N,\ V=\log\log N\)。下面的 \(V^C\) 表示固定次幂，允许其指数逐式增大。本文证明对每个固定的 \(\ell,D\)，
\[
 \left|\sum_{b,k\ge1} f_\ell(b)\,\theta(N-bk)
       W\big(\log(b/D),(N-bk)/N\big)\right|
       \ll N U^{-\delta_0}V^C,\qquad
 f_\ell(b)=\mu(b)\frac b{\varphi(b)}\mathbf1_{(b,\ell)=1}.                     \tag{F6}
\]
这里 \(W\) 的第二变量限于 \([1/4,3/4]\)，第一变量限于固定紧区间，各阶第一变量导数一致有界。(F5) 的权满足条件，因为 \(x=(D\ell/Q)\exp(\log(b/D))\)，且 \(g_x\) 在 \(x=1\) 光滑接零。\(b\asymp D,\ k\asymp N/D\) 均为 \(N^{1/2+o(1)}\)。

### 2.1 小素因子的重新分配

取 \(z=\exp(U/V^2)\)，\(L=\log z\)。分解 \(b=s b_0,\ k=t k_0\)，其中 \(s,t\) 的素因子均至多为 \(z\)，\(b_0,k_0\) 的素因子均大于 \(z\)。令 \(h=st\)。舍去 \(h>N^{1/8}\) 只需 \(O_A(N/U^A)\)。事实上，此时 \(s,t\) 至少一个大于 \(N^{1/16}\)。在任一倍增区间内，此类整数的个数至多为区间尺度乘以
\[
 (N^{1/16})^{-1/\log z}\prod_{p\le z}(1-p^{-1+1/\log z})^{-1}
                  \ll \exp(-V^2/16)\log z .
\]
该乘积界由 Mertens 估计及 \(\sum_{p\le z}(\log p)/p\ll\log z\) 得到。用 \(\theta\le U,\ b/\varphi(b)\ll V\) 即可。

对保留的三元组 \((h,b_0,k_0)\)，素数候选 \(p=N-hb_0k_0\) 固定。所有 \(s\mid h\) 均是小因子在 \(b,k\) 之间的一种分配，\(t=h/s\)。\(f_\ell(b)=f_\ell(b_0)f_\ell(s)\)，即使 \(s\) 与 \(t\) 不互素也成立。令 \(v=\log(D/b_0)\)。需要估计的带符号内和为
\[
      \sum_{s\mid h} f_\ell(s) W(\log s-v,p/N).                                \tag{F7}
\]
在包含支集的固定较大区间上，对第一变量作 Fourier 级数，再乘等于 1 于原支集的光滑紧支函数 \(\kappa\)。区间选成使 \(\kappa\) 的支集与其它周期副本不交。于是 (F7) 的绝对值至多为
\[
 C_J\sum_{j\in\mathbb Z}(1+|j|)^{-J}|F_{h,j}(v)|,\qquad
 F_{h,j}(v)=\sum_{s\mid h} f_\ell(s)\kappa(\log s-v)
                         e^{i\lambda_j(\log s-v)},                              \tag{F8}
\]
其中 \(\lambda_j\) 是 \(j\) 的固定倍数，\(C_J\) 对 \(p/N,D,\ell\) 一致。这一步保留了同一乘积内部的符号。

固定 \(h\)，把 \(v\) 放入整数单位区间 \(I_i=[i,i+1]\)。有贡献的区间共 \(O(1+\log h)\) 个。设该区间对应 \(b_0\asymp B'\)。此时 \(B'\gg D/h\gg N^{1/3}\)，\(K'=N/(hB')\gg N^{1/3}\)。两个区间的上界也都至多为 \(O(N)\)。有 \(O(B'/L)\) 个候选粗数 \(b_0\)。固定其中之一，对 \(k_0\asymp K'\) 筛去小于等于 \(z\) 的素因子，并要求 \(N-hb_0k_0\) 为支集内的素数。后一个数大于 \(z\)。对 \(p'\nmid Nhb_0\) 排除两个模 \(p'\) 的剩余类。对例外素数至少排除一类。若一个线性式恒为 \(0\bmod p'\)，则没有可计的素数。因 \(b_0\) 为粗数，局部例外乘积至多为 \(\prod_{p'\mid Nh}(1+O(1/p'))\ll V^C\)。于是 \(k_0\) 的个数为 \(O(K'V^C/L^2)\)。

这里可以用初等上筛核对一致性。按至多 \(J_0\) 个素因子作偶数阶 Bonferroni 截断，取 \(J_0\) 为略大于 \(100V\) 的偶数。模 \(d\) 的计数误差至多为 \(\nu(d)\le2^{\omega(d)}\)，总误差为 \(O(z^{J_0}(1+\log(z^{J_0})))=N^{o(1)}\)。局部密度乘积的截断尾绝对值至多为 \(\sum_{j>J_0}(2\log\log z+O(1))^j/j!\ll U^{-20}\)。两者均可吸收到上述界中。一维的粗数计数用同一论证，每个素数只排除一类。Mertens 乘积给出 \(L^{-1},L^{-2}\)。对例外素数，分割 \(p'\le\log(Nh)\) 和其余部分即可得 \(V^C\)。

包括素数的 \(\log p\) 和 \(|f_\ell(b_0)|\) 后，每个 \((h,i)\) 的总权至多为 \(NUV^C/(hL^3)\ll NV^C/(hL^2)\)。因此只需估计
\[
    \sum_{\substack{h\le N^{1/8}\\P^+(h)\le z}}\frac1h
                  \sum_i \sup_{v\in I_i}|F_{h,j}(v)|.                          \tag{F9}
\]
对 \(h=1\) 也使用空素因子集的约定。

### 2.2 除数个数和带符号平方平均

写 \(\nu(h)\) 为不同素因子的个数，\(\alpha=1/\log 2\)。分界为 \(\nu(h)=\alpha\log L\)。目标是对 (F9) 得到
\[
              O\big((1+|j|)^C V^C L^{2-\delta_0}\big).                          \tag{F10}
\]

**少素因子。** 因 \(\kappa\) 紧支，每个 \(s\) 只覆盖 \(O(1)\) 个单位区间。因此 \(\sum_i\sup |F_{h,j}|\ll\sum_{s\mid h}|f_\ell(s)|\)。取 \(r=\alpha/2<1\)，用 \(r^{\nu(h)-\alpha\log L}\) 上界稀少素因子的指示函数。对所有 \(z\)-光滑 \(h\) 的 Euler 乘积给出
\[
  r^{-\alpha\log L}\prod_{p\le z}
     \left(1+\frac{r(1+|f_\ell(p)|)}{p-1}\right)
          \ll L^{2r-\alpha\log r}=L^{2-\delta_0}.                              \tag{F11}
\]
这里 \(|f_\ell(p)|\le1+O(1/p)\)。

**多素因子。** 令 \(u=\alpha,\ v_2=\alpha/2\)，则 \(uv_2=\alpha^2/2>1\)。对每个单位区间用一维 Sobolev 不等式，
\(\sum_i\sup_{I_i}|F_{h,j}|^2\ll\|F_{h,j}\|_2^2+\|F'_{h,j}\|_2^2\)。
在 \((h,i)\) 上用 Cauchy，把 \(u^{\nu(h)}\) 放在第一平方和，把 \(v_2^{\nu(h)}\) 放在第二平方和。代价是因子
\((uv_2)^{-\alpha\log L/2}\)。第一平方和至多为
\[
 C\,U\sum_{P^+(h)\le z}\frac{u^{\nu(h)}}h\ll U L^u .
\]
第二平方和用 Plancherel。其除数部分在频率 \(\tau\) 处的乘积恰为
\[
 \sum_{P^+(h)\le z}\frac{v_2^{\nu(h)}}h
       \left|\sum_{s\mid h}f_\ell(s)s^{i\tau}\right|^2
     =\prod_{p\le z}\left(1+\frac{v_2|1+f_\ell(p)p^{i\tau}|^2}{p-1}\right)
     \ll L^{2v_2}(2+|\tau|)^C V^C.                                             \tag{F12}
\]
证明末界时，\(p\nmid\ell\) 的局部对数至多为 \(v_2(2-2\cos(\tau\log p))/p+O(p^{-2})\)。\(p\mid\ell\) 的例外损失至多为 \(\prod_{p\mid\ell}(1+O(1/p))\ll V^C\)。一致下界
\(\sum_{p\le z}\cos(\tau\log p)/p\ge-C\log(2+|\tau|)\)
可直接由素数定理得到。到 \(y=\exp((2+|\tau|)^2)\) 用 Mertens 估计。在 \(y<p\le z\) 用 \(\pi(t)=\mathrm{Li}(t)+O(t/\log^2t)\) 分部积分，误差 \(O((1+|\tau|)/\log y)\)。连续余项是 \(\int_{\log y}^{\log z}\cos(\tau a)\,da/a\)，它有一致的常数下界。在 \(|\tau|a\le1\) 被积函数非负，其余区间用 Dirichlet 检验。若 \(y\ge z\)，只需第一段。

对 (F12) 乘上 \((1+\tau^2)|\widehat{\kappa}(\pm\tau-\lambda_j)|^2\) 并积分。因 \(\kappa\) 光滑紧支，第二平方和至多为 \(L^{2v_2}V^C(1+|j|)^C\)。用 \(U=LV^2\)，两平方和开方后的 \(L\) 指数为
\[
 \tfrac12+\tfrac u2+v_2-\tfrac{\alpha}{2}\log(uv_2)
       =1+\alpha-\alpha\log\alpha=2-\delta_0 .
\]
这证明 (F10)。在 (F8) 取 \(J>C+2\)，用 (F9) 前的 \(NV^C/L^2\) 即得 (F6)。这个论证只对具有光滑除数权的**带符号和**使用 Fourier 平方平均。逐模取绝对值会丢掉 (F7)。

### 2.3 减去同余主项

剩下的同余主项在一个光滑块上形如
\[
 N\sum_b \frac1b\mu(b)(b/\varphi(b))^2\mathbf1_{(b,H)=1}\,W_0(b/D),
       \qquad H=N\ell,
\]
其中 \(W_0\) 有一致有界的固定阶导数。它为 \(O_A(N/U^A)\)。细节如下。把去掉 \(1/b\) 的系数写作 \(\mu*g_H\)。对于 \(j\ge1\)，当 \(p\nmid H\) 时 \(g_H(p^j)=1-(p/(p-1))^2=O(1/p)\)，当 \(p\mid H\) 时 \(g_H(p^j)=1\)。因此
\[
 \sum_k |g_H(k)|/k\ll V^C,\qquad
 \sum_k |g_H(k)|/k^{3/4}\ll_\epsilon H^\epsilon .
\]
在卷积中，对 \(k\le\sqrt D\)，用经典 Möbius 素数定理
\(\sum_{m\le x}\mu(m)\ll_A x/\log^A(2x)\) 和分部积分。对 \(k>\sqrt D\)，绝对尾至多为 \(O_\epsilon(D^{-1/8}H^\epsilon)\)。因 \(D=N^{1/2+o(1)}\) 可选固定的小 \(\epsilon\)。这也解释了为何 \(N\) 含许多小素因子时仍有一致性。

最后 \(\sum_{\ell\ll U^B}\mu^2(\ell)/\varphi(\ell)\ll_B V\)。合并所用 \(O_B(V)\) 个光滑块，得到
\(\sum Z_1\ll NU^{-\delta_0}V^C\)，从而得到 (F1)。在 GRH 下，单独把原来的 \(q\le Q/\log^B N\) 切去也不影响这个结论，因为 Track E 式 (10) 给它 \(O(N\log^{1-B}N)\)。中间区间的节省来自重新分配小素因子。两端每一类约有 \(N/b\) 个候选数的事实在整个计算中都保留了。

## 3. 双零点系数的本原导子分解

给定一对本原特征 \(\chi_i^*\bmod d_i\)，令 \(L_0=[d_1,d_2]\)，\(q=L_0\ell\)，\(r_i=L_0/d_i\)。用 \(\chi_{i,m}\) 表示诱导到模 \(m\) 的特征。若 \(\ell\) 含平方因子或 \((L_0,\ell)>1\)，至少一个端点的 Gauss 和为零。当 \(\ell\) 平方自由且与 \(L_0\) 互素时，有精确公式
\[
 C_q(\chi_{1,q},\chi_{2,q})
    =\frac{c_\ell(-N)}{\varphi(\ell)^2}
      \frac{B_1B_2}{\varphi(L_0)^2}\,G_{L_0}(\xi;-N),\quad
 B_i=\mu(r_i)\overline{\chi_i^*}(r_i)\tau_{d_i}(\overline{\chi_i^*}),\quad
 \xi=\chi_{1,L_0}\chi_{2,L_0}.                                                  \tag{F13}
\]
证明使用
\(\tau_q(\bar\chi_{i,q})=\mu(q/d_i)\overline{\chi_i^*}(q/d_i)\tau_{d_i}(\overline{\chi_i^*})\)。
若 \(p^\alpha\Vert q,\ \alpha\ge2\)，非零系数要求两个导子在 \(p\) 处的指数都为 \(\alpha\)。当 \((L_0,\ell)=1\) 且 \(\ell\) 平方自由时，两个端点各贡献 \(\mu(\ell)\overline{\chi_i^*}(\ell)B_i\)。CRT 在中间和中给出 \(\xi(\ell)c_\ell(-N)G_{L_0}(\xi;-N)\)。相位相消。这个证明包括 \(q=1\)、两导子不互素、\(N\) 与 \(q\) 不互素及 \(B_i=0\) 的情形。

设乘积特征 \(\xi\) 的本原诱导特征为 \(\xi^*\bmod f\)，令 \(t=L_0/f\)。即使两个端点均为本原，\(f\) 也可以为 1。对任意整数 \(k\) 有
\[
 G_{L_0}(\xi;k)=\tau_f(\xi^*)
     \sum_{h\mid(t,k)} h\,\mu(t/h)\xi^*(t/h)\overline{\xi^*}(k/h).             \tag{F14}
\]
证明是对额外的互素条件作 Möbius 反演。写出其除数 \(j\mid t\)，在模 \(fh\) 上提升本原和，\(h=t/j\)。只有 \(h\mid k\) 的提升存留，大小因子是 \(h\)。这也说明为何把所有 \(G\) 都替换为同一平方根大小会错。

因此完整导子求和是
\[
 \frac{c}{N}\sum_{[d_1,d_2]=L_0\le Q}
 \sum_{\chi_1^*\bmod d_1,\ \chi_2^*\bmod d_2}^{\rm prim}
 \frac{B_1B_2G_{L_0}(\xi;-N)}{\varphi(L_0)^2}
 \sum_{\substack{\ell\le Q/L_0\\(\ell,L_0)=1}}
  \frac{\mu^2(\ell)c_\ell(-N)}{\varphi(\ell)^2}
 \sum_{\rho_1,\rho_2}N^{\rho_1+\rho_2}K_{L_0\ell/Q}(\rho_1,\rho_2).             \tag{F15}
\]
第一求和遍历所有满足最小公倍数约束的正整数对。零点属于对应的本原 \(L\) 函数，按重数计。算术系数的 \(\ell\) 部分独立，但核仍依赖 \(\ell\)。

## 4. 两次大筛比较与带符号的总界

取固定光滑紧支函数乘 \(h(x,y)\)，使它在 \(|y|\le1/2\) 上保持原值。记所得函数的 Fourier 变换为 \(H_x(\beta)\)，约定变换指数为 \(-2\pi i\beta y\)。由 Track E 式 (2)，
\[
 |H_x(\beta)|\ll_j(1+x|\beta|)^{-j}.
\]
对端点测度 \(A_a\) 记 \(\mathcal F A_a(\beta)=\int w(u)e(\beta u)\,dA_a(u)\)。特别地，
\[
 \mathcal F D_a(\beta)=\sum_m b_q(m)\Lambda(m)w(m/N)e_q(am)e(\beta m/N).
\]
Fourier 反演给出
\[
 Z_2(q)=\frac cN\int H_x(\beta)e(-\beta)
          \sum_{a(q)}^*e_q(-Na)\big(\mathcal F Z_a(\beta)\big)^2\,d\beta,
 \qquad \mathcal F Z_a=\mathcal F P_a-\mathcal F T_a-\mathcal F D_a .          \tag{F16}
\]
这是全谱配对的单一实积分。原来两个 Mellin 高度均包含在其中。对单个特征，这个操作将零点侧的权写作 \(N^\rho\int w(u)u^{\rho-1}e(\beta u)\,du\)。

**直接应用乘性大筛。** 令 \(q\in(D,2D]\)，\(a_m=\Lambda(m)w(m/N)e(\beta m/N)\)，\(A_\chi=\sum a_m\chi(m)\)。对单位 \(a\) 的正交性和提升 Gauss 和给出精确的能量
\[
 \sum_{D<q\le2D}\sum_{a(q)}^*|\mathcal F D_a(\beta)|^2
 =\sum_{\ell\le2D}\frac{\mu^2(\ell)}{\varphi(\ell)}
   \sum_{\substack{D/\ell<d\le2D/\ell\\(d,\ell)=1}}
         \frac d{\varphi(d)}\sum_{\chi^*\bmod d}^{\rm prim}|A_{\chi^*}|^2 .
\]
如果 \(2D>Q\)，可在两侧加上原来的上截断。对每个 \(\ell\) 用乘性大筛，上界为
\[
 \ll (N\log(2D)+D^2)\sum_m|a_m|^2.
\]
对于 \(\ell=1,D\asymp Q\)，除以 \(N\) 后，大筛给出的尺度为 \(O(N\log N)\)。对所有提升先取正能量再积分，整个块的这个直接上界为
\(O((Q/D)(N\log(2D)+D^2)\log N)\)。在 Mellin 多项式
\(\sum a_m\chi^*(m)m^{it}\) 上，混合大筛把单段平均改成
\(\ll((D/\ell)^2 T+N)\sum|a_m|^2\)，\(T\ge1\)。在顶块 \(T\asymp1\) 时尺度相同。这是对真正的 Dirichlet 多项式的估计。离散零点可有重数，不能把每个零点直接当作间隔至少 1 的独立抽样点。且 \(G_{L_0}(\chi_1\chi_2;-N)\) 与 \(K_x(\rho_1,\rho_2)\) 同时耦合两个端点。固定 \(q\) 时 \(G_q(\chi\psi;-N)/\varphi(q)\) 酉。跨 \(q\) 作两次 Cauchy 只留下正能量。[Montgomery–Vaughan 大筛](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED) · [Gallagher 混合大筛的形式](https://aimath.org/~kaur/publications/u14.pdf)

**一次覆盖所有模数。** 在 (F16) 以 \(|\mathcal F Z_a|^2\) 为上界。极点 Fourier 变换为 \(N\mu(q)\widehat w(-\beta)/\varphi(q)\)，它的总能量为 \(O(N\sum_{q\le Q}\mu^2(q)/\varphi(q))=O(N\log N)\)。平凡零点密度是三个一致光滑端点密度的线性组合，贡献 \(O(1)\)。离散端去掉 \(b_q-1\) 后是
\[
 S(a/q+\beta/N),\qquad S(\alpha)=\sum_m\Lambda(m)w(m/N)e(m\alpha).
\]
差的绝对值为 \(O_w(\log(2q))\)。这个差的平方对所有模数的积分贡献至多为
\(\ll N^{-1}\sum_{q\le Q}\varphi(q)(Q/q)\log^2(2q)\ll\log^2(2N)\)。

令 \(\alpha=a/q+\beta/N\) 并折回单位圆。对于 \(M\ge1\)，满足 \(|\alpha-a/q|\le M/(qQ)\) 的既约分数（包括整数平移）共 \(O(1+M^2)\) 个。分母至多 \(Q/(4M)\) 者至多一个，由分数间距至少 \(1/(qq')\) 可见。其余均在半径 \(4M^2/Q^2\) 的区间内，间距至少 \(1/Q^2\)。在 \(M\) 上按倍增加和，取 \(j>2\)，得
\[
 \frac1N\sum_{q\le Q}\sum_{a(q)}^*\int
       (1+q|\beta|/Q)^{-j}|S(a/q+\beta/N)|^2\,d\beta
       \ll \int_0^1|S(\alpha)|^2\,d\alpha
       =\sum_m\Lambda(m)^2 w(m/N)^2\ll_w N\log N .                            \tag{F17}
\]
这证明 (F2) 的绝对模数和，比 Track E 的 \(O(N\log^2 N)\) 少一个对数。对这一个**正的主控积分**，尺度也有下界。Dirichlet 逼近保证每个 \(\alpha\) 都有 \(q\le Q\) 满足 \(|q\alpha-a|\le 1/\lfloor Q\rfloor\)，约分只会改善不等式。故折回后的主控权一致 \(\gg_j1\)。素数定理给出 \(\int|S|^2\sim N\log N\int w^2\)。这个下界适用于 (F17) 中取绝对值后的正积分。

**带符号和。** 由 Track E 式 (12) 和 (F1) 得 (F3)。支集内两端若皆为素数，可用有序 Goldbach 表示数的筛上界，再乘两次 \(\log N\) 及 \(\|w\|_\infty^2\)。有高次幂的一端只贡献 \(O_w(\sqrt N\log^2 N)\)。\(N\) 为偶数时 \(\mathfrak S(N)\) 一致有正下界，且 \(\mathfrak S(N)\ll\log\log(3N)\)。于是 \(R_w(N)\ll_w N\mathfrak S(N)\)，结合 (F3) 得到 (F2) 的带符号界。奇异级数沿 \(N=\prod_{p\le y}p\) 无界，因此这个估计没有给出一致常数乘 \(N\)。由 (F3)，得到全体偶数的 \(\sum Z_2=o(N)\) 等价于把光滑 Goldbach 的绝对误差控制为 \(o(N)\)。单侧界可以比这个等价目标弱。[Lichtman，Goldbach 上筛的定理 1.2](https://arxiv.org/pdf/2309.08522)

## 5. 展开加性相位后实际出现的和

在系数定义中的三个 Gauss 和里，将前两个单位变量写作 \(au,av\)，直接得到
\[
 C_q(\chi,\psi)=\frac1{\varphi(q)^2}
     \sum_{u,v(q)}^*\bar\chi(u)\bar\psi(v)c_q(u+v-N).
\]
再反演端点时，在单位上得到 \(c_q(m+n-N)\)。其除数条件为
\(m+n\equiv N\bmod b,\ b\mid q\)。原始相位只有 \(a(m+n-N)/q\)。在此处直接套用经典双相位 Kloosterman 和的 Weil 界或 Linnik 型模数抵消，没有对应的逆元变量。

下面给出一个确实产生逆元的变换，并写明所需估计。对每个倍增块 \(J\)，定义明确居中的量
\[
 \mathcal B_J=\frac cN\sum_{q\in J}\int H_{q/Q}(\beta)e(-\beta)
 \left\{\sum_{a(q)}^*e_q(-Na)S(a/q+\beta/N)^2
   -c_q(-N)\left(\frac{N\mu(q)}{\varphi(q)}\widehat w(-\beta)\right)^2\right\}d\beta . \tag{F18}
\]
它是原始素数配对减极点配对。对全部块有
\(\sum_J\mathcal B_J=R_w(N)-NI_w\mathfrak S(N)+O_{w,\epsilon}(N^{1/2+\epsilon})\)。
这里原始素数配对包括局部素数幂。对所有块，若有一致估计
\[
        |\mathcal B_J|\ll Q\sqrt{\#J}\log^C(2N),                                \tag{F19}
\]
则由 \(\sum_J\sqrt{\#J}\ll\sqrt Q\)，Goldbach 的误差为 \(O(N^{3/4}\log^C(2N))\)（增大 \(C\) 即可）。相应的 \(\sum Z_2=o(N)\) 由 (F1) 得到。若在 (F19) 中直接使用 (F16) 的零点配对，则所得 \(N^{3/4}\log^C N\) 界直接适用于 \(\sum Z_2\)。全块一致的 \(o(Q\#J)\) 在大块上也足够，较小的 \(q\le Q/\log^4(2N)\) 可沿用 Track E 的逐模界。

在 (F18) 第一项的一端使用 \(\Lambda(m)=\sum_{uv=m}\mu(u)\log v\)。固定 \(\beta,u\)，令
\(F_u(v)=\log(v)\,w(uv/N)e(\beta uv/N)\)，在非正半轴延拓为零。第二端整数记为 \(n\)，仍带有 \(\Lambda(n)w(n/N)e(\beta n/N)\)。若 \((u,q)=1\)，在 \(v\) 上 Poisson 求和给出精确的式子
\[
 \sum_{a(q)}^* e_q(a(n-N))\sum_v F_u(v)e_q(auv)
       =\sum_{\substack{h\in\mathbb Z\\(h,q)=1}}
                    \widehat F_u(h/q)e_q(h(N-n)\bar u).
\]
将 \(u\) 依剩余类作有限 Fourier 反演后，其乘以 \(\mu(u)\) 并求和的结果等于
\[
 \frac1q\sum_{\substack{h\in\mathbb Z\\(h,q)=1}}\sum_{s(q)}
       A_{q,h,\beta}(s)\,S_{\rm Kl}(s,h(N-n);q),\quad
 A_{q,h,\beta}(s)=\sum_{\substack{u\le3N/4\\(u,q)=1}}
         \mu(u)\widehat F_u(h/q)e_q(-su),
\]
\[
 S_{\rm Kl}(s,t;q)=\sum_{r(q)}^*e_q(sr+t\bar r).
\]
若 \(g=(u,q)>1\)，则以 \(q'=q/g,\ u'=u/g\) 作相同的 Poisson 求和。保留 \((h,q')=1\)，对应的相位和为
\[
 \sum_{\substack{a(q)^*\\a\equiv-h\overline{u'}\ (q')}}e_q(a(n-N))
   =\frac1{q'}\sum_{s(q')} e_{q'}(s h\overline{u'})\,c_q(n-N+g s).
\]
模 1 约束为空。因而 (F18)–(F19) 规定了具体的加权模数和、归一化和所需的节省。谱方法必须连同 \(A_{q,h,\beta}(s)\)、素数侧的 \(n\) 和、退化频率、非单位项及减去的极点一起估计。无权的 \(\sum_{q\sim D}S_{\rm Kl}(s,t;q)/q\) 即使发生抵消，也不自动给出 (F19)。光滑模数权的 Titchmarsh 型色散定理有额外的权与同余假设。[Assing–Blomer–Li，定理 2.1、2.3](https://arxiv.org/pdf/2005.13915)

## 6. 37 个偶数的有限谱实验

数值权沿用 Track E 的定义。\(\beta(t)=\exp(1-1/(1-t^2))\) 于 \(|t|<1\)，在其余位置取零。\(w(u)=\beta(4(u-1/2))\)，\(\omega(t)\) 为 \(\beta(4(t-3/4))\) 除以其积分。预定样本为 \(N_j=2\lfloor 256\,2^{j/6}+1/2\rfloor,\ 0\le j\le36\)。样本包括 512 和 32768，共 2826 个 \((N,q)\) 行。最大整数模数为 181。256 和 510 只用于外部基准复核，不参加拟合。

**算法。** 在 \(s=u-1/2\) 上用周期 2 表示连续端。四个密度基底为 \(w(u)\) 乘 \(1,1/u,1/[2(u-1/N)],1/[2(u+1/N)]\)，相应的算术相位标签为 \(0,0,1,-1\)。在 \(|y|\le1/2\) 上，核恰等于常数
\(\sum_{q\mid r,\ r\le Q}\omega(r/Q)Q/r\) 减去有限个偶函数 \(\omega(|y|Q/r)Q/r\)。在周期 2 上延拓这些偶函数，仍与支集上的原核相等。预计算其 Fourier 系数并与光滑端相乘，得到连续配对和离散节点处的连续积分。两档计算同时提高两种分辨率。正频率截止取 512、1024。最窄缩放长度内的最少采样数取 768、1536。离散端保留所有素数幂。用零填充的线性 FFT 卷积，另加每个整除 \(q\) 的底数所产生的稀疏修正。

记 \(C=P-T\)。程序使用 \(Z_1=[P,C]-[P,D]\)，\(Z_2=[C,C]-2[C,D]+[D,D]\)，另存平凡零点修正 \(-2[D,T]-[T,T]\) 和局部素数幂修正。逐模配对的定义是精确的。连续积分和文件中的数是浮点近似。没有截断 Dirichlet 零点，也没有用独立的零点表来估算无限尾项。

| \(N\) | \(\sum Z_1\) | \(\sum\lvert Z_1\rvert\) | \(\sum Z_2\) | \(\sum\lvert Z_2\rvert\) | 顶块个数 | 顶块抵消比 |
|---:|---:|---:|---:|---:|---:|---:|
|512|−11.073|39.417|34.134|103.774|11|0.1923|
|1024|18.977|62.429|39.415|196.866|16|0.5101|
|2048|−21.081|96.919|−53.355|433.590|23|0.3441|
|4096|53.147|194.498|−86.989|724.568|32|0.2388|
|8192|81.483|491.959|139.329|1371.587|45|0.0805|
|16384|−148.548|886.957|293.417|2627.181|64|0.0317|
|32768|−330.928|1775.682|507.539|4736.109|91|0.2222|

在自然对数坐标做等权最小二乘。下面的上半范围是 \(4096\le N\le32768\) 的 19 个目标，不是独立验证集。

| 因变量 | 自变量 | 全样本斜率 | \(R^2\) | 上半范围斜率 |
|---|---|---:|---:|---:|
| \(\Bigl\lvert\sum Z_1\Bigr\rvert\) | \(N\) | 0.7942 | 0.6193 | 0.8546 |
| \(\sum\lvert Z_1\rvert\) | \(N\) | 0.9756 | 0.9776 | 0.9929 |
| \(\Bigl\lvert\sum Z_2\Bigr\rvert\) | \(N\) | 0.6331 | 0.3891 | 0.6591 |
| \(\sum\lvert Z_2\rvert\) | \(N\) | 0.9595 | 0.9866 | 0.9164 |
| 顶块抵消比 \(\rho_J\) | \(\#J\) | −0.4279 | 0.0758 | +0.4281 |

在 \(J=(\sqrt N/2,\sqrt N]\) 内，\(\rho_J=|\sum_J Z_2|/\sum_J|Z_2|\)。\(\#J\) 计入所有整数模数，平方端点即使核为零也计入。所有样本的 \(\rho_J\) 从 0.00766（\(N=1824\)）到 0.82844（\(N=724\)）。\(\rho_J\sqrt{\#J}\) 从 0.0351 到 4.3272。全样本的斜率接近 \(-1/2\)，但拟合只解释了 7.6% 的对数方差，上半范围的斜率甚至改号。这些数据不能判定渐近平方根律。

**验证。** 程序对全部整数 \(\lvert k\rvert\le N/2\) 核对平滑 \(\delta\) 恒等式，并逐模核对五项重建。以下数字为实测绝对差，不是严格积分误差证书。

| 检查 | 覆盖 | 最大绝对差 |
|---|---|---:|
| 平滑 \(\delta\) 核与 Kronecker \(\delta\) | 37 个 \(N\)，全支集 | \(4.45\,10^{-16}\) 以下 |
| 逐模五项之和与原始配对 | 2826 行 | \(9.10\,10^{-13}\) 以下 |
| 切换分辨率后的 \(Z_1,Z_2\) | 2826 行 | \(6.22\,10^{-9},\,1.25\,10^{-8}\) 以下 |
| 依 \(b\mid q\) 的同余投影与 \([P,D]\) | 2826 行 | \(1.91\,10^{-11}\) 以下 |
| 全部谱项与独立的有序单和 \(R_w\) | 37 个 \(N\) | \(6.19\,10^{-11}\) 以下 |
| 连续端的独立实空间 Gauss 求积 | \((512,1),(512,6),(4096,31),(32768,91),(32768,121),(32768,162)\) | \(1.10\,10^{-12}\) 以下 |
| 模 1 至 36 及 40、45、60、72 的系数分解 | 72524 个特征对与目标的组合 | (F4) \(1.90\,10^{-13}\)，(F13) \(6.38\,10^{-13}\) 以下 |
| Poisson 频率按模数分组后的 Kloosterman 完成与非单位提升 | 7 个模数，3 个移位，含零移位 | \(5.21\,10^{-14}\) 以下 |
| (F7) 的除数重新分配及 (F12) 的有限除数因子 | 三个不同的 \((N,D,\ell)\) | \(5.00\,10^{-15}\) 以下 |

另以完整离散 FFT 核对每个目标的选定稀疏修正。Wave 1 两例的五个总分量均吻合其报告的六位小数。以本目录为工作目录运行以下两条命令。第二条命令在新进程中从头计算，并将序列化结果与文件逐字节比较。

~~~sh
python3 -B spectral_sieve_lab.py
python3 -B spectral_sieve_lab.py --verify
~~~

在 Python 3.14.10、NumPy 2.5.5、单线程 BLAS 上，在两个不同哈希种子的进程中逐字节一致。文件为 932907 字节，SHA-256 为
\(\mathtt{ad8cb87dd3dfa7dea942c28091c5e6597c6151fcdb4013faf9ceb832f23375e7}\)。最后几位的跨平台一致性没有验证。全部行、各倍增块、拟合系数与复核残差均在 [results.json](results.json) 中。[实验程序](spectral_sieve_lab.py)
