# 奇偶障碍、陈氏换筛与二次幂补项

设 $N\ge4$ 为偶数，$\mathbb P$ 为素数集，$X=N-1$。对正整数 $m$，$\Omega(m)$ 按重数计素因子，$\Omega(1)=0$。下文用 $\mathcal P_j=\{m:\Omega(m)=j\}$ 表示恰有 $j$ 个素因子的整数。文献中陈氏定理的 $P_2$ 允许一个或两个素因子，本文写作 $\mathcal P_1\cup\mathcal P_2$。所有对数均为自然对数，$\log_2$ 除外。

**结论。** 广义黎曼猜想（GRH）给出 Liouville 函数在单个算术级数上的平方根加任意小幂的误差。用一个显式乘法因子校正 $1+\lambda$ 后，可以同时匹配哥德巴赫筛的总质量、整除密度和一切固定水平 $1-\delta$ 的整除余项界，而在素数上的质量仍为零。这个反例限定了经典一维筛的输入。陈氏换筛利用了三素因子乘积的双线性分布，给出 $\mathcal P_1\cup\mathcal P_2$ 的正下界。二次幂补项的作用则可以用表示函数的二阶矩量化。

体制 I 把 RH 与所有狄利克雷 $L$ 函数的 GRH 列为解析输入。体制 II 的证明不调用这两个假设。本文的证明是数学推导，本地实验只用整数筛验证有限范围。项目所述形式化的来源见 [Lean 社区代码库](https://github.com/leanprover-community/riemann-hypothesis)。

## 定理 B1　整除公理的奇偶障碍

记 $\lambda(m)=(-1)^{\Omega(m)}$，$w(m)=1+\lambda(m)$。整数的唯一分解给出 $\lambda(uv)=\lambda(u)\lambda(v)$。于是 $w(1)=2$，$w=2$ 于 $\mathcal P_2,\mathcal P_4,\ldots$，$w=0$ 于 $\mathcal P_1,\mathcal P_3,\ldots$。两个区间端点很重要。对 $1\le m<N$ 筛去所有素因子 $q\le\sqrt N$，留下 $1$ 和大于 $\sqrt N$ 的素数，因为每个合数有一个不超过自身平方根的素因子。此时 $w$ 的素数质量为零，总剩余质量为 $2$。把支撑限制为 $2\le m<N$ 后，总剩余质量也为零。经典反例及打破它所用的额外双线性公理见 [Friedlander–Iwaniec，§1](https://arxiv.org/pdf/math/9811186)。

### B1.1　从欧拉乘积到单个剩余类

**命题（体制 I）。** 对每个 $\varepsilon>0$，均匀于 $x\ge2$、正整数 $q$ 和 $a\bmod q$，
$$
 \sum_{\substack{n\le x\\n\equiv a\pmod q}} w(n)
       =\frac{x}{q}+O_\varepsilon(x^{1/2+\varepsilon}).
 \tag{1}
$$
这里的主项是全体整数在该剩余类中的期望。特别地，在互素类上也可以用总互素质量除以 $\varphi(q)$ 作中心，把各互素类的 (1) 取平均即可。

**证明。** 对模 $q$ 的任意特征 $\chi$，在 $\Re s>1$ 绝对收敛，且
$$
 F_\chi(s)=\sum_{n\ge1}\frac{\chi(n)\lambda(n)}{n^s}
 =\prod_p(1+\chi(p)p^{-s})^{-1}
 =\frac{L(2s,\chi^2)}{L(s,\chi)} .
 \tag{2}
$$
在 $\Re s>1/2$，分子的欧拉乘积绝对收敛。GRH 和 $L(1,\chi)\ne0$ 对非主特征的定理排除了分母的零点。主特征在 $s=1$ 的极点给倒数一个零点。非本原特征缺失的欧拉因子只会在 $\Re s=0$ 产生零点。因此 (2) 在指定半平面给出全纯延拓。

移线还需要增长界。固定 $0<\eta<1/4$、$\xi>0$，写 $Q=q(3+|t|)$。对 $\sigma\ge1/2+\eta$ 有
$$
 |L(\sigma+it,\chi)^{-1}|\ll_{\eta,\xi}Q^\xi .
 \tag{3}
$$
给出证明以明确模数的一致性。对于非主特征，$\left|\sum_{n\le u}\chi(n)\right|\le q$。分部求和给出 $\Re s>0$ 时 $|L(s,\chi)|\le q|s|/\Re s$。在圆心 $2+it$、半径 $R=3/2-\eta/4$ 的圆盘内，由无零性选取 $\log L$ 的解析分支，其中心值由绝对收敛的欧拉乘积固定。实部至多为 $O_\eta(\log(2Q))$。Borel–Carathéodory 定理给出半径 $R'=3/2-\eta/2$ 上的模长界 $O_\eta(\log(2Q))$。在半径 $1/2$ 上，绝对收敛给出 $O(1)$。对 $\log L$ 应用 Hadamard 三圆定理，半径 $r=3/2-\eta$ 上得
$$
 |\log L|\ll_\eta (\log(2Q))^{b},\qquad
 b=\frac{\log(2r)}{\log(2R')}<1.
$$
这覆盖了 $1/2+\eta\le\sigma\le2$，再向右使用欧拉乘积即得 (3)。对 $\zeta$ 且 $|t|\ge3$，同样的圆盘避开极点。由对 $\lfloor u\rfloor=u+O(1)$ 的分部求和得所需多项式增长界。在有界高度，$1/\zeta$ 在相应紧集上有界。主特征的附加倒因子至多为 $\prod_{p\mid q}(1-p^{-1/2-\eta})^{-1}\ll_{\eta,\xi}q^\xi$，因为充分大的 $p$ 的因子至多为 $p^\xi$。对 $\xi$ 作任意缩小即得全式。从而 (2) 的模长至多为 $\zeta(1+2\eta)O_{\eta,\xi}(Q^\xi)$。

令 $y=\lfloor x\rfloor+1/2$，$c=1+1/\log y$，$T=y^2$。截断 Perron 公式在 $\Re s=c$ 表示 $\sum_{n\le x}\chi(n)\lambda(n)$，误差为 $O(y\log(2y)/T)$。事实上 $y/2<n<2y$ 上的误差以 $(y/T)\sum_{n}1/|n-y|$ 为界，其余用绝对收敛。半整数端点避开跳跃。将积分线左移至 $1/2+\eta$ 无留数。两条水平边和新竖边分别为
$$
 \ll_{\eta,\xi}\frac{y^c(q(T+3))^\xi}{T},
 \qquad
 \ll_{\eta,\xi} y^{1/2+\eta}(q(T+3))^\xi\log(2T).
$$
这一步说明仅有全纯性不足以得出平方根界。任取小参数并吸收对数，得到对 $u\ge1$ 一致的
$$
 \left|\sum_{n\le u}\chi(n)\lambda(n)\right|
       \ll_\varepsilon (2u)^{1/2}(2qu)^\varepsilon .
 \tag{4}
$$
对 $(a,q)=1$ 用特征正交性。$\varphi(q)$ 个特征的和带有 $1/\varphi(q)$ 因子，所得界仍为 (4)。对一般剩余类，置 $g=(a,q)$，写 $n=gm$。此时 $(a/g,q/g)=1$，并可提出 $\lambda(g)$。当 $q\le x$ 时，(4) 取 $u=x/g$，缩小其中的 $\varepsilon$ 即得 $\lambda$ 部分为 $O_\varepsilon(x^{1/2+\varepsilon})$。当 $q>x$ 时每类至多一项。常数序列的类和为 $x/q+O(1)$，故 (1) 成立。$\square$

### B1.2　整除余项与 EH 的量词

记 $L_\lambda(u)=\sum_{n\le u}\lambda(n)$。由完全乘法性有精确公式
$$
 \sum_{\substack{n\le X\\d\mid n}} w(n)
 =\lfloor X/d\rfloor+\lambda(d)L_\lambda(X/d).
 \tag{5}
$$
在 RH 下，(4) 的 $q=1$ 情形给出对 $1\le D\le X$ 的整除余项总界
$$
 \sum_{d\le D}\left|\sum_{d\mid n,\,n\le X}w(n)-X/d\right|
 \ll_\varepsilon D+X^\varepsilon\sqrt{XD}.
 \tag{6}
$$
这说明为何 $D=X^{1-\delta}$ 时仍有幂次节省。这里利用了零剩余类特有的变量替换 $n=dm$。对任意剩余类直接求和，(1) 只给出 $O_\varepsilon(DX^{1/2+\varepsilon})$。它推不出对所有模数逐一取最大剩余类的 Elliott–Halberstam 型平均界。

体制 II 也可在 (5) 中取得任意固定对数幂的节省。经典无零区给出的 Möbius 和估计为 $\sum_{n\le u}\mu(n)\ll_B u/\log^B(2u)$，任意固定 $B>0$。恒等式 $\lambda(n)=\sum_{k^2\mid n}\mu(n/k^2)$ 随欧拉因子成立。对 $k\le u^{1/4}$ 用前述估计，对 $k>u^{1/4}$ 用 $O(u\sum k^{-2})=O(u^{3/4})$，得 $L_\lambda(u)\ll_B u/\log^B(2u)$。若 $D\le X^{1-\delta}$，则 $\log(2X/d)\gg_\delta\log(2X)$。把 (5) 求和即得任意 $A>0$ 的 $O_{A,\delta}(X/\log^A X)$ 整除余项界。

### B1.3　与哥德巴赫筛具有相同整除密度的反例

令
$$
 \mathcal A_N=\{N-p:p\in\mathbb P,\ p<N,\ p\nmid N\},\qquad
 M_N=|\mathcal A_N|=\pi(X)-\omega(N),
 \qquad
 g_N(d)=\frac{\mathbf1_{(d,N)=1}}{\varphi(d)}.
 \tag{7}
$$
$\omega$ 只计不同素因子。$(d,N)>1$ 时 $\mathcal A_N$ 中没有 $d$ 的倍数。$(d,N)=1$ 时，整除和恰为 $\pi(X;d,N)-\#\{\ell\mid N:\ell\in\mathbb P,\ \ell\equiv N\bmod d\}$。故主项为 $M_Ng_N(d)$。举例，$3\nmid N$ 时整除 $3$ 的密度为 $1/2$，(5) 的密度却为 $1/3$。原始权不能直接充当 (7) 的反例。把 $1+\lambda(N-p)$ 乘到真实素数上还会引入 $\sum_{p\le X,\,p\equiv N\bmod d}\lambda(N-p)$ 的相关性。(2) 没有估计这个和。

**命题。** 对所有充分大的偶数 $N$，存在支撑于 $[2,X]$ 的非负权 $b_N$，其总质量恰为 $M_N$，且对每个素数 $p$ 有 $b_N(p)=0$。设
$$
 R_d=\sum_{d\mid m,\,m\le X}b_N(m)-M_Ng_N(d).
$$
在 RH 下，任意 $\varepsilon>0$ 有 $|R_d|\ll_\varepsilon N^\varepsilon\sqrt{X/d}$（$1\le d\le X$）。无条件地，对任意固定 $0<\delta<1,\ A>0$ 有
$$
                 \sum_{d\le X^{1-\delta}}|R_d|
                      \ll_{\delta,A} M_N(\log N)^{-A}.
 \tag{8}
$$

**构造与证明。** 对 $v\ge1$ 定义乘法函数
$$
 H_N(p^v)=
 \begin{cases}0,&p\mid N,\\ (p-1)/(p-2),&p\nmid N.\end{cases}
 \qquad H_N(1)=1 .
$$
$2\mid N$ 保证分母有定义。先取 $a_N(m)=\mathbf1_{2\le m\le X}H_N(m)w(m)$。以下计算同时证明分母正且给出归一化常数。若 $(d,N)>1$，相应整除和恒为零。其余情形写 $m=du$，定义乘法函数 $H_{N,d}$ 在 $p\mid d$ 的各正次幂取 $1$，在别处与 $H_N$ 相同。则 $H_N(du)=H_N(d)H_{N,d}(u)$。令 $h_{N,d}=H_{N,d}*\mu$，此处 $*$ 是狄利克雷卷积。$h_{N,d}$ 支撑于无平方因子整数，在素数上的值依次为 $-1$（$p\mid N$）、$0$（$p\mid d$）、$1/(p-2)$（$p\nmid Nd$）。故每个固定 $\sigma>0,\ \eta>0$ 均有
$$
 \sum_{k\ge1}\frac{|h_{N,d}(k)|}{k^\sigma}
 \le \prod_{p\mid N}(1+p^{-\sigma})
       \prod_{p>2}\left(1+\frac{1}{(p-2)p^\sigma}\right)
 \ll_{\sigma,\eta}N^\eta .
 \tag{9}
$$
后一乘积绝对收敛。前一乘积的大素数因子逐个至多为 $p^\eta$。设
$$
 C_{N,d}=\sum_{k\ge1}h_{N,d}(k)/k
  =\prod_{p\mid N}(1-1/p)
       \prod_{p\nmid Nd}\left(1+\frac1{p(p-2)}\right),\qquad C_N=C_{N,1}.
$$
置 $Y=X/d$。展开 $H_{N,d}=1*h_{N,d}$，用 $\lfloor Y/k\rfloor=Y/k+O(1)$ 并补回 $k>Y$ 的尾和，可得对 $0<\sigma<1$ 有
$$
 \sum_{u\le Y}H_{N,d}(u)=YC_{N,d}
             +O\left(Y^\sigma\sum_k |h_{N,d}(k)|/k^\sigma\right).
$$
另一半展开为
$$
 \sum_{u\le Y}H_{N,d}(u)\lambda(u)
       =\sum_{k\le Y} h_{N,d}(k)\lambda(k)L_\lambda(Y/k).
 \tag{10}
$$
在 RH 下以 (4) 和 (9) 估计 (10)。$H_N(d)\ll_\eta N^\eta$，去除 $m=1$ 只损失 $d=1$ 上的 $2$。重新选择小参数可得
$$
 \sum_{d\mid m}a_N(m)= X C_Ng_N(d)+E_d,\qquad
 |E_d|\ll_\varepsilon N^\varepsilon\sqrt{X/d}.
 \tag{11}
$$
主项中的关键恒等式为
$$
 \frac{H_N(d)C_{N,d}}{dC_N}
 =\prod_{p^v\parallel d}\frac{p^{-v}(p-1)/(p-2)}
                                  {1+1/[p(p-2)]}
 =\prod_{p^v\parallel d}\frac{p^{1-v}}{p-1}=\frac1{\varphi(d)} .
$$

无条件的情形取 $d\le X^{1-\delta}$。在 (10) 中，$k\le\sqrt Y$ 时使用上节 $L_\lambda$ 的对数幂界，此时 $\log(2Y/k)\gg_\delta\log N$。由 Mertens 乘积估计，(9) 左侧在 $\sigma=1$ 时为 $O(\log(2N))$。其余 $k$ 的贡献至多为
$$
 Y\sum_{k>\sqrt Y}|h_{N,d}(k)|/k
       \ll_\eta Y^{3/4}N^\eta .
$$
因 $Y\ge X^\delta$，取 $\eta<\delta/8$ 即有幂次节省。无符号和取 $\sigma=1/2$ 同样成立。另有 $H_N(d)\ll\log(2N)$，因为 $\prod_{2<p\le N}(1+1/(p-2))\ll\log(2N)$。于是 (11) 无条件地满足 $E_d\ll_{\delta,B}(X/d)(\log N)^{-B}$，其中 $B$ 任意。

最后取 $b_N(m)=M_Na_N(m)/\sum_t a_N(t)$。由 $C_N\ge\varphi(N)/N\gg 1/\log(2N)$ 和 $d=1$ 的估计，分母为 $(1+o(1))XC_N>0$。由素数定理，$M_N\asymp N/\log N$，归一化乘子为 $O(1)$。事实上 $C_N^{-1}\le N/\varphi(N)\ll\log\log(3N)$。对 $(m,N)=1$，由 $H_N(m)\le [m/\varphi(m)]/C_2\ll\log\log(3N)$（此处 $C_2=\prod_{p>2}(1-(p-1)^{-2})$），还可知 $\max_m b_N(m)\ll(\log\log(3N))^2/\log N<1$ 对充分大的 $N$ 成立。新的余项正好是该乘子乘以 $E_d-g_N(d)E_1$。利用 $g_N(d)\ll(\log(2d))/d\ll d^{-1/2}$，得所述 RH 界。再利用 $\sum_{d\le X}1/\varphi(d)\ll\log^2(2X)$，将无条件界求和，放大 $B$ 得 (8)。$\square$

**逻辑推论。** 将普通 Elliott–Halberstam 猜想（EH）用于素数，只取模 $d$ 的 $N\bmod d$ 一类，给真实序列以 (8) 的同型界。由 (7)，去掉 $p\mid N$ 每个模数至多损失 $\omega(N)$。把中心 $\operatorname{li}(X)$ 换成 $M_N$ 的总差由素数定理的任意对数幂余项吸收。在体制 I，真实序列还具有通常的逐模 $O_\varepsilon(N^{1/2+\varepsilon})$ 余项。因此，任何仅以**非负性、总质量、(7) 的整除主项、这个逐模上界及 (8)** 为前提的推理，若给出正的素数质量，就会在 $b_N$ 上导出矛盾。这才是“即使再假定 EH 仍有奇偶障碍”的量化含义。这个端点也体现在经典线性下筛函数中。筛至 $\sqrt N$ 时 $s=\log D/\log\sqrt N=2(1-\delta)+o(1)$，而 $f(s)=0$ 于 $0<s\le2$。[线性筛定理及函数初值](https://arxiv.org/pdf/2207.09452)

这个命题没有声称 $b_N$ 匹配真实序列在每一个非零剩余类上的主项，也没有排除使用素数的其他结构。若知道所有 $d\le X$ 的**精确**整除和 $A_d$，反演式 $a(m)=\sum_{k\le X/m}\mu(k)A_{km}$ 就能恢复整个序列。一个直接相关的充分条件是普通 EH 与 Möbius 扭曲的分布估计相结合，分布指数之和超过 $1$ 时，Huang–Li 给出充分大偶数的二元哥德巴赫结论。该扭曲假设包含本文反例所缺的相关信息。[Huang–Li](https://arxiv.org/abs/2005.03811)

## 定理 B2　陈氏换筛、显式阈值与二次幂

### B2.1　一个逐项成立的陈氏下权

取 $z=N^{1/10}$、$y=N^{1/3}$，$\mathcal A'=\mathcal A_N\setminus\{1\}$。记 $P^-(m)$ 为 $m>1$ 的最小素因子，$S(C,t)=\#\{m\in C:P^-(m)\ge t\}$（下文对含 $1$ 的换筛集合约定 $P^-(1)=+\infty$）。对 $m\in\mathcal A'$ 且 $P^-(m)\ge z$，定义
$$
 j(m)=\sum_{z\le q<y}\nu_q(m),\qquad
 T(m)=\mathbf1_{\{m=q_1q_2q_3,\ z\le q_1<y\le q_2\le q_3\}},
 \qquad W(m)=1-\tfrac12 j(m)-\tfrac12 T(m).
 \tag{12}
$$
这里及下文的 $q_i,q$ 都是素数，$\nu_q$ 是 $q$ 进赋值。$m<N=y^3$，所以至多两个因子达到 $y$。若 $\Omega(m)\ge3$，则 $j(m)\ge1$。其中 $j=1$ 强迫 $\Omega=3$ 且 $T=1$，权为零。若 $j\ge2$，权至多为零。若 $1\le\Omega(m)\le2$，则 $T=0$ 且 $0\le W\le1$。因此
$$
 W(m)\le\mathbf1_{\mathcal P_1\cup\mathcal P_2}(m).
$$
对无平方因子的 $m$，(12) 的 $j$ 正是 $\sum_{z\le q<y,\ q\mid m}1$。若对一般 $m$ 也只计不同素因子，会得到错误的逐项不等式。例如 $100-73=27=3^3$，$T=0$，只数一次 $3$ 得 $W=1/2$，按重数得 $W=-1/2$。两种公式之间的精确修正是 $\sum_{z\le q<y}\sum_{k\ge2}\mathbf1_{q^k\mid m}$。

设 $C_d=\{m\in\mathcal A':d\mid m\}$，$D_{1,2}(N)=\#(\mathcal A'\cap(\mathcal P_1\cup\mathcal P_2))$。唯一分解给出**换筛集合**
$$
 \mathcal B=\{N-q_1q_2q_3 : z\le q_1<y\le q_2\le q_3,\
       q_1q_2q_3<N,\ (q_1q_2q_3,N)=1\}.
$$
每个三因子数给出唯一排序的三元组。$\sum_{m\in\mathcal A'}T(m)=\#(\mathcal B\cap\mathbb P)$，因为 $\gcd(N-q_1q_2q_3,N)=1$ 恰好保留 $p\nmid N$。求和得到下权的**精确恒等式**
$$
 \sum_{\substack{m\in\mathcal A'\\P^-(m)\ge z}}W(m)
 = S(\mathcal A',z)-\frac12\sum_{z\le q<y}\sum_{k\ge1}S(C_{q^k},z)
                      -\frac12\#(\mathcal B\cap\mathbb P).
 \tag{13}
$$
换筛使用上界 $\#(\mathcal B\cap\mathbb P)\le S(\mathcal B,y)+\pi(y)$。重复素因子的总修正至多为 $N\sum_{j\ge\lceil z\rceil}\sum_{k\ge2}j^{-k}=N/(\lceil z\rceil-1)$。结合 (13)，得
$$
 D_{1,2}(N)\ \ge\
 S(\mathcal A',z)-\tfrac12\sum_{z\le q<y}S(C_q,z)
 -\tfrac12 S(\mathcal B,y)-\frac{N}{2(\lceil z\rceil-1)}-\tfrac12\pi(y).
 \tag{14}
$$
三因子项从对 $N-p$ 的因式分解，变成对 $N-q_1(q_2q_3)$ 的上筛。下面说明这一转换如何给出有余量的正下界。

### B2.2　体制 II 的正下界

写
$$
 C_2=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),\qquad
 \mathfrak S(N)=2C_2\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},
 \qquad K_N=\mathfrak S(N)\frac{N}{\log^2 N}.
$$
对 $t=N^\alpha$、固定 $\alpha>0$，(7) 给
$$
 V_N(t)=\prod_{p<t}(1-g_N(p))
       =(1+o(1))\, e^{-\gamma}\mathfrak S(N)/\log t .
$$
把乘积除以 $\prod_{p<t}(1-1/p)$ 后，$p>2,\ p\nmid N$ 时留下 $1-1/(p-1)^2$，$p\mid N,\ p>2$ 时再乘 $(p-1)/(p-2)$，$p=2$ 给因子 $2$。漏掉的 $p\mid N,\ p\ge t$ 至多 $1/\alpha$ 个，尾因子一致地趋于 $1$。

推导使用一维线性筛的上下界函数 $F,f$，素数的 Bombieri–Vinogradov 定理，以及两个长因子的卷积在一切固定水平 $<1/2$ 的广义 Bombieri–Vinogradov 定理。后一定理要求至少一个因子满足 Siegel–Walfisz 条件。下面指出它在哪个和上使用。[一维筛定理 6](https://arxiv.org/pdf/2207.09452)　[D. H. J. Polymath，定义 12、定理 14](https://mathdept.byu.edu/~pace/s40687-014-0012-7.pdf)

固定小量 $\rho>0$，筛水平取 $D=N^{1/2-\rho}$。先令 $N\to\infty$，最后令 $\rho\downarrow0$。线性筛与上述乘积给出
$$
 \liminf_{N\to\infty,\ 2\mid N}\frac{S(\mathcal A',z)}{K_N}
 \ge 10 e^{-\gamma} f(5)\ge4\log4.
 \tag{15}
$$
事实上 $f(2)=0$，$(sf(s))'=F(s-1)$，且 $F(u)\ge 2e^\gamma/u$ 于 $1\le u\le4$。从 $2$ 积到 $5$ 即给出末式。删除单位元只改动至多一项。

令 $t=\log q/\log N$。$C_q$ 上只用小于 $z$ 的筛素数，故与 $q$ 互素，所用水平为 $D/q$，主质量为 $M_N/(q-1)$（$q\nmid N$）。余项求和时每个模数 $qd\le D$ 作为这种乘积仅出现 $O(1)$ 次，因为 $q\ge N^{1/10}$。由素数定理作分部求和，$\sum_q1/(q-1)$ 对应 $dt/t$。于是在 (14) 中，第二项的绝对大小除以 $K_N$ 的上极限至多为
$$
 5e^{-\gamma}\int_{1/10}^{1/3}F(5-10t)\,\frac{dt}{t}
              \le 2\log8+\frac5{24}.
 \tag{16}
$$
为核对常数，$sF(s)=2e^\gamma$ 于 $1\le s\le3$。在 $3\le s\le4$，其相对增量为 $\int_3^s\log(v-2)/(v-1)\,dv\le(s-3)^2/4$。故 (16) 的基础积分是 $\int_{1/10}^{1/3}dt/[t(1/2-t)]=2\log8$。增量只在 $1/10\le t\le1/5$ 出现，以 $\int_{1/10}^{1/5}(2-10t)^2\,dt/(4\cdot0.04)=5/24$ 为界。

对第三项，令 $u=q_1,\ v=q_2q_3$。$u$ 是区间上的素数指标，满足 Siegel–Walfisz 条件。$v$ 的系数为 $0$ 或 $1$，因为 $y\le q_2\le q_3$ 的分解唯一。下面给出换筛上界的水平与体积。可去掉 $(uv,N)=1$ 并只筛 $p\nmid N$，这扩大上界。$uv<N^{1-\rho}$ 贡献 $O(N^{1-\rho})$，因为每个乘积唯一。对较大的乘积分割 $u,v$ 为公比 $1+h$ 的小区间，$0<h<1/2$ 固定。保留与 $uv<N$ 相交的矩形，边界至多把上端扩大到 $(1+h)^2N$。筛的可除关系 $d\mid N-uv$ 在这些矩形上仍有定义。若左端点为 $U,V$，保留的大乘积保证 $UV\gg_h N^{1-\rho}$，两因子都在 $UV$ 的固定正幂范围内。故 $(UV)^{1/2-\rho/4}>D$ 对充分大的 $N$ 成立。对每个矩形应用广义 Bombieri–Vinogradov 定理，$O_h(\log^2 N)$ 个矩形的余项之和为 $O_{h,\rho,A}(N/\log^A N)$，对数幂可任取。这里用的是对乘积 $uv\bmod d$ 的卷积分布定理。$u$ 上附加互素条件只删去给定整数的素因子，符合该定理的 Siegel–Walfisz 条件。

对 $d$ 无平方因子且其素因子小于 $y$、不整除 $N$，主项原先只计 $(uv,d)=1$ 的乘积，再除以 $\varphi(d)$。$v$ 的素因子均至少为 $y$。因此改用所有乘积所引起的绝对误差之和至多为
$$
 \ll_h N\sum_{z\le q<y}\frac1q
             \sum_{\substack{d\le D\\q\mid d}}\frac1{\varphi(d)}
 \ll_h N(\log N)^2\sum_{q\ge z}\frac1{q(q-1)}
 \ll_h N(\log N)^2/z .
$$
矩形并集的质量可由对 $q_3\le (1+h)^2N/(q_1q_2)$ 使用素数定理来估计。$q_2\le\sqrt{(1+h)^2N/q_1}$，素数定理各处一致，因为非空项对应的上端至少为 $y$。对 $q_1,q_2$ 先后分部求和，再令 $h\downarrow0$，质量除以 $N/\log N$ 的上极限至多为
$$
 c=\int_{1/10}^{1/3}\!\frac{dt}{t}
       \int_{1/3}^{(1-t)/2}\!\frac{dv'}{v'(1-t-v')}
   =\int_{1/10}^{1/3}\frac{\log(2-3t)}{t(1-t)}\,dt .
$$
这里 $v'=\log q_2/\log N$。固定 $h$ 的外扩只给体积上界乘子 $(1+h)^2$ 和积分端点的 $O_h(1/\log N)$ 移动。上筛的极限参数为 $\log D/\log y\to3/2$，$3e^{-\gamma}F(3/2)=4$。故 $S(\mathcal B,y)/K_N$ 的上极限至多为 $4c$。维数条件对 $N$ 一致，因为去掉 $p\mid N$ 只会减小区间内 $\prod(1-g_N(p))^{-1}$ 的上界。

正性可用有理数界核对。对 $0\le x\le7/10$，
$x-\log(1+x)=\int_0^x t/(1+t)\,dt\ge5x^2/17$。取 $x=1-3t$ 并积分，有
$$
 c\le \frac{12}{17}\log(10/3)+\frac{54}{17}\log(20/27)+\frac{21}{34}
       <\frac{885}{1598}.
$$
最后一步使用 $\log(10/3)<5/4$ 和 $\log(27/20)>14/47$。前者由指数级数的前四项得出，后者由 $\log u>2(u-1)/(u+1)$（$u>1$）得出。同理 $\log2>2/3$。把 (15)、(16) 和换筛界代回 (14)，得到
$$
 \liminf_{N\to\infty,\ 2\mid N}\frac{D_{1,2}(N)}{K_N}
 \ge 2\log2-\frac5{24}-2c
 > \frac43-\frac5{24}-2\frac{885}{1598}
 =\frac{111}{6392}>0 .
 \tag{17}
$$
这给出 $z=N^{1/10}$ 下的一个非最优正余量。此处的 $\liminf$ 证明未给显式起点。下节的双指数来自显式版本对各余项的定量控制。

### B2.3　从两个素因子到一个，缺哪一项

令 $\mathcal Y=\{m\in\mathcal A':P^-(m)\ge y\}$。由 $m<y^3$，$\mathcal Y$ 只含素数与两个素数的乘积。有精确等式
$$
 \#(\mathcal Y\cap\mathbb P)
 =S(\mathcal A',y)-
  \sum_{\substack{y\le q_1\le q_2,\ q_1q_2<N\\(q_1q_2,N)=1}}
       \mathbf1_{\mathbb P}(N-q_1q_2)
 =\frac12\sum_{m\in\mathcal Y}(1-\lambda(m)).
 \tag{18}
$$
$q_1\ge N^{1/3}$ 且 $q_1q_2<N$ 蕴含 $q_2<N^{2/3}$。严格内点 $N^{1/3}<q_1\le q_2<N^{2/3}$ 上，两个因子都避开了 (12) 的中段，$W(q_1q_2)=1$。若 $q_1=N^{1/3}$ 是素数，则 $N=q_1^3$，与和式中的互素条件冲突。素数 $m\ge y$ 同样得权 $1$。例如 $100-23=7\cdot11$ 和 $100-17=83$ 都得满权。把 $q_1,q_2$ 各自分入形如 $[Q,2Q)$ 的区间后，(18) 中需控制的典型 Type II 和是
$$
 \sum_{q_1\asymp Q_1}\sum_{\substack{q_2\asymp Q_2\\
          q_1\le q_2,\ q_1q_2<N}} \mathbf1_{\mathbb P}(N-q_1q_2)
$$
（保留 (18) 的区间和互素限制）。这包含两个因子均在 $\sqrt N$ 附近的情形。该和是**在筛至 $y$ 后**所余的全部合数项。在原来的 $z$ 筛中，只有一个中段因子的半素数也可有正权。没有证明它是所有方法的唯一障碍。具体充分条件是把 $\sum_{m\in\mathcal Y}\lambda(m)$ 严格压到 $|\mathcal Y|$ 以下。(4) 的特征扭曲和与这个带有因子 $\mathbf1_{\mathbb P}(N-m)$ 的和不同。

### B2.4　体制 I 改善显式阈值的位置

设 $\psi(x;d,a)=\sum_{n\le x,\,n\equiv a\bmod d}\Lambda(n)$，$\Lambda$ 为 von Mangoldt 函数。真实特征若有接近 $1$ 的实零点 $\beta$，在其导子整除 $d$ 时，显式公式的对应项为 $-\overline{\chi^*}(a)x^\beta/(\varphi(d)\beta)$，其中 $(a,d)=1$。体制 I 的每个非平凡零点实部都是 $1/2$，所以没有这样的例外零点。利用特征正交性及显式公式，均匀于 $d\le x$ 得
$$
 \left|\psi(x;d,a)-\frac{x}{\varphi(d)}\right|
              \ll \sqrt x\,\log^2(2dx).
 \tag{19}
$$
具体地，截断到高度约 $x$ 后，各非平凡零点的 $x^\rho$ 模长为 $\sqrt x$，按单位高度的零点数 $O(\log(2d(|t|+2)))$ 求和，$\sum_{|\Im\rho|\le x}1/|\rho|\ll\log^2(2dx)$。主特征的极点给主项。非本原因子与截断余项纳入 (19)。去除素数幂并分部求和即得 $\pi(x;d,a)$ 相应的逐模估计。对 $D=\sqrt x/\log^B x$ 直接求和，(19) 的总误差为 $O(x/\log^{B-2}x)$。在体制 II，Bombieri–Vinogradov 本身就是无条件平均定理。求**显式常数**要另行处置例外导子。两种推导都没有从逐模平方根界推出普通 EH。[Bordignon–Starichkova，§§2、4–5](https://arxiv.org/pdf/2211.08844)

以下只比较指定文献已经证明的充分阈值 $N>T$。已发表的无条件版本还给出 $D_{1,2}$ 对应的文献计数 $\pi_2(N)>2\cdot10^{-4}e^{-\gamma}\mathfrak S(N)N/\log^2 N$，以及取无平方因子补项的推论。单位元与素数平方合计至多损失 $1+\sqrt N$ 项。如另限 $p\nmid N$，至多再损失 $\omega(N)$ 项。故该量级的下界足以得到非退化表示。[Bordignon–Johnston–Starichkova，定理 3 与推论 4](https://arxiv.org/pdf/2207.09452)

| 解析输入与版本 | $\log\log T$ | $\log_{10}T=e^{\log\log T}/\log 10$ |
|---|---:|---:|
| 体制 II，2025 年论文 | $32.7$ | $6.9057979808\cdot10^{13}$ |
| 体制 I，2022 年预印本 | $15.85$ | $3\,321\,634.55\ldots$ |
| 体制 I，2024 年期刊版 | $14$ | $522\,284.40\ldots$ |

期刊版把 GRH 充分阈值降到 $\exp(\exp(14))$。两篇期刊论文的阈值之比的常用对数为 $(e^{32.7}-e^{14})/\log 10\approx6.9057979286\cdot10^{13}$。这衡量的是两个**证明阈值**之间的差距。数值 $14$ 还依赖显式线性筛常数、换筛余项和参数选择，只从“无 Siegel 零点”这一定性结论推不出它。[2022 年预印本](https://arxiv.org/abs/2211.08844)　[2024 年期刊版](https://link.springer.com/article/10.1007/s11139-024-00866-x)

### B2.5　Linnik–Goldbach 的幂数与奇异级数

令 $r$ 表示二次幂项的个数，指数为正整数，允许重复。下表中的量词都是“每个充分大的偶数”。表列可用上界，故恰用所列项数的定理也给出“至多”的结论。

| 来源 | 体制 II | 体制 I |
|---|---:|---:|
| Heath-Brown–Puchta（2002） | $13$ | $7$ |
| Pintz–Ruzsa，I（2003）、II（2020） | $8$（II） | $7$（I） |
| Li–Liu（2026 年 10 月预印本，定理 1.1、1.2） | $6$ | $5$ |

经典的 $8/7$ 分别有独立的无条件证明和 GRH 证明。Heath-Brown–Puchta 的无条件数值为 $13$。[Heath-Brown–Puchta](https://arxiv.org/abs/math/0201299)　[Pintz–Ruzsa I，定理 1](https://www.impan.pl/shop/publication/transaction/download/product/83286)　[Pintz–Ruzsa II](https://real.mtak.hu/124682/)

以下给出一个可复核的充分判据，说明 $7$ 如何降至 $6$。取 $L=\lfloor\log_2 N\rfloor$，记 $r'_k(m)$ 为 $m=p+\sum_{i=1}^k2^{\nu_i}$ 的有序表示数，以 $\log p$ 加权，$p$ 是奇素数，$1\le\nu_i\le L$。写 $U=\{1,3,\ldots,N-1\}$。由素数定理，
$$
 \sum_{m\in U}r'_k(m)=(1+o(1))NL^k .
$$
上界用 $p\le N$ 及每个指数至多 $L$ 种。下界取 $p<N-N/L$、$2^{\nu_i}\le N/(kL)$，仍有 $L-O_k(\log L)$ 个可用指数。令 $s_k(m)=r'_k(m)-2L^k$。若有二阶矩界 $\sum_U s_k(m)^2\le(2V_k+o(1))NL^{2k}$，则对两素数、$r=i+j$ 个幂的对数加权计数 $r''_r(N)$，由 $m\mapsto N-m$ 在 $U$ 上的双射及 Cauchy–Schwarz 不等式得
$$
 \begin{aligned}
 r''_{i+j}(N)&=\sum_{m\in U}r'_i(m)r'_j(N-m)\\
 &=2NL^{i+j}+\sum_{m\in U}s_i(m)s_j(N-m)+o(NL^{i+j})\\
 &\ge 2NL^{i+j}\bigl(1-\sqrt{V_iV_j}+o(1)\bigr).
 \end{aligned} \tag{20}
$$
这就把正性归结为严格不等式 $\sqrt{V_iV_j}<1$。

在 Pintz–Ruzsa 的二阶矩界中，可在任意小误差内取
$$
 V_k=A_k+B\,b^{\,2k-2},\qquad
 B=\tfrac12(C_1-2)C_2R_0+\tfrac12(1-\theta)\log 2.
 \tag{21}
$$
这里 $C_1$ 是**均匀于非零偶差 $h$** 的素数对上筛常数，出现在 $\#\{p\in\mathbb P:p+h\in\mathbb P,\ p+h\le N\}$ 的上界中（取 $0<h<N$，负差可交换素数次序）。归一化为 $(C_1+o(1))(\mathfrak S(h)/2)N/\log^2 N$。$R_0=\sum_{d\ {\rm odd,\ squarefree}}(\operatorname{ord}_d(2)\prod_{p\mid d}(p-2))^{-1}$，其中 $\operatorname{ord}_1(2)=1$。$A_k$ 表示二次幂差值的奇异级数平均。若 $D_{k,L}(h)$ 计数两个有序 $k$ 项幂和之差为 $h$ 的方式，则
$$
 A_k=\lim_{L\to\infty}\left(\frac{1}{2L^{2k}}
                 \sum_{h\ne0}D_{k,L}(h)\mathfrak S(|h|)-1\right).
$$
正指数保证这些 $h$ 都是偶数。文献对平均常数也用从 $0$ 开始的指数。去掉含端点指数的 $O_k(L^{2k-1})$ 组并使用 $\mathfrak S(h)\ll\log\log(3|h|)\ll\log(2L)$，得到同一极限。$b$ 控制小弧上二次幂指数和的较大取值，$\theta$ 是主弧模数截断相对于 $N$ 的对数指数。体制 I 可取极限 $\theta=1/2$、$b=0.7163436$。体制 II 的经典输入可令 $\theta$ 从下方趋于 $4/9$、取 $b=0.7894009$。以上二阶矩与数值输入引用 [Johnston–Trudgian，§3.1，式 (17)–(23)](https://arxiv.org/html/2605.17825v2#S3.SS1)。

用 $A_3<0.013598$、$A_4<0.003992$、$C_2R_0<1.279$ 和 $\log2<0.694$ 代入 (21)。各行的余量允许先吸收任意小的截断损失，再取充分大的 $N$。

| $C_1$ | 体制 | $(i,j)$ | (20) 中 $\sqrt{V_iV_j}$ 的极限上界 |
|---:|---|---|---:|
| $7.8342$ | II | $(4,4)$ | $<0.954$ |
| $7.8342$ | I | $(4,3)$ | $<0.745$ |
| $6.7814$ | I | $(3,3)$ | $<0.865$ |

表中最后一行就是在 GRH 下减少一项的实例。Lichtman 的进展改善了奇异级数前的**素数对上界系数**，Johnston–Trudgian 利用其对差值的一致性使 $C_1=6.7814$ 进入 (21)。同一论文还在额外假定普通 EH 时得到 $r=4$（定理 3）。只知道 $\mathfrak S(h)\ge2C_2$ 不能替代 (21) 中的上界，而且 $h=2^j$ 时这个逐点下界恰取等号。[Lichtman](https://arxiv.org/abs/2309.08522)　[Johnston–Trudgian，命题 2、定理 1–3](https://arxiv.org/html/2605.17825v2)

2026 年 10 月 Li–Liu 的预印本进一步报告无条件 $r=6$、GRH 下 $r=5$。作者结合带符号的低次表示函数、混合奇异级数矩及小弧大值集估计。其无条件部分调用 Maynard–Pandey–Radziwiłł 的素数指数和界。补项减少依赖这些联合输入。任一处主项的正性或有限区间内观察到 $r=0$，都没有提供 $r=0$ 时逐个 $N$ 的误差控制。此处按预印本陈述结果，未对整篇预印本作独立复证。[Li–Liu，定理 1.1、1.2 与 §§6–7](https://arxiv.org/html/2610.15784)　[Maynard–Pandey–Radziwiłł](https://arxiv.org/abs/2608.14777)

## 有限验证　所有偶数 $4\le N\le100\,000$

在本目录运行下列命令即可重建结果。程序只依赖 Python 3 和 NumPy。正偶数 $N=2$ 单列为定义域外的边界检查，此时没有素数对。原始计数和 $2W$ 都按整数计算。归一化误差的小数与校正权的抽查使用浮点数。

~~~sh
python3 -B sieve_experiment.py
~~~

**剩余类。** 两个模型都覆盖 $49\,999$ 个偶数、$10\,516\,163$ 个 $(N,d)$ 和 $1\,250\,033\,905$ 个 $(N,d,a)$，其中 $1\le d\le\lfloor\sqrt N\rfloor$、$0\le a<d$。对 $\mathcal A_N$ 使用中心 $M_N\mathbf1_{(N-a,d)=1}/\varphi(d)$。非互素类如含有 $p\mid d$ 的单个素数，仍保留其计数。对原始 $w$ 使用 $(N-1)/d$。下表列各自对 $|\text{计数}-\text{中心}|/\sqrt N$ 的有限最大值，见证的 $a$ 是补数 $m$ 的剩余类。

| 序列 | 剩余类 | 最大值（约） | 达到处 $(N,d,a)$ |
|---|---|---:|---|
| $\mathcal A_N$ | 所有类 | $0.394120$ | $(68,8,3)$ |
| $w$ | 所有类 | $1.672266$ | $(2918,3,2)$ |
| $\mathcal A_N$ | 整除类 $a=0$ | $0.283473$ | $(28,3,0)$ |
| $w$ | 整除类 $a=0$ | $1.327007$ | $(96862,1,0)$ |

计数由各剩余类的分块前缀和取得，再从素数计数中扣除 $p\mid N$。每个模型有 $1\,246$ 个模数直方图另外用直接枚举核对。两组主项各有自己的尺度。这些最大值只描述给定有限区间，无法区分渐近的 $O(\sqrt N)$、对数损失或 $O_\varepsilon(N^{1/2+\varepsilon})$。另对五个偶数构造 B1.3 的 $b_N$，检查支撑、总质量和整除余项，并用有理数核对局部欧拉因子。例如 $N=100\,000$ 时，整除 $3$ 的实际质量占比依次为 $49.8853\%$（真实序列）、$33.5312\%$（原始权）与 $51.0476\%$（校正权）。

**素数与单位元。** 独立整数卷积共得 $50\,728\,833$ 个普通有序素数对，每个偶数至少有一对。若限定 $p\nmid N$ 并筛去 $q\le\sqrt N$，得到 $50\,304\,804$ 个素数补项，计数为零的 $N$ 恰为 $4,6$。这两例的普通表示只含对角项。一般而言 $p\mid N$ 且 $N-p$ 也是素数时必有 $N=2p$。原始 $w$ 在每个 $N$ 的剩余素数质量都是零，单位元仍有质量 $2$。

**陈氏分解。** 分母按 $(N,p)$ 计，每个表示计一次。去掉单位元并筛去严格小于 $z$ 的素因子后得到如下精确总数。

| 总量 | 计数 |
|---|---:|
| $P^-(N-p)\ge N^{1/10}$ 的非单位补项 | $199\,105\,865$ |
| 恰一个素因子 | $50\,720\,076$ |
| 恰两个素因子 | $81\,953\,594$ |
| 至少三个素因子 | $66\,432\,195$ |
| (12) 中的 $j$ 之和 | $217\,445\,404$ |
| (12) 中的 $T$ 之和 | $8\,383\,796$ |
| $\sum W$ | $86\,191\,265$ |

逐项核对了 (12) 的下界性质。对每个 $N$，另从三个素因子正向枚举乘积，检验补数的素性，独立核对 (13) 的换筛计数。还逐个 $N$ 核对了 (18) 中的半素数扣除项。若漏掉重复素因子修正，恰有 $12\,384\,360$ 个 $\Omega\ge3$ 的补项得到错误的正权。粗筛半素数中，两因子都在闭区间 $[N^{1/3},N^{2/3}]$ 内的有 $24\,183\,240$ 个，占 $29.508456\%$。若按**因子出现次数**作分母，比例为 $(19\,365\,069+2\cdot24\,183\,240)/(2\cdot81\,953\,594)=41.323111\%$。数据中的 $\sum W>0$ 恰有 $49\,997$ 个偶数，不能用这些数拟合陈氏定理的显式阈值。

**二次幂。** 在普通素数对中允许 $2+2$，指数要求 $k\ge1$。对所有 $2^k\le N-4$ 逐个检查 $N-2^k$，全部 $734\,449$ 个 $(N,k)$ 都有两素数表示。允许零个幂时，各 $N$ 的最小幂数都是 $0$。强制至少一个幂时，所有 $6\le N\le100\,000$ 的偶数最少用一个，$N=4$ 连最小的 $2+2+2$ 都容纳不了。这个区间中 $k=1$ 的结果也直接来自对 $N-2$ 的普通哥德巴赫验证。
