# Track H　显式哥德巴赫例外集与陈氏换筛

本文用自然对数。解析输入为每个本原狄利克雷特征及模 1 特征的非平凡零点均在临界线上。这样可以逐项检查 GRH 在证明中的作用。在题设接受 2026 年形式化定理的体制中，可以消去这个前提。本文没有重编译该形式化。显式化解决的是常数和起点问题；一个含隐常数的定理也可以是无条件定理。[原证明的独立核验记录](https://math.mit.edu/~drew/grh/)

## H1　对每个实数 X 的例外数界

设 $E_{\mathbb P}(X)$ 计数 $[4,X]$ 内没有两素数表示的偶数。则
$$
 E_{\mathbb P}(X)\le 2\,183\,995\,\sqrt X(\log X)^3\qquad(X\ge4).
$$
下文从 $Y_*=4\cdot10^{18}$ 开始证明每段 $(Y/2,Y]$ 的界。一个权函数覆盖整段。较小的偶数使用 Oliveira e Silva、Herzog、Pardi 的已发表计算。[原论文](https://doi.org/10.1090/S0025-5718-2013-02787-1)

### 1　光滑权及两个傅里叶变换

记 $e(t)=\exp(2\pi i t)$。取 $r=1/64$，把 $\exp[-1/(1-(v/r)^2)]\mathbf1_{|v|<r}$ 归一化为积分为 1 的 $C^\infty$ 核 $\eta$。令
$$
 K=\frac{\mathbf1_{[-r,r]}}{2r}*\eta,\qquad
 w=\mathbf1_{[3/32,25/32]}*K,\qquad f(x)=w(x/Y).
$$
$0\le w\le1$，支撑在 $[1/16,13/16]$，在 $[1/8,3/4]$ 上取 1。$w'$ 是 $K$ 的两个支撑不交的平移之差。$K'$ 是 $\eta$ 的两个平移之差除以 $2r$。故
$$
 \|w'\|_1=2,\quad \|w'\|_\infty\le32,\quad
 \|w''\|_1\le128.
$$
写 $S(\alpha)=\sum_m\Lambda(m)f(m)e(m\alpha)$，$V(\beta)=\int f(x)e(\beta x)\,dx$，$L=\log Y$。实线 Plancherel 给 $\int |V|^2=\int |f|^2\le Y$，分部积分给 $|V(\beta)|\le1/(\pi|\beta|)$。以下圆周取质量 1 的 Haar 测度。另一变换 $G(u)=\int F(v)\exp(iuv)\,dv$ 则满足 $\int |G|^2=2\pi\int |F|^2$。

### 2　单位区间零点数和无截断的显式公式

对导子 $d$、奇偶性 $a\in\{0,1\}$ 的本原特征，令 $\delta=\mathbf1_{d=1}$。把 $L(s,\chi)$ 乘以 $(s(s-1))^\delta(d/\pi)^{(s+a)/2}\Gamma((s+a)/2)$，得到整函数 $\xi_\chi$（无关的归一化常数略去）。使用本原函数方程、阶一 Hadamard 乘积、欧拉乘积及 digamma 收敛级数。这些均为恒等式。[狄利克雷函数方程](https://dlmf.nist.gov/25.15)　[Hadamard 乘积与对数导数，Davenport 第 12 章](https://doi.org/10.1007/978-1-4757-5927-3)　[digamma 级数](https://dlmf.nist.gov/5.7.E6)

写 $s=2+it$，$\rho=1/2+i\gamma$，零点按重数计。取对数导数的实部得
$$
 \sum_\rho\frac{3/2}{9/4+(t-\gamma)^2}
 =\delta\Re\left(\frac1s+\frac1{s-1}\right)+\tfrac12\log(d/\pi)
 +\tfrac12\Re\psi_0((s+a)/2)+\Re(L'/L)(s,\chi).                 \tag{1}
$$
其中 $\psi_0=\Gamma'/\Gamma$。确实，在临界线上任选非零点，函数方程使 $\Re(\xi'_\chi/\xi_\chi)=0$，且每项 $\Re(1/(s-\rho))=0$。这消去了乘积对数导数中的实常数，对复特征同样成立。$\sum|\rho|^{-2}$ 收敛。由欧拉乘积，$|L'/L|\le\sum_{n\ge2}(\log n)n^{-2}\le\sum_{n\ge2}n^{-3/2}\le2$。对 $z=(s+a)/2$、$m=\lceil |t|+2\rceil$，在
$\psi_0(z)=-\gamma_E+\sum_{n\ge0}(1/(n+1)-1/(n+z))$
中，前 $m$ 项实部至多为 $1+\log m$，余项绝对值至多为 $|z-1|/m\le1$，因为 $\Re z\ge1$。故 $\Re\psi_0(z)\le2+\log(|t|+3)$。在 $|t-\gamma|\le1/2$ 上左端每项至少为 $3/5$。以 $t=j+1/2$ 代入得到
$$
 b_j:=\#\{\rho:j\le\gamma<j+1\}\le 8+\log(d(|j|+4)),\qquad j\in\mathbb Z.       \tag{2}
$$

对 $g(x)=f(x)e(\beta x)$，写 $M(s)=\int g(x)x^{s-1}dx$。所需公式为
$$
 \sum_n\Lambda(n)\chi(n)g(n)
 =\delta M(1)-\sum_\rho M(\rho)+\delta M(0)-\sum_{n\ge0}M(-a-2n).            \tag{3}
$$
可直接在 $\Re s=2$ 证明。对 $-L'/L$ 作 Mellin 反演，代入 $\xi'_\chi/\xi_\chi$ 的一次规范乘积和上面的 digamma 级数。常数积分为 $g(1)=0$。核 $1/(s-h)$ 的积分为 $M(h)$，因为 $1/(s-h)=\int_0^\infty\exp(-(s-h)v)dv$，且 $g$ 的支撑在 1 右边。故 gamma 项给 $-\sum M(-a-2n)$，极点因子给 $\delta(M(0)+M(1))$。交换积分时，规范零点项的绝对和至多为 $|s|(1+2|s|/3)\sum|\rho|^{-2}$，digamma 级数的绝对和至多为 $|z-1|\sum_{n\ge0}(n+1)^{-2}$（常数项另计）。$M(2+it)$ 是紧支撑光滑函数的傅里叶变换，可任意次分部积分，故这些多项式权均可积。模 1 时两项 $M(0)$ 相消。因此式 (3) 最后两项的总绝对值（先相消）至多为 $\int_{Y/16}^Y dx/(x-1)\le32$。

### 3　每个狄利克雷逼近上的误差

取 $T=\lfloor\sqrt Y/8\rfloor$，故 $\sqrt Y/9\le T\le\sqrt Y/8$。以下 $q\le T$、$|\beta|\le1/(qT)$，$d\mid q$。令
$$
 v=\log(4x/Y),\quad z=e^v/4,\quad F(v)=\sqrt z\,w(z)e(\beta Yz),
 \quad B=33+7Y|\beta|.
$$
$|M(1/2+iu)|=\sqrt Y\,|G(u)|$。支撑内 $|v|\le\log4<1.4$，$z\le1$，故 $|F|\le\sqrt z$、$|F'|\le B\sqrt z$。用 $\int_{\rm supp} z\,dv\le1$ 和 $1+1.4B\le1.5B$，对 $F,vF,F',(vF)'$ 分别用 Plancherel，得
$$
 \int (1+u^2/B^2)(|G|^2+|G'|^2)du
 \le 2\pi(1+2+1+2.25)<40.
$$
在单位区间 $J=[j,j+1]$ 选 $|G|$ 不超过其均方根的一点，积分 $G'$，得 $\sup_J|G|^2\le2\int_J(|G|^2+|G'|^2)$。$\sqrt{1+j^2/B^2}\le(1+1/B)\sqrt{1+u^2/B^2}$，比值平方小于 $9/8$。因此 $\sum_j(1+j^2/B^2)\sup_J|G|^2\le90$。

由 $q(B+4)\le37T+7Y/T<68\sqrt Y$，有 $8+\log(q(B+4))\le L$。将整数 $j$ 分成 $|j|\le B$ 及 $2^{k-1}B<|j|\le2^kB$（$k\ge1$）。首段至多 $3B$ 项，$b_j\le L$；第 $k$ 段至多 $3\cdot2^{k-1}B$ 项，$b_j\le L+k$。后一计数来自每侧至多 $2^{k-1}B+1$ 个整数且 $B\ge33$。于是
$$
 \sum_j \frac{b_j^2}{1+j^2/B^2}
 \le 3BL^2+6B\sum_{k\ge1}2^{-k}(L+k)^2
 \le17BL^2 .
$$
这里 $\sum_{k\ge1}2^{-k}(L+k)^2=L^2+4L+6$，$L>40$。Cauchy–Schwarz 给
$$
 \sum_\rho|M(\rho)|\le 40\sqrt{YB}\,L.                         \tag{4}
$$

在单位群上展开 $e(am/q)$，$(a,q)=1$。归一化特征系数的平方模之和为 1，模之和至多 $\sqrt{\varphi(q)}$，主特征系数为 $\mu(q)/\varphi(q)$。换成本原特征或补回非单位类时，每次所涉素数幂的总权至多 $\omega(q)L\le L^2/\log2\le2L^2$。故 (3)、(4) 给
$$
 |S(a/q+\beta)-\mu(q)V(\beta)/\varphi(q)|
 \le40\sqrt{YqB}\,L +\sqrt q(32+2L^2)+2L^2 .
$$
$qB\le33T+7Y/T<68\sqrt Y$。末两项至多 $Y^{3/4}L$，因为 $32+4L^2\le e^{L/2}L$ 于 $L\ge40$（$e^{L/2}/L$ 单调增加）。

### 4　奇异级数的逐点尾界

设 $c_q(k)=\sum_{a\bmod q}^*e(ak/q)$，$A_q=\mu(q)^2c_q(k)/\varphi(q)^2$。欧拉因子给
$$
 \mathfrak S(k)=\sum_q A_q=2\prod_{p>2}(1-(p-1)^{-2})
                 \prod_{p\mid k,\ p>2}\frac{p-1}{p-2}\ \ge1
$$
对偶数 $k$ 成立。最后使用 $\prod_{n=2}^m(1-n^{-2})=(m+1)/(2m)$。我们直接估计加权绝对系数的欧拉乘积，取代逐点估计 $\tau(k)$。在 $\sum\sqrt q|A_q|/\mathfrak S(k)$ 的积中，$p\mid k$ 的因子为 $1+(\sqrt p-1)/p\le5/4$。$p\ge7$ 时它至多为 $p^{1/8}$。三个较小素数的额外乘积至多 $(5/4)^3<2$，故这部分至多 $2k^{1/8}$。$p\nmid k$ 的因子为 $1+(\sqrt p+1)/(p(p-2))$。$p=3$ 的因子小于 2；$p\ge5$ 的增量至多 $(5/2)p^{-3/2}$。用所有从 5 开始的奇数扩大求和，$\sum_{n\ge5,\ n\ {\rm odd}}n^{-3/2}\le\frac12\int_3^\infty x^{-3/2}dx=1/\sqrt3$，这部分积小于 $2e^{5/(2\sqrt3)}<10$。上述积也证明绝对收敛。因此对 $Y/2<k\le Y$，
$$
 \left|\mathfrak S(k)-\sum_{q\le T}A_q\right|
 \le20\,k^{1/8}T^{-1/2}\,\mathfrak S(k)
 \le60Y^{-1/8}\mathfrak S(k)\le\tfrac12\mathfrak S(k).              \tag{5}
$$
使用了 $120^8<Y_*$。也可把尾界写成通常的除数函数形式。直接计算 $\sum\sqrt q|A_q|$ 时，$p\mid k$ 的因子为 $1+\sqrt p/(p-1)$，在 $p\ge3$ 时至多为 2，在 $p=2$ 时等于 $1+\sqrt2$。其余因子的积至多为上文的 10。故绝对尾界至多为 $5(1+\sqrt2)\tau(k)/\sqrt T<13\tau(k)/\sqrt T$。此外 $\tau(k)\le10^6 k^{1/4}$：对 $p\ge17$ 用 $j+1\le2^j\le p^{j/4}$，对小素数用 $(j+1)p^{-j/4}\le\sum_{i\ge0}(i+1)p^{-i/4}=(1-p^{-1/4})^{-2}$。至 13 的六个小素数的常数乘积小于 $10^6$。判定相对误差时使用更强的 (5)。

### 5　同一组弧上的均方、素数幂和二进求和

核弧 $|\beta|\le1/(2qT)$ 按既约 $a/q$ 构造，分数距离下界 $1/(qq')$ 保证内点不交。核弧上取 $H=\mu(q)V(\beta)/\varphi(q)$，其余地方取 0。以下三个初等界均来自 $q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)$ 和 $\prod_p(1+1/(p(p-1)))\le\exp(\sum_{n\ge2}1/(n(n-1)))<3$：
$$
 \sum_{q\le x}q/\varphi(q)\le3x,\quad
 \sum_{q\le x}1/\varphi(q)\le3(1+\log x),\quad
 q/\varphi(q)\le3(1+\log q).
$$
第二式在除数和中使用调和和上界，第三式扩大第一个恒等式的除数集。在核弧外，Dirichlet 逼近给既约 $q\le T$ 及 $1/(2qT)<|\beta|\le1/(qT)$。此处 $|V|/\varphi(q)\le2Tq/(\pi\varphi(q))\le2TL$。合并第 3 节得到
$$
 \|S-H\|_\infty\le340Y^{3/4}L.
$$
由核弧不交，$\|H\|_2^2\le Y\sum_{q\le T}1/\varphi(q)\le2YL$。圆周 Parseval 给 $\|S\|_2^2\le L\psi(Y)\le2YL$。此处用 Schoenfeld (6.2)，$|\psi(Y)-Y|<\sqrt Y L^2/(8\pi)$，适用范围 $Y\ge73.2$。[Schoenfeld，定理 10](https://doi.org/10.1090/S0025-5718-1976-0457374-X)

按分母分组并把 $V^2$ 的积分延长到实线，傅里叶反演给
$$
 \left|\widehat{H^2}(k)-(f*f)(k)\sum_{q\le T} A_q\right|
 \le\sum_{q\le T}\frac1{\varphi(q)}\,\frac{4qT}{\pi^2}
 <2T^2\le Y/32 .
$$
积分尾界来自 $|V(\beta)|^2\le1/(\pi\beta)^2$。对 $k/Y\in[1/2,1]$，两个平台区间 $[Y/8,3Y/4]$ 和 $k-[Y/8,3Y/4]$ 的交长至少 $Y/4$（两端分别为 $Y/4,Y/2$，交长在中间先增后减）。由 (5)，$\Re\widehat{H^2}(k)\ge3Y/32$。

真素数幂 $p^j\le Y$（$j\ge2$）至多 $\sqrt Y+(L/\log2)Y^{1/3}\le2\sqrt Y$ 个。这里 $e^{L/6}/L$ 在 $L\ge40$ 递增。若偶数 $k$ 没有两素数表示，每对有序加数中至少一个是真素数幂，因而
$$
 0\le\widehat{S^2}(k)\le4\sqrt Y L^2\le Y/32 .
$$
最后一步来自 $128L^2\le e^{L/2}$ 于 $L\ge40$。每个例外至少贡献 $(Y/16)^2$。由 Bessel 及 $|S^2-H^2|=|S-H||S+H|$，
$$
 E_{\mathbb P}(Y)-E_{\mathbb P}(Y/2)
 \le256\cdot8\cdot340^2\sqrt Y L^3=236\,748\,800\sqrt Y L^3 .
$$
对 $Y=X/2^j\ge Y_*$ 求和，其余偶数在已发表有限验证的范围内。几何因子为 $(1-2^{-1/2})^{-1}=2+\sqrt2$。这一组简单参数给出的常数是 $810\,000\,000$。

### 5a　三参数优化及 H1 的最终常数

令 $L_*=\log(4\cdot10^{18})$，取 $\pi_-=3.14,\ \pi_+=22/7$。在第 1 节的构造中，将指示函数的区间改为 $[1/8-2r,3/4+2r]$。平台仍是 $[1/8,3/4]$。支撑端点为 $x_0=1/8-4r,\ x_1=3/4+4r$。写 $s_0=x_1-x_0$，$v_0=\frac12\log(x_1/x_0)$。导数范数分别为 $\|w'\|_1=2,\ \|w'\|_\infty\le1/(2r),\ \|w''\|_1\le2/r$。用 $v=\log(x/(Y\sqrt{x_0x_1}))$ 中心化，则 $|v|\le v_0$。取 $T=\lfloor h\sqrt Y\rfloor$、$h_-=h-1/(2\cdot10^9)$，有 $h_-\sqrt Y\le T\le h\sqrt Y$。下式保留第 3 节各不等式中的实际因子：
$$
 b=\tfrac12+x_1/(2r),\quad B=b+2\pi_+ x_1Y|\beta|,\quad
 Q=bh+2\pi_+x_1/h_-,\quad
 P_s=4\pi_+s_0(1+1/b)^2\big(2+v_0^2+(v_0+1/b)^2\big).
$$
确实，$qB\le Q\sqrt Y$，$q(B+5)\le(Q+5h)\sqrt Y$；$|F'|\le B\sqrt z$，$\int_{\rm supp}z\,dv=s_0$。四个 Plancherel 积分加权之和至多为 $2\pi_+s_0[2+v_0^2+(v_0+1/b)^2]$。单位区间的采样再乘 $2(1+1/b)^2$，故采样平方和至多为 $P_s$。

把 (1) 的直线改为 $3/2\le\sigma\le2$。写 $D=(\sigma-\frac12)+1/(4(\sigma-\frac12))$。每个单位区间的零点对中心的核至少为 $1/D$。令
$$
 J_\sigma=\sum_{p^k\le32}\frac{\log p}{p^{k\sigma}}
     +32^{1-\sigma}\left(\frac{\log64}{\sigma-1}+\frac1{(\sigma-1)^2}\right),\qquad
 A=D\big(1/\sigma+1/(\sigma-1)+1+J_\sigma-\tfrac12\log\pi_-\big).
$$
欧拉乘积尾从 33 起以 $\int_{32}^\infty\log(2x)x^{-\sigma}dx$ 控制，每一项在前一个单位区间上被积函数都足够大。对 $z=(\sigma+a+it)/2$，$\Re z\ge3/4$。取 $m=\lceil|t|+3\rceil$，digamma 级数从 $m$ 起的尾绝对值至多为 $4|z-1|/(3m)\le1$；前部实部至多 $1+\log m$。这给出 $b_j\le A+(D/2)\log(d(|j|+5))$。置
$$
 b_0=D/4+\big(A+(D/2)\log(Q+5h)\big)/L_*,
 \quad b_1=D\log2/(2L_*),\qquad
 P_z=3b_0^2+6(b_0^2+4b_0b_1+6b_1^2).
$$
在第 $k$ 个二进段使用 $b_j\le (b_0+k b_1)L$；所有格点候选均有 $B>2$。由第 3 节同一求和，零点计数的加权平方和至多为 $P_z BL^2$。因此 (4) 中的 40 可换成 $\sqrt{P_sP_z}$。公式 (3) 的余项仍小于 32，因为各候选都有 $x_0\ge1/16$。补回非本原项以及核弧外的主项，归一化到 $Y^{3/4}L$ 后，合计至多
$$
 (32+4L^2)e^{-L/2}/L+2e^{-L/4}\le 0.0001 .
$$
这两项从 $L_*$ 起递减。因此 $\|S-H\|_\infty/(Y^{3/4}L)\le U=\sqrt{P_sP_zQ}+0.0001$。

由 Schoenfeld 的界，$\|S\|_2^2\le1.0001YL$。由 $h\le1/5<1/e$，$\|H\|_2^2\le3s_0Y(1+\log T)\le1.5s_0YL$。故 $\|S+H\|_2^2/(YL)\le M=(\sqrt{1.0001}+\sqrt{1.5s_0})^2$。每个例外在第 5 节的傅里叶系数差至少为 $gY$，其中
$$
 g=\tfrac14(1-20 e^{-L_*/8}/\sqrt{h_-})
          -(12/\pi_-^2)h^2-4L_*^2 e^{-L_*/2}.
$$
三项分别来自 (5) 的相对尾界、延长 $V^2$ 积分的尾界，以及真素数幂的绝对权。各误差在 $Y_*$ 处达到所用上界。只要 $g>0$，同一 Bessel 证明即给全局常数 $(2+\sqrt2)MU^2/g^2$。

程序比较 $1/r\in\{64,96,128,160,180,192,224\}$、$h\in\{1/8,3/20,1/6,9/50,1/5\}$、$\sigma\in\{3/2,8/5,13/8,7/4,2\}$ 的全部 175 组。每组均满足 $g>0$。区间比较得最小组为 $r=1/180,\ h=1/6,\ \sigma=13/8$。该组有 $P_s<35.174$、$P_z<2.787$、$U<63.22615$、$M<4.00853$、$g>0.15827372$。以未截短的各项复算，段常数小于 $639677.219$，全局常数小于 $2183994.635$。向上取整给出 H1 的 $2\,183\,995$；也可以使用便于记忆的 $2.2\cdot10^6$。这里的参数最小性只涉及所列格点和上述不等式。

## H2　陈氏筛的阈值及其优化范围

**存在性定理。** 设
$$
 S_{24}=\log24+0.27+\frac1{2\cdot24^2},\qquad
 \lambda_* =\frac{e S_{24}}{7/2}\exp\!\left(\frac5{7/2}\right).
 \tag{6}
$$
在本文的狄利克雷 GRH 输入下，每个满足 $\log\log N\ge\lambda_*$ 的偶数都有 $N=p+P_2$ 表示，$P_2>1$ 有至多两个素因子，按重数计。$11.177134684097<\lambda_*<11.177134684098$，故可以使用向上舍入值 $11.177135$。对应的 $\log_{10} T$ 在 $(31042.181088,31042.181089)$ 内。第 8–12 节给出独立推导。变化最大的步骤是对小素数作截断容斥。第 12 节另给一个真正随 $t$ 变化且在部分区间低于 $1/2$ 的权函数。

**最小值的含义。** 式 (6) 是第 13 节所列证书族的最小起点。该族允许连续变化的 $a,b,B,\rho$，固定三素数换筛项的系数为 $1/2$。证明包括排除更小起点的区间证书。若允许重新设计换筛项、改变筛函数界或改用另一种 Chen/Cai/Wu 恒等式，就改变了目标函数。GRH 本身没有定义这些方法共同的“最优权阈值”。本文给出了这类更广问题的充分上界。

### 6　2024 年期刊版的误差预算

Bordignon–Starichkova 在 §5.4 取 $z=N^{1/8}$、$y=N^{1/3}$、$u=1000$、$A=10$、三个水平损失 $\delta=0.001$、矩形步长 $h=10^{-20}$。期刊版定理 3 的系数是 $0.004$，起点为 $\log\log N>14$。2022 年预印本的参数和起点不同。期刊公开页面给出最终定理；下列逐项复算采用 Hubbard v4 附录 A、D 及其公开源码对期刊页码和括号的转录。附录 B 指出，期刊所印 $U_N$ 与局部乘积的极限有因子 2 的归一化差异。这里的六项使用同一个正因子 $U_N N/(\log N)^2$，第 8 节起的独立证明直接保留有限乘积。[2024 年期刊版](https://doi.org/10.1007/s11139-024-00866-x)　[2022 年预印本](https://arxiv.org/abs/2211.08844)　[Hubbard 的转录和假设范围](https://hexagonmath.org/pdf/2610.00560v4)　[可逐式比对的源码](https://github.com/sthubbar/lean-lab-preprints/blob/2fdf0dc/LeanLab/BS2022GRH/ChenThresholdGRH.lean)

令 $L_2=\log X_2$，$s=4-8\delta$，$v=1/2-\delta$，$g=e^{\gamma_E}$。期刊式 (19)、(21)、(25) 共同要求
$$
 L_2\ge (A+1)/\delta,\qquad \delta L_2-(A+1)\log L_2\ge u.             \tag{7}
$$
其来源是小素数乘积 $Q\le e^u$ 占用了分布水平，即 $Q N^{1/2-\delta}\le\sqrt N/L_2^{A+1}$ 在起点的充分条件。最后一个不等式在 $L_2>11000$ 严格递增。其等号给出 $13.958347614070<\log L_2<13.958347614071$。取 $\log L_2=14$ 时左边减 $u$ 还有 $48.604284164776\ldots$。同时 $L_2/8>150000$（引理 7 要求 $>2753$），$L_2/48-(34/3)\log L_2>24000>\log(0.44)$，$L_2>48(A+4/3)$。这定位了**固定期刊参数时**限制起点的条件。

取 $e_0=1/5235$、$C_1=113,C_2=114$，把换筛体积用 $c=0.363084$ 向上估计。置 $h_0=1.00005$。下表直接列出带 Chen 权重之后的有符号系数。

| 项 | 表达式 | 系数，显示到小数点后六位 |
|---|---|---:|
| 下筛主项 | $16g\log(s-1)/s$ | $+7.823456$ |
| 下筛误差 | $-24e_0 C_2 e^{8\delta-2}/s$ | $-0.017861$ |
| 中段素数主项 | $-h_0 g\log(6(3-8\delta)/(3-18\delta))/v$ | $-6.407567$ |
| 中段上筛误差 | $-4h_0\log(8/3)e_0 C_1$ | $-0.084691$ |
| 三素数换筛主项 | $-g c/v$ | $-1.295950$ |
| 换筛中的线性筛误差 | $-3e_0 C_1 c/2$ | $-0.011756$ |

六项和在 $[0.00563131,0.00563139]$ 内。最大一项显式**线性筛**损失来自中段上筛。直接的三素数**分布余项**在相同单位下小于 $1.41\cdot10^{-16}$。$u$ 又通过期刊式 (6) 控制 $e_0$；缩小 $u$ 会使表中三项线性筛损失增大。这解释了式 (7) 和正余量之间的制约。仅靠逐模 GRH 常数或一个未指定的对数幂，推不出 $14$。

为复核小项，以下给出程序实际执行的包络。令 $L=L_2=e^{14}$、$Y=e^{L/3}$、$k=8(1/6-\delta)$、$j=\log(1+h)/2$、$\lambda_\pm=1\pm0.62L e^{-L/16}$、$T_w=(e^{-\gamma_E} C_{\rm twin})^{-1}\le4$、$0\le c_G\le1$，其中 $C_{\rm twin}=\prod_{p>2}(1-(p-1)^{-2})\ge1/2$。后三个完整括号的贡献是
$$
\begin{aligned}
 P_5={}& 8\lambda_-\frac{2g\log(s-1)-3e_0 C_2e^{8\delta-2}}s
          -\frac{T_wc_G}{\lambda_-L^8},\\
 P_6={}&-4\left[\frac{h_0\lambda_+}{1-e^{-L/8}}
  \left(\frac g4\left(\frac{\log(6(3-8\delta)/(3-18\delta))}{v}
                       +\frac{512}{kL^2}\right)
       +\left(\log(8/3)+64/L^2\right)e_0 C_1\right)
   +\frac{c_GT_w(0.50007+1/L)}{8L^7}
   +\frac{\lambda_+(2g/k+e_0 C_1)c_G}{L^9}\right],\\
 P_7={}&-\tfrac12(1+0.06L e^{-L/6})(2g/v+3e_0C_1)(1+h)J\!
 \left[c+36/L^2+(\log(8/3)+64/L^2)\!
 \left(\frac{j}{(L/3)^2-j^2}+27/L^2\right)\right]-R_7,\\
 R_7={}&\frac{T_w(1+h)}{2\log(1+h)L^6}
  \left[0.053\bar m(1+h)^{-1/2}+0.08e^{-L/8}L^{11}\right].
\end{aligned}
$$
$J=(\log Y)(\operatorname{li}(Y)+\sqrt Y\log Y/(8\pi))/Y$。令 $v_0=L/3$，把 $\int_{v_0/2}^{v_0}e^t/t\,dt$ 分部积分两次；余积分至多 $16e^{v_0}/v_0^3$。用 Schoenfeld 的素数计数界和 Rosser–Schoenfeld (3.2) 控制下端 $\operatorname{li}(e^{v_0/2})\le4 e^{v_0/2}/v_0$，得到 $1+1/v_0-1/v_0^2\le J\le1+1/v_0+18/v_0^2$。令 $w=e^{L/8}$。程序将 $N,w,2w$ 代入引理 3 的 $q_G$，三值均在 $(0.15,1)$。再代入 $c_G(N)=0.608(0.02+q_G(N))+0.85/(\sqrt N\log L)$，得 $0<c_G<1$。对式 (31) 用 $M_\varphi(e^t)\le1+1.333/t+2.44e^{-t/2}/t$。其两个自变量的对数分别为 $L/2-11\log L$ 和 $((\log w)/2-\log(2\log2\,q_G(w)\log w))/3$，都超过 100，所以 $M_\varphi,M_{\varphi_0}<2$。在式 (31) 的内括号中，去掉大于 1 的对数分母，保留共同因子 $L^{12}w^{-1/6}$。除 $2/\log2$ 外的三组系数分别小于 6、5、20，和小于 100。故 $\bar m\le4(2/\log2+100L^{12}e^{-L/48})<40$。单位、平方及引理 9 的损失按同一单位至多 $20L^2 e^{-L/8}$。程序得完整保守括号在 $[0.005628047,0.005628125]$，超过 $0.004$。这里的区间包住**指定上界代入后的表达式**，真实表示数另有剩余余量。[逐模函数的逐项公式](https://github.com/sthubbar/lean-lab-preprints/blob/2fdf0dc/LeanLab/BS2022GRH/Constants.lean#L39-L43)

程序用整数筛从 $1000$ 加到 $2\cdot10^7$（右端开），逐项包住 $10^{23}/p^2$。剩余 $p\ge H$ 的和由 Rosser–Schoenfeld (3.6) 分部求和，以 $2.51012/(H\log H)$ 为界。代入 $\exp(1.131\cdot10^{-7}+(1000/998+0.501)\sum_{p\ge1000}p^{-2})-1$，上端严格小于 $1/5235$。这项检验只使用期刊规定的大筛终点。若要求两个端点都自由，取 $w=p=1009$、$z\downarrow p$ 自右趋近，局部积趋于 $1+1/1007$，比 $1+1/5235$ 大。第 8 节将另外证明对两个端点一致的筛维数界。

### 7　权函数及待估的三个和

以下重新写 $L=\log N$，$z=N^a$，$y=N^b$。设 $0.09\le a\le0.125$，$1/3\le b\le0.36$。取 $\mathcal A=\{N-p:p<N,\ p\nmid N\}$，其中 $p$ 为素数。$\mathcal P$ 由不整除 $N$ 的素数组成。$S(\mathcal C,v)$ 表示筛掉 $\mathcal P$ 中小于 $v$ 的素因子后的质量。$\mathcal A_q$ 保留 $q\mid m$ 的项。中段指 $z\le q<y$。对平方自由的粗数 $m<N$，令
$$
 W(m)=1-\sum_{\substack{q\mid m,\ q\ {\rm prime}\\z\le q<y}}\rho(\log q/L)
       -\tfrac12\mathbf1_{m=q_1q_2q_3,\ z\le q_1<y\le q_2\le q_3}.
 \tag{8}
$$
将连续函数 $\rho$ 限制为非负，并要求它在整个实数因子指数单形上给下权。若恰有一个中段因子和两个大因子，要求 $\rho(t)\ge1/2$ 当 $t+2b<1$。若有两个中段因子和一个大因子，要求 $\rho(t)+\rho(v)\ge1$ 当 $t+v+b<1$。若有三个中段因子，要求 $\rho(t)+\rho(v)+\rho(w)\ge1$ 当 $t+v+w<1$。连续性给出可达边界上的非严格极限。三个大因子之积至少为 $N$，故条件充分。把 $\rho$ 截到上界 1 后仍满足条件且只减少扣项，所以优化可以取 $0\le\rho\le1$。

把 $[z,y)$ 分成首端为 $Z=z(1+\eta)^j$、末端为 $Y=\min(y,(1+\eta)Z)$ 的左闭右开区间，$\eta=10^{-5}$。构造多重集 $\mathcal B_j$，元素为 $N-pn$，其中 $Z\le p<Y$ 为素数，$n\le N/Z$ 可写成 $q_2q_3$，且 $y\le q_2\le q_3$。每个 $n$ 只计一次。用正整数序列的筛定理时，可以将整个矩形的元素平移一个足够大的筛素数乘积的倍数，这保留所有筛除关系。允许矩形包含 $pn\ge N$ 只扩大上界。每个实际乘积有唯一的中段因子和有序约定下唯一的大因子对，所以总矩形质量至多 $(1+\eta)N<2N$。真换筛项中 $N-q_1q_2q_3$ 为小于 $y$ 的素数时至多损失 $y$ 项。对不平方自由的粗数，平方因子错误至多 $\sum_{n\ge\lceil z\rceil} N/n^2\le N/(z-1)$。合并权 (8)，得
$$
 \#\{N=p+P_2,\ P_2>1\}
 \ge S(\mathcal A,z)-\sum_{z\le q<y,\ q\nmid N}\rho(\log q/L)S(\mathcal A_q,z)
 -\tfrac12\sum_j S(\mathcal B_j,y)-1-y-N/(z-1).                        \tag{9}
$$
第一项中的 $m=1$ 至多计一次。本论证也可以从左端只计平方自由的 $P_2$。

### 8　把预筛代价从一个素数乘积改为截断容斥的水平

令 $g(d)=1/\varphi(d)$，只对来自 $\mathcal P$ 的无平方因子整数使用它，并记 $V(w)=\prod_{p<w,\ p\nmid N}(1-g(p))$。下列外部输入都有明确的常数。

- Schoenfeld 的 RH 界 $|\vartheta(x)-x|\le\sqrt x\log^2 x/(8\pi)$ 用在 $x\ge e^{19}>599$。端点的左极限也满足同一界。[Schoenfeld，定理 10](https://doi.org/10.1090/S0025-5718-1976-0457374-X)
- Rosser–Schoenfeld (3.2)、(3.5)、(3.18)、(3.29) 分别给出素数计数上下界、素数倒数和上界、Mertens 乘积上界。[论文](https://doi.org/10.1215/ijm/1255631807)
- 对 $x\ge4\cdot10^{18}$，$3\le d\le\sqrt x$，$(c,d)=1$，使用 $|\pi(x;d,c)-\operatorname{li}(x)/\varphi(d)|\le\sqrt x\log x$。Bordignon–Starichkova 引理 3 从 Ernvall-Hytönen–Palojärvi 定理 1 得到更小的 $0.640$。普通 $\pi$ 用 Schoenfeld 的 $1/(8\pi)$ 界。[显式 GRH 素数计数期刊版](https://doi.org/10.1090/mcom/3691)　[取 $d\le\sqrt x$ 后的常数](https://arxiv.org/pdf/2211.08844)
- 线性筛使用 Bordignon–Johnston–Starichkova 定理 6、表 1 的 $1/2000$ 行。对更小的 $\epsilon$，可用 $C_1\le109,C_2\le110$。误差乘子 $e^2 h(s)\le1$。此处取该定理中的例外素数集合为空，筛素数只从 $u$ 起。[期刊版](https://doi.org/10.1142/S1793042125501192)　[定理、表及单调性](https://arxiv.org/pdf/2207.09452)
- 对长 $M$ 的系数串 $c_n$，乘法大筛给 $\sum_{r\le Q}(r/\varphi(r))\sum_{\chi\bmod r}^{*}|\sum c_n\chi(n)|^2\le (M+Q^2)\sum|c_n|^2$，星号只含本原特征。[原始大筛](https://doi.org/10.1112/S0025579300004708)　[乘法形式的明确陈述](https://doi.org/10.1112/S0010437X2500747X)

对 $e^{19}\le x\le x'$，用 $1/(t\log t)$ 对 $d\vartheta(t)$ 分部求和，得到任一开闭端点约定下
$$
 \left|\sum_{x\le p<x'}1/p-\log(\log x'/\log x)\right|
 \le A(\log x),\qquad A(v)=\frac{4v+6}{24e^{v/2}}.                      \tag{10}
$$
两个边界各至多 $(\log x)/(8\pi\sqrt x)$，积分误差至多 $\int_x^\infty (\log t+1)t^{-3/2}dt/(8\pi)=2(\log x+3)/(8\pi\sqrt x)$。用 $8\pi>24$。单点闭区间同样成立。令 $u=e^\ell$，$19\le\ell\le30$。因 $\log((p-1)/(p-2))-1/p\le2/[p(p-2)]$，所有 $p\ge u$ 的附加和至多 $3/(u-2)$（用所有整数和积分比较）。故对任意两个端点 $1<w<v$，
$$
 \prod_{w\le p<v,\ p\ge u,\ p\nmid N}(1-g(p))^{-1}
 \le (1+\epsilon_\ell)\frac{\log v}{\log w},
 \quad \epsilon_\ell=\exp\big(A(\ell)+3/(u-2)\big)-1<1/2000.
 \tag{11}
$$
若 $w<u$，用 $\max(w,u)$ 起算；若 $v\le u$，积为 1。由 (3.18) 及 $\sum_{n\ge3}1/[n(n-1)]=1/2$ 抵消被去掉的 $p=2$，得
$$
 \sum_{p<u,\ p\nmid N}g(p)\le S_\ell:=\log\ell+0.27+1/(2\ell^2).
$$
程序用 (3.17) 在 $x=10000$ 和素数表独立证出这里的 Mertens 常数小于 $0.27$。

设 $L\ge L_0=e^\lambda\ge50000$。对指定 $\kappa,K$，取
$$
 m=2\lceil\kappa\log L/2\rceil,\quad
 P=\kappa\log(\kappa\lambda/(e S_\ell)),\quad
 B\ge K+\kappa\ell+2\ell/\lambda,\quad
 D=\sqrt N/L^B,\quad H=\sqrt N/L^K .                                      \tag{12}
$$
我们使用的证书要求 $P\ge5$，于是 $Du^m\le H$，且
$\Delta=S_\ell^m/m!\le(eS_\ell/m)^m\le L^{-P}\le L^{-5}$。
这里 $m!\ge(m/e)^m$ 来自 $\sum\log j\ge\int_1^m\log t\,dt$。$P\ge5$ 是本证书的精度选择。

具体证明截断后的筛不等式。设一个非负有限序列满足 $|\mathcal C_d|=M_0 g(d)+r(d)$。用星号表示筛掉全部 $p<u$ 后的序列，以 $V_s=V(u)$、$V_m=V(v)/V_s$ 表示两段局部积。对只含 $u\le p<v$ 的 $d$，Bonferroni 的相邻 $m-1,m$ 阶截断给
$$
 \big||\mathcal C_d^*|-M_0g(d)V_s\big|
 \le M_0g(d)\Delta+R_d,\qquad
 R_d=\sum_{h\mid\prod_{p<u,p\nmid N}p,\,\omega(h)\le m}|r(dh)|.
$$
理由是独立乘积的两个相邻截断之差至多 $S_\ell^m/m!$；同样的逐元素容斥夹住真实计数。对 $\mathcal C^*$ 用定理 6，中心为 $|\mathcal C^*|g(d)$。因小、中两组素数不交，$dh$ 的拆分唯一，故 $\sum_{d<D'}R_d\le\sum_{n\le D'u^m}^{\flat}|r(n)|$。上标 $\flat$ 只取对应筛素数的平方自由乘积。由第 5 节 $\sum_{d<D'}g(d)\le3L$，下列余量同时适用于下筛和上筛：
$$
 \mathcal R(\mathcal C,D')=10L\left(M_0\Delta+\sum_{n\le D'u^m}^{\flat}|r(n)|\right).           \tag{13}
$$
确切地，把 $|\mathcal C^*|$ 换成 $M_0 V_s$，主项损失至多 $5(M_0\Delta+R_1)$（$F+110\epsilon_\ell<5$）；再把每个实际模数中心换回，损失至多 $6LM_0\Delta+\sum R_d+3LR_1$。于是可用主项 $M_0 V(v)(f(s)-110\epsilon_\ell)$ 或 $M_0 V(v)(F(s)+110\epsilon_\ell)$，分别减、加 (13)。$s=\log D'/\log v$；下筛须 $s\ge2$，上筛须 $s\ge1$。这种截断仍筛掉全部小素数。它用 $u^m$ 控制模数，免去了期刊条件 (7) 中的 $e^u$。

### 9　逐模余项与换筛双线性余项

对 $\mathcal A$ 取 $M=\pi(N)$。在不整除 $N$ 的筛素数所成的平方自由 $d\le H$ 上，$|r(d)|\le3\sqrt N L$。确实，其元素来自 $p\equiv N\pmod d$，删去 $p\mid N$ 至多 $L/\log2$ 项。第 8 节两个素数计数界给余下误差。$d=1$ 直接计数，$d=2$ 不出现。对 $\mathcal A_q$ 取 $M_q=M/(q-1)$、水平 $D/q$，余项恰为 $r(qd)$。$d$ 的素因子全部小于 $z$，故合计每个模数至多一次。两组分布余项之和至多 $6H\sqrt N L$。另有 $\sum M_q\le 2M$，这是 (10) 在 $[z,y)$、$1/(q-1)\le(1+1/(z-1))/q$ 及 $\log(b/a)\le\log4$ 的结果。

现对一个换筛矩形记 $M'=N/Z$，$M_j=|\mathcal B_j|$，$c_n=\mathbf1_{n=q_2q_3,\ y\le q_2\le q_3}$，所以 $0\le c_n\le1$，$N^a\le Y\le M'$ 且 $M'Y\le2N$。令 $r_j(d)=|(\mathcal B_j)_d|-M_j/\varphi(d)$。只取 $d\le H$，平方自由、$(d,N)=1$、其素因子小于 $y$。特征正交中，主特征只留下 $(np,d)=1$ 的项。$n$ 的素因子至少为 $y$，故损失至多 $M'\omega(d)/\varphi(d)$。其总和至多 $6NL^2/z$。

非主特征按本原导子 $r>1$ 分组，写 $d=rs$。因 $d$ 平方自由，$1/\varphi(d)=1/(\varphi(r)\varphi(s))$。对固定 $s$，两系数串再乘 $\mathbf1_{(n,s)=1}$、$\mathbf1_{(p,s)=1}$，与 $r$ 无关。用绝对值去掉相位 $\overline\chi(N)$ 后可以扩大 $r,s$ 的求和集合。取 $R_0=N^{a/8}$。

1. 若 $r<R_0$，则 $r\le\sqrt Z$ 且 $Z\ge e^{4500}$。对 $[Z,Y)$ 的两端分别使用第 8 节的逐模素数计数界，再对约化剩余类求和。本原非主特征使 $\operatorname{li}$ 主项消失。去掉 $p\mid s$ 至多再损失 $2L$。从而素数特征和至多 $4r\sqrt Y L$，另一串至多 $M'$。本原特征数不超过 $\varphi(r)$。对 $r$ 求和再用 $\sum_{s\le H}1/\varphi(s)\le3L$，得至多 $12R_0^2 M'\sqrt Y L^2\le24NL^2 N^{-a/4}$。
2. 若 $r\ge R_0$，按 $R\le r<2R$、$R=2^jR_0\le H$ 分段。对固定 $s$，Cauchy–Schwarz 和乘法大筛给出上界
   $$
    \frac{\sqrt{M'Y}}{R\varphi(s)}\sqrt{(M'+4R^2)(Y+4R^2)}
    \le \frac{M'Y/R+2M'\sqrt Y+2Y\sqrt{M'}+4R\sqrt{M'Y}}{\varphi(s)}.
   $$
   两个系数串的平方模和分别至多 $M'$ 和 $Y$。在方根中，筛长取实际整数长度，不超过所写的实数上界。括号中第一项至多 $2N/R_0$；中间两项合计至多 $8N N^{-a/2}$；末项至多 $6N/L^K$。段数小于 $L$。对 $s$ 和段求和至多 $48NL^2(N^{-a/8}+L^{-K})$。

加上主特征损失，一个矩形的 $\sum^{\flat}|r_j(d)|$ 至多 $100NL^2(N^{-a/8}+L^{-K})$。矩形数 $\lceil (b-a)L/\log(1+\eta)\rceil\le2\cdot10^5 L$。故
$$
 \sum_j\sum_{d\le H}^{\flat}|r_j(d)|
 \le2\cdot10^7 NL^3(N^{-a/8}+L^{-K}).                                  \tag{14}
$$
这一估计控制真正的乘积同余 $pn\equiv N\pmod d$。不能把它替换成对单个素数的逐模估计。

用 $2e^{\gamma_E}MV(z)$ 归一化 (9)。由 (3.5)、(3.29) 及第 4 节的望远镜乘积，$M\ge N/L$，$V(z)\ge\prod_{p<z}(1-1/p)>1/(4L)$。由 (13)，三组截断损失的分子至多 $10L\Delta(M+2M+2N)\le30LN\Delta$，这里 $M\le2N/L$。用 (14) 控制其余误差。$1+y+N/(z-1)\le4N e^{-aL}$。以下余量覆盖全部这些归一化误差，并预留 $10^{-24}$ 给第 10 节的分部求和：
$$
 R(L,a,K)=200/L^2+10^9 L^6(e^{-aL/8}+L^{-K})+10^{-24}.                 \tag{15}
$$
确实，截断项至多 $120L^3\Delta$；普通分布余项至多 $240L^{4-K}$；矩形余项至多 $8\cdot10^8 L^6(e^{-aL/8}+L^{-K})$。对于 $L\ge50000,a\ge0.09,K\ge9$，(15) 递减，故可在起点一次计算。

### 10　有限起点的筛函数与换筛体积

取 $\theta=1/2-B\lambda/e^\lambda$，要求 $\theta\ge0.46$、$\theta-b\ge a$。对一切 $L\ge L_0$ 有 $D\ge N^\theta$。各次可以主动降低水平以使用以下函数：
$$
 l(s)=\frac{\log(s'-1)}{s'},\quad s'=\min(s,4.5),\qquad
 U(s)=\frac{1+(s''-3)_+^2/4}{s''},\quad s''=\min(s,3.6),\quad
 d_\ell=110\epsilon_\ell/3.5.                                          \tag{16}
$$
这是以 $2e^{\gamma_E}$ 归一化后的函数。下筛 $s\ge2$，上筛 $s\ge1$。事实上，$(s f(s))'=F(s-1)$，$F(v)\ge2e^{\gamma_E}/v$ 给 $f(s)/(2e^{\gamma_E})\ge\log(s-1)/s$。当 $1\le s\le3$ 时 $F(s)=2e^{\gamma_E}/s$；当 $3\le s\le3.6$ 时其分子的相对增量为 $\int_3^s\log(v-2)/(v-1)dv\le(s-3)^2/4$。使用小于原水平的截断点即可在两个封顶值处保持有效。$l$ 递增至封顶处，$U$ 递减至封顶处。前者由 $4.5/3.5>\log3.5$，后者由 $3.6^2<13$ 得到。程序验证 $2e^{\gamma_E}>3.5$。故下筛归一化至少给 $l(\theta/a)-d_\ell$。

中段的权密度为 $h(t)=U((\theta-t)/a)+d_\ell$。为容许任意连续 $\rho$，定义其可用上界
$$
 \mathcal M(\rho)=
 \inf_{1\ge H_0\ge\rho,\ H_0\in C\cap BV}
 \left\{\int_a^b H_0(t)h(t)\frac{dt}{t}
                      +10^{-27}\operatorname{Var}_{[a,b]}H_0\right\}.     \tag{17}
$$
$C\cap BV$ 表示连续且有界变差的函数，常数 1 永远可用。任一子区间上，(10) 估计 $\sum 1/q$ 对 $dt/t$ 的差不超过 $10^{-30}$，因为 $aL\ge4500$。改用 $1/(q-1)$ 的总改变量小于 $3/(z-1)$。$0<h<1.1$ 且变差小于 1，所以分部求和的误差不超过 $10^{-24}+10^{-27}\operatorname{Var}H_0$。于是每个可用上界均控制 (9) 的中段主项。常权时 (17) 恰等于显示的积分。对仿射权可代入该仿射函数作为 $H_0$，其总变差等于斜率绝对值乘以 $b-a$。

逐个估计换筛矩形的总质量。把 (10) 用于 $[z,y)$ 且扣除至多 $1/a$ 个整除 $N$ 的素数，得
$$
 V(y)/V(z)\le (a/b)\exp(A(aL)+1/(az))<(a/b)(1+10^{-28}).
$$
若 $t=\log q_1/L$、$v=\log q_2/L$，外扩矩形内 $q_3\le(1+\eta)N/(q_1q_2)$，且 $q_3\ge q_2$。令 $\sigma=\log(1+\eta)/L$，则 $b\le v\le(1+\sigma-t)/2$。在区间非空时，用 (3.2) 估计 $q_3$ 的个数，上端至少为 $y$，结果至多
$$
 1.001(1+\eta)\frac NL\frac1{q_1q_2(1-t-v)} .
$$
固定 $t$，对 $q_2$ 的倒数和用 (10) 分部求和；权 $1/(1-t-v)$ 递增且小于 4，误差至多 $8\cdot10^{-30}$。积分上限为 $(1+\sigma-t)/2$ 时，原函数为 $(1-t)^{-1}\log(v/(1-t-v))$。故内层至多
$$
 \frac{[\log((1-t-b)/b)]_+}{1-t}+7\sigma+8\cdot10^{-30}.
$$
这里 $\log((1-t+\sigma)/(1-t-\sigma))<4\sigma$ 且 $1-t\ge0.64$。外层主函数在 $[a,b]$ 非负递减：分子为正处，分子的对数值小于 1，而 $(1-t)/(1-t-b)>1$。再次分部求和，$\sum_{q_1}1/q_1<2$；$14\sigma<3\cdot10^{-9}$。得到
$$
 c(a,b)=\int_a^{1-2b}\frac{\log((1-t-b)/b)}{t(1-t)}\,dt,\qquad
 \frac{\sum M_j}{M}\frac{V(y)}{V(z)}
 \le 1.0012\,(a/b)\big(c(a,b)+10^{-8}\big).                            \tag{18}
$$
上端 $1-2b\le b$，参数范围内它大于 $a$。这给出有限起点的换筛体积。相应上筛参数为 $\theta/b\in[1,2]$，故归一化的换筛成本至多
$$
 \mathcal B=\frac{1.0012}{2}a\left(\theta^{-1}+d_\ell/b\right)
                                  (c(a,b)+10^{-8}).                      \tag{19}
$$

### 11　完整充分判据及连续权的优化

合并 (9)、(13)–(19)，充分判据为
$$
 J=l(\theta/a)-d_\ell-\mathcal M(\rho)-\mathcal B-R(e^\lambda,a,K)>0.
 \tag{20}
$$
除去 $R$ 中预留的分部求和余量后，各项均带有自己的来源。若 (20) 在起点成立，对所有更大的偶数都成立。证明使用单调的余项及可降低到 $N^\theta$ 的水平。

**连续权。** 写 $b_0=1-2b$、$b_1=(1-b)/2$。对 $a\le t\le b_1$，两个趋近 $t$ 的中段因子与一个指数为 $b$ 的因子给 $2\rho(t)\ge1$。令 $m_0=\min_{[b_1,b]}\rho$。对 $a\le v\le b_0$，将 $v$ 与一个取得 $m_0$ 的指数配对，再取一个大因子趋近 $b$，得 $\rho(v)\ge1-m_0$。由 $(b_0+b)+b=1$，所有边界均可由内侧取极限。当 $m_0<1/2$，右端区间每单位质量最多节省 $1/2-m_0$；左端区间每单位质量至少增加同一数值。取中段成本的测度 $h(t)dt/t$。因 $1/5\le h(t)\le1.1$，且
$$
 \tfrac15\log((1-2\cdot0.36)/0.125)>1.1\log(2\cdot0.36/(1-0.36)),
$$
左端质量严格大于右端质量。当 $m_0\ge1/2$，全区间权均至少为 $1/2$。两种情况都给 $\mathcal M(\rho)\ge\mathcal M(1/2)$。故在本换筛恒等式和参数范围内，常数 $1/2$ 已经最优。这个结论控制任意连续函数，未对权函数离散取样。

**第二个截断点。** 常权时对 $b$ 求成本导数。记 $C=1.0012$，
$$
 -b\partial_b c(a,b)=I_b=\frac1{1-b}\log\frac{(1-2b)(1-b-a)}{ab}.
$$
将 $\partial_b(\mathcal M+\mathcal B)$ 除以 $a/(2b\theta)$，下界为
$$
 \frac{\theta}{\theta-b}+\frac{d_\ell\theta}{a}
 -C\left[(1+d_\ell\theta/b)I_b+(d_\ell\theta/b)(c+10^{-8})\right].
$$
此处 $U((\theta-b)/a)\ge a/(\theta-b)$。第一项至少为 3，$\theta/b\le1.5$。$I_b\le\log((2/3-0.09)/0.09)/0.64$，$c\le c(0.09,1/3)<1$，$d_\ell<0.01$。以区间算术代入可知方括号乘 $C$ 小于 3。因此 $b=1/3$ 给最小成本。下筛与中段上筛使用的函数随 $\theta$ 改变时分别单调增加、减少，式 (19) 也随 $\theta$ 减少成本，故最有利的 $B$ 是 (12) 的最小许可值。

### 12　两个阈值见证

取 $\ell=24,\ \kappa=7/2,\ K=9$，$B=K+\kappa\ell+2\ell/\lambda_*$。此时 $P=5$ 精确成立；$B\in(97.294481667854,97.294481667855)$，$\theta\in(0.484785742018,0.484785742019)$。

| 权与截断点 | 下筛 | 中段成本 | 换筛成本上界 | (15) 上界 | (20) 严格下界 |
|---|---:|---:|---:|---:|---:|
| $a=401/4000,\ b=1/3,\ \rho=1/2$ | $>0.2775710652$ | $<0.2265547878$ | $0.050737852$ | $0.000002778$ | $0.0002756489$ |
| $a=1/10,\ b=167/500,\ \rho(t)=1/2+((1-b)/2-t)/1000$ | $>0.2775710652$ | $<0.2272478677$ | $0.050226717$ | $0.000002778$ | $0.0000937031$ |

对一般 $\rho(t)=1/2+c_1((1-b)/2-t)$，在 $0\le\rho\le1$、$c_1\ge0$、$c_1(3b-1)\le1$ 时，式 (8) 的三个条件均成立。对于一中两大，$t<1-2b\le(1-b)/2$。对于两中一大，两中指数和小于 $1-b$。对于三中，权和至少为 $3/2-c_1(3b-1)/2\ge1$。第二行确实给 $t>(1-b)/2$ 的中段素数较小权。两行均独立推出 (6)。相对于期刊阈值，主要节省来自 (12) 的小素数截断。

### 13　最小起点证书及其复算

式 (20) 的证书族取 $L_0\ge50000$、$a\in[9/100,1/8]$、$b\in[1/3,9/25]$、$\theta\ge0.46$、$\theta-b\ge a$，及 (8) 的全部连续可用权。$B$ 在 (12) 的全部实数许可值内变化。程序还比较了以下辅助参数：
$$
 \ell\in\{19,20,\ldots,30\},\quad
 \kappa\in\{7/2,15/4,4,17/4,9/2\},\quad K\in\{9,10,11\}.
$$
固定 $\ell,\kappa,K$ 后，$P$ 随 $\lambda$ 增加，最大许可 $\theta=1/2-((K+\kappa\ell)\lambda+2\ell)e^{-\lambda}$ 也随 $\lambda$ 增加。第 11 节给 $b,\rho$ 的最优值。在 $\lambda_* $ 的左侧，$(\ell,\kappa)=(24,7/2)$ 违反 $P\ge5$。对其他组合，在 $\lambda_*$ 检查 $P$；对每个 $\ell$ 取仍可用的最小 $\kappa$，并取 $K=9$，再把 $R$ 整项设为零。这比左侧任意许可选择都更有利。下面排除该放宽问题的正余量。

把 $[9/100,1/8]$ 二分。对区间 $[a_l,a_r]$，下筛不大于 $l(\theta/a_l)-d_\ell$。中段成本至少为
$$
 \tfrac12\int_{a_r}^{1/3}\big(U((\theta-t)/a_l)+d_\ell\big)\,dt/t.
$$
换筛成本至少为 $0.5006a_l(1/\theta+3d_\ell)(c(a_r,1/3)+10^{-8})$。上界严格为负的区间停止细分；其余区间继续二分。程序以 $4096$ 个最细格作终止保护。所有区间均通过，12 个 $\ell$ 的严格负上界见 JSON。由此，低于 (6) 的起点没有任何许可 $a,b,B,\rho$ 通过 (20)。这一排除只涉及写出的证书，不能给实际陈氏表示数加下限障碍。

**数值积分。** 中段积分可用初等原函数精确求值。在 $s=(\theta-t)/a\le3$ 的部分，对数积分为 $(a/\theta)\log(t/(\theta-t))$。当 $3<s\le3.6$ 时，再加 $(\theta-3a-t)^2/(4at(\theta-t))$ 的积分。置 $c'=\theta-3a$，该被积函数乘 $4a$ 等于 $c'^2/(\theta t)+9a^2/(\theta(\theta-t))-1$。其余部分用常数 $U(3.6)$。仿射权另用 $\int U((\theta-t)/a)dt$，同一分段只产生对数和二次多项式。

对 (18) 使用复合中点公式。被积函数为 $h_1(t)k_1(t)$，其中 $h_1=\log((1-t-b)/b)$，$k_1=1/t+1/(1-t)$。在积分区间上 $|h_1|<1,\ |h_1'|\le3,\ |h_1''|\le9$。因 $t\ge0.09,1-t\ge0.64$，乘积二阶导数的绝对值至多
$$
 2/0.09^3+2/0.64^3+6(1/0.09^2+1/0.64^2)+9(1/0.09+1/0.64)<5000.
$$
长度 $h$、$n$ 个等长格的总误差至多 $5000h^3/(24n^2)$。两个见证取 $n=384$。排除计算缓存 $[a_r,1/8]$ 的后缀积分，对每个后缀分别加上中点误差。所有基本算术、平方根、对数和指数均用 42 位十进制最近舍入并向两端各扩一 ulp。$\gamma_E$ 的区间用 $n=4096$ 的调和和，配以 $H_n-\log n-1/(2n)<\gamma_E<H_n-\log n-1/(2n)+1/(12n^2)$（Euler–Maclaurin 的首个余项界）。程序的 NumPy 搜索只选择待验证参数。最终正余量、连续参数区间排除以及 H1 的常数均用区间或整数算术复算。

在本目录运行：

~~~sh
python3 -B explicit_bounds.py
python3 -B explicit_bounds.py --check
python3 -B explicit_bounds.py --scan 11.18
python3 -B explicit_bounds.py --optimize
~~~

第一条命令重建结果。第二条逐字节比对。第三条搜索指定起点的参数。第四条用浮点搜索独立定位阈值。结果中的最小值由 (6)、(20) 及区间排除证明。
