# Centered Goldbach exceptions under Dirichlet GRH

Let \(E(X;H)\) count the integers \(n\) with \(X<2n\le2X\) for which
there are no primes \(p,p'\) such that \(p+p'=2n\) and
\(|p-n|=|p'-n|\le H\). Equal primes are allowed. All logarithms are natural.

**Theorem.** Assume GRH for every primitive Dirichlet \(L\)-function, including
the Riemann zeta function. Write \(r=\sqrt X,\ L=\log X,\ X_*=4\cdot10^{18}\).
For every real \(X\ge X_*\) and \(rL^3\le H\le X/4\), put
\[
 h=H/2,\qquad T=\left\lfloor\frac{27H}{200r}\right\rfloor .
\]
Then both bounds hold:
\[
 \boxed{E(X;H)\le\frac{243}{10}\frac{X^{3/2}L^3}{H}},\qquad
 E(X;H)\le 19\frac{X^{3/2}L^3}{H}+8\frac{XL}{\sqrt T}.                 \tag{1}
\]
The proof requires no finite Goldbach verification. It estimates the absolute
singular-series tail by \((7+10\log T)\tau(2n)/T\). Averaging this quantity on
each block makes the first inequality possible even for logarithmic \(T\).

* If \(B\ge3\) is real and \(H=rL^B\le X/4\), then
  \(E(X;H)\le(243/10)X/L^{B-3}\). In particular \(B=6\) gives \(X/L^3\)
  with that coefficient. At **every** \(X\ge X_*\), including those for
  which \(rL^6>X/4\), one has \(E(X;rL^6)\le(9/50)X/L\).
* For \(5/8\le\theta\le1\) and **every** \(X\ge X_*\),
  \(E(X;X^\theta)\le(486/5)X^{3/2-\theta}L^3\).
  The coefficient is \(243/10\) in the admissible range of (1). At
  \(\theta=5/8\) the power of \(X\) is \(7/8\). The endpoint
  \(\theta=1\) uses monotonicity in \(H\). More generally, (1) applies
  directly to \(H=\kappa X^\theta\) in its stated range.

The moving phase pivot, the two lattice axes and the averaged tail below
adapt the full-interval Mellin method to Track A's short blocks.
[Track A, §§3.2–3.5](../../tracks/analytic_rh_circle/THEOREMS.md) ·
[Track K, §§2–5](../ExceptionalSetGRH/SHARPENED_H1.md)

## 1. The blocks and the window

Take \(N=\lfloor X/h\rfloor+1\) and edges
\(a_j=\min(X/2+jh/2,X)\), \(0\le j\le N\).
The integer midpoints in the disjoint intervals \((a_j,a_{j+1}]\) cover
\(X/2<n\le X\) exactly. An empty last block contributes zero.
\(N\le X/h+1\le9X/(8h)\). In one block write \(x=(a_j+a_{j+1})/2\).
Then \(X/2\le x\le X\), \(|n-x|\le h/4\), \(h\le X/8\), and \(h/x\le1/4\).

Let \(w(z)=1\) for \(|z|\le1/2\), \(w(z)=2(1-|z|)\) for
\(1/2\le|z|\le1\), and \(w(z)=0\) elsewhere. Define
\[
 f(t)=w((t-x)/h),\quad S(\alpha)=\sum_{m\ge1}\Lambda(m)f(m)e(m\alpha),
 \quad V(\beta)=\int f(t)e(\beta t)\,dt,\qquad e(z)=e^{2\pi iz}.
\]
The support lies in \([x-h,x+h]\subset[3X/8,9X/8]\).
Both positive-weight addends of a pair at \(2n\) are within
\(5h/4\le H\) of \(n\). Also
\[
 \int f=3h/2,\quad \int f^2=4h/3,\quad
 |V(\beta)|\le\min(3h/2,1/(\pi|\beta|)),\quad (f*f)(2n)\ge h.       \tag{2}
\]
The Fourier bound uses variation \(2\). For the convolution, \(w\) is the
indicator of \([-3/4,3/4]\) convolved with uniform probability on
\([-1/4,1/4]\). Let \(Z\) be the sum of two such uniforms. At
\(z=2(n-x)/h\) the overlap divided by \(h\) is
\(\mathbb E(3/2-|z-Z|)_+\). Here \(|z|,|Z|\le1/2\) and
\(\mathbb EZ=0\). Convexity bounds \(\mathbb E|z-Z|\) by its maximum at
the two endpoints, where it is \(1/2\).

Use the exact parameters
\[
 c=27/100,\quad u_0=17/100,\quad d_0=17/100,\quad
 b_1=1737/1000,\quad b_2=2671/1000,\quad Q=2315/1000,\quad Q_c=653/1000.
\]
Here \(c\) sets the cutoff \(T=\lfloor ch/r\rfloor\), \(u_0\) sets the
arc radius, and \(d_0\) is the allowed absolute tail. Write
\(c_-=c-2/42^3\). Since \(L\ge42\) and \(h/r\ge L^3/2\),
\[
 10000\le T,\qquad c_-h/r\le T\le ch/r .
 \tag{3}
\]

## 2. Moving-window Mellin estimate

For a primitive character of conductor \(d\), set
\(g(t)=f(t)e(\beta t)\) and \(\widetilde g(s)=\int g(t)t^{s-1}dt\).
The untruncated explicit formula gives
\[
 \left|\sum_m\Lambda(m)\chi(m)g(m)-{\bf1}_{d=1}\widetilde g(1)
                         +\sum_\gamma\widetilde g(1/2+i\gamma)\right|
 \le \int_{x-h}^{x+h}\frac{dt}{t-1}\le1.                            \tag{4}
\]
The poles of \(-L'/L\) give the principal pole and the nontrivial zeros,
counted with multiplicity. The trivial-zero terms are bounded by the sum
of all powers \(t^{-j-1}\), \(j\ge0\). The last inequality uses \(x\ge4h\)
and \(h\ge1\). For a trapezoid, apply the smooth formula to mollifications
with support bounded away from 1. At fixed \(x,h,\beta\), two integrations
by parts in the logarithmic variable bound the critical-line transforms by
a common multiple of \((1+\gamma^2)^{-1}\): the second distributional
derivatives have uniformly bounded total variation. The unit-interval zero
count gives summable domination (it also follows from (5)). This limiting
argument introduces no constant in (4). [Helfgott, *Major arcs for Goldbach's theorem*](https://arxiv.org/abs/1305.2897) ·
[Track H1, §2](../../tracks/wave2_explicit_grh_bounds/THEOREMS.md)

At \(s=3/2+iy\), let \(\epsilon=0\) or \(1\) be the parity. The
Hadamard logarithmic derivative of the completed \(L\)-function gives
\[
 Z(y):=\sum_\gamma\frac1{1+(y-\gamma)^2}
 ={\bf1}_{d=1}\Re(1/s+1/(s-1))+\tfrac12\log(d/\pi)
  +\tfrac12\Re\psi((s+\epsilon)/2)+\Re(L'/L)(s,\chi).                \tag{5}
\]
The real-part identity applies to complex characters as well. For
\(\Re z\ge1/2\), \(\Re\psi(z)\le\log|z|\). Indeed the unit-interval
trapezoid error in the digamma series is bounded by
\(\tfrac14\int_0^\infty |z+t|^{-3}dt\le1/(4|z|^2)\) after extracting
\(\log z-1/(2z)\). Also \(|L'/L|\le-\zeta'(3/2)/\zeta(3/2)\le7/4\).
Bounding the numerator by its \(n=2\) term plus the integral from 2,
and the denominator by \(1+\int_2^\infty t^{-3/2}dt\), gives the upper
bound \(575/336\) using \(\log2\le7/10,\sqrt2\ge7/5\). The numerator
integrand decreases from 2. The conductor-one pole is at most \(8/3\).
[DLMF, §5.7(ii)](https://dlmf.nist.gov/5.7.E6) · [Track K, equation (2)](../ExceptionalSetGRH/SHARPENED_H1.md)

Use \(v=\log(t/x),\ R(v)=e^{|v|},\ \tau=2\pi\beta x\) and
\(P(v)=R(v)\sqrt t\,f(t)e(\beta t)e^{-i\tau v}\). With
\(\widehat P(y)=\int P(v)e^{iyv}dv\), convolution by
\(1/[\pi(1+y^2)]\) multiplies the original function by \(e^{-|v|}\).
The factor \(e^{i\tau v}\) shifts the argument by \(\tau\).
Consequently, by positivity and Tonelli,
\[
 \sum_\gamma|\widetilde g(1/2+i\gamma)|
 \le\pi^{-1}\int_{\mathbb R} Z(y-\tau)\,|\widehat P(y)|\,dy .          \tag{6}
\]

For \(j\ge0\) put \(m_j=\int_0^1 v^j w(v)^2dv\),
\(A_j=(1-2^{-j-1})/(j+1)\). Then
\(m_j=2^{-j-1}/(j+1)+4(A_j-2A_{j+1}+A_{j+2})\). Write
\(I(j)=2m_j+(23/18)m_{j+1}+m_{j+2}/16\). For \(v_0=|t-x|/h\),
the left side satisfies \(R^2\le (1-v_0/4)^{-2}\le1+7v_0/9\) by
convexity, and the right side satisfies \(R^2\le(1+v_0/4)^2\). Thus
\[
 I_0=I(0)=28217/17280,\qquad I_2=I(2)=2377/8064 .
\]
Changing variables in \(\|P\|_2^2\) gives \(\|P\|_2^2\le h I_0\).
For the amplitude derivative in \(\|P'\|_2^2\) the integrand with respect
to \(dt\) is \(R^2(sw+(t/h)w')^2\), with \(s=-1/2\) on the left and
\(3/2\) on the right. The cross term is nonpositive on both ramps.
On the left \(Rt=x\). On the right \(Rt=(x+hv_0)^2/x\le X(1+v_0/8)^2\)
because the expression increases with \(x\ge h\). The coefficient of
\(h(X/h)^2\) in the squared amplitude-derivative bound is at most
\[
 I_1=\frac9{256}I_0+2+4\int_{1/2}^1(1+v/8)^4\,dv=242039/49152.
\]
The phase derivative is purely imaginary after the common phase is
removed. Its contribution is at most \(h(2\pi\beta h)^2I_2\). The
corners produce no atoms in the first weak derivative. Set
\[
 B^2=(b_1X/h)^2+(b_2\beta h)^2.
\]
The certificate checks \(I_1\le I_0b_1^2\) and
\(4\pi^2 I_2\le I_0b_2^2\) using \(\pi\le22/7\). Plancherel yields
\[
 \int(1+y^2/B^2)|\widehat P(y)|^2\,dy\le4\pi h I_0 .                 \tag{7}
\]

## 3. Rational approximations and the zero sum

At each reduced \(a/q,\ q\le T\), take the core
\(|\alpha-a/q|\le u_0r/(qh)\), with signed local coordinate \(\beta\)
on the unit circle. Two distinct cores have disjoint interiors by
\(2cu_0\le1\). On them set \(M(\alpha)=\mu(q)V(\beta)/\varphi(q)\).
Set \(M=0\) elsewhere. On a core,
\(qB\le[(b_1c)^2+(b_2u_0)^2]^{1/2}r\le Q_cr\).

Outside the cores use the shortest nonzero vector of the lattice
\[
 \big(b_1Xq/h,\ b_2h(q\alpha-a)\big),\qquad (q,a)\in\mathbb Z^2 .
\]
Its determinant is \(b_1b_2X\). A shortest vector of length \(l\) is
primitive and extends to an integral basis. Subtract a nearest multiple of
it from the second basis vector. The parallel component then has length at
most \(l/2\), and the perpendicular component has length at least
\(\sqrt3\,l/2\) by minimality. Thus \(l^2\le 2b_1b_2X/\sqrt3\).
Since \(4b_1^2b_2^2\le3Q^4\) and \(b_2h>Qr\), this vector has \(q\ne0\).
Choose its sign to get a reduced \(a/q,\ q>0\), with \(qB\le Qr\).
Both types of rational satisfy
\(q\le (Q/b_1)h/r\le2h/r\le r/4\) and
\(q|\beta|\le Qr/(b_2h)\). The rational \(q=1,\beta=0\) used below
also satisfies these bounds and \(qB\le Qr\).

For \(d\le q,\ y=Bv-\tau\), the triangle inequality gives
\[
 q\sqrt{(3/2+\epsilon)^2+y^2}
 \le X\max(1,|v|)\left[\frac{5/8+Q}{2\cdot10^9}
                    +\frac{4\pi Q}{b_2\,42^3}\right]
 \le \frac{X}{4096}\max(1,|v|).
\]
The three terms before scaling are \((5/2)q,\ qB|v|\), and
\(2\pi q|\beta|x\). Since
\(\tfrac12\log(2\pi\cdot4096)\ge7\log 2\ge8/3+7/4\), equation (5) gives
\(Z(Bv-\tau)\le(L+\log^+|v|)/2\).
Write \(j_0=1/2,\ j_1=1/84,\ \pi_-=157/50,\ \pi_+=22/7\), and put
\[
 P_z=\pi_+ j_0^2+4j_0j_1+4j_1^2=\frac{1429}{1764},\qquad
 K=4I_0 P_z/\pi_-=\frac{28801495}{17091648}.
\]
The integrals of \(\log v/v^2\) and \((\log v)^2/v^2\) from 1 to infinity
are 1 and 2. They give the displayed upper bound \(P_z\) for
\(\int(j_0+j_1\log^+|v|)^2/(1+v^2)\,dv\).
Weighted Cauchy–Schwarz in (6) with (7) proves
\[
 \sum_\gamma|\widetilde g(1/2+i\gamma)|\le L\sqrt{KhB}.              \tag{8}
\]

## 4. The arithmetic sums

For \(k=2n\) put \(A_q(k)=\mu(q)^2c_q(k)/\varphi(q)^2\), where
\(c_q(k)=\sum^*_{a\bmod q}e(-ak/q)\). Write
\(\mathfrak S_T=\sum_{q\le T}A_q,\ \mathfrak S=\sum_{q\ge1}A_q\).
The Ramanujan sum is multiplicative in \(q\). Its factor at a prime
is \(p-1\) for \(p\mid k\), and \(-1\) otherwise.

**Totient bound.** For all \(q\ge1\),
\[
 (q/\varphi(q))^2\le 1+5\log q.                                      \tag{9}
\]
Insert the distinct prime factors in increasing order. After \(j\ge1\)
insertions the squared product is at most \(4(2j-1)\). Indeed the
\(i\)-th prime is at least \(2i-1\) for \(i\ge2\), and
\(((2i-1)/(2i-2))^2\le(2i-1)/(2i-3)\). The first insertion costs at
most 3 above 1. Inserting \(2,3,5\) costs at most \(3,5,81/16\)
respectively, each at most \(5\log p\). For the next \(p\ge7\) with
\(j\ge1\) previous insertions, \(p\ge2j+1\), so the increment is at most
\((2j-1)(4j+1)/j^2<8\le5\log p\). Here \(\log3>1\), by the first
term of the positive series for \(\log3\). Summing the increments proves (9).

**Absolute tail.** For every \(k\ge1,\ T\ge10000\),
\[
 \boxed{|\mathfrak S(k)-\mathfrak S_T(k)|
 \le P_T\,\tau(k),\qquad P_T=\frac{7+10\log T}{T}.}                  \tag{10}
\]
Indeed \(|\mu(q)^2c_q(k)|\le(q,k)\le\sum_{d\mid(q,k)}d\). Put
\(F(v)=(1+5\log v)/v^2\). For each \(d\mid k\) take
\(m=\lfloor T/d\rfloor+1\) and \(z=dm>T\). Since \(d\le z\),
\[
 \sum_{j\ge m} dF(dj)
 \le d F(z)+\int_z^\infty F(v)\,dv
 \le \frac{7+10\log z}{z}\le P_T.
\]
Both decreasing-function comparisons hold for \(z\ge T\). This argument
includes \(d>T\) and proves absolute convergence. In particular it
justifies the Euler product at even \(k\)
\[
 \mathfrak S(k)=2\prod_{p>2}(1-(p-1)^{-2})
                 \prod_{p\mid k,\,p>2}(p-1)/(p-2)
 \ge s_0\ge653/500 .
\]
Here \(s_0=2(1-1/60)\prod_{3\le p\le31}(1-(p-1)^{-2})\). For \(p>31\)
put \(p-1=2j\). The sum of the omitted decrements is at most
\(\sum_{j\ge16}1/(4j^2)\le1/60\) by comparison with
\(1/[4j(j-1)]\). The product of \(1-a_j\) is at least \(1-\sum a_j\)
for \(0\le a_j\le1\).

The identity \(q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)\) gives
\[
 \sum_{q\le T}q/\varphi(q)\le2T,\qquad
 \sum_{q\le T}1/\varphi(q)\le2(1+\log T)\le L.                       \tag{11}
\]
The common multiplier is at most
\(\prod_{p}(1+1/[p(p-1)])\le\prod_{p\le31}(1+1/[p(p-1)])/(1-1/60)<2\).
The reciprocal bounds the remaining product by expanding a geometric
series in the sum of its nonnegative increments. For the second sum in
(11) divide the divisor identity by \(q\) and use the harmonic bound.
Here \(T\le r/8\) and \(\log8>1\).

**Averaging on the actual block.** For \(I=(a,b]\) in §1,
\(\tau(2n)\le2\tau(n)\), by the factor at 2, and
\(\tau(n)\le2\sum_{d\mid n,\ d\le\sqrt n}1\) by divisor pairing. Thus
\[
 \sum_{n\in I}\tau(2n)
 \le4\sum_{d\le r}\left(\frac{h}{2d}+1\right)
 \le h(L+2)+4r\le \frac{21}{20}hL.                                  \tag{12}
\]
The last inequality uses \(1+2/42+8/42^4\le21/20\).
By (10) the block sum of the absolute errors is at most
\((21/20)P_T hL\). Two useful bounds are
\[
 T P_T\le5L,\qquad \sqrt T\,P_T\le107/100.                            \tag{13}
\]
For the first, \(4T\le r\) and \(10\log4\ge7\). For the second, write
\(v=\sqrt T\ge100\). Then \(\log T\le\log10000+2(v/100-1)\)
and \(\log10000\le14\log2<10\).

## 5. Pointwise and energy estimates on the same arcs

Expand \(e(am/q)\) on the units in Dirichlet characters. Its coefficients
are \(\varphi(q)^{-1}\sum_{b\bmod q}^* e(ab/q)\overline{\chi(b)}\).
Their squared moduli sum to one by orthogonality. Their absolute sum is
at most \(\sqrt{\varphi(q)}\), and the principal coefficient is
\(\mu(q)/\varphi(q)\). Replacing an imprimitive character by its primitive
inducer costs at most \(\omega(q)\log(x+h)\), by summing \(\log p\)
over the powers of each \(p\mid q\). The same bound adds back the
nonunit terms in the original sum. Set
\(\lambda=1+1/(8\cdot42)\); \(\log(x+h)\le\lambda L\) since
\(\log(9/8)\le1/8\). Each of these two corrections before its coefficient
factor is at most \(L^2\), since \(q\le r/4\) and
\(\lambda/(2\log2)\le1\).

Normalize amplitudes by \(A=L\sqrt{hr}\). Equations (4) and (8) give
\[
 \frac{|S(a/q+\beta)-\mu(q)V(\beta)/\varphi(q)|}{A}
 \le \sqrt{KqB/r}+e_c,\qquad e_c=10^{-6}.
\]
Indeed the residual is at most
\((\sqrt q(1+L^2)+L^2)/A\le3\sqrt2\,L/r\le e_c\).
The ratio \(L/r\) decreases for \(L>2\); at \(X_*\) it is below
\(43/(2\cdot10^9)\).

Outside the cores one must also bound the principal term. If its
lattice denominator exceeds \(T\), then \(q>ch/r\) and
\(|V|/\varphi(q)\le(3/(2c))r(q/\varphi(q))\).
If \(q\le T\), then \(|\beta|>u_0r/(qh)\) and (2) gives
\(|V|/\varphi(q)\le (1/(8\pi u_0))r(q/\varphi(q))\).
By (9), \(q/\varphi(q)\le 2\sqrt L\). Thus
\[
 e_o=e_c+\frac3{42^2}\max\{3/(2c),1/(8\pi_-u_0)\}
\]
covers the residual outside, since \(r(q/\varphi(q))/A\le2\sqrt2/L^2\).
The two certified amplitude bounds are
\[
 |S-M|/A\le U_o=1985/1000\ \text{off the cores},\qquad
 |S-M|/A\le U_c=1049/1000\ \text{on the cores}.                      \tag{14}
\]
Indeed \(KQ\le(U_o-e_o)^2,\ KQ_c\le(U_c-e_c)^2\), with both bases positive.

For the prime mass, use \(q=1,\beta=0\) directly in (4) and (8).
Now \(B=b_1X/h\), so \(\sum\Lambda f\le3h/2+1+Lr\sqrt{Kb_1}
\le3h/2+4Lr\). Parseval, \(f^2\le f\), and
\(\Lambda(m)\le\lambda L\) on the support give
\[
 \|S\|_2^2/(hL)\le\lambda(3/2+8/42^2)\le151/100.
\]
Disjoint cores, (11), and \(\int_{\mathbb R}|V|^2=4h/3\) give
\(\|M\|_2^2/(hL)\le4/3\).

For normalized Fourier coefficients use
\(S_n=\widehat{S^2}(2n)/h,\ M_n=\widehat{M^2}(2n)/h\), where
\(\widehat F(k)=\int_{\mathbb R/\mathbb Z}F(\alpha)e(-k\alpha)d\alpha\).
Put \(o=U_o^2,\ i=U_c^2\) and \(v=oi/(o-i)\). Write \(a\) for the
outside squared mass of \(S\) divided by \(hL\), and \(p,q'\) for the
core norms of \(S,M\) divided by \(\sqrt{hL}\).
Bessel at the distinct frequencies \(2n\) and
\(S^2-M^2=(S-M)(S+M)\) give
\[
 \begin{split}
 \sum_{n\in I}|M_n-S_n|^2
 &\le rL^3[oa+i(p+q')^2]\\
 &\le rL^3[o(a+p^2)+v(q')^2]\le W rL^3,\qquad
 W=o(151/100)+v(4/3).                                                \tag{15}
 \end{split}
\]
The middle inequality is the nonnegative square
\(((o-i)p-iq')^2/(o-i)\). This retains both core and off-core errors.

## 6. Fourier gap and aggregation

For fixed \(q\) the integral of \(V^2e(-2n\beta)\) on a core is
independent of the numerator after extracting \(e(-2na/q)\).
Extending both ends to infinity costs at most
\(2qh/(\pi^2u_0 r)\) by (2). Multiply by
\(\mu^2(q)|c_q(2n)|/\varphi(q)^2\le1/\varphi(q)\) and apply (11).
Fourier inversion on the line gives, with \(A_n=(f*f)(2n)/h\ge1\),
\[
 \Re M_n\ge A_n\mathfrak S_T(2n)-a_0,\qquad
 a_0=\frac{c}{2\pi_-^2 u_0}=\frac{33750}{419033}.
 \tag{16}
\]
The normalized extension loss is at most \(4T/(\pi^2u_0r)
\le 4ch/(\pi^2u_0X)\le a_0\).

At a centered prime-pair exception each positive term of \(S_n\) has
a proper prime power in at least one of the two positions. Put \(Y=9X/8\).
There are at most
\[
 \sqrt Y+Y^{1/3}\frac{\log Y}{\log2}
 \le r\left(\frac{17}{16}+
     \frac{21}{20}\frac{\lambda\cdot43}{1250\log2}\right)\le (6/5)r
\]
proper powers up to \(Y\). The exponent range starts at 3 after the
squares. Use \(X_*^{1/6}\ge1250\) and the decrease of \(L/X^{1/6}\)
for \(L>6\). A fixed proper power determines the other addend. Its
own von Mangoldt weight is at most \((\log Y)/2\). Counting both
positions gives \(0\le S_n\le (6/5)r(\lambda L)^2/h\le D=3/50\).

Let \(e_n=|\mathfrak S(2n)-\mathfrak S_T(2n)|\). Each exception in a
block satisfies at least one of the following conditions:

1. \(e_n\ge d_0\).
2. \(\Re(M_n-S_n)\ge g=199/200\).

Indeed, if \(e_n<d_0\), the truncated series exceeds \(s_0-d_0>0\).
Equations (2) and (16) then give the second alternative since
\(s_0-d_0-a_0-D\ge g\). This argument uses positivity before replacing
the overlap by its lower bound. By (10), (12) and (15), the block count
is at most
\[
 \frac{W}{g^2}rL^3+\frac{21}{20d_0}P_T hL
 \le \frac{807}{100}rL^3+\frac{21}{20d_0}P_T hL.                    \tag{17}
\]
In particular the bound applies when either class of exceptions is empty.
For the single-term estimate, (3) and (13) give
\[
 \frac{21}{20d_0}P_T hL
 \le \frac{5(21/20)}{42c_-d_0}rL^3\le\frac{273}{100}rL^3.
\]
Multiply by \(N\le9X/(8h)=9X/(4H)\).
The final multiplier is \((9/4)(807/100+273/100)=243/10\).
For the second inequality in (1), retain the tail in (17), use
\(P_T\le107/(100\sqrt T)\), and apply the same cover.
The two multipliers are at most 19 and 8 respectively.

## 7. Window endpoints and verification

In the admissible range, substituting \(H=rL^B\) or \(X^\theta\) in (1)
gives the asserted exponents. For all \(X\ge X_*\),
\(4L^3\le r,\ 4L^6\le13r\): \(L^j e^{-L/2}\) decreases for \(L>2j\),
and at the lower endpoint \(\log X_*<43,\ r=2\cdot10^9\).
Thus \(X/4\) is always admissible. If \(H<rL^3\), the elementary
count \(E(X;H)\le X\) suffices. If \(H>X/4\), use
\(E(X;H)\le E(X;X/4)\). Replacing \(H\) by \(X/4\) costs at most a
factor 4 for \(0<H\le X\), and at most 13 for \(H=rL^6\).
In the latter case \(13(243/10)/42^2\le9/50\).
The Lean proof of the two cutoff comparisons uses
\(y=(r/(2\cdot10^9))^{1/8}\ge1\) and
\(L\le43+16\log y\le43y\), so it needs only the tangent inequality
for the logarithm and three successive square roots. In particular the
sixth-log window also satisfies the all-cutoff bound \(E(X;rL^6)\le(3159/10)X/L^3\).

**Exact arithmetic.** For \(0\le t<1\), integrate the geometric
expansion of \(2/(1-t^2)\). After \(2(t+t^3/3)\) the positive remainder
is at most \(2t^5/[5(1-t^2)]\). Taking \(t=1/3,1/9\) encloses
\(\log2,\log(5/4)\), hence \(\log X_*=56\log2+18\log(5/4)\).
For \(\pi\), use Machin's identity
\(16\arctan(1/5)-4\arctan(1/239)\), from tangent addition and angles
in \((0,\pi/2)\). The alternating arctangent sums of lengths 3 and 4
at \(1/5\), and 1 and 2 at \(1/239\), bracket it between \(\pi_-\)
and \(\pi_+\). All numerical bounds use integer powers or fractions.
An optional exact grid search compares 1,331 triples
\((100c,100u_0,100d_0)\in[22,32]\times[12,22]\times[12,22]\)
of integers. It selects \((27,17,17)\) for the objective in (17) after
absorption and covering. For this comparison the square roots are
rounded upwards on the \(10^{-8}\) grid. The theorem uses the coarser,
independently certified rational witness in §§1–6. The minimization
claim is restricted to this finite grid. [Exact verifier](optimize_short.py) · [Witness values](results.json)

**Formal scope.** The pure Std library specifies primes by divisibility
and counts actual missing centered pairs on the integer list
\((\lfloor X/2\rfloor,\lfloor X\rfloor]\). The field interface supplies floor,
square root, monotonicity and the product and tangent laws of the logarithm.
The kernel derives its bracket for \(\log2\) from these laws and two rational
power comparisons. It also brackets every later partial sum and the limits
of the Machin and logarithm series. The finite Euler-product bounds and the
omitted reciprocal-square tail hold at arbitrary truncation depths.
The kernel proves exact
block coverage, the divisor pairing and block average (12), the two-alternative count,
the mass and gap reductions,
the floor loss, both inequalities in (1), and the two endpoint extensions.
The analytic interface supplies the moving-block Poisson estimates,
Fourier and Euler estimates, and the proper-power bound proved
above. It contains no bound on the count of exceptions. The implication
from Dirichlet GRH to these analytic data is proved in this manuscript.
The Lean logarithmic corollary quantifies over integer \(B-3\); (1) gives
the real-\(B\) corollary by substitution. Its polynomial corollary holds
for every real \(0<H\le X\) before the substitution \(H=X^\theta\).
[Block cover](ShortIntervalGoldbach/BlockCover.lean) · [Divisor average](ShortIntervalGoldbach/DivisorMass.lean) ·
[Finite certificate](ShortIntervalGoldbach/Witness.lean) · [Series bounds](ShortIntervalGoldbach/SeriesBounds.lean) ·
[Analytic interface and theorem](ShortIntervalGoldbach/ShortIntervalCert.lean) ·
[Window corollaries](ShortIntervalGoldbach/Windows.lean)

Reproduce from this directory with Lean 4.36.0 and Lake 5.0.0.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
python3 -B optimize_short.py --check --search
lake build
lake env lean -o .lake/build/lib/lean/VerifyAxioms.olean VerifyAxioms.lean
for m in Basic BlockCover DivisorMass Witness SeriesBounds Parameters ShortIntervalCert Windows; do
  lake env leanchecker -v "ShortIntervalGoldbach.$m" || exit 1
done
lake env leanchecker -v VerifyAxioms
lake env leanchecker --fresh -v ShortIntervalGoldbach
~~~

**Verification on the pinned toolchain.** The build and the Python witness
check passed. The axiom audit reports only `propext`, `Classical.choice`
and `Quot.sound`. Separate replay passed for all eight library submodules
and the audit module. Fresh replay of the library root and its imported
declarations also passed. On this installation the optional prefix-wide
invocation `lake env leanchecker -v ShortIntervalGoldbach` exits with status
139. The commands above give the successful per-module and fresh replays.
