# Effective binary Goldbach exceptions below three quarters

Let \(E_{\mathbb P}(Z)\) count the even integers \(4\le n\le Z\) with no representation \(n=p_1+p_2\) by primes. Equal primes are allowed. Write \(E(X,H)\) for the same count on \(X<n\le X+H\).

**Theorem 1.** There is an effectively computable absolute \(C_0\) such that
\[
 E_{\mathbb P}(Z)\le C_0 Z^{51/70}\qquad(Z\ge4).
\]
Here \(51/70=0.728571\ldots<11/15<29/39<3/4\).

**Theorem 2.** Suppose \(7/12<\theta\le1,\ H=\lfloor X^\theta\rfloor,\ X\ge2\). For
\[
 0<d<\min\{1/20,\;(\theta-7/12)/2\}
\]
we have \(E(X,H)\ll_{\theta,d,\mathrm{eff}} X^{\theta-d}\). At \(\theta=3/5\) one can take \(d=1/125\), giving exponent \(74/125\). At \(\theta=13/20\) one can take \(d=4/125\), giving \(309/500\). On longer windows one may also take the minimum with Theorem 1 and with the bounds in [Wave 17, Theorem (2)](../wave17_1plus1_effective_sub79/THEOREMS.md).

We use two additional analytic inputs. They are the actual-gap form of the Selberg-sieve repulsion estimate of Benli, Goel, Twiss and Zaman (BGTZ), and the exponential-sum theorem of Maynard, Pandey and Radziwiłł (MPR). Section 1 explains why the proposed Burgess substitution is unavailable. The cubefull bound itself holds with constant **8**. Section 5 uses the progression overlap both in the modulus for BGTZ and in the divisor-restricted density estimate. Section 6 uses squared angular weights. These changes leave strict reserves even at the largest possible inverse gap. We make no optimality claim. [BGTZ, (5.2)–(5.3)](https://arxiv.org/pdf/2410.06082) · [MPR, Theorem 1.1](https://arxiv.org/pdf/2608.14777)

## 1. Which repulsion estimate is available

Use a block \(Y/2<n\le Y\), \(L=\log Y\), \(u=1-\Re\rho\), and put \(R=19/70,\ A=12/5\). Test real primitive characters of conductor at most \(Y^{1/2}\) for a zero \(\beta_1=1-\delta\) with \(\Delta=\delta L<h\), where \(h>0\) is a sufficiently small effective constant. The exceptional character, if it exists, is unique, primitive quadratic of conductor \(r>400000\), and its zero is simple. All regular zeros under consideration have \(u>\delta\) by reducing \(h\) in the effective zero-free region. We use \(\delta\ge 100/(\sqrt r\log^2r)\). Set
\[
 c=\log_Y r,\qquad g=\min\{-\log_Y\Delta,c/2\}.
\]
Then \(\Delta\le Y^{-g}\) and \(\Delta^{-1}\ll Y^g L\). Bounded \(r\) is excluded for sufficiently large \(Y\), effectively. The test at \(Y^{1/2}\) controls zero conductors and does not select a circle-method arc width. [Thorner–Zaman, Lemmas 2.1–2.4 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4)

**Audit of Pintz's Theorem 4.** Write \(d_\psi\) for the primitive conductor of \(\psi\), \(d'\) for that of \(\chi_1\bar\psi\), and \(P=d_\psi d'(2+|\gamma|)^2\). For \(0<\delta<u<1/7\), Pintz proves
\[
 \Delta\gg_\epsilon (1-6u)\frac{L}{\log D}
        D^{-(1+\epsilon)u/(1-6u)},\qquad D=(r^2P)^{3/8}.                 \tag{1}
\]
In his §4 the series in Lemma 4 factors into two \(L\)-functions times local factors. Lemma 5, equation (4.8), estimates the exceptional-character factor on the critical line. Lemma 6, equations (4.10)–(4.13), moves Perron's contour to \(\Re(s+\beta_1)=1/2+\epsilon\) and averages it. Lemma 7 uses the critical-line bound for the other two factors in (4.14)–(4.16). More explicitly, write \(H,Z_d\) for Pintz's \(R_0,Y\) in (4.21). With a hybrid central estimate \((d(2+|t|))^{\vartheta+\epsilon}\), the last two errors there, up to adjustable losses, are
\[
 H P^\vartheta Z_d^{-1/2+\delta},\qquad H^{-1/2}r^\vartheta .
\]
The first also majorizes the one-character error since \(r\mid[d_\psi,d']\). To make both smaller than \(Z_d^{-u}\), take \(H\) just above \(r^{2\vartheta}Z_d^{2u}\) and \(Z_d\) just above \(((r^2P)^{2\vartheta})^{1/(1-6u)}\), with the small positive powers prescribed in (4.22). One may assume \(\delta\ll 1/\log Z_d\) as in (4.21). Expansion of \(e^{\delta\log Z_d}-1\) gives (4.23)–(4.24). In the pole/exceptional-character alternative use (4.25)–(4.29), which for \(\psi=\chi_1\) uses \(Z_d\ge r\). This is valid at both \(\vartheta=3/16\) and \(\vartheta=1/6\), since \(P\ge r\). Thus independent hybrid Weyl subconvexity supplies \(2\vartheta=1/3\) for arbitrary conductors, up to adjustable powers. At \(t=0,\ c=R,\ g=c/2\) that particular single-zero test would still require \(4R<1\). The proof below retains the published (1) wherever it uses Pintz. [Pintz, (2.26)–(2.27), (3.1)–(3.3), Lemmas 4–7 and (4.18)–(4.29)](https://arxiv.org/pdf/1804.05552) · [Petrow–Young, Theorem 1.1](https://arxiv.org/pdf/1908.10346)

For \(v(q)=\prod_{p^e\parallel q,\ e\ge3}p^e\le72\), the cubefull loss \(v(q)^{(3k-1)/(4k^2)}\) in Heath-Brown's character-sum bound is bounded for each fixed moment \(k\). Writing \(x_0=q^{(k+1)/(4k)}\), the Burgess bound up to \(q\) is \(\ll_{k,\epsilon} x^{1-1/k}x_0^{1/k}q^\epsilon\), after absorbing that cubefull factor. For \(x\le x_0\) use the trivial character sum bound \(x\). On \([x_0,q]\) the partial-summation integral is bounded, up to logarithms and \(1+|t|\), by \(x_0^{1/k}\int_{x_0}^q x^{-\sigma-1/k}\,dx\ll x_0^{1-\sigma}\log(2q)\) when \(1-1/k\le\sigma\le1\). Above \(q\), periodic cancellation gives the same bound by applying Burgess to the last incomplete period, since \(q^{1-\sigma-1/k}\le x_0^{1-\sigma-1/k}\). Consequently \(|L(\sigma+it,\chi)|\ll_{k,\epsilon}q^{(1-\sigma)(1+1/k)/4+\epsilon}(1+|t|)\) in this strip. Taking \(k\) arbitrarily large approaches the quarter coefficient on the near-one line. The point \(\sigma=1/2\) only permits \(k\le2\), which excludes this limit. Substitution of \(D=(r^2P)^{1/4}\) into the critical-line proof above would require \(\vartheta=1/8\) there. A contour moved to \(1-1/k\) also changes the powers of both \(H\) and \(Z_d\) in the error balance. Heath-Brown's bounded-height repulsion theorems apply in a zero rectangle whose defects are measured on the \(1/\log q\) scale. They supply no such uniform critical-line estimate. [Heath-Brown, §§2, 3, 5 and Lemma 8.8](https://ora.ox.ac.uk/objects/uuid%3Ab63b8b4f-ad21-4de4-a86b-c82fdfc87997/files/m23439806c997d19e6ad333ac00b75a12) · [Wave 16, §1](../wave16_1plus1_effective_sub45/THEOREMS.md)

**An effective substitute at positive \(g\).** Lift \(\chi_1,\psi\) to \(q_0=[r,d_\psi]\). Extra Euler factors have no zero at \(\Re s>0\). The pole/exceptional cases use the same product of all characters modulo \(q_0\), excluding just \(\beta_1\). If \(q_0\le Y^{O(1)}\) then \(\delta<1/(10\log q_0)\) after reducing \(h\). Take \(T\ge\max(4,|\gamma|)\). Apply BGTZ §5 with their \(\vartheta=1/4,\ A_0=3\) (Proposition 2.3), and the effective choice \(\epsilon_0=1/2,\ B_0=100\) (Theorem 2.7). For their proof parameter, before replacing it by a conductor-only bound, (5.2) gives exactly
\[
 N=(3\cdot 10^{16})A_0^8 e^{8(\log q_0)^{3/4}}
       [\log(14A_0^2q_0^3)]^{24}\ q_0^2 T\,\delta^{-2}.
\]
Equation (5.3) gives \(u>\log(\vartheta/(4\delta\log N))/\log N\) for every other zero with \(\Re\rho>1/2\). In that proof Proposition 5.1 treats the possible pole, (5.4) isolates the term at 1, and the upper bounds for the other terms give (5.3) at this very \(N\). Neither the ineffective Corollary 1.2 nor a Siegel estimate is used. If \(q_0T\le Y^{d_0+O(s)}\), \(g\ge G>0\), it follows that
\[
 u\ \ge\ \frac{g}{2d_0+2g}-O_G(s)-o_G(1).                           \tag{2}
\]
Indeed \(\log N/L\le 2d_0+2g+O(s)+O(L^{-1/4}+\log L/L)\) and the numerator is at least \(gL-O(1)\). All constants and the convergence here are effective. Equation (2) applies up to defect \(1/2\), and uses the actual gap on an arbitrary modulus. On the linear progression \(d_0=c+t\). In the folded core \(d_0=b+c-j\). [BGTZ, Proposition 2.3, Theorem 2.7 and (5.1)–(5.5)](https://arxiv.org/pdf/2410.06082)


At the limiting conductor and gap \(t=0,\ g=c/2,\ c>0\), (2) gives \(u\ge 1/6-o(1)-O_G(s)\), which exceeds \(R/2+10^{-6}\). More generally its denominator on the linear progression satisfies
\[
 2(c+t)+2g\ \le\ (3c/4+t/2)+6g
       \quad\Longleftrightarrow\quad 5c+6t\le16g .
\]
In this subrange it implies the depth that the proposed quarter bound would supply. Outside it we use (2) in its own form and the squared character weights in §6. This comparison gives an unconditional replacement exactly at the obstruction highlighted in Wave 17.

## 2. Circle-method inputs and target classes

Write \(e(t)=\exp(2\pi it)\). Choose \(0\le W\le1\) supported on \([1/8,1]\), equal to 1 on \([3/16,3/4]\), with sufficiently many effective bounded derivatives (fixed polynomial transitions suffice). Put
\[
 S(\alpha)=\sum_m\Lambda(m)W(m/Y)e(m\alpha),\qquad
 B_\rho(\xi)=Y^\rho\int W(t)t^{\rho-1}e(Y\xi t)\,dt.
\]
Use \(\mathfrak M(Q)=\bigcup_{q\le Q,(a,q)=1}\{a/q+\xi:|\xi|\le Q/(qY)\}\), with the union on the circle. All widths are \(\le Y^{5/12}\). Distinct arcs are disjoint since \(2Q^2<Y\). On a difference of two levels \(Y^a,Y^b\) one has \(Y^a<q(1+Y|\xi|)\le2Y^b\), interpreting a lower endpoint up to absolute factors.

A primitive angular character of conductor \(d\) has multiplier \(\tau_q(\bar\chi)\chi(a)/\varphi(q)\). Its unit Gauss sum is zero unless \(q=dm\) with \(m\) squarefree and \((d,m)=1\), and otherwise has magnitude \(\sqrt d\). Let \(M_p=a_0 B_1,\ M_e=-a_1B_{\beta_1}\), with \(a_0,a_1\) the principal and exceptional multipliers (zero when absent), and \(V=S-M_p-M_e\). The smoothed explicit formula supplies the regular-zero columns. In a column twisted by \(\chi_1\), its zero conductor is the primitive conductor of the twist. Omitting prime powers on nonunits of \(qr\) costs \(O(L^2)\) per column. Orthogonality and Cauchy give an aggregate \(O(\sqrt q L^{O(1)})\) pointwise error and \(O(Q^3L^{O(1)}/Y)\) squared integrated error. The contour on \(\Re s=-9/2\) costs \(O(Y^{-9/2}(1+Y|\xi|)^2 L^{O(1)})\) per column, apart from \(O(1)\) trivial residues. Thus the estimates extend without a change of proof to the widths just specified. For a freely chosen \(s>0\), repeated integration by parts restricts \(|\gamma|\) to \(16\max(Y^s,1+Y|\xi|)\) with \(O(Y^{-10})\) error. The real transforms have arbitrarily fast frequency decay. The second derivative test in \(\log t\) and Plancherel give
\[
 |B_\rho(\xi)|\ll Y^{1-u}(1+Y|\xi|)^{-1/2},\qquad
 \|B_\rho\|_2\ll Y^{1/2-u}.
\]
For a fixed primitive column use a common height cutoff valid for all its inducing arcs. Sum over numerators before extending its squared integral to the line. The Gram kernel of the normalized transforms is \(O((1+|\gamma-\gamma'|)^{-2})\) by two integrations by parts after Plancherel, with row sum \(O(L)\). For ordinary integrated columns the conductor weight is \(\sum_{q\le Q,\ d\mid q}d/\varphi(q)\ll Y^\epsilon\), and one may use \(T_d=16\max(Y^s,Q/d)\). This bounds the squared regular norm by \(Y^{1+\epsilon}\sum_{d,\rho}Y^{-2u}\) plus the squared error. [Derivations including the induction errors, Wave 16, §2](../wave16_1plus1_effective_sub45/THEOREMS.md)

We use Jutila's log-free counts at \(u\le v\le1/5\) with bases \(qT,Q^2T\) and slope \(2+\epsilon\). Huxley's count for conductors \(m\mid d\le Q\) at \(v\le1/2\) is \(\ll_\epsilon (Q^2T/m)^{Av+\epsilon}\). At a fixed modulus sum over the primitive divisors (or use the single-modulus density theorem). In the positive-depth Huxley bound a divisor factor fits the adjustable loss. At fixed modulus \(q\), conductor/height product \(\ll Y^{b+s}\), the shallow, bulk and total exponents are respectively \(2bv,Abv,b\), to adjustable losses. For the integrated family at level \(Y^b\) the respective exponents are \(4bv,2Abv,2b\). These follow by binning \(d\) and using \(T_d\). For the close shallow scalar estimates also use Pintz's log-free restricted-family bound
\[
 N(v)\ll_\epsilon
 [D_1^{1/(1-2v)}D_2^{1/((1-2v)(1-4v))}T^{2/(1-4v)}]^{(3/4+\epsilon)v},\quad v<1/5,    \tag{3}
\]
where \(D_1\) bounds conductors and \(D_2\) pairwise quotient conductors. Distinct zeros of one character may recur. Local multiplicity is \(O(1+v\log(2QT))\) in a box of size \(v\), absorbed by an adjustable slope loss. For (3) near \(v=0\) set the unique exceptional zero aside and use the effective zero-free region to meet the small-separation condition in Pintz (3.21), as in his proof of Theorem 1. [Jutila, (1.7)–(1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Huxley, (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf) · [Pintz, Theorem 1, (3.9)–(3.10), (3.21) and (3.45)](https://arxiv.org/pdf/1804.05552)

Put \(r^*=\prod_{p\mid r,\ p\ge5}p\), so \(r/r^*\le24\). On \(r^*\mid n\) the means of \(X_1=\chi_1(x),X_2=\chi_1(n-x)\), with both arguments units modulo \(r\), vanish. Their correlation factors by CRT. At odd \(p\mid r\) the factors are \(\chi_p(-1)\) if \(p\mid n\) and \(-\chi_p(-1)/(p-2)\) otherwise (by the quadratic Jacobi sum). At \(2^e\parallel r\) it is \(\chi_2(-1)c_{2^e}(n)/\varphi(2^e)\). Thus \(\kappa=\mathbb E X_1X_2\in\{-1,0,1\}\) on the progression. Off it the square has magnitude at most \(1/3\), and the one-slot means are each at most \(\sqrt{3/r}\) in magnitude. The normalized completed real coefficient on the progression has integrand \(1+\kappa y^{-\delta}(n-y)^{-\delta}\) times \(W(y/Y)W((n-y)/Y)\). For
\[
 F(\alpha)=\sum_{(m,r)=1}\tfrac12(1+\chi_1(m))\Lambda(m)W(m/Y)e(m\alpha)
\]
the coefficient of \(FS\) instead has integrand \((1-y^{-\delta})(1-\kappa(n-y)^{-\delta})/2\) times the same weight. This follows by inserting \((1+X_1)/2\) into the two-factor residue average. The singular-series normalizer is \(\mathfrak S(n)\ge1\). On the only attenuated class \(r^*\mid n,\kappa=-1\), both coefficients have height \(\gg\mathfrak S(n)Y\Delta\). On an interval of length \(\gg Y\) both smooth weights are one and \(1-y^{-\delta}\asymp\Delta\). The real column of \(F\) is \(M_F=(a_0+a_1)(B_1-B_{\beta_1})/2\). Its transform difference saves \(\Delta\) at every fixed order of frequency decay, by differentiation in \(\rho\).

At level \(P\), the completion error for ordinary real terms is \(O_\epsilon(Y^{1+\epsilon}(r,n)/P)\), with the \(r\)-factor absent for the pole square. The mixed sum vanishes modulus by modulus on this progression. At separate cuts \(P_p,P_e\), completing \(M_F M_p,M_F M_e\) costs \(O_\epsilon(Y^{1+\epsilon}\Delta(P_p^{-1}+r/P_e))\). Indeed the primary exceptional square costs at most \(r(r,n)/\varphi(r)^2\). Extra squarefree coprime moduli \(m\) contribute \(c_m(n)/\varphi(m)^2\). A width tail or missing modulus costs \(O(Y\min(1,q/P))\) before the angular weight. Majorize the minimum by \((q/P)^{1-\epsilon'}\) and use the absolutely convergent Euler product off \(n\) and the divisor bound at its primes. For arbitrary zero slots the sum of absolute angular coefficients is \(\ll\mathfrak S(n)\). For a real conductor \(h_1=1,r\) paired with \(d\) it is also \(\ll_\epsilon\mathfrak S(n)Y^\epsilon(d,h_1)/d\). [Pintz I, Main Lemma 1 and §7](https://arxiv.org/pdf/1804.05561) · [Wave 16, §3, (9)–(12)](../wave16_1plus1_effective_sub45/THEOREMS.md)

For the outer circle we use MPR Theorem 1.1. Off \(\mathfrak M(Y^w)\), take at each endpoint \(N\le 2Y\) a Dirichlet approximant \(a/q\) with \(q\le\sqrt N\). Its parameter \(\max(q,qN|\alpha-a/q|)\gg\min(1,N/Y)Y^w\). Thus partial summation gives \(\sup |S|\ll_\epsilon Y^{1-w/2+\epsilon}\) for \(w\le5/12\), including the differenced prime-only sums of Pintz I after removing proper powers. The power \(19/24\) is at most \(1-w/2\). For any fixed positive loss its proof gives effective bounds by treating the von Mangoldt sum with a finite combinatorial identity, mean values and character-polynomial large values. The \(Y^{o(1)}\) factors there come from divisor bounds, powers of logs and adjustable losses in the large-values theorem. These have computable thresholds. In particular MPR Lemma 3.6 uses the character-polynomial large-values inequality, independently of prime distribution or a lower bound for \(L(1,\chi)\). For the small-parameter range their §4 invokes Kumchev, Theorem 2. Its proof specializes Lemma 5.6, obtained by Buchstab decomposition and character-polynomial mean values. [Kumchev, §§2, 5–6](https://tigerweb.towson.edu/akumchev/a21.pdf) · [MPR, Theorem 1.1 and §§2–4](https://arxiv.org/pdf/2608.14777) · [Chen–Gupta–Li, Theorem 1.1 and §§3–11](https://arxiv.org/pdf/2507.08296)


## 3. The seven-row rectangle and the constant-height class

Write \(\lambda=(1-\beta)\log q\) at a common modulus \(q\). Enlarge the fixed rectangle to include the zero slots of the major-arc formula, with bounded physical height. Partition its characters into cosets in which every pairwise quotient has conductor bounded by a fixed constant. Write \(\phi=1/3,\ M=92/25,\ S_i=\sum_{\rho\in i} e^{-M\lambda}\). We show, for first defect at least \(b_0>0\),
\[
 \sum_iS_i^2\le 1-\min(b_0/2,1/200).                                      \tag{4}
\]
Multiplicities are included throughout. The empty list satisfies (4).

For cutoff \(l\), put \(T_i=\sum e^{-M\max(l,\lambda)}\), \(H_i=S_i-T_i\), \(T=\sum T_i,\ H=\sum H_i\). Positivity gives \(\sum_i S_i^2\le H^2+(2H+T)\max_i T_i\). For a lower bound \(a\) on the defects let
\[
 B(z)=\frac{\phi(1-e^{-2(l+a)z})}{2(l+a)}
      +\frac{1-e^{-lz}}{l(l+a)}
      +\frac{e^{-2(l+a)z}-e^{-lz}}{(l+a)(l+2a)} .
\]
For parameters \(x_1,y,z>0\) the clipped sum is at most
\[
 (1+\varepsilon)\frac{1/2+(\phi+x_1)/y}{x_1z}
       \sqrt{B(\phi+x_1+y)B(z)}\,e^{-(M-k)l},\qquad \varepsilon=10^{-6}.
\]
This is Zhao (3.4), multiplied termwise by \(e^{-(M-k)l}\), with \(k=2(2\phi+3x_1+y+z)\) globally and \(k=2(\phi+3x_1+y+z)\) in a coset. All choices below satisfy \(k<M\). The global detector uses \((.10,.24,.18)\), the coset detector \((.039,.108,.072)\). [Zhao, Lemmas 2.2–2.4, 3.1 and 3.3](https://arxiv.org/pdf/2511.05631v2)

To improve the coset bound at \(l\), place cuts \(b_j\) at \(1.52,1.93,2.64,3.84\) strictly above \(b_0'=l\). For the first row use the coset detector directly at \(l\). Otherwise sum
\[
 T_i(l)\le \sum_{j=1}^m N_i(b_j)
      (e^{-Mb'_{j-1}}-e^{-Mb_j})+T_i(b_m),\qquad b'_j=b_j\ (j\ge1).
\]
For a slot above \(b_j\) the change across that layer is zero, and for all others it is at most the displayed difference. With scale \(x\), use
\[
 G(s)=\int_0^2 (2-y)^3(4+6y+y^2)e^{-sy}\,dy/30,\quad
 \psi(v)=G((v-a)/x)/G(-a/x),\quad \xi=16\phi x/(30G(-a/x)).
\]
Set \(D(v)=\psi(v)-\xi\). Zhao (3.25) gives the integer bound
\(N_i(v)\le\lfloor(D(v)^2-\varepsilon)^{-1}\rfloor\), for \(D(v)>\sqrt\varepsilon,\ x\ge4a/5\). For the four cuts take the larger of \(1.46,1.52,1.56,1.70\), respectively, and \(\lceil50(b_j-a)\rceil/100\). The lab and the Lean package check the side conditions at each cut.

In the first five rows only one slot can occur strictly below \(l\), by Zhao Lemma 2.4 and Pintz II Theorems E–G. In the last two rows at most two slots lie below \(s\). For these rows set \(U(v)=e^{-Mv}-e^{-Ml}\), \(C_s=U(s)/(\psi(s)-\psi(l))\). As a function of \(\psi\), \(U\) is convex since the logarithmic rate of decrease of \(-\psi'\) is at most \(2/x<M\). Use its chord on \([s,l]\) and bound the excess below \(s\) at either endpoint. Zhao (3.24) now gives
\[
 H\le C_s(1-\xi)/(2D(l))
       +2\max(0,U(a)-C_s(\psi(a)-\psi(l))).
\]
The checked conditions are \(D(l)>\sqrt{\xi}+\varepsilon,\ D(l)^2>\xi+\varepsilon\). Each of the last four columns below is an independent upward rounding in millionths. [Pintz II, Theorems E–G and (4.12)–(4.15)](https://arxiv.org/pdf/1804.09084v2)

|First defect|\(l\)|Head scale \(x\), threshold \(s\)|\(H\)|\(T\)|\(\max_iT_i\)|\(\sum_i S_i^2\)|
|---|---:|---|---:|---:|---:|---:|
|[.025,.10]|3.08|one slot|912106|671977|42163|937181|
|[.10,.20]|1.58|one slot|692118|4064236|66840|843199|
|[.20,.30]|1.58|one slot|479027|3962218|61751|533298|
|[.30,.40]|1.29|one slot|331543|5542716|107965|779926|
|[.40,.44]|1.18|one slot|229467|6198016|140750|989614|
|[.44,.60]|1.28|.76, .92|580677|5415013|99389|990803|
|[.60,\(\infty\))|1.33|.85, .702|535394|4891833|87090|805928|

If \(b_0\le t=\lambda_1\le1/40\), all other slots have defect at least \(l_t=(27/25)\log(1/t)>3.9\), by Theorem G with the triple-log cap exceeding \((27/25)\log(1/b_0)\). Use the global detector \((.035,.085,.05)\) with \(a=0\). The undamped factor at \(l=3.9\) is less than 110 and decreases with \(l\), and \((27/25)(M-k)>2\). The remaining mass is at most \(110t^2\). The convex function \(e^{-Mt}+110t^2\) is 1 at zero and less than \(1-1/80\) at \(1/40\). Its chord gives \(1-t/2\) throughout. This proves (4), without a restriction on prime cubes in the rectangle.

For application use Pintz I, Theorem 1, with \(X'=2Y\), upper level \(P_0=Y^{2/5}\) globally, and \(P_0=Y^w\), \(w\) as in §7, in a window. His selected level \(P\) loses at most a factor \(X'^{e'}\), with arbitrarily small fixed \(e'>0\) and harmless absolute factors. These \(P_0\) lie below \(X'^{4/9-e'}\). In particular the targets belong to \([X'/4,X'/2]\). In units of \(\mathfrak S(n)n\) the errors in the selected formula are \(O_{e'}(e^{-c_{e'}H_0})+O(\log(T_0)/\sqrt{T_0})+o(1)\), for fixed depth and ordinate/quotient cutoffs \(H_0,T_0\). For the close branch first fix cutoffs making the error less than a small absolute constant. By (1), decreasing \(h\) excludes every regular zero in this rectangle. Off \(r^*\mid n\) the two mixed terms cost at most \(2\sqrt{3/r}\), and the square at most \(1/3\). On the progression with \(\kappa\ge0\) the mixed terms vanish and the square is nonnegative. A real zero beyond the cap is absent in both of its slots. The lower bound is therefore a positive constant times the ordinary height in all these cases. Section 2 and Bessel bound errors of this height from the complementary arcs by \(O_\epsilon(Y^{1-\log_Y P_0+O(e')+\epsilon})\). For \(r>Y^\eta\) discard the remaining progression of period \(r^*\ge r/24\). [Pintz I, Theorem 1, (1.20)–(1.22), Lemma 4.10 and §7](https://arxiv.org/pdf/1804.05561)

In the no-close case choose \(\eta=R\) globally and \(\eta=C\) in §7. The fixed list of candidate zeros has effectively bounded size by log-free density. For \(D_0=\operatorname{lcm}(1,\ldots,\lfloor T_0\rfloor)\), the conductor of each retained slot divides \(D_0 n\), by the conductor/gcd parameter of the selected formula. For each subset whose conductor lcm is \(D>X'^\eta\), discard the multiples of \(D/(D,D_0)\). On all remaining targets the retained lcm \(D\le X'^\eta\) divides \(q=D\lfloor X'^\eta/D\rfloor\in[X'^\eta/2,X'^\eta]\). Lift to this modulus. A retained pole/regular pairing would have bounded conductor and is excluded by the effective zero-free region at fixed height. Among the other retained pairs the product character has conductor dividing \(D_0\). The cosets of the group pulled back from \((q,D_0)\) therefore pair with their conjugates. The absolute completed series ratio is at most one. The beta integral is bounded by the beta integral of the real parts, which is \(1+o(1)\) uniformly in the fixed defect rectangle. Replacing \(n^{-u}\) by \(X'^{-u}\) costs \(1+o(1)\) since \(n\ge X'/4\). Since \(M\eta\le MR=874/875\), the damping supplied by \(X'\) pays \(M\lambda\) per slot. Cauchy bounds the total cost by \((1+o(1))\sum_i S_i^2\).

For the enlarged fixed rectangle one may use \(b_0=\min(1/50,h\eta/2)\). The only possible real exceptional zero of a lifted character has conductor at most \(q<Y^{1/2}\) and is covered by the initial test. For the other zeros use the effective fixed-height region at the common modulus, taking \(Y\) large after fixing the height. Thus the gap in (4) is independent of the cutoffs subsequently chosen to make the two errors smaller than that gap. This order avoids any dependence of \(h\) on the no-close cutoffs. Each discarded period has size \(\gg_{T_0} Y^\eta\). [Fixed-parameter application, Wave 16, §4](../wave16_1plus1_effective_sub45/THEOREMS.md)


## 4. Ordinary close branch

Suppose \(c\le R,\ g\le G=1/20\). Work on \(r^*\mid n,\ \kappa=-1\), with \(w=.28,\ e=.325,\ w_2=.375\). Write \(\tau=10^{-6},\ U_0=1-\tau,\ \nu=1+2\tau,\ \mu=\nu/2,\ t_0=.001\), and \(K(C,b)=3(3C+2b)/8\). Since \(d_\psi d'\le rd_\psi^2\), the modulus-height product in (1) costs at most \(K(C,b)+O(s)\) for \(d_\psi T\ll Y^{b+O(s)},\ c\le C\). At \(v<1/7\), (1) charges a factor \(\Delta^{-\theta}\) against the damping at slope \(\theta K/(1-6v)\), allowing an arbitrarily small relative loss in \(K\) and an effective multiplicative constant. More precisely a regular zero of defect \(v\) gives \(\Delta^{-1}\ll Y^{(K+\epsilon)v/(1-6v)}\) on any closed subinterval of \([0,1/7]\) below its right endpoint. We also have \(\Delta^{-1}\ll Y^G L\). To pass between these two charges, their crossover \(G/(K+6G)\) is strictly less than \(1/7\) at the ordinary levels. For \(v\) above the crossover use \(G/v\). Logarithms there cost an arbitrarily small slope loss. At positive \(g\) bounded away from zero, (1) also implies \(v\ge g/(K+6g)-o(1)-O(s+\epsilon)\), when the right side is \(<1/7\).

Retain \(M_p^2\) to \(w_2\), all real pairings with \(M_e\) to \(e\), and apply the completion in §2. Its cost is negligible at height \(Y\Delta\) since \(e>R+G\). In the inner arcs absorb \(V^2,2M_pV\) up to \(w\), and \(2M_eV\) up to \(e\), as scalar Fourier errors. For the quadratic term the three tests for the integrated Gram bound are
\[
 4w+\nu(K(R,w)+6G)<2U_0,\quad 2Aw+5\nu G<2U_0,\quad 2w+\nu G<1.         \tag{5}
\]
In the shallow region combine \(4wv\) with the smaller gap charge using the crossover. In \(1/5\le v\le1/2\) integrate \(2Awv\) against \(Y^{-2v}\) after paying \(\nu G\). Above \(1/2\) use the total count. Thus the portion \(v>t_0\) has squared norm \(\ll Y^{1-\zeta}\Delta^\nu\) for a uniform \(\zeta>0\). The shallow portion has squared norm \(\ll_\epsilon Y^{1+\epsilon}\Delta^\nu\), so all its crosses with the deep portion fit by Cauchy.

For a pair of shallow slots use the absolute sum of its angular coefficients before applying the transform norm. The cost is \(O(\mathfrak S(n)Y)\) times the product of the two zero weights \(Y^{-u}\). In conductor bins \(d\asymp Y^t\) (bins of arbitrarily small fixed logarithmic width), (3) and \(T_d\ll Y^{w-t+O(s)}\) give slope at most \(wJ(v)\), where
\[
 J(v)=\frac{3(3-4v)}{4(1-2v)(1-4v)} .
\]
The checked inequality \(wJ(v)+\mu K(R,w)/(1-6v)<U_0\) holds on \([0,t_0]\). Log-free partial summation gives \(\sum_{u\le t_0}Y^{-u}\ll\Delta^\mu\). Indeed at each occupied depth absorb \(\Delta^{-\mu}\) with (1) and integrate the remaining exponential using the strict slope reserve, including the upper boundary term. The finite number of bins and the height exponent in (3) cost only constants and adjustable slope losses. The cost of the shallow pair is \(O(\mathfrak S(n)Y\Delta^\nu)\).

For a linear pairing with real conductor \(h_1=1,r\), put \(d=kb'\), \(k=(d,h_1)\). For \(h_1=r\) the other character agrees with the real one at every \(p\mid r^*\) by the numerator sum, with bounded choices at 2 and 3. For \(h_1=1\) use \(k=1\). The two available absolute bounds for the series are \(\ll\mathfrak S(n)\) and \(\ll_\epsilon \mathfrak S(n)Y^\epsilon/b'\). The real transform restricts \(|Y\xi|\le Y^s\), then \(|\gamma|\ll Y^s\) at negligible cost. For fixed ramification in a bin \(b'\asymp Y^t\), the conductor is \(\ll Y^{R+t+O(s)}\), the pairwise quotient conductor \(\ll Y^{2t+O(s)}\), and (1) costs \(9R/8+3t/4+O(s)\). For the pole use \(d'\le rd\). In the exceptional case the fixed ramified part cancels in the twist. When \(v\le t_0,\ t\le.01\), the slope test using (3) with the constant series bound is
\[
 \tfrac34[(R+.01)/(1-2v)+.02/((1-2v)(1-4v))]
       +\nu(9R/8+.0075)/(1-6v)<U_0.
\]
The left side increases with \(v\). For larger \(b'\), the saving \(.01\) exceeds \(4et_0+\nu K(R,e)t_0/(1-6t_0)\) and pays for both the list and the gap.

For \(v\ge t_0\) use \(x=G/(9R/8+6G)\), \(z=19/125,\ m=1/3\). The six tests are
\[
\begin{array}{ll}
[t_0,x]:&3R/(4(1-2v))+9\nu R/(8(1-6v))<U_0,\quad vJ(v)+3\nu v/(4(1-6v))<1,\\
[x,z]:&3R/(4(1-2v))+\nu G/v<U_0,\quad vJ(v)<1,\\
[z,m]:&Ae/(2-Av)+\nu G/v<U_0,\\
[m,1/2]:&Ae+\nu G/v<U_0 .
\end{array}                                                            \tag{6}
\]
In the first two ranges the weighted count has slope at most \(3R/(4(1-2v))+t(J(v)-1/v)\). In the third its exponent is at most \(\min(t,A(e+t)v-t)\). The two bounds follow by counting the characters trivially over \(b'\) and by Huxley with divisor \(k\), respectively. Eliminating \(t\) gives \(Aev/(2-Av)\). In the last range use the fixed-modulus estimate followed by \(\sum 1/b'\) over the possible conductors. For \(v>1/2\) one has \(e+\nu G<1/2\). For the explicit-formula error \(3e/2+\nu G<1\). Thus both scalar linear terms also cost \(O(\mathfrak S(n)Y\Delta^\nu)\). Choose \(h\) small enough to absorb this into the main term since \(\nu>1\). These estimates are uniform as \(h\) decreases. The cleared polynomials in (6) and the shallow pair test are of degree at most three. The record gives their Bernstein coefficients. [Wave 16, §5, scalar and Gram estimates](../wave16_1plus1_effective_sub45/THEOREMS.md) · [Rational coefficients](results.json)

The consecutive annuli use the following parameters.

|Lower exponent \(a\)|Upper exponent \(b\)|Gap power \(\ell\)|
|---:|---:|---:|
|.28|.29|.47|
|.29|.30|.44|
|.30|.32|.37|
|.32|.34|.28|
|.34|.36|.21|
|.36|.375|.12|

On each row \(2b+\ell(K(R,b)+6G)<U_0,\ Ab+5\ell G<U_0,\ b+\ell G<1/2\). Combining the fixed-modulus counts with the angular factor \(q^{-1/2+\epsilon}\) and the transform bound gives \(\sup |V|\ll_\epsilon Y^{1-a/2+\epsilon}\Delta^\ell\). Doubling the inequalities suffices for \(\int|V|^2\ll_\epsilon Y^{1+\epsilon}\Delta^{2\ell}\). The induction and contour costs fit since \((a+b)/2+\ell G<1,\ 3b+2\ell G<2\). The savings from Bessel for \(V^2,M_pV\) are respectively \(a-(2-4\ell)G,\ 2a-(2-2\ell)G\). Each exceeds \(R\). Here \(|M_p|\ll_\epsilon Y^{1-a+\epsilon}\) by rapid decay.

On the portion beyond \(P_e=Y^e\) the fourth moment of the exceptional slot is \(\ll_\epsilon Y^{3+\epsilon}r/P_e^2\). A contributing denominator is \(q=rm\). Its contribution after integrating and summing numerators is \(\ll_\epsilon Y^{3+\epsilon}r^2 q^{-3}\min(1,(q/P_e)^4)\). Summation over \(m\) proves the assertion. Thus the count after division by \((Y\Delta)^2\) saves \(2e-R-2G>R\). Hölder controls \(M_e V\) using this and the fourth moment of \(V\). Either real mixed term vanishes on the progression also for its truncated moduli. Outside \(w_2\), §2, Parseval and Bessel give saving \(w_2-2G>R\). This accounts for all terms of \(S^2\).


## 5. The sparse sign and overlap on deep annuli

Now \(G\le g\le c/2,\ 2G\le c\le R\). Parseval gives
\[
                       \|F\|_2^2\ll Y\Delta L^{O(1)}.                       \tag{7}
\]
Indeed \(1*\chi_1\ge0\) is multiplicative and equals 2 on split primes. Splitting the character divisor at \(D=\sqrt{Yr}\) yields
\(\sum_{n\le Y}(1*\chi_1)(n)=Y L(1,\chi_1)+O(D+Yr/D)\). The short divisor range has \(O(D)\) floor error. Periodic cancellation bounds the complementary range and harmonic tail by \(O(Yr/D)\). Between \(\beta_1\) and 1, truncate \(L'(\sigma,\chi_1)\) at \(r^2\). Periodic summation bounds the derivative by \(O(\log^2(2r))\), using \(r^{2\delta}=O(1)\). Hence \(L(1,\chi_1)\ll\delta\log^2(2r)\). Proper prime powers contribute \(O(\sqrt Y L^{O(1)})\). The error fits (7) since \(c+2g\le2R<1\). This proof is uniform also when \(g<G\).

Outside \(Y^{.41}\), Bessel applied to \(FS\), §2 and (7) saves \(.41-g>R\). On its major arcs use \(FS=FV+FM_p+FM_e\). Only \(V\), whose angular and zero conductors agree, is used in this section. Fix \(k=(q,r^*)\), \(j=\log_Y k\), and denote \(s_f=c-j\). Thus \(k/r^*\ll Y^{-s_f}\), including the bounded factor \(r/r^*\). If \(A_k\) is supported on arcs of this fixed \(k\) up to level \(Q\le Y^{.36}\), then
\[
       \sum_{r^*\mid n}|\widehat A_k(n)|^2\le (k/r^*)\int |A_k|^2.        \tag{8}
\]
Under multiplication by \(r^*\) a center has reduced denominator \(q/k\). Distinct image centers have distance at least \(k^2/(qq')\), and the sum of the image half-widths is at most \(r^*Q(q+q')/(Yqq')\). The images therefore separate since \(2r^*Q^2<Y\) for large \(Y\). Equal images force equal denominators and allow at most \(k\) numerators by the congruence modulo \(q/k\). An individual arc is shorter than \(1/r^*\). Consequently at most \(k\) of the \(r^*\) translates in the projection average are nonzero at each point. Apply Cauchy and integrate the average, then apply Parseval. There are at most \(\tau(r^*)\ll_\epsilon Y^\epsilon\) choices of \(k\).

Use an individual core of exponent
\[
              b=B(c)-s_f,\qquad B(c)=.29+c/5 .
\]
It satisfies \(j<b\le B(c)<.36\), also when \(k=1\). The Gram weight of a conductor \(d\) is at most
\(\sum_{[k,d]\mid q,\ q\le Y^b}d/\varphi(q)\ll_\epsilon Y^\epsilon m/k\), where \(m=(k,d)\). Use the common height \(T_{d,k}=16\max(Y^s,Y^b/[k,d])\) for this column. If it occurs then \([k,d]\le Y^b\). The common modulus for the exceptional zero and this character satisfies \([r,d]\mid(r/k)[k,d]\), since the right side is a common multiple. Thus
\[
              [r,d]T_{d,k}\ll Y^{b+s_f+s},\qquad f=2b-j.
\]
In a narrow conductor bin \(d\asymp Y^t\), \(d^2 T_{d,k}\ll Y^{2b+O(s)}\), enlarging \(s\) by the bin width when necessary. For each \(m\mid k\), Huxley's divisible-conductor count at defect \(\le v\), multiplied by \(m/k\), gives \(\ll_\epsilon Y^{2Abv+O(s)+\epsilon}m^{1-Av}/k\). Up to \(v=1/A\) use \(m^{1-Av}\le k^{1-Av}\) and the divisor bound. The total weighted count at all depths is \(\ll_\epsilon Y^{f+O(s)+\epsilon}\). In fact \(\varphi(d)T_{d,k}\ll Y^{b+s}\), and summing over the at most \(Y^b/m\) multiples of \(m\) cancels the numerator of \(m/k\). Thus through \(v=1/2\) one may always use the exponent \(Afv\). This deduction uses both the common modulus and the restricted Gram weight.

By (2) the regular depth is at least \(g/(2(b+s_f)+2g)-O_G(s)-o(1)\). Below \(1/2\) the squared zero weight has damping slope \(2-Af\), so it saves strictly more than \(g\) if
\[
 Af+2(b+s_f)+2g<2.
\]
Above \(1/2\) the test is \(1-f>g\), and the squared induction error fits if \(2-3b>g\). All three follow by substituting \(s_f=0,\ 2g=c\) in the left sides of the corresponding upper tests, where the left sides are maximal, then testing the affine functions at \(c=2G,R\). The positive margins hold uniformly. Hence on all the cores \(\int|V|^2\ll Y^{1-\zeta}\Delta\) for some effective \(\zeta>0\), after summing over \(k\). Cauchy with (7) makes the core \(FV\) coefficient \(o(Y\Delta)\) at every target.

For each \(k\) partition the part from its own core to .36 into intervals of exponent length at most \(h_0=1/500\). Above .36 partition the whole annulus to .41 with the same mesh and use ordinary Bessel there. Write \(a,b\) for the two exponents. For the folded part put \(D=2(b+s_f)+2g\). For the upper part set \(s_f=0,\ D=K(R,.41)+6g\). The latter bound follows from (1), since \(g/(K(R,.41)+6g)<1/7\). In the folded part the pointwise height satisfies \([r,d]T\ll Y^{b+s_f+O(s)}\) by \(qT\ll Y^{b+O(s)}\). For fixed modulus, §2 therefore gives
\[
 |V|\ll_\epsilon
 Y^{\,1-a/2-\min\{(1-2b)g/D,\ (1-Ab)/5,\ 1/2-b\}+\epsilon}.
\]
Indeed sum the shallow and bulk lists with slopes \(2b,Ab\), and use the total count \(Y^b\) for \(u\ge1/2\). The angular and transform prefactors give the saving \(a/2\). The induction error \(O(\sqrt q L^{O(1)})\) can also be handled separately in (8) and (7). It fits since \(1-.41/2-3R/4>0\). After division by \((Y\Delta)^2\), the three sufficient inequalities are
\[
\begin{split}
 &(a+s_f-R-g)D+2(1-2b)g>0,\\
 &a+s_f+2(1-Ab)/5>R+g,\qquad a+s_f+1-2b>R+g .
\end{split}                                                            \tag{9}
\]
They include the outer boundary of each sector.

For the first folded test set \(x=a+s_f\ge B(c)\). If \(x>R+g\) the inequality is immediate. Otherwise replace \(D\) by its upper bound \(2(x+h_0+g)\) and \(b\) by \(x+h_0\). The resulting lower bound
\[
 (x-R-g)2(x+h_0+g)+2(1-2(x+h_0))g
\]
increases in \(x\), with derivative \(4x+2h_0-2R-4g>0\). At \(x=B(c)\) it is concave in \(g\). On \(g=G,c/2\) its Bernstein coefficients on \([2G,R]\) are strictly positive. For the upper part the same first test with \(b=a+h_0\) has positive derivative \(K(R,.41)+2g\) in \(a\), and at \(a=.36\) is concave in \(g\). Use \(g=G,R/2\). For the bulk the left side is at least \(.4+.04x-.96h_0>3R/2\), with \(x=a\) in the upper annuli. The last inequalities follow from \(B(c)\ge.29,\ b\le.36\) and \(a\ge.36,\ b\le.41\), respectively. Thus (9) holds on the entire continuous parameter range. Only a bounded number of annuli per \(k\) is required. The strict margins absorb the \(Y^\epsilon\) divisor count and the squared summation over sectors. This completes the bound on \(FV\). [Continuum certificate](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/Schedule.lean)


## 6. Deep linear terms on the attenuated progression

On the entire arcs to .41 choose separate cuts \(a_p=.205,\ a_e=\min(.345,c+.205)\), and write \(P_h=Y^{a_h}\) for \(h=1,r\), with \(c_h=0,c\). Beyond the appropriate cut the rapid real transform and its angular weight give \(|M_h|\ll_\epsilon Y^{1-a_h+c_h/2+\epsilon}\). By (7) the exceptional count for \(FM_h\) on this portion saves \(2a_h-c_h-g>R\). The two tests for the capped exceptional cut are \(2(.345)>5R/2\) and \(2(.205)>R\) for its \(c+.205\) alternative. The pole test is \(2(.205)>3R/2\). Completing \(M_FM_h\) on the retained parts costs \(o(Y\Delta)\) since \(a_p>0,\ a_e>c\). For \((F-M_F)M_h\) the explicit-formula induction error costs \(O_\epsilon(P_h^{3/2}Y^\epsilon)=o(Y\Delta)\), by Cauchy with \(\int|M_h|^2\ll_\epsilon Y^{1+\epsilon}\) and \(3(.345)/2+R/2<1\). The real transform restricts \(|Y\xi|\le Y^s\), then all regular heights to \(\ll Y^{O(s)}\).

Fix \(n\bmod r\) with \(r^*\mid n\). There are at most 24 such classes. Let \(\chi\) be a primitive angular character of conductor \(d\), and \(h\) the real character or its conductor as appropriate. For a common inducing modulus the coefficient after summing the reduced numerator is
\[
 \tau_q(\bar h)\tau_q(\bar\chi)\,\varphi(q)^{-2}
               \sum_{a\bmod q}^{*}(h\chi)(a)e(-na/q).
\]
Write \(k=(d,r),\ d=kb,\ q=[h,d]m\). The unit Gauss rule forces \(m\) squarefree and coprime to \([h,d]\). For \(h=1\), \(q\) is squarefree. A local character at \(p\mid r^*,p\mid q\) must be principal by the numerator sum. Thus \(k\mid6\). For \(h=r\), \(q/r\) is squarefree and coprime to \(r\). The angular character must match the quadratic character at each \(p\mid r^*\). Hence \(r^*\mid k\mid r\) with bounded choices of local characters at 2 and 3. In both cases \(b\) is squarefree and coprime to \(r\). Its angular character \(\chi_b\) is primitive. Now \(b\le P_p\) or \(b\le P_e/r\), so \(b\le Y^{.205}\).

The primitive conductor of \(\chi\), that of its twist, and \(r\) all divide \(rb\). At each odd prime the latter modulus has exponent at most one, since the odd part of a quadratic conductor is squarefree. At 2 its exponent is at most three. Thus the product of full prime-power factors with exponent at least three **divides 8** for each of the three conductors, including \(\operatorname{cond}(\chi_1\bar\psi)\) for either zero column \(\psi\). This proves the requested cubefull bound for every possible character on this branch. At primes away from 2 and 3 the two conductors \(d_\psi,\operatorname{cond}(\chi_1\bar\psi)\) together contain the ramification at \(r\) just once, so their product is \(\ll rb^2\).

At a prime \(p\mid b\) the first angular slot is principal. The two primitive Fourier identities give a factor \(p/(p-1)^2\) times a primitive character of \(n\), zero on nonunits. The factor on \([h,k]\) is constant on the fixed class and bounded by \([h,k]/\varphi([h,k])\). At \(m\) one obtains \(c_m(n)/\varphi(m)^2\). CRT only adds phases independent of \(n\), with the conjugate of \(\chi_b\) in one convention for the Gauss sum. In particular the dependence on \(b\) in absolute value is \(b/\varphi(b)^2\ll_\epsilon Y^\epsilon/b\), with a primitive multiplicative character of the target still present. This supplies coherent coefficients for the dual inequality below. [Wave 16, §6, (22)–(25)](../wave16_1plus1_effective_sub45/THEOREMS.md) · [General conductor divisibility proof](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/Conductors.lean)

The zero conductor is that of either \(\chi\) or its twist by \(\chi_1\). In each logarithmic bin \(b\asymp Y^t\) with fixed ramified character and twist, the individual conductor is \(\ll Y^{c+t+O(s)}\), and the quotient conductor for any two characters is \(\ll Y^{2t+O(s)}\). The real-zero test covers these characters since \(R+.205<1/2\). For (2) the common modulus \([r,d_\psi]\) is at most \(rb\). Write
\[
 D_t=2(c+t)+2g,\quad v=g+(R-c)/2+10^{-6},\quad t_* =1/40,\quad
 v_{\max}=R/2+10^{-6},\quad \alpha_0=26/25,\quad \beta_0=28/5 .
\]
At \(t\le t_*\) it suffices to exclude all regular zeros through \(v\). By (2) it suffices that
\[
                         P=g-D_{t_*}v>0.                                  \tag{10}
\]
For \(t\ge t_*\) split at \(v\). Strip off \(c_m(n)/\varphi(m)^2\), the real transform and the character of \(n\). For fixed \(m,\xi\) each remaining coefficient is \(\ll_\epsilon Y^{1+\epsilon}b^{-1}\sum_\rho Y^{-u}\). At this height each character has at most \(O(Y^{O(s)}L)\) zeros, counted with multiplicity. Cauchy bounds its squared zero sum by this factor times \(\sum_\rho Y^{-2u}\). The part \(u>v\) therefore contributes in total \(\ll_\epsilon Y^{2-2v+\epsilon}\), since \(\sum_{b\le B}\varphi(b)/b^2\ll\log(2B)\). The same estimate applies to \(t\le t_*\) by (10).

In the remaining list \(u\le v\le v_{\max}<1/5\). By (3) the count up to depth \(z\le v_{\max}\) is \(\ll_\epsilon Y^{(\alpha_0 c+\beta_0t)z+\epsilon}\), since \(\alpha_0>3/(4(1-2v_{\max}))\) and \(\beta_0>J(v_{\max})\). Distinct primitive angular characters in a fixed ramified family and twist have distinct zero characters. The depth floor is \(g/D_t-O_G(s)-o(1)\). The net damping \(2-\alpha_0c-\beta_0t\) is positive for \(t\le.205\). Including the \(b^{-2}\) weight, partial summation costs at most \(Y^{2-2v+\epsilon}\) provided
\[
             B(t)=(2t-2v)D_t+(2-\alpha_0c-\beta_0t)g>0.                  \tag{11}
\]
Both \(P\) and \(B(t_*)-1/1000\) are concave in \(g\). At \(g=G,c/2\) their cleared polynomials in \(c\) have strictly positive cubic Bernstein coefficients on each interval between the knots \(.10,.14,.15,.17,R\). For \(t\ge t_*\) write \(h=t-t_*\). Then \(B(t)-B(t_*)=D'h+4h^2\), where
\[
 D'=4c+(4-\beta_0)g-4v+8t_*>-1/40.
\]
For the inequality use \(g\le c/2,\ v\le v_{\max}\) and \(4+(4-\beta_0)/2>0\). Completing the square bounds the loss by \(1/25600<1/1000\). This proves (10)–(11) on the continuum. Effective strictly positive reserves allow the height and bin widths in the exponents to be chosen arbitrarily small. The residual \(+\epsilon\) can be taken smaller than the explicit reserve in \(v\).

Finally write \(n=r^*j\), so \(\chi_b(r^*)\) is a constant of absolute value 1. Freeze the class modulo \(r\) in the coefficients, then extend the \(j\)-norm to the whole interval of length \(N\ll Y/r+1\). A primitive Gauss expansion turns coefficients \(z_\chi\) into reduced additive columns. By orthogonality their total square is \(\sum_b(\varphi(b)/b)\sum_{\chi_b}|z_\chi|^2\). The reduced frequencies for \(b\le B_0=Y^{.205}\) are separated by \(B_0^{-2}\). Their interval Gram entries have size at most \(\min(N,O(1/\|\xi-\xi'\|))\) off the diagonal. The diagonal is \(N\). Ordering the frequencies and summing the two harmonic tails gives row bound \(O(N+B_0^2\log(2B_0))\). The inequality \(2|z_jz_k|\le|z_j|^2+|z_k|^2\) gives the same operator bound. The conductor 1 contributes its single zero frequency. Since \(2(.205)<1-R\) the cost is \(O(Y/r)\).

At fixed \(m,\xi\), both arc masks \(q\le P_h\), \(|\xi|\le P_h/(qY)\) are independent of the target. The remaining factors \(e(-n\xi)\) and \(c_m(n)/\varphi(m)^2\) cost at most \(1/\varphi(m)\) together in norm. Apply Minkowski in \(m,\xi\), using \(\sum_{m\le Y}1/\varphi(m)\ll L\) and \(\int(|B_1|+|B_{\beta_1}|)\,d\xi\ll1\). The total squared norm is \(\ll_\epsilon (Y/r)Y^{2-2v+\epsilon}\) on the progression. Dividing by the squared height gives at most
\[
 O_\epsilon(Y^{1-c+2g-2v+\epsilon})
           =O_\epsilon(Y^{1-R-2\cdot10^{-6}+\epsilon}).                   \tag{12}
\]
This ends the global deep-branch argument.


## 7. Counting genuine prime pairs and localizing the argument

If \(n\) has no prime pair, every term of the full smoothed convolution has a proper prime power in at least one slot. Either slot contributes at most \(O(\sqrt Y L)\) possible powers and each product has size \(O(L^2)\). Hence the coefficient is \(O(\sqrt Y L^3)=o(Y\Delta)\) on the retained close branch. For the prime-only sum it is zero. Absorb these and the scalar errors into the appropriate positive height. For the remaining coefficients Bessel, (8), and the dual inequality bound the counts because a residual of squared norm \(E_2\) costs at most \(O(E_2/\mathrm{height}^2)\). There are boundedly many sums, except for the divisor partition in §5, for which there is a strict power reserve. In §3 with \(\eta=R\), each of the boundedly many discarded progressions costs \(O(Y^{1-R}+1)\), including when a period is at the threshold. All the other global estimates save strictly more than \(R\). Summing dyadic blocks and using the length of the effectively bounded initial segment proves Theorem 1.

For Theorem 2 choose a rational \(C\) with \(d<C<1/20,\ 7/12+C<\theta-d\). This is possible under the strict inequalities in the statement, including for real \(\theta,d\). Set \(Y=X+H,\ w=5/12-C/2\). The window lies in the block, \(Y\asymp X\). Apply §3 with \(\eta=C\), upper level \(Y^w\), and take its selected-level loss sufficiently small. The constant-height minor arcs cost \(O(Y^{1-w+O(e')+\epsilon})\). A period \(q\gg Y^C\) discards at most \(H/q+1\) targets by the difference of the two floor functions. This covers the attenuated progression also when \(r>Y^C\). Hence assume \(c\le C\).

**When \(g\le C/4\).** Apply the ordinary core argument through \(w\) for all real terms, using \(G'=C/4,\ \tau=10^{-6}C,\ \nu=1+2\tau,\ U_0=1-\tau\). The tests (5) now have \(R,w,G\) replaced by \(C,w,G'\). The first and the total are strict at the endpoints \(0,1/20\) after conservatively bounding \(\tau\) in these tests by \(10^{-6}/20\). For the bulk use \(Aw=1-6C/5\) and \(12/5-5\nu/4-2\cdot10^{-6}>0\). The outer fourth moment costs \(O_\epsilon(Y^{1-w+2g+\epsilon})=O_\epsilon(Y^{7/12+C+\epsilon})\).

For the shallow scalar pairs mark, for every regular shallow angular conductor \(d'>Y^{1/8}\), all multiples of each divisor of \(d'\) exceeding \(Y^{1/16}\). The shallow list has size \(O(Y^{1/500})\) including the divisor choices, since \(4w t_0<1/500\) leaves room for the divisor and height factors. This union costs \(O(Y^{1/500}(H Y^{-1/16}+1))\). On its complement a pairing with such a regular slot gains \(Y^{-1/32+\epsilon}\) by the conductor/gcd bound in Pintz I (1.21) and Main Lemma 1, since \((n,d')\le Y^{1/16}\). This pays for two shallow lists and \(\Delta^{-\nu}\), as \(1/32>2/500+\nu C/4\). It suffices to mark regular conductors because the exceptional one is already \(\le Y^C\). The marked count fits since \(1/16-1/500>C>d\) and \(1/500<\theta-d\).

For the remaining small conductors set \(a_0=1/8,\ v=t_0,\ D(v)=(1-2v)(1-4v)\). In a bin \(d'\asymp Y^t,\ t\le a_0\), (3) gives the quadratic single-slot slope at most
\(\tfrac34[3a_0/D(v)+2(w-a_0)/(1-4v)]\) and the linear slope at most \(9a_0/(4D(v))\). Indeed the quotient exponent is \(\le2t\), the individual exponent \(\le t\), and the height exponent is \(\le w-t+O(s)\) or \(O(s)\), respectively. Add \(\mu K(C,w)/(1-6v)\) or \(\nu K(C,w)/(1-6v)\), where \(\mu=\nu/2\). Both sums are \(<U_0\), even at \(C=1/20,\ w=5/12\). This pays the shallow scalar costs with log-free damping as in §4.

For the deeper linear slots use (6) with \(C,G',w\) in place of \(R,G,e\). Its first crossover is the constant \(2/21\). The first four polynomials are covered by \(C=1/20,\ \tau=10^{-6}/20\), by monotonicity. In the blended strip, even replacing \(Aw\) by 1 at those same upper values gives positive Bernstein coefficients. In the last strip \(v\ge1/3\) gives \(\nu G'/v\le3\nu C/4\) while \(1-Aw=6C/5\). Above \(1/2\), \(w+\nu C/4<1/2\). Both the induction and real completion errors fit at these widths. This proves the inner scalar bounds for each fixed \(C\). [Conductor marking and angular weights, Wave 16, §7](../wave16_1plus1_effective_sub45/THEOREMS.md) · [Pintz I, (1.21)–(1.22) and (7.5)–(7.7)](https://arxiv.org/pdf/1804.05561)

**When \(g\ge C/4\).** Now \(c\ge C/2\). Use \(FS\) and choose \(w_i=w-C/3\). The single core satisfies
\[
 4w_i+K(C,w_i)+3C<2,\qquad
 2Aw_i+5C/2<2,\qquad 2w_i+C/2<1 .
\]
The first and last follow at the endpoints of \(0\le C\le1/20\). The middle is strict for \(C>0\) since \(2A(5/6)>5/2\). The shallow regular depths have an effective positive lower bound by (1) for this fixed \(C\). This gives \(\int_{\rm core}|V|^2\ll Y^{1-\zeta}\Delta\), so all core coefficients of \(FV\) fit by (7). Outside \(w\) the sparse count costs \(O_\epsilon(Y^{1-w+g+\epsilon})\).

On the remaining annulus from \(w_i\) to \(w\), the fixed-modulus supremum calculation in §5 applies with \(D=K(C,w)+3C\) and ordinary Bessel. Its three tests against the budget \(Y^{1-w+C/2+\epsilon}\) are
\[
 C/6-g+2(1-2w)g/D>0,\qquad
 C/6-g+2(1-Aw)/5>0,\qquad C/6-g+1-2w>0 .
\]
For the first, \(2(1-2w)>(2/3)D\) at both endpoints and \(g\le C/2\). For the second use \(2(1-Aw)/5=12C/25\). The third is immediate. The error term \(O(\sqrt q L^{O(1)})\) fits these budgets.

Truncate the linear real slots at \(a_p=w/2+.001,\ a_e=(w+c)/2+.001\). Both are below \(w_i\) and \(a_e>c\). Their omitted portions cost \(O_\epsilon(Y^{1-w+g-.002+\epsilon})\) by (7), and the completed scalar model gains a power. In §6 one now has \(t\le.21\), and \(C+.21<1/2\). Put \(h'=g/C,\ z=c/C\) and \(v_\ell=g+(C-c)/2+.001C\). Then \(1/2\le z\le1,\ 1/4\le h'\le z/2\). With \(v_\ell<1/7\), (1) excludes all regular linear zeros through \(v_\ell\) if
\[
 h'-[C(9z/8+6h')+3(.21)/4]\,[h'+(1-z)/2+.001]>0 .
\]
The product is at most \(((33/8)/20+3(.21)/4)\cdot.501<1/4\). There is a uniform strict reserve for fixed \(C\). The squared coefficient estimate now follows just from the individual depth bound and \(\sum\varphi(b)/b^2\). Apply the dual sieve of §6 on the window of length \(O(H/r+1)\) in \(j\). Its \(B_0^2\log(2B_0)\) term fits since \(2(.21)+C<7/12<\theta\). The count is
\[
 \ll_\epsilon H Y^{-c+2g-2v_\ell+\epsilon}
                 =H Y^{-C-.002C+\epsilon}.
\]
The finite choices of residue class modulo \(r\) are already included. The strict choices of \(C,d\) absorb every adjustable loss and finite endpoint error. At \((\theta,d)=(3/5,1/125)\) one may choose \(C=33/4000\). At \((13/20,4/125)\) choose \(C=33/1000\). This proves Theorem 2.


## 8. Reproduction and formal scope

The Python lab uses exact fractions and outward rounding. For \(0\le y\le16\), apply alternating Taylor degrees 13 and 14 to \(e^{-y/16}\), then square four times. The \(j\)-th kernel moment in §3 is \(2^{j+6}/((j+1)(j+3)(j+4)(j+6))\). Degree 24 and the remainder bound \((8/9)81(2|z|)^{25}/25!\) enclose \(G(z)\) for \(|z|\le2\). All square-root upper bounds are obtained by integer square roots with upward rounding. For degree at most three, take samples \(a,b,c,d\) at four equally spaced points of a strip. The cubic Bernstein coefficients are \(a,(2m-n)/18,(2n-m)/18,d\), where \(m=27b-8a-d,\ n=27c-a-8d\). Positivity of these coefficients proves positivity throughout the closed strip because the basis is nonnegative and sums to one. The symbolic polynomial identities are checked in Lean. The smallest outer-circle reserve is \(1/350\) in the deep branch. The ordinary outer reserve is \(1/280\). [Exact rational lab](effective_sub34_lab.py) · [Regenerated results](results.json)

The additional finite tests include 1,317 coprime quadratic-conductor and squarefree-cofactor pairs, with 17,682 divisors and maximum cubefull part 8. Direct residue arithmetic checks 651 quadratic local targets and 90 linear angular targets. Two composite folding steps test 204 image fibers and their circular spacings. These enumerations test the implementation. The universal statements follow from the conductor lemma and the arguments in §§2, 5–6.

The package imports only the Lean 4.36.0 distribution and its own modules. The library uses Init and Std. The separate declaration audit uses Lean's bundled environment-query API. The executable predicate is equivalent to being even, at least four, and having no representation by two integers that are prime in the divisibility sense. The formal results include interval arithmetic, the seven coset rows and small-first gap, the Bernstein identities, the ordinary and folded annulus inequalities, the arithmetic conductor bound, finite folded-fiber and dual-sieve inequalities, and the global and rational-window counting transfers. In particular the global conclusion has the form \(E_{\mathbb P}(Z)^{70}\le C^{70}Z^{51}\) with an explicit overhead in terms of its block data. The two window samples also have kernel-checked rational cuts. [Prime pairs](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/PrimePairs.lean) · [Rectangle](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/Rectangle.lean) · [Finite Fourier estimates](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/Gram.lean) · [Global transfer](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/Transfer.lean) · [Window transfer](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/Localization.lean)

The transfer takes as hypotheses the Fourier evidence on each class, pointwise main height after scalar losses, energy bounds, and progression discard budgets. The manuscript derives that evidence for the actual prime weights using the explicit formula, density estimates, repulsion, the exponential-sum estimate and Parseval. The Lean kernel checks the subsequent implications and the finite numerical certificates. Its character-conductor lemma starts from the quadratic conductor shape and the elementary conductor divisibilities derived in §6. The exact exponent comparison for the proposed quarter price has an explicit parameter condition in §1. [Schedule](../../lean/SubThreeQuartersEffective1Plus1/SubThreeQuartersEffective1Plus1/Schedule.lean) · [Axiom audit](../../lean/SubThreeQuartersEffective1Plus1/VerifyAxioms.lean)

From the standalone package directory the four commands are

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 ../../tracks/wave18_1plus1_effective_sub34/effective_sub34_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubThreeQuartersEffective1Plus1
~~~

All four commands exited successfully under the 12 GB memory limit. The audit covered 1,198 declarations in 11 nonempty library modules. Its whitelist contains propext, Classical.choice and Quot.sound.
