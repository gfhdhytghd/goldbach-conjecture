# AE2. Power savings for two-prime exceptions in a short interval

Write \(E(X,H)\) for the number of even \(n\ge4\) in \((X,X+H]\) for which there are no primes \(p,p'\ge2\) with \(n=p+p'\). The primes may coincide. An exponent \(\delta_X\) denotes a saving on \(X\). For \(H=X^\theta\) the equivalent saving on \(H\) is \(\delta_X/\theta\).

| Range or input | Conclusion | Basis |
|---|---|---|
| \(1/5<\theta\le1\) | \(E(X,X^\theta)\ll X^{\theta-\delta}\) for some \(\delta>0\) | Matomäki's public main statement |
| \(5/6<\theta\le1\) | \(E(X,X^\theta)\ll_{\theta,\mathrm{eff}} X^{\theta-(\theta-5/6)/16}\) | §5, localization of the full-scale analytic proof in AC3. At \(9/10\) the saving is \(1/240\). |
| \(X^a\le r\le X^b,\ 0<a\le b\le1/10\), sufficiently close real zero as in §6 | \(E(X,H)\le 24H X^{-a}+1\) on those blocks, for any \(0<H\le X\) | Matomäki–Merikoski, Theorem 1.4, and the conductor calculation |
| Candidate \(17/90<\theta\le1/5\), including \(19/100\) | Scale inequalities and compact zero-density margins hold. An unconditional Goldbach power saving and its effective exponent remain unproved here. | §§1–4 give two independent reasons. |

For the first row the publisher gives *Monatshefte für Mathematik* **155** (2008), 167–189. Changing its closed left endpoint changes the count by at most one. Its abstract gives the existence theorem, without the sieve weights, internal lemma statements, or a claim about computability of all constants. The result quoted here uses only that public statement. [Matomäki, publisher's abstract](https://link.springer.com/article/10.1007/s00605-008-0561-1)

Effective power-saving results for shorter-than-dyadic intervals predate this investigation. Montgomery–Vaughan's Theorem 1 and their effective-constant convention in §2 already give such intervals by restriction of their global count. Languasco states an effective saving parameter \(d>0\) in Theorem 1.8 of his survey of his own work, with \(H\ge X^{7/24+7d}\) and \(E\ll H^{1-d/600}\). The statement has an existential \(d\). In his proof outline the central major arcs require \(y>7/12\) with slack, but a weighted sum with an excluded zero in the periphery requires \(y>7/8\) with slack. His mean-square step takes \(H=Y^{1/3+6d+\varepsilon}\). These are distinct requirements. We use §5 below for an independent, specified exponent and starting-point effectivity. [Montgomery–Vaughan, Theorem 1 and §2](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Languasco, Theorem 1.8 and its proof outline, pp. 3–4](https://www.dei.unipd.it/~languasco/lavoripdf/R18.pdf)

## 1. The two local integrals

Let \(Y=X^y,\ H=X^\theta\), with \(H\le Y=o(X)\). Put \(e(t)=e^{2\pi i t}\),
\[
 F_Y(\alpha)=\sum_{Y<p\le 2Y}\log p\,e(p\alpha),\qquad
 G(\alpha)=\sum_{X-2Y\le p'\le X+H-Y}\log p'\,e(p'\alpha).
\]
On this reflected interval every partner \(p'=n-p\) of a short prime is included. The coefficient of \(FG\) counts genuine prime pairs with positive weights. For a polynomial denominator bound one must also specify an arc width. Throughout §§1–4 we test the usual narrow arcs on the short summand's scale,
\[
 \mathfrak M=\bigcup_{q\le P,\,(a,q)=1}
       \{\alpha\in\mathbb R/\mathbb Z:\|\alpha-a/q\|\le P/(qY)\},
 \qquad \mathfrak m=\mathbb T\setminus\mathfrak M,\qquad P=Y^\varpi .
\]

**Proposition 1 (the peak at zero).** Suppose \(P^2=o(Y)\), \(P\to\infty\), and \(HP=o(Y)\). Take \(\alpha=2P/Y\). Its distance from zero exceeds \(P/Y\), and its distance from every other reduced fraction is at least \(1/P-2P/Y>P/Y\) eventually. Yet its \(1/(2H)\)-neighborhood contains \([0,1/(16Y)]\). On that subinterval every \(p\beta\) is in \([0,1/8]\), so \(\operatorname{Re}F_Y(\beta)\gg\sum_{Y<p\le2Y}\log p\gg Y\) by the prime number theorem. The integral over the neighborhood is \(\gg Y\). Thus a minor-arc restriction on the *center alone* cannot yield \(O(Y^{1-d})\) for any fixed \(d>0\) under these size conditions. For any proposed threshold \(\sigma<1\), take an exponent of \(H\) strictly between \(\sigma\) and 1 and then choose sufficiently small positive \(\varpi\).

The local norm relevant to a minor Fourier coefficient instead is
\[
 J(Y,H)=\sup_{\alpha\in\mathfrak m}
  \int_{\mathfrak m\cap\{\|\beta-\alpha\|\le1/(2H)\}} |F_Y(\beta)|^2\,d\beta . \tag{1}
\]
MRT Proposition 3.4 assumes \(Q=(\log Y)^B\). Its (62) and (63) have right side \(Y(\log Y)^{-A}\). The discussion after (63) gives the classical \(1/3\) case of part (ii), and the proposition allows \(8/33\) there. Its near-rational part (i) is a separate estimate. Neither part supplies the fixed \(d>0\) in question. In general \(A\) is fixed before \(Y\) tends to infinity. A polynomial range of moduli and a polynomial rate of decay are independent conditions. [MRT, Proposition 3.1, (54), and Proposition 3.4, (62)–(63)](https://arxiv.org/pdf/1707.01315v3)

There *is* an elementary sufficient range for (1) from a pointwise minor-arc estimate. Dirichlet approximation with denominator limit \(\lceil Y/P\rceil\) puts each minor frequency within \(1/q^2\) of a fraction with \(P\ll q\ll Y/P\) (rounding only changes constants). Vaughan's prime sum bound gives
\[
 J(Y,H)\ll H^{-1}(Y^2/P+Y^{8/5})\log^{O(1)}Y .
\]
Use it at \(Y\) and \(2Y\) for the dyadic sum. The proper prime powers in a von Mangoldt sum have total weight \(O(\sqrt Y\log^2 Y)\). Thus if \(0<\varpi\le2/5\) and \(H\ge Y^{1-\varpi+\varepsilon}\), (1) saves, for instance, \(Y^{\varepsilon/2}\) relative to \(Y\). This pointwise result has a different \(H\)-dependence from the proposed \(1/3\). [Pintz II, (2.2)–(2.6), Vaughan's bound and arc dissection](https://arxiv.org/pdf/1804.09084)

**Proposition 2 (a consequence of a power saving even after clipping).** Fix \(0<\varpi\le1/1000\). If \(J(Y,\lfloor\sqrt Y\rfloor)\ll Y^{1-d}\) for some fixed \(d>0\) and all sufficiently large \(Y\), then there is an \(\eta'>0\) such that \(\zeta(s)\) has no zeros in \(\operatorname{Re}s>1-\eta'\). The deduction below is an implication. It neither assumes nor proves its zero-free conclusion unconditionally. It concerns exactly (1) for the raw dyadic prime sum. A bound uniform for \(H\ge Y^{1/3+\varepsilon}\), \(Y^{7/20+\varepsilon}\), or \(Y^{2/5+\varepsilon}\) with small fixed slack would apply at this test height. An estimate at smaller \(H\) also bounds (1) at larger \(H\) by nesting.

*Proof.* Use the trivial primitive character of conductor one in Thorner–Zaman, Theorem 4.2. Take a zeta zero \(\beta+iT\), \(T\ge3\cdot10^{12}\), with \(1-\beta\le\eta\). Use \(Q=T,\tau=T\). For fixed \(0<\eta<1/(10A)\), the lower requirement \(1/(3A\log(QT))\le\eta\) holds eventually. Their §3 gives
\[
 M=(\alpha_0-1)\{A\eta(1+10^{-7})^{-1}[(2/3)\log(QT)+13.04]+9\},\quad
 N=e^{A_0 M/\eta},\quad N^*=e^{A_1 M/\eta}.
\]
Here \(\alpha_0,A,A_0,A_1\) are the authors' numerical constants. The coefficient of \(\eta\log T\) in \(M\) lies strictly between 36 and 37. In their notation \(A_0>0.0879,\ A_1<11.07\). Thus \(T^3\le N\le N^*\le T^{410}\) for all sufficiently large \(T\) at fixed \(\eta\). Also \(2.67232M\le100\eta\log T+O_\eta(1)\). The zero satisfies their disk hypothesis at \(\tau=T\). The detector implies
\[
 1\le \frac{\eta^3}{200}M e^{2.67232M}
 \int_N^{N^*}\left|\sum_{N<p\le v}\frac{\log p}{p^{1+iT}}\right|^2\,\frac{dv}{v}. \tag{2}
\]
[Thorner–Zaman v4, §3 (i)–(xxii), Hypothesis 4.1 and Theorem 4.2](https://arxiv.org/pdf/2208.11123v4#page=13)

To estimate the sum on a segment \(Y<p\le v\le2Y\), take \(T^3\le Y\le T^{410}\). In the variable \(z=p/Y\) replace the upper cutoff by a smooth transition of width \(T^{-1/4}\). Multiply by a smooth cutoff supported on \([1/2,3]\), equal to 1 on \([1,2]\), and by \(1/z\). The amplitude \(a(z)\) is bounded and \(\|a^{(j)}\|_\infty\ll_j T^{j/4}\), uniformly in \(v\). Since each prime contributes \(\ll\log(2Y)/Y\), the endpoint error is \(O((T^{-1/4}+1/Y)\log(2Y))\), even for an interval shorter than the transition. The sharp lower cutoff is already in \(F_Y\).

Use the Fourier transform with kernel \(e(-\nu z)\) on \(a(z)e^{-iT\log z}\), calling the transform \(b_T(\nu)\). Its \(L^2\) norm is \(O(1)\) by Plancherel. Outside \(I=[-2T,-T/100]\) the phase derivative has magnitude \(\gg T+|\nu|\) on the support. Repeated integration by parts gives \(|b_T(\nu)|\ll_j T^{j/4}(T+|\nu|)^{-j}\) there. Thus its tail has \(L^1\) norm \(O_B(T^{-B})\) for arbitrary fixed \(B\).

Fourier inversion for the smoothed sum gives \(Y^{-1-iT}\int b_T(\nu)F_Y(\nu/Y)\,d\nu\). On \(I/Y\), \(|\nu|\ge T/100>P\) eventually because \(P\le T^{410/1000}\). Every nonzero rational center is at distance at least \(1/P-2T/Y\) from these frequencies, which exceeds \(P/Y\) since \(T\le Y^{1/3}\). The band lies in \(\mathfrak m\), has length \(O(T/Y)=o(Y^{-1/2})\), and fits inside the interval of (1) centered at its own midpoint. Cauchy–Schwarz bounds its contribution by \(Y^{-1}\|b_T\|_2(YJ)^{1/2}\ll Y^{-d/2}\). The discarded Fourier tail costs \(O_B(T^{-B}\log Y)\) by the trivial bound on \(F_Y\).

Split \((N,v]\) into at most \(O(\log T)\) doubling segments, the last one possibly incomplete. With \(a_*=\min(d,1/8)>0\) the resulting partial sum is \(O(T^{-a_*})\), uniformly in \(v\). Integer starts can be used by beginning at \(\lfloor N\rfloor\) and doubling, since the margins in the detector endpoints are strict. Choose \(0<\eta<\min(1/(10A),a_*/100)\). The right side of (2) is \(O_\eta((\log T)^2T^{100\eta-2a_*})=o(1)\). This excludes all such sufficiently high zeros. Conjugation handles negative heights, and the finitely many remaining zeros are a positive distance from \(\operatorname{Re}s=1\) by the classical zero-free line. This proves the implication.

A sieve weight in the short slot, substantially wider low-denominator arcs, or a bound for the *product* \(FG\) can change this argument. The detector uses the raw prime weight and the narrow width \(P/Y\) at zero. It does not rule out a power saving for \(E(X,H)\) by a different dissection.


## 2. Local Fourier energy and the conductor discard

For \(r_{\mathfrak m}(n)=\int_{\mathfrak m}F(\alpha)G(\alpha)e(-n\alpha)\,d\alpha\), one has
\[
 \sum_{X<n\le X+H}|r_{\mathfrak m}(n)|^2
 \ll H\,J(Y,H)\int_{\mathbb T}|G|^2. \tag{3}
\]
Indeed, majorize the output indicator by a nonnegative Schwartz cutoff at scale \(H\), with Fourier support in \([-1/2,1/2]\) before scaling, as in MRT (54). Expanding and applying Poisson summation bounds the left side by \(O(H)\) times the integral of \(|F(\alpha)G(\alpha)F(\beta)G(\beta)|\) on the symmetric subset of \(\mathfrak m^2\) with \(\|\alpha-\beta\|\le1/(2H)\). Apply \(2uv\le u^2+v^2\) to \(u=|F(\alpha)G(\beta)|,\ v=|F(\beta)G(\alpha)|\). The two resulting integrals are equal by symmetry. Integrate first in the coordinate carrying \(|F|^2\) to obtain (3). Parseval gives \(\int|G|^2\ll Y\log^2 X\) for the specified long slot. This retains the entire power of \(Y\) from (1). [MRT, proof of Proposition 3.1](https://arxiv.org/pdf/1707.01315v3#page=32)

Suppose a proof supplies \(J\ll Y^{1-d}\) and a real major coefficient \(\gg YX^{-b}\) on the retained even integers. A missing genuine-prime representation forces a minor coefficient at least this large in absolute value. Dividing (3) by the squared gap gives \(O(HX^{-yd+2b}\log^2 X)\) exceptions, plus the discard. If a proof starts with \(\Lambda\), its gap must also pay for all proper prime powers. In the two-scale case their per-output weight is \(O((\sqrt Y+Y/\sqrt X+X^{1/3})\log^3 X)\) by counting short-slot powers, long-slot squares in a length \(O(Y)\) interval, and long-slot powers of exponent at least three. In §5 the full-scale cost is \(O(\sqrt X\log^3 X)\). The definition used in (3) already takes two genuine primes.

For integers \(d\ge1\) the exact count in \((X,X+H]\), for integral \(X,H\), is
\[
 M_d=\lfloor(X+H)/d\rfloor-\lfloor X/d\rfloor\le\lfloor H/d\rfloor+1. \tag{4}
\]
If \(d>H\) the possible singleton matters, as \((100,101]\) with \(d=101\) shows. For a primitive real quadratic conductor \(r\), put \(r^*=\prod_{p\mid r,\ p\ge5}p\). The odd part is squarefree and the 2-part divides 8, so \(r\le24r^*\). For \(P=X^\lambda=Y^\varpi\) and \(r>P^f\), (4) costs at most \(24HX^{-f\lambda}+1\) for \(r^*\). Discarding also all \(d\mid r,\ d>P^f\), costs \(O_{\kappa,\mathrm{eff}}(X^\kappa(HX^{-f\lambda}+1))\) altogether by the elementary divisor bound. This yields every saving on \(X\) strictly less than \(\min(f\lambda,\theta)\) after a sufficiently small choice of \(\kappa\). It needs no upper bound on \(r^*/H\). For \(r\le P^f\), the effective Page bound gives \((1-\beta_1)\log X\gg_{\lambda,f} P^{-f/2}/\log X\). *If* the regular major terms are small relative to this gap and the large-conductor retained gap is a positive constant in normalized units, (3) and (4) allow
\[
             0<\delta_X<\min(yd-f\lambda,\ f\lambda,\ \theta). \tag{5}
\]
Equation (5) keeps the loss from squaring the gap. Uniqueness of the real zero by itself supplies neither major coefficient. [Thorner–Zaman v4, Theorem 2.6 and Propositions 6.2–6.4](https://arxiv.org/pdf/2208.11123v4) · [AC3, §§3–5, signed coefficients and quadratic conductor](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

## 3. What survives at \(19/100\)

The pair \(y>17/30,\ \theta>y/3\) has a solution exactly when \(\theta>17/90\). At \(\theta=19/100\) take \(y=341/600\), \(t=173/400\), \(T=X^t\), and \(P=X^\lambda,\ \lambda=10^{-6}\). Then
\[
 y-17/30=1/600,\quad \theta-y/3=1/1800,\quad
 t-(1-y)=1/1200,\quad 1-(30/13)t=1/520.
\]
In these same parameters \(P=Y^{3/1705000}\), and \(H=Y^{114/341}<\sqrt Y\). By nesting the integration intervals, a raw bound \(J(Y,H)\ll Y^{1-d}\) uniform in \(X\) here already implies the zero-free conclusion of Proposition 2. If starts are restricted to integers, \(\lfloor X^y\rfloor\) attains every sufficiently large integer since \(0<y<1\). Also \(T\gg XP/Y\). For a smooth bump at \(X\) of width \(Y\) the gamma phase varies on scale \(|\gamma|Y/X\), while an arc frequency gives variation \(O(P/q)\). This explains the height \(X^{1-y+\text{slack}}\) even on the principal arc. In the unsmoothed interval formula the per-character endpoint error \(O(X\log^{O(1)} X/T)\) also has room at this choice. [Guth–Maynard, Corollary 1.3 and §13.2](https://arxiv.org/pdf/2405.20552v2) · [AB3, fixed-character proof and truncation](../wave8_1plus1_guth_maynard_short/THEOREMS.md)

Guth–Maynard Theorem 1.1 concerns bounded coefficients and separated ordinates. Their Theorem 1.2 and (1.4) count *zeta* zeros. Corollary 1.3 gives the prime number asymptotic for \(x^{17/30+\varepsilon}\le h\le x^{0.99}\). In §13.2 the relative error obtained from (13.3) and the zero-free region is subpolynomial. AB3 gives a fixed-character extension with a polynomial conductor cost. Its piecewise density coefficient \(A(u)\), for \(u=1-\beta\), is \(2\) on \([0,1/6]\), \(3/(2-3u)\) on \([1/6,1/5]\), \(15/(8-5u)\) on \([1/5,3/10]\), and \(3/(1+u)\) on \([3/10,1/2]\). The maximum of this envelope is \(30/13\). The loss \(X^{o(1)}\) is harmless on compact subintervals away from \(u=0\). [Guth–Maynard, Theorems 1.1–1.2](https://arxiv.org/pdf/2405.20552v2) · [AB3, §1 and its Huxley conductor term](../wave8_1plus1_guth_maynard_short/THEOREMS.md)

**Proposition 3 (a polynomial-conductor zero sum).** At the displayed test point,
\[
 \sum_{d\le P}\ \sum_{\chi\bmod d}^{*}
  \sum_{\substack{L(\beta+i\gamma,\chi)=0,\ |\gamma|\le T\\0<\beta\le 19/20}}
        X^{\beta-1}\ll X^{-1/12000}. \tag{6}
\]
The last sum uses nontrivial zeros with multiplicity. This particular estimate uses the following independently public hybrid theorem. As \(d\le P<T\), every \(d\) is \(T\)-smooth. Chen–Gupta–Li v2, Theorem 1.2, in its \(T\)-smooth case, counts **all** characters modulo \(d\) by \((dT)^{(30/13)v+o(1)}\) at \(\sigma=1-v,\ 1/2<\sigma<1\). Thus on a fixed mesh of width \(h_0=10^{-6}\) in \(1/20\le u<1/2\) a bin with left end \(u\) and right end \(v\) contributes at most
\[
 X^{-u+\lambda+(30/13)(t+\lambda)v+10^{-6}}
\]
after summation over the moduli. The finite mesh permits a common threshold for the arbitrarily small exponent loss. Put \(A=(30/13)(t+\lambda)\). The saving is at least \((1-A)/20-\lambda-Ah_0-10^{-6}>1/12000\). For \(u\ge1/2-h_0\) the elementary total zero count over the family is \(O(P^2T\log(2PT))\), giving saving \(1/2-h_0-2\lambda-t>1/12000\) with room for the logarithm. This covers the boundary of the density theorem as well as \(u>1/2\). Analogously every \(y>17/30\) with \(y<1\) permits \(1-y<t<13/30\) and sufficiently small \(\lambda>0\) for a power on each fixed compact strip. Equation (6) is a bound for a zero sum. It gives no pointwise assertion for the remaining zeros or the full Goldbach major coefficient. [Chen–Gupta–Li v2, Theorem 1.2](https://arxiv.org/html/2507.08296v2#S1) · [Thorner–Zaman v4, Lemma 2.8, unit-height zero counts](https://arxiv.org/pdf/2208.11123v4)

| \(u\) range | Fixed-character coefficient bound | Lowest guaranteed \(u(1-t\sup A)\) on this strip, before conductor costs |
|---|---:|---:|
| \(0<u\le1/20\) | \(2\) | infimum \(0\) |
| \(1/20\le u\le1/6\) | \(2\) | \(27/4000\) |
| \(1/6\le u\le1/5\) | \(15/7\) | \(41/3360\) |
| \(1/5\le u\le3/10\) | \(30/13\) | \(1/2600\) |
| \(3/10\le u\le1/2\) | \(30/13\) | \(3/5200\) |
| \(u>1/2\) | total zero count | \(1/2-t=27/400\) |

## 4. Near-one zeros and a sieve minorant

For \(u=C/\log X\), \(X^{-u}=e^{-C}\) and \(Y^{-u}=e^{-Cy}\). A zero-free boundary approaching 1, even of Vinogradov–Korobov type, does not turn those weights into \(X^{-d}\) with a fixed \(d>0\). Siegel's bound for the exceptional zero, when available, concerns that zero. A pointwise *positive* lower major coefficient can suffice for an exceptional-set proof even if its terms have only a small constant error. Establishing such positivity requires keeping track of the relevant signed terms or another argument that controls the coefficient. [Guth–Maynard, §13.2](https://arxiv.org/pdf/2405.20552v2) · [Montgomery–Vaughan, §§5–7](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

In Pintz I Theorem 1, \(P_0\le X^{4/9-\varepsilon}\) and some \(P_0 X^{-\varepsilon}\le P\le P_0\) works. Both prime sums have the full native scale specified in (2.8)–(2.12). The beta-integral for that problem permits \(|\gamma_i|\le U\) with fixed \(U\) after a tail estimate. For a translated interval of length \(Y\ll X\) at frequency zero, the normalized transform includes \(\int v(s)(1+sY/X)^{-u+i\gamma}\,ds\), with \(v\) a nonnegative smooth bump. For \(|\gamma|\le c X/Y\) with small fixed \(c>0\), its real part is bounded below uniformly for \(0<u\le1\). Ordinates growing like \(X/Y\) are therefore not removed by the full-scale oscillatory tail. The short slot has its own transform, and the two slots need a joint major-arc estimate or a different positive lower model. [Pintz I, Theorem 1, (1.22), (2.8)–(2.12)](https://arxiv.org/pdf/1804.05561) · [Pintz II, (2.26)–(2.44)](https://arxiv.org/pdf/1804.09084)

The numerical problem with copying the AC3 estimate can be seen even with all positive conductor losses deleted. Near \(u=0\) Jutila's (1.8) costs \(T^{(2+\varepsilon)u}\) at unit conductor. For (1.10) the common modulus times \(1+|\gamma|\) has to accommodate \(T\), giving a repulsion exponent at least \(2t\) when uniform up to that height. In the absolute-value integral of AC3 (7), the *best limiting power supplied by these two envelopes* relative to the small real gap is at most \((1-2t)/(2t)\), treating both in \(X\)-units. At \(t=173/400\) this is \(27/173<1\). Making the exceptional gap small does not make that estimate small relative to the gap. Even in this optimistic calculation, a relative exponent above 1 requires \(t<1/4\). Thorner–Zaman Theorem 1.2 also uses a **joint** family bound on both modulus and height. With \(T\) of polynomial size, inserting \(Q=P\) into that theorem does not cover the ordinates. These are limitations of the specified sufficient bounds. [Jutila, Theorems 1–2, (1.8), (1.10)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Thorner–Zaman v4, (1.2), Theorem 1.2](https://arxiv.org/pdf/2208.11123v4) · [AC3, (4)–(9)](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

Alweiss–Luo Theorem 2.3(i) gives a signed pointwise minorant of the prime indicator on \([2,x)\). Part (ii) gives mass on a reference interval of length \(z_0=x\exp(-3(\log x)^{1/3})\). Part (iii) subtracts the reference mass scaled by \(h/(z_0\varphi(q))\) and averages the maximum discrepancy over \(q\le Q\). Its range \(x^{21/40}\le z\le x,\ Q\le z x^{-21/40+\varepsilon_0}\) does permit polynomial \(Q\) for \(z=X^y,\ y>21/40,\ x\asymp X\). The conclusion is \(O_A(z(\log x)^{-A})\). This is a genuine distribution result at polynomial moduli, with a logarithmic error. It supplies no \(O(z^{1-d})\) remainder and no signed short-interval major coefficient in the presence of an arbitrary near-one zero. A signed lower weight can be paired with a nonnegative genuine-prime weight. Multiplying two independent signed minorants need not give a lower bound. [Alweiss–Luo, Theorem 2.3(i)–(iii)](https://arxiv.org/pdf/1707.05437#page=8) · [AC4, asymmetric use of a signed minorant](../wave9_1plus1_asymmetric_harman_short/THEOREMS.md)



## 5. An effective bound by localizing the full-scale argument

**Theorem 4.** For \(5/6<\theta\le1\), putting \(H=X^\theta\), one has
\[
 E(X,H)\ll_{\theta,\mathrm{eff}} X^{\theta-(\theta-5/6)/16}. \tag{7}
\]
Here the implied constant and starting point are computable for each specified rational \(\theta\). The proof describes the dependence for real \(\theta\) below. This is a sufficient range from the full-scale proof. In particular it gives \(E(X,X^{9/10})\ll_{\mathrm{eff}}X^{43/48}\). Its analytic inputs are the full-scale lemmas of AC3 §§2–4. Their stated global corollary (11) alone would only give a saving by restriction for \(\theta>16/17\). We localize the explicit divisibility conditions *before* taking their cardinalities.

*Choice of scales.* First take rational \(f=\theta-5/6\in(0,1/6]\), \(B=6+6f,\ w=1/B\). Apply AC3 on the block \(Z/2<n\le Z\) with \(Z=2X\). The entire output interval is in this block. Here both input supports are of full native scale. In the very-close-zero branch \(P_s=Z^w\). In the other branch the auxiliary full-scale parameter for Pintz is \(2Z\). Factors of 2 are absorbed in the implied constants. Choose the admissible exponent loss \(e_P\) for Pintz smaller than \(f/400\). Choose auxiliary logarithmic and divisor losses so their combined exponent in each final bound is at most \(f/100\), decreasing them further when required by a strict intermediate inequality. [AC3, §2, (3)–(11)](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

*No very close real zero.* Use AC3 §2 with conductor-lcm cutoff \((2Z)^{wf}\). Its proof uses \(1/(wf)>8,\ wf<w,\ w<2/5,\ w<4/9\), and \(0<e_P<w-wf\), all strict in the present range. The density estimate with fixed height bounds the number of relevant characters and zeros per block by an effective constant \(K\). The lcm \(D\) of the conductors in each of at most \(2^K\) subsets divides \(Ln\), where \(L\) is fixed effectively in terms of the height. If \(D>(2Z)^{wf}\), count these integers in the output interval using (4) with modulus \(D/(D,L)\). This gives \(O_{\mathrm{eff}}(H Z^{-wf}+1)\) after summing the subsets. Otherwise pad the common modulus to \(q\asymp Z^{wf}\) as in AC3. A non-extracted zero has \((1-\beta)\log q\ge b>0\) on the fixed rectangle, with effective \(b\) independent of the rectangle size after the threshold is enlarged. The zero-sum estimate AC3 (1) applies with \(M=\log(2Z)/\log q\ge1/(wf)>8\). The positive major margin and the fixed-height tails in AC3 (2) follow in the same order of choices. The global minor energy is \(\ll Z^3 P^{-1}\log^C Z\), and the positive gap is \(\gg Z\). The retained cost on our subset is consequently \(O_{\kappa,\mathrm{eff}}(Z^{1-w+e_P+\kappa})\). These inputs retain true primes in the representation. [Pintz I, Theorem 1 and (2.12)](https://arxiv.org/pdf/1804.05561) · [Pintz II, (2.26)–(2.30)](https://arxiv.org/pdf/1804.09084) · [AC3, §2, including the fixed-modulus Maynard estimate](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

*Very close real zero.* Here the two cutoffs in AC3 §3 are \(d\le P_s\) and \(T_d=16\max(P_s/d,P_s^s)\) for small fixed \(s>0\). These fit the full-scale smooth transform. Put \(\Delta=(1-\beta_1)\log P_s\). The small-conductor gap satisfies \(g=\min(1,B\Delta)\gg_{B,f}P_s^{-f/2}/\log P_s\) by the effective Page bound. We verify the range change from the numerical example \(f=1/2\) in AC3 to \(0<f\le1/6\).

* For \(0<u\le u_0\) choose \(u_0\) strictly between \(f/[2(B-4)]\) and \([1-2(1+f)/(B-4)]/6\). The interval is nonempty because \(B>6+5f\), and lies in \((0,1/6)\). Choose \(c>(2+e)(2+s+2/J_0)\) close to 4. Choose \(z_s>1+f+s,\ z_l>2+s\), \(k_i>(2+e)z_i/(1-6u_0)\) with \(B-c>k_s\) and \((B-c)u_0>f/2\). Such positive rational padding exists by the two strict cutoff inequalities. Jutila (1.8) in the \(J_0\) conductor boxes and (1.10) on a common multiple yield AC3 (7), \(O(\Delta^{(B-c)/k_i})\). For \(r\le P_s^f\) the exponent exceeds 1. For \(r>P_s^f\) it is positive. Choosing the closeness threshold effectively after these constants makes the regular sum arbitrarily small relative to \(g\) or to 1, respectively.
* For \(u_0<u\le1/5\), AC3 (4) integrated from \(u_0\log P_s\) gives \(O(P_s^{-(B-c)u_0})\). This saves strictly more than \(f/2\) in \(P_s\)-units.
* For \(1/5\le u\le1/2\), the Montgomery density exponent on the boxes is at most \(5.01u\) after shrinking padding. The saving \((B-5.01)/5> f/2\) holds throughout the proposed range. For \(u>1/2\) the total number of zeros gives saving \(B/2-(2+s+2/J_0)>f/2\).
* For the high ordinates the normalized tail costs \(P_s^{5/2-s(j-1)}\log^{O(1)}Z\). Choose \(s(j-1)>3\). The residue and shifted-line errors in AC3 §3 have savings \(B-5/2\) and \(3B/2-9/2\) in \(P_s\)-units. Each exceeds \(f/2\). Thus AC3 (9) holds at these parameters. The \(P_s^{5/2}\) primitive-character induction error, the \(O(\sqrt Z\log^3 Z)\) stripping cost and the completion error in AC3 §4 are below the respective gaps, using \(B-5/2>f/2,\ B/2>f/2,\ 3f/2<1\). On the large-conductor retained set, completion uses \((n,r)\le P_s^f\).

[Jutila, (1.8) and (1.10)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [AC3, (3)–(10) including the Archimedean tail estimates, completion and the signed real-zero model](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

The full-scale model gives a positive major gap \(\gg Zg\) on small conductors. The global minor energy \(\ll Z^3P_s^{-1}\log^C Z\), divided by its square, costs \(O_{\kappa,\mathrm{eff}}(Z^{1-w(1-f)+\kappa})\). On large conductors the gap on retained integers is \(\gg Z\). The cost there is \(O_{\kappa,\mathrm{eff}}(Z^{1-w+\kappa})\), plus the progressions in (4), whose contribution in this interval is \(O_{\kappa,\mathrm{eff}}(Z^\kappa(HZ^{-wf}+1))\). The signed model, its \(2/3\) lower bound away from multiples of \(r^*\), and the removal of all higher prime powers are the ones in AC3 §4. Restriction to a subinterval only reduces a sum of nonnegative squares.

Combining the three cases, the available savings before the final losses include \(wf\) on the local discard, \(\theta-[1-w(1-f)]\) on the charged energy, and \(\theta\) on the singleton. Here
\[
 wf\ge f/7,\qquad
 \theta-[1-w(1-f)] = f-\frac{f}{3(1+f)}\ge 2f/3.
\]
The no-very-close case has at least the same final room if \(e_P\) and the remaining losses are budgeted as above. Subtracting \(f/100\) still leaves more than \(f/16\) in all cases. Every choice uses strict rational inequalities, effective estimates, or the finite searches specified in AC3. This argument does not give a numerical value of \(X_0\). For real \(\theta\) choose rational \(f'\) strictly between \((\theta-5/6)/2\) and \(\theta-5/6\) and use \(f'\) in the construction. The guaranteed discard saving is at least \(f'(1/7-1/100)>(\theta-5/6)/16\), and the energy and endpoint margins are larger. Rational enclosures for the supplied exponent suffice to find \(f'\). This proves (7). The [exact certificate](results.json) gives rational witnesses for the zero strips and height cutoffs at \(\theta=167/200,9/10,1\).

At \(\theta=9/10\), use \(S=\lfloor X^{1/240}\rfloor\). All the discarded progressions have spacing \(\gg X^{1/96}\) up to constants depending on the fixed parameters, hence at least \(S^2\) eventually. Their number is \(O(S)\). The count of large residuals on the block is \(O(X^{41/48+\kappa})\) for sufficiently small \(\kappa\), hence \(O(S^{210})\). Extend the indicator of these residuals by zero off the block. The Lean theorem <code>nine_tenths_of_full_scale</code> takes exactly such a cover and proves \(E(X,H)S\le3CH\), where \(C\) bounds both counts. It proves from the exact floors that \(S^{216}\le H\). This makes the transition from the analytic estimates to the numerical exponent uniform in every integer start.

## 6. A positive result on exceptional-conductor blocks

**Proposition 5.** Fix \(0<a\le b\le1/10\). Suppose there is a primitive quadratic character of conductor \(X^a\le r\le X^b\) with a real zero \(1-1/(\eta\log r)\) and \(\eta\ge\eta_0(a)\). For sufficiently large \(X\) and all \(0<H\le X\),
\[
                          E(X,H)\le24H X^{-a}+1. \tag{8}
\]
The quantifier is over blocks satisfying this exceptional-character hypothesis.

Indeed, in Matomäki–Merikoski Theorem 1.4 put \(h=n\) for each even \(n\in(X,X+H]\), with \(C=1,\varepsilon=1/10\). Their \(V=\log n/\log r\) belongs to \([10,2/a]\), so \(n\ge r^{10}\). Every even \(n\) with \(r^*\nmid n\) misses a prime \(\ell\ge5\) dividing \(r\). The signed correction to 1 in their formula has absolute value \(\le1/(\ell-2)\le1/3\), and all its other local factors have magnitude at most 1. Their singular series \(\mathfrak S_n\asymp n/\varphi(n)\) on even \(n\). The relative error controlled by their theorem tends uniformly to zero upon first increasing \(\eta_0(a)\), then \(X_0(a)\). Indeed, its three terms are bounded by \(e^{-\sqrt{10\log\eta}}, e^{-(\log X)^{1/2}}\), and \((2/a)(\log\eta)^6/\eta\), times a fixed constant. Hence the full \(\Lambda*\Lambda(n)\gg n\mathfrak S_n\). The total from pairs with at least one proper prime power is \(O(\sqrt n\log^3 n)\), so every such \(n\) has two genuine primes. Count the remaining multiples by (4). For \(a=1/1000,\ b=1/20,\ H=X^{19/100}\), this gives \(O(X^{189/1000})\) on those blocks. The thresholds in this application have not been certified effective. No assumption about the existence or frequency of these blocks enters (7). [Matomäki–Merikoski v2, Theorem 1.4, singular series on p. 1 and (6)](https://arxiv.org/pdf/2112.11412v2)

## 7. Verification and scope

The [standalone Lean package](../../lean/PowerSavingShort1Plus1/README.md) defines a genuine prime by its positive divisors and proves correctness of a decision procedure for \(n=p+p'\). It proves the exact count (4), its rational-power consequence with the endpoint, a finite Gram expansion and Parseval identity, the local energy inequality for symmetric frequency neighborhoods, the resulting exception count, and a full-scale localization theorem with an arbitrary list of discarded progressions. Its uniform power-saving theorem takes the analytic estimates as explicit hypotheses. No theorem in the package supplies those analytic inputs at \(19/100\). The proof of (7) invokes classical analysis from AC3 in this manuscript. The kernel checks the finite reductions and the rational schedules. The zero detector, the continuous transforms, and the cited density theorems have no Lean formalization in this package.

The [Python laboratory](powersaving_short_lab.py) uses exact integers and rational arithmetic. It checks every rational strip endpoint using its monotonicity, realizes the strict full-scale padding at three test exponents, verifies (4) on 301,056 windows with spacings, and checks 240 complex Fourier examples and 468 prime-pair windows, including restricted sums with actual missing pairs. Two explicit null entries in [results.json](results.json) record the unproved unconditional and effective savings at \(19/100\). Small windows and the finite Gram calculation provide reproducible test cases for the formal reductions.

