# Short smooth Dirichlet polynomials and effective two-prime exceptions

For real \(X\ge 1\) and integer \(H\ge0\) put
\[
 E(X,H)=\#\{X<n\le X+H:\ n\ge4,\ 2\mid n,\
                  \nexists\,p,q\ \text{prime with }p+q=n\}.
\]
Equal primes are allowed. The long prime need not have a prescribed residue.

**Theorem 1.** Put
\[
 \kappa=13/84,\qquad h_*={247\over1325},\qquad
 y_0={17\over30},\qquad \theta_*=y_0h_*={4199\over39750}.
\]
For \(\theta_*<\theta\le1\), choose any rational
\(0<a\le\min(1/128,\theta-\theta_*)\). Set
\[
 \omega=\min(1/5000000,a/400),\qquad d={\omega\over160}.
 \tag{1}
\]
Then, for every \(\epsilon>0\), effectively and uniformly in the starting point,
\[
 E(X,\lfloor X^\theta\rfloor)\ll_{a,\epsilon}X^{\theta-d+\epsilon}.
 \tag{2}
\]
In particular \(d=1/800000000\) works at \(\theta=1/9\) and throughout \(17/150<\theta\le1\). The proof gives no assertion at \(\theta_*\). Positive saving with no displayed epsilon follows, for example, by taking \(\epsilon=d/2\).

**Theorem 2.** The short-slot inequalities in §§2–4 have exact uniform boundary \(h_*\) as the conductor exponent tends to zero, in the domain \(1/6<h\le1/5,\ 1-h\le\tau\le1\). They cover every admissible vector of factor lengths. Their extremizer has three equal smooth factors. This is optimality for the stated collection of inequalities. It makes no optimality assertion for Goldbach representations, or for estimates of a signed, unmajorized Fourier integral.

The new input to the reduction is the pointwise estimate (7) for a **moving second moment**. Its phase is the logarithm of a ratio of neighboring integers. Bourgain's exponent-pair theorem applies to this phase even when a critical-line subconvexity bound for a single factor is too weak. For (1), we use two different zero detectors and orient the bilinear sums before choosing a derivative order. The long-slot sieve and its arithmetic completion come from [AP4, §§2–6](../wave22_1plus1_minorant_sub325_short/THEOREMS.md). The published estimates used below include [Bourgain, Theorem 6](https://arxiv.org/pdf/1408.5794#page=20), [Guth–Maynard, Theorem 1.1](https://annals.math.princeton.edu/2026/203-2/p06), [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3), and [Matomäki–Radziwiłł–Tao (MRT), §§2, 3, 5](https://arxiv.org/pdf/1707.01315). The deductions combining them are part of this manuscript.

## 1. Scales and reduction to boxes

Write \(L=\log X,\ e(x)=e^{2\pi ix}\). For one block take
\[
 y=y_0+a,\quad b=\theta_*+a,\quad h=b/y,\quad Y=X^y,\quad H=\lfloor X^b\rfloor,\qquad
 \lambda=\omega/40,\quad g=\lambda/4,\quad p=\lambda/y,\quad V=X^\lambda .
\]
In particular \(h_*+10000p<h<1/5\), \(1000p<1/20000\), \(y-b+10\lambda<.47\), and \(2y-(12/5)(y-b+10\lambda)>1/40\). Floors of the cutoffs have no effect on these strict comparisons. Let \(C\) consist of the arcs \(q\le P_c=\lfloor X^\omega\rfloor,\ |\xi|\le P_c/(qY)\) about reduced fractions. Let \(M\) consist of the arcs \(q\le \lfloor V\rfloor,\ |\xi|\le1/(q Q_0)\), \(Q_0=\lfloor X^{b-4\lambda}\rfloor\). Distinct centers cannot overlap across these families since \(P_c/Q_0+VP_c/Y<1\), or within a family by \(2P_c^2<Y,\ 2V<Q_0\). Write \(A=M\setminus C\) and \(\mathfrak m=\mathbb T\setminus(C\cup M)\).

Take \(W_F(x)=w_F(x/Y)\), \(W_G(v)=w_G((X-v)/Y)\). The smooth functions take values in \([0,1]\). Their respective supports are \([1/4,3/4]\) and \([1/8,7/8]\), and they equal one on \([3/8,5/8]\) and \([1/4,3/4]\). Thus \(\int W_F(x)W_G(n-x)\,dx\ge Y/4\) throughout the block for large \(X\). Write \(S_F,S_\nu\) for the positive-frequency exponential transforms of \(W_F\Lambda,W_G\nu\), where §5 defines \(\nu\). For each arc family \(U\), let \(R_U(n)=\int_U S_F(\alpha)S_\nu(\alpha)e(-n\alpha)\,d\alpha\). The three families are symmetric under negation, so their contributions are real. The required short-slot bound is
\[
 \sup_{\alpha\notin M}\int_{\|\xi-\alpha\|\le 1/(2H)} |S_F(\xi)|^2\,d\xi
       \ll_a Y V^{-1/2}(1+L)^{O(1)} .                         \tag{3}
\]
Here and below the scale comparisons use fixed support ratios. Write \(w'=|\alpha-a_0/q|\) for a Dirichlet approximation of order \(\lfloor V\rfloor\). Thus \(q\le V,\ (qQ_0)^{-1}<w'\ll1/(qV),\ B=w'H,\ qB\gg V^4\). On prime powers sharing a prime with \(q\), the unweighted exponential sum has cost \(O(L^2)\). Apply MRT Proposition 5.1(i) to the additive twist on the units before the character expansion as in [AM4 §6](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md). Its error divided by \(Y\) is \(O((V^{-1/3}+1/B)^2L^2)\). The induced Gauss coefficient has modulus \(\ll L/\sqrt q\). It remains to bound, for each box \(D\),
\[
 {\cal I}={1\over qB^2Y}\int_{I_T}
  \left(\sum_{\chi\bmod q}\int_{t-B}^{t+B}|D(1/2+is,\chi)|\,ds\right)^2dt
     \ll_a V^{-1/2}(1+L)^{O(1)}.                                \tag{4}
\]
On the enlarged dyadic ordinate interval \(|t|\asymp T\) one has \(w'Y V^{-1/2}\ll T\ll w'YV^{1/3}\). Hence \(1-h\le\tau=\log_Y T\le1,\ qT/Y\ll V^{-2/3}\), and \(|\log_Y B-(h+\tau-1)|\le p\) eventually. The enlargement includes the moving window and a common Mellin displacement of size at most \(V\). Removing the total smooth cutoff by Mellin inversion has integrable cost. Repeated differentiation of order depending on \(p\) makes its tail negligible.

Use Heath-Brown's order-six identity on \([1,2Y]\), with terms \((\mu 1_{n\le(2Y)^{1/6}})^{*j}*1^{*(j-1)}*\log\), signed binomial coefficients, \(1\le j\le6\). The identity follows by expanding the sixth convolution power of \(1_{\{1\}}-(\mu 1_{n\le(2Y)^{1/6}})*1\), supported above \(2Y\). Dyadically partition the unrestricted factors smoothly. There are \(O(L^{12})\) boxes. A group of length \(N\in[V^2,H/V^2]\) and its complement can be handled by the hybrid mean square \(O((qZ+D_0)L^{O(1)})\) for a normalized polynomial of length \(D_0\) on an interval of length \(Z\), first to the group locally and then to the complement after Fubini. In (4) the four costs are \(qT/Y,1/N,NT/(BY),1/(qB)\), each \(O(V^{-2/3})\). The hybrid estimate follows by character orthogonality and spacing of logarithms in each residue class.

If necessary join factors smaller than \(V^2\) up to first crossing. Their first crossing has size at most \(V^4<H/V^2\). Otherwise their whole product \(N_0\) is smaller than \(V^2\). Every remaining factor has length \(>H/V^2\), hence is smooth because \(h-2p>1/6\). Six such factors would exceed the total length. With one or two, use the local hybrid mean square for \(N_0\). The complementary full-height mean square is \(\ll qT V^{1/12}\) by Cauchy and the smooth fourth moments. For example, sum MRT Proposition 2.13 on alternate intervals of length \(V^2\sqrt T\). Its two terms sum to \(O(qT(qT)^{p/32})\). Mellin inversion of each fixed smooth factor, including the logarithmic weight, transfers this to the polynomial with at most the displayed loss. The principal residue decays rapidly at these heights. The costs in (4) are \(\ll V^{1/12}(qT/Y+N_0T/(BY))L^{O(1)}\).

## 2. Moving variance and the oscillating off-diagonal

Take a fixed nonnegative Schwartz majorant \(\phi\ge1\) on \([-3,3]\) with compactly supported Fourier transform, obtained by rescaling a squared transform of a smooth bump. For a normalized polynomial \(P(s)=\sum_{n\asymp M_1}a_n n^{-1/2-is}\), put \(W_P(t)=\int\phi((s-t)/B)|P(s)|^2ds\) and \(d_P=B\widehat\phi(0)\sum |a_n|^2/n\). If \(|a_n|\le U\), then
\[
 \int_{I_T}|W_P-d_P|^2\ll U^4(T+M_1^2)B\log^2(2M_1),\qquad
 \int_{I_T}W_P\ll U^2B(T+M_1)\log(2M_1).                       \tag{5}
\]
For a reduced off-diagonal ratio \(u/v\) there are \(O(v/B)\) admissible numerators when any exist. Its coefficient after summing common multiples is \(O(BU^2/v)\). The distinct logarithms are \(\gg M_1^{-2}\) apart. Integrating their Gram matrix gives the first inequality. The second follows by integrating the ordinary mean square on translates of the interval.

If two complementary groups have lengths \(M_1,M_2\), Cauchy within the window gives the product of their \(W\)'s. Expand this as \(d_1 W_2+d_2 W_1-d_1d_2+(W_1-d_1)(W_2-d_2)\). Applied to each character, (5) bounds (4) by
\[
 Y^{p/30}\left\{ {q(T+M_1+M_2)\over Y}
       +{q\sqrt{(T+M_1^2)(T+M_2^2)}\over BY}\right\}.
 \tag{6}
\]
The tiny group stays in one of the two polynomials. Fixed divisor bounds with exponent \(<p/10000\) suffice. This saves \(V^{1/2}\) if the larger exponent is at most \(h+\tau/2-20p\). Indeed the radical is bounded by \(T+(M_1+M_2)\sqrt T+M_1M_2\). Use \(T\ll BYV^{1/3}/H,\ q/B\ll V^{-2}\) and \(M_1M_2\asymp Y\).

**Lemma 3 (individual smooth window).** Write \(M_i=Y^m\) and \(P_i(s)=\sum w(n/M_i)\chi(n)n^{-1/2-is}\). On a cell with \(\tau>2m+c\) for fixed \(c>0\), for every \(\eta>0\),
\[
 {W_{P_i}(t)\over B}\ll_{c,\eta} Y^\eta
       \{1+ q^{1/2} M_i^{1/2} B^{-1}(T/B)^{13/84}\}.               \tag{7}
\]
Fixed powers of \(L\) may accompany a logarithmic factor. Without the condition on the cell, if \(m\ge .18,\ 4/5-o(1)\le\tau\le1\), then uniformly
\[
                    |P_i(t)|^2\ll Y^{m-1/250}.                      \tag{8}
\]

To prove (7) expand \(W/B\). The diagonal is \(O(L^{O(1)})\). Write \(n+d\) for the other index, taking \(d>0\) by symmetry. The Fourier support imposes \(1\le d\ll M_i/B\). The new smooth weight contains \(\widehat\phi(B\log(1+d/n)/(2\pi))\). Its supremum and total variation, including both original cutoffs and normalization, are \(O(M_i^{-1}L^{O(1)})\) uniformly in \(d\). Split \(n=q\ell+r\) into classes modulo \(q\). \(\chi(n+d)\overline{\chi(n)}\) is constant there. The phase in cycles is \(\pm(t/2\pi)\log(1+d/(q\ell+r))\). On a dyadic \(\ell\)-interval of length parameter \(M_i/q\) its dimensionless phase scale is \(G\asymp T d/M_i\). After choosing a sign its first derivative and every fixed number of subsequent derivatives agree with those of the leading first derivative \(c_1\ell^{-2}\) to relative error \(O_j((q+d)/M_i)\). This follows by differentiating the two reciprocals, or by integrating \(1/(q\ell+r+v)\) in \(0\le v\le d\). Here \(q/M_i+1/B=o(1)\). The exponent-pair smooth phase condition holds with \(s=2\). Also \(G\gg M_i/q\) even at \(d=1\). Bourgain's Theorem 6, including subintervals, bounds the unweighted sum on a class by \(Y^\eta(M_i/q)^{1/2}G^\kappa\). Partial summation, summation over classes, and \(\sum_{d\ll M_i/B}d^\kappa\ll (M_i/B)^{1+\kappa}\) give (7). If the shift range is empty only the diagonal occurs. This is a use of Bourgain's **exponent pair for sums**. His zeta subconvexity bound alone gives a different inequality. [Bourgain, §5](https://arxiv.org/pdf/1408.5794#page=20)

For (8) use Heath-Brown's eighth derivative test on each period class for the undifferenced logarithmic phase. For a length parameter \(D\), phase scale \(G\), and fixed-sign \(k\)-th derivative comparable to \(G/D^k\), the normalized three terms from his Theorem 1 are
\[
 D^\eta\{(G/D^k)^{1/[k(k-1)]}+D^{-1/[k(k-1)]}
                          +G^{-2/[k^2(k-1)]}\}.                   \tag{9}
\]
The bound also holds normalized by the original \(D\) on shortened intervals because after multiplication by length the powers of the actual length in the theorem are nonnegative with derivative size fixed. Take \(D\asymp M_i/q,\ G\asymp T,\ k=8\). Each term saves more than \(Y^{1/400}\) before a sufficiently small epsilon and logarithms. This proves (8). [Heath-Brown, Theorem 1](https://arxiv.org/pdf/1601.04493#page=3)

## 3. A certificate covering every box and height

There remain \(r=3,4,5\) smooth factors. Use \(m_i\) for the logarithms of their lengths normalized by the logarithm of their product. They sum to one. Any subset exponent differs from its actual base-\(Y\) logarithm by at most \(4p\) eventually. Order \(m_1\le\cdots\le m_r\). Use \(\beta=h+\tau-1\) and \(\delta_s=1000p\). In this section write \(e_s=\delta_s\). All the following inequalities concern a putative failure of (3) in (4).

* Every \(m_i\ge h-e_s\). Every nonempty proper split, of nominal length exponent \(\mu\) and complement \(1-\mu\), satisfies \(\max(\mu,1-\mu)\ge h+\tau/2-e_s\) by (6). To see that \(\tau<.98\), for a triple take the largest against its complement (bounds \(1-2(h-e_s),2/3\)). For four or five take two against the rest (both at most \(1-2(h-e_s)\)).
* Drop the tiny group at squared cost \(Y^{2p+o(p)}\). Use Cauchy in characters then sum the fixed-character bounds, at cost at most \(q\). Dyadically localize the smooth factors at \(Y^{f_i}\). Values below \(Y^{-2}\) are negligible by trivial bounds on the other factors. Denote \(F=\sum f_i\). In bins \(J\) of length \(B\), let \(s_J\) be the measure of the common level set. Before the factors \(q,N_0\), the normalized numerator is \(\ll Y^{2F}\sum_J s_J^2/B\) by neighboring-bin Cauchy. The ordinary product mean gives \(Y^{2F}\sum_J s_J\ll Y^{1+p/20}\). Bins with \(s_J< B Y^{-40p}\) suffice with a strict saving. For the others let \(Y^R=\sum_J s_J\). Failure forces \(R+2F\ge1-e_s\). The number of levels, boxes and height ranges costs only fixed powers of \(L\).
* For a subset with length exponent \(\mu\) and level sum \(f_J\), the ordinary mean gives \(R+2f_J\le\max(\tau,\mu)+e_s\). Apply it to a singleton's complement and use (8). The length alternative would give \(m_i-2f_i\le2e_s\), contradicting (8) even after the \(4p\) conversion. Thus
\[
                  2f_i\ge1-\tau-2e_s .                              \tag{10}
\]
In particular all levels exceed .009, and the diagonal of each moving moment is negligible on an occupied bin.
* Each occupied bin contributes \(W_i(t)\gg B Y^{2f_i-40p}\) throughout that bin, since \(\phi\ge1\) on \([-3,3]\). Apply (5). The union of bins has length at least \(Y^R\). Full-height smooth fourth moments also apply. Consequently
\[
 R+\beta+4f_i\le\max(\tau,2m_i)+e_s,\qquad R+4f_i\le\tau+e_s .
 \tag{11}
\]
Where Lemma 3 applies, comparison with (7) yields
\[
           2f_i\le m_i/2-\beta+\kappa(\tau-\beta)+e_s.              \tag{12}
\]
The alternative \(2f_i\le e_s\) from the diagonal is excluded by (10).
* For a complementary product put \(\mu=1-m_i,\ z=F-f_i\). A maximal one-separated subset of its superlevel set controls its measure. Apply the classical reflection estimate and the published Guth–Maynard estimate, separately. The raw threshold has exponent \(\mu/2+z\). Absorb the fixed character in the coefficients and bound divisor coefficients by \(Y^{p/10000}\). Each product splits into \(O(1)\) dyadic polynomials. At a large value at least one is large. The two bounds for \(R\), before \(e_s\), are respectively
\[
 \max(\mu-2z,\tau+\mu-6z),\qquad
 \max(\mu-2z,\tfrac85\mu-4z,\tau+\tfrac25\mu-4z).                 \tag{13}
\]
They follow from (1.1) and Theorem 1.1 of [Guth–Maynard](https://arxiv.org/html/2405.20552v2#S1.Thmtheorem1). The common first alternative is excluded by (8) as above. Reflection gives \(4F-6f_i\le\tau-m_i+2e_s\). Summing this and (10) gives
\[
                \tau\ge1-\frac1{2r}-2e_s.                           \tag{14}
\]

For clarity, the \(1000p\) allowance is per row. Each input length discrepancy is at most \(4p\) for the **whole subset**. A term of (13) has coefficient at most \(8/5\) on that length. The fixed-character mean and large-value power losses can each be taken \(<p/20\). The costliest variance row uses \(80p\) from occupancy and \(8p\) from lengths. The individual smooth row uses \(40p\) from occupancy, \(p/2\) from \(q^{1/2}\), and \(<5p\) from the width, lengths and arbitrary small powers. The failure row loses less than \(10p\) including the tiny group and characters. Hence no limiting interchange is required.

**Five factors.** Split two against three. Both lengths are at most \(1-2(h-e_s)\), so \(\tau\le2-6h+6e_s\). With (14) this gives \(h\le11/60+2e_s\).

**Four factors.** Split two against two and denote the larger pair's length and levels by \(m_J,f_J\). Add its two reflection bounds and use (10) on its complement. This gives
\[
 m_J\le2\tau-8F+6f_J+4e_s\le12\tau-10+24e_s,
\]
since \(f_J\le F-(1-\tau-2e_s)\) and \(F\ge2(1-\tau-2e_s)\). Again \(\tau\le2-6h+6e_s\) and \(h+\tau/2-e_s\le m_J\). Hence \(h\le13/70+2e_s\).

**Three factors.** Put \(m=m_3,\ f=f_3\). The smaller pair has \(\mu=1-m\le2/3\), so \(6\mu/5\le4/5<\tau\) by (14). In its GM bound the last term dominates the middle one and the first has been excluded. Thus
\[
            R+4(F-f)\le \tau+\tfrac25(1-m)+e_s.                     \tag{15}
\]
Adding the full fourth moment for the largest factor gives \(\tau\ge4/5+m/5-2e_s\). If the largest singleton fails the split, \(h+\tau/2-e_s\le m\le1-2(h-e_s)\) gives \(h\le5/28+2e_s\). Otherwise its complement fails. Then \(m\le1-h-\tau/2+e_s\) and \(2m_i\le\tau+2e_s\), using \(\tau\ge1-h\). From (11) one obtains \(h-4e_s\le2F-4f_i\). Summation gives \(3h-12e_s\le2F\), and (15) with the largest-factor variance gives \(\tau\ge h+11/15-6e_s\). In particular \(\tau-2m_i\ge 2(\tau+h-1)-2e_s>1/10\). Lemma 3 applies with fixed slack. Sum (12) to obtain
\[
  3h-12e_s\le2F\le\tfrac12-3(h+\tau-1)+3\kappa(1-h)+3e_s.
\]
Eliminating \(\tau\) gives \((9+3\kappa)h\le13/10+3\kappa+33e_s\). The ratio of the two constant coefficients is \(247/1325\). Therefore \(h\le h_*+4e_s\). All three factor counts now contradict §1. This proves (3) on the entire continuous domain.

## 4. Sharpness of the exponent calculation

Put \(p=0\) in the exponent inequalities (the closure of the normalized estimates). An extremizer is
\[
 h=h_*,\quad \tau=h+11/15={3656\over3975},\quad
 \beta={422\over3975},\quad m_i=1/3,\quad f_i=h/2,\quad
 R=1-3h={584\over1325}.
 \tag{16}
\]
The bad-mass row, all three single-factor variances, the pair GM row and all three local smooth rows are equalities. Their positive combination in §3 gives the matching upper certificate. The singleton/complement split fails strictly. This geometry occurs among the lengths in the \(j=3\) term of the order-six identity with all Möbius arguments 1. At \(q=1\) an offset \(Y^{\tau-1}\) has the indicated height and width and stays outside \(M\) for small \(p>0\). The asserted level-set **measure** is an exponent witness, not a construction of such large values.

The old triple \(h=1/5,\ \tau=14/15,\ f_i=1/10,\ m_i=1/3\) violates (12) by \(1/5-(1/6-2/15+(13/84)(4/5))>0\). A Mellin shift alone gives an integrable average of \(L(1/2+i(t+v),\chi)\) with weight \(M_i^{iv}\widehat w(iv)/(2\pi)\), where here \(\widehat w\) is the Mellin transform. The principal residue is \((\varphi(q)/q)M_i^{1/2-it}\widehat w(1/2-it)\). A polynomial displacement cutoff and repeated integration by parts control the tails. This reduction justifies transferring moments. At conductor one even the sharper pointwise \(f_i\le\kappa\tau\) and the fourth and twelfth moment conditions \(R+4f_i\le\tau,\ R+12f_i\le2\tau\) hold at (16). For comparison see [Heath-Brown's twelfth moment](https://doi.org/10.1093/qmath/29.4.443) and [Petrow–Young's theorem for general conductor](https://doi.org/10.1215/00127094-2022-0069).

For a monomial of integral degree \(j\) in the balanced factors use \(m'=j/3,\ z=jh/2\) in (13) and in the ordinary mean and variance. For \(j=1,2\) all conditions hold by rational substitution. For \(j\ge3\), \(m'-2z\ge R\) and \(2(m'-2z)-\beta\ge R\). These inequalities settle all higher degrees. Even granting the conductor-one Watt bound after transferring two smooth slots by Cauchy and Mellin, an amplifier of degree \(j\) gives
\[
 R+4f+2jf\le \tau+\max(0,2j/3-\tau/2).
\]
It holds for \(j=0,1\). The right side grows faster for \(j\ge1\). Watt's original theorem is for zeta. No uniform character version is needed. For selected fourth moments, place \(Y^{R-\beta}\) occupied intervals of length \(Y^\beta\) at equal spacings in height \(Y^\tau\), at the level of exponents. In \(s\) intervals of length \(\Delta\) their intersection has measure \(\ll\min(Y^R,sY^\beta+s\Delta Y^{R-\tau})\). Its fourth-moment mass is within Jutila's \(s\Delta+(sT)^{2/3}\) since the term with \(\Delta\) uses \(R+4f\le\tau\). The remaining term uses \(R+4f\le2(R-\beta+\tau)/3\) at \(s=Y^{R-\beta}\), then monotonicity on either side. This covers every allowed selected length. [Watt, 1995](https://doi.org/10.1006/jnth.1995.1086) · [MRT, Proposition 2.13](https://arxiv.org/pdf/1707.01315#page=24)

Keeping signs in the original moving integral would require its Fourier kernel. For the single term \(n^{-1/2-is}\), the unweighted signed band integral vanishes when \(B\log n\) is a positive multiple of \(\pi\). Its absolute first moment is \(2B/\sqrt n\). Thus simply removing the absolute value from MRT's upper bound has no justification. The cancellation used in (7) occurs in an exact expansion of a nonnegative second moment with its kernel attached.

Decreasing \(h\) from (16) lowers the required split length, the bin-width exponent and the left side of each variance row. The same triple remains feasible throughout \(1/6<h\le h_*\). \(\tau\ge1-h\) continues to hold. Thus a failure witness at one height suffices for the lower side of the uniform boundary. The proof of the upper side required all heights.

## 5. Long sieve and an effective conductor cutoff

Choose the long-slot exponents
\[
 \beta_0=y-\omega/2,\qquad \alpha_0=1-\beta_0,\qquad w_0=\beta_0-\alpha_0.
 \tag{17}
\]
This maximizes the balanced upper endpoint while reserving \(\omega/2\) for the shorter bilinear shift range. One has \(17/30\le\beta_0<23/40,\ 1/3<\alpha_0\le13/30,\ 2/15\le w_0<\alpha_0\). Apply the marked depth-two sieve of AP4. For specificity, partition \(\log_2 p\) into marks \(2^j\) with weights \(\psi(\log_2p-j)\). One may take \(\psi=1_{[-1/2,1/2]}*\eta_0\), where \(\eta_0\) is a smooth probability density supported in \([-1/4,1/4]\). Convolving a triangular probability density of radius \(1/8\) with a smooth probability density of radius \(1/8\) gives \(\|\psi'\|_\infty\le16,\ \|\psi''\|_\infty\le128\). Marks of distinct primes are independent and repeated occurrences use the same mark.

On the support \(X/2<m<X\) the pointwise loss from the prime indicator, for a fixed marking, is
\[
 D_{\rm sieve}(m)=R(m)(1-B_{\rm bal}(m))(t(m)-1)_+ .
\]
Here \(R\) excludes prime marks below \(X^{w_0}\), \(t\) counts distinct divisors marked in \([X^{w_0},X^{\alpha_0})\), and \(B_{\rm bal}\) asks if any subset of occurrences has mark product in \([X^{\alpha_0},X^{\beta_0}]\). Enlarging the balanced range as in (17) shrinks the rough set and the medium range. It increases \(B_{\rm bal}\). Thus the nonnegative loss decreases pointwise, including in the continuous symmetric integral with occurrence counts. The old exact upper mass \(1910487965299/2016000000000<19/20\) still bounds the limiting loss. There are at most seven rough occurrences. All coordinate and subset cut surfaces have finite measure in a logarithmic slab of width \(O(1/L)\). The finite-scale loss is at most \(24/25\) eventually. The signed weight \(U=1_{\mathbb P}-D_{\rm sieve}\) has the four-row decomposition of AP4 (2). Its negative rough semiprime row uses \(3\alpha_0>1\), and the unique first crossing in the small-prime Möbius expansion uses \(\alpha_0+w_0=\beta_0\). Consequently the Type I divisor is \(O(X^{\alpha_0})\). In Type II both groups have length in \([cX^{\alpha_0},CX^{\beta_0}]\). The discrete Fourier separation of comparisons costs only a fixed log power. These facts hold before averaging marks. [AP4, Lemmas 2–4](../wave22_1plus1_minorant_sub325_short/THEOREMS.md)

Use \(L\,\mathbb E U(m)\) on the long side, multiplied by \((1-\chi_1(m))/2\) if the selected real character has conductor \(r\le P_c\). Write \(\nu\) for this coefficient and \(S_\nu\) for its transform with \(W_G\). Always \(\nu\le L1_{\mathbb P}\), \(|\nu|\ll L\), and \(\int_{\mathbb T}|S_\nu|^2\ll YL^2\).

### Two uniform zero counts

Use \(Q=X^{2\omega}\), \(M_0=1/(50\omega)\ge100000\), and \(u=1-\Re\rho\). Include zeta and multiplicities. Up to height \(2X^{1-y+2\omega}\), and also throughout the annular ordinate range, every zero satisfies \(uL\ge M_0\) except possibly a single simple zero \(1-\delta\) of a primitive quadratic character \(\chi_1\) of conductor \(r\le Q\). At low heights use Thorner–Zaman, Proposition 6.2, at scale \(Q\) (\(\lambda_1=1/20\)). Above \(Q\) the coefficient of \(\log q\) in Khale's region is at most \(10.5\) and the height term is \(o(\omega L)\) effectively, for fixed \(\omega\). Bounded zeta heights are harmless. The effective individual real gap yields \(D=\min(1,\delta L)\gg r^{-1/2}/L\), and \(r>400000\) eventually if selected. Put \(D=1\) when no character is selected. The required accuracy is
\[
 D_c=D\ \text{if }r\le X^g\text{ is selected},\qquad D_c=1\ \text{otherwise}.
\]
In particular \(D\le D_c,\ D_c\gg X^{-g/2}/L\). The latter exponent uses the **small conductor branch**. [Thorner–Zaman, §§2, 6](https://arxiv.org/pdf/2208.11123v4) · [Khale, Theorem 1.1](https://doi.org/10.1093/qmath/haae010)

Write \(u_0=10^{-9},\ u_1=1/250000\). For \(zL=m_0\ge M_0\), the cumulative count of zeros with \(u\le z,\ |\gamma|\) up to any of the above heights, summed over primitive conductors \(\le Q\), satisfies
\[
 N(z)\le
 \begin{cases}
    \exp(.005m_0),&z\le u_0,\\
    \exp(.11m_0),&z\le u_1 .
 \end{cases}                                                         \tag{18}
\]
The second slope serves at intermediate deficits. Using the first slope all the way up to \(u_1\) would give the wrong detector budgets.

Here are quantitative details to avoid an unspecified upper cap on \(\omega\). Use the Graham weights \(\Psi,\Theta\) of Pintz (3.16)–(3.18), with \(W=X^{w'}, U=X^{u'}, V'=UW,\ Z=X^{z'}, U'=U/L^2\). The kernel is \(K(n)=e^{-n/Z}-e^{-n/U'}\). The detector parameters, including the shift to real part \(1-\eta\) and an upper exponent \(c\eta\) for \(|L|\) there, are
\[
\begin{array}{c|c|c|c|c|c|c}
 z_{\max}&\eta&w'&u'&z'&c&2z'\\\hline
 10^{-9}&10^{-8}&1/20000&9/10000&17/10000&1/4500&.0034\\
 1/250000&1/25000&1/2000&26/1000&1/20&.014&.10
\end{array}                                                         \tag{19}
\]
For all heights required, including differences and the contour tails up to \(L^2\), their logarithms divided by \(L\) are \(<.47\) eventually. The Hurwitz bound of Ford in Khale (2.4), summing the progressions of a character of modulus \(\le Q^2\), gives \(4\omega+4.45(.47)\sqrt\eta<c\) in units of \(\eta\), with logarithms absorbed by strict slack. The initial Hurwitz terms sum to \(O_\eta((Q^2)^\eta)\). Bounded heights also follow by Euler summation. Both rows satisfy
\[
 z'(1-z_{\max}/\eta)>u'+2w'+c,\qquad
 u'(1-2z_{\max}/\eta)>2w'+c.                                        \tag{20}
\]
These are respectively the detector and Gram contour budgets. [Pintz, §3, especially (3.23)–(3.36)](https://arxiv.org/pdf/1804.05552#page=8) · [Khale, §2](https://arxiv.org/pdf/2210.06457#page=4)

For \(|\gamma|>Q\), the modulus of \(\sum\Psi(n)\Theta(n)K(n)\chi(n)n^{-\rho}\) exceeds \(1/2\) eventually. At \(Z\), shift the gamma integral to real part \(1-\eta\) in the Dirichlet argument. The zero kills its gamma pole and a zeta-pole residue has exponential decay. At \(U'\) the term \(n=1\) gives \(1+o(1)\) since \(\Psi\) vanishes on \(1<n\le U\). After separating the gcd in the two divisor sums, the finite factor on the shifted line is \(O_\eta((V'W)^\eta L^3)\). The analogous Gram factor costs \(O_\eta(W^{2\eta}L^3)\). Its gamma pole at zero cancels in the difference of cutoffs. By (20) each Gram entry has error \(o(1)\) uniformly. The norm \(\sum\Psi^2 K/n\) is \(<1000\) eventually, by Graham's square estimate and partial summation, using \(1+2(z'-u')/w'<999\). Only a coincident primitive character gives a Gram residue. The principal residue of the \(\Theta^2\) series on units is at most \(2/\log W\) by positivity and the unrestricted Graham bound. Thus the absolute Gram residue is bounded by
\[
 {2\over w'L} e^{2z'm_0}\min\big(\log(Z/U'),2/|\gamma-\gamma'|\big).
\]
For the first term integrate the cutoff powers in log scale. For the second use \(|\Gamma(1+s)|\le1\) for \(0\le\Re s\le2z_{\max}\). This also covers coincident ordinates by the first term. [Graham's square estimate](https://doi.org/10.1016/0022-314X(78)90010-0)

For each character there are at most \(100(1+m_0)\) such zeros in a bin of width \(1/L\). Indeed the positive zero sum at \(1+z+1/L+it\) is at most \(2L+2/(z+1/L)\) eventually, by the logarithmic derivative bound to the right of 1 and the gamma factors. Each counted zero at distance \(\le1/L\) contributes at least \(1/(5(z+1/L))\). For \(J\ge1\) detected zeros the Gram row sum uses at most \(J\) occupied ordinate bins on each side, with \(\sum_{j\le J}1/j\le1+\log J\). Use the first bound for the nearest bins. Align the phases of the detectors and apply Cauchy. Absorb the per-entry error at most \(1/10000\) against \(J^2/4\). With \(w'\ge1/20000\) the resulting bound, allowing both neighboring bins, is
\[
 J\le10^{20}(1+m_0)(1+\log J)e^{2z'm_0}.
\]
This counts repeated zeros as separate vectors. For \(m_0\ge100000\), \(J\le e^{s m_0}\) with \(s=.0049,.109\) respectively. Monotonicity of \(J/(1+\log J)\) reduces this to the inequality \(2^{\lfloor(s-2z')100000\rfloor}>10^{20}(1+100000)(1+s\,100000)\). The exponential thereafter grows faster. Low ordinates \(|\gamma|\le Q\) cost at most \(10^{88}(10^{421}Q^{99})^z\) by Thorner–Zaman Theorem 1.2. This fits together with \(J\) in (18). No unspecified detector prefactor is being compared to a fixed major-arc tolerance.

On the central heights a regular zero with \(u\le u_1\) satisfies \(D_c\ge D\ge\tfrac14 e^{-(7/8)uL}\). At \(|\gamma|\le X^{2\omega}\) replace \(7/8\) by .01. In the nontrivial case \(D<1\), induce the regular and real characters to a common modulus and apply Jutila's repulsion with \(B'=[r,\operatorname{cond}\chi](1+|\gamma|)\). His lower bound on \(\delta L\) is \((1-6u)L(B')^{-2.01u/(1-6u)}/(8\log B')\). The height gives \(\log B'/L<.434\) centrally or \(<7\omega\) at low heights. The exponents follow from \(2.01(.434)/(1-6u_1)<7/8\). If \(B'\) stays below the effective starting point, the individual real gap excludes \(D<1\) eventually. [Jutila, Theorems 1–2](https://doi.org/10.7146/math.scand.a-11701) · [Pintz, equation (2.23)](https://arxiv.org/pdf/1804.05552#page=6)

### Central norm at the scales (1)

Subtract the pole and selected real models in each slot as in AP4 (7). Their regular error norms on \(|\xi|\le P_c/Y\), **summed over the primitive family**, are \(\le10^{-8}\sqrt Y D_c\) eventually. We give the details in which the exponent schedule matters.

At central height \(T_*=X^{1-y+2\omega}\) the range \(u_1\le u\le1/5\) uses Jutila's fixed-**modulus** estimate. Summing all characters at that modulus is included in the estimate. Summing moduli costs \(X^{2\omega}\). After weighting by \(X^{-u}\), the exponent is at most
\[
      2\omega-\{1-2.01(.434)\}u_1<-1/20000000
\]
before arbitrarily small losses. For \(1/5\le u\le1/2\) apply the published-input polynomial detector of AP4 §4 for **one** character, \(N(1-u,T,\chi)\ll_\eta(q(T+3))^{(30/13)u+\eta}\). It applies GM to powers of the dyadic zero-detecting polynomial with the character in its coefficients and uses a separate fourth-moment bound for the critical-line alternative. The zeta zero-count corollary alone is insufficient. Here the family cost is \(4\omega\). Since \(400\omega\le a\), the resulting exponent is at most \([ (30/13)(13/30-a+5\omega)-1]u+4\omega\le -a/3\). Above \(u=1/2\) ordinary counting gives \(O(X^{1-y+7\omega-1/2}L^{O(1)})\). All three ranges give \(o(D_c)\), even with fixed log powers. Ordinary partial summation uses a smaller arbitrary power than these strict margins. [AP4, proof of (5)](../wave22_1plus1_minorant_sub325_short/THEOREMS.md) · [Guth–Maynard, §13.1](https://arxiv.org/html/2405.20552v2#S13.SS1)

For the long products, use the smooth log-coordinate formula of AP4 §5. Removing repetitions and proper prime powers costs \(O_\eta(X^\eta(YX^{-w_0/2}+\sqrt X))\) per character in supremum norm, by summing \(Y/v+1\) over square divisors and higher powers. This remains a power error after the family sum and the central arc length. At length \(N_i=2^{j_i}\) the regular zero has a log-coordinate kernel
\[
 K_i(t-\gamma)=
  \int {\psi(\log_2 x-j_i)\over\log x}\,
      x^{-u+i(\gamma-t)}{dx\over x}.
\]
It decays to every fixed order on its unit frequency scale. At bounded orders one can use \(\|K_i\|_\infty\le50 N_i^{-u}/L,\ \|K_i\|_1\le10^6 N_i^{-u}/L\) by using support width \(<2\) in \(\log x\), \(\log x\ge L/8\) eventually and the two derivative bounds after (17). These bounds include the constant from variation of \(x^{-u}\). In the prime row \(N_i\asymp X\). An additional smooth dyadic partition gives the same estimates. There are at most \(20(3L)^{k-1}\) compatible mark boxes of each length \(k\le7\) for sufficiently large \(X\), since the product lies in a fixed dyadic enlargement of \(X\). The physical kernel \(\int W_G(v)v^{it}e(\xi v)\,dv\) has \(\xi\)-norm \(\le\sqrt Y\). Frequencies \(|t|>T_*\) give arbitrary power tails by integration by parts on the interval of length \(Y\). The original finite box transforms are bounded polylogarithmically. For \(|t|\le T_*\) truncate zero heights at \(2T_*\). At fixed orders the unit-ordinate count gives \(O(L)\) row sums for the decaying kernels after removing \(N_i^{-u}/L\).

For products with only regular factors, choose an index with least deficit \(u\). Write \(a_i=\log N_i/\log\prod N_j\), so \(a_i\ge1/8\) and \(\prod N_i\asymp X\).
 
1. If \(u\ge u_1\), weight the anchor by \(X^{-u}\). Integrate its kernel and bound all other ordinate row sums polylogarithmically. The preceding bulk estimate applies.
2. For \(u_0\le u\le u_1\), divide by \(D_c\) at the anchor. The exponent saved is at least \((1-7/8-.11)u\) by (18), before logarithms. This tends to zero as a power after normalization of the error.
3. If \(u<u_0\) but some \(u_j\ge u_0\), use the additional weight \(X^{-(u_0-u)/8}\) at that index. After repulsion the product is \(O(D_c X^{-u_0/8})\), since \(1-7/8=1/8\). There are at most \(e^{.005u_0 L}\) choices of the anchor. The other local row sums cost log powers, giving \(o(D_c)\). This use of repulsion on the mixed range removes the old requirement \(\omega\ll a u_0\).
4. If all \(u_i<u_0\), apportion \(D_c^{-1}\) with shares \(a_i\). The remaining weight per index is at most a common bounded product factor times \(e^{-.014u_iL}\), since \((1-7/8)/8>.014\). Integrate one kernel in absolute value and bound the rest in supremum norm. For each index the sum of these weights over the entire primitive family of regular zeros is \(\le 3 e^{-.009M_0}\) by partial summation of (18). Taking the product over indices bounds the subfamily of tuples sharing a character, including multiplicities.

If both model and regular factors occur, the character is principal or selected. For \(|t|>X^\omega\) at least one model kernel has integrated tail \(O(X^{-7\omega}L^{O(1)})\). For the remaining \(t\), ordinates above \(X^{2\omega}\) have negligible tails by fixed sufficiently many differentiations. At low height the family count for all \(0\le u\le1\) is \(\le10^{88}(10^{421}Q^{127})^u\) by Thorner–Zaman Corollary 6.1. If a regular factor has deficit \(\ge u_0\), sum its weight using the following two ranges. For \(u\le u_1\) the low-height repulsion leaves decay \(>(1/8-.01)u\) after division by \(D_c\). Above \(u_1\) the ordinary bound \(D_c^{-1}\ll LX^{g/2}\) suffices. Other kernel rows lose only logarithms after integrating one model kernel. This gives \(o(D_c)\). If all regular factors have deficit \(<u_0\), charge \(D_c^{-1}\) to just one such factor using the low-height coefficient .01. All still have decay \(\ge.014u_i\). Apply the sum from case 4. Pure model products are retained exactly, including the sign \((-1)^k\) and \(v^{-\delta}\) for the real model.

In the constant-tolerance cases the \(L^{-k}\) cancels the external \(L\) and the \(O(L^{k-1})\) boxes. For example the cost before the decaying zero sums is less than \(10^{65}\). Indeed, one \(L^1\) kernel costs \(10^6\), the other six at most \(50^6\), the boxes cost \(20\cdot3^6\), and allowing \(7!\,2^7\cdot 7^3\) for patterns, coefficients and anchor choices is more than sufficient. The bounded products from \(D_c^{-a_i}\) cost at most 4, and \((\prod N_i)/X\) lies between \(2^{-10}\) and \(2^{10}\). Already \(3\cdot10^{65}e^{-.009M_0}<10^{-20}\). Thus no unknown smooth seminorm determines the fixed power \(\omega\). Higher derivative constants in terms with strict power slack only affect the effective starting point.

For the short raw slot use its explicit formula directly. Its regular transform has norm \(\ll\sqrt Y\,Y^{-u}\). Truncate heights at \(X^{2\omega}\) and use the low-height count and repulsion exactly as for a single low-height factor above (with length exponent \(y>1/2\)). The resulting sum is within the same tolerance. Twisting the long slot by the mask induces an injective map of primitive antecedents into conductors \(\le P_c^2=Q\), since twisting twice recovers the primitive antecedent. On the actual support of \(U\) the integers are units for the relevant moduli.

Complete the model transforms and moduli as in AP4 §6. In brief, if \(o(v),e_0(v)\) denote the odd- and even-length loss densities at \(v\), the masked long coefficient is
\[
 {L\over 2\log v}
 [1-o(v)-e_0(v)+v^{-\delta}(1-o(v)+e_0(v))](1-\chi_1(v)).
\]
Its bracket is at least \((1+v^{-\delta})/25\). Reduced numerators are summed first. The absolute coefficient sum over moduli for each primitive pair is at most \(4\sqrt3\,\mathfrak S(n)\), by the local Gauss-sum calculation AP4 (10). Thus the preceding **sum** of norms suffices. Modulus and frequency completion cost \(O_\eta(YX^\eta (n,r)/P_c)\), with \(r=1\) for the pole-only model. On units the remaining expectation is \(\mathbb E[(1-\chi_1(v))(1-x^{-\delta}\chi_1(n-v))]\). It is bounded below by a positive constant times \(D\), and by an absolute positive constant if \(r^*\nmid n\), \(r^*=\prod_{p\ge5,p\mid r}p\ge r/24\). Indeed the two single-character means have modulus \(\le\sqrt{3/r}\), and when \(r^*\nmid n\) the product mean has modulus \(\le1/3\). In the absence of the mask use the pole-only coefficient. This gives a central contribution \(\gg YD_c\) on even targets except for
\[
 O_\eta\big(X^\eta(HP_c^{-1/2}+1)+HX^{-g}+1\big)                   \tag{21}
\]
discards: for a selected \(r\le P_c\) drop \((n,r)>P_c^{1/2}\), and also drop \(r^*\mid n\) if \(r>X^g\). For \(r>P_c\) the real character is absent on the central arcs. The scale inequalities in §1 and \(D_c\gg X^{-g/2}/L\) absorb the completion errors. [AP4, equations (9)–(12)](../wave22_1plus1_minorant_sub325_short/THEOREMS.md)

## 6. Annuli with a fixed derivative order

Let \(I\subset A\) be a one-sided clipped dyadic interval at \(a_0/q\), with \(|\xi|\asymp\Xi,\ Y\Xi=X^k\). Then \(\omega-2\lambda\le k\le y-b+8\lambda\). Use the short smooth explicit formula, keeping ordinates of opposite sign to \(\xi\) with \(X^k/10\le|\gamma|\le32X^k\) (adjusting absolute endpoints to the cutoff). Other modes, including the real zero and the pole, have arbitrary power decay by integration by parts. The unit-interval zero count sums their tails. The cost of trivial residues and induction is \(O(YP^2Q_0^{-1}L^{O(1)})\), \(P=\lfloor V\rfloor\). There are \(O(P^4L)\) center/character/interval terms, an overcount allowing all such choices.

For \(u>u_1\) the squared \(L^2(I)\)-norm of the short transforms for one character is bounded by \(YL^{O(1)}\sum Y^{-2u}\). In fact Plancherel in the additive frequency gives a log-coordinate Gram kernel after factoring \(Y^{-u}\). Two integrations by parts bound it by \(O((1+|\gamma-\gamma'|)^{-2})\). Huxley's hybrid bound and elementary total counting give density exponents \((12/5)(k+2\lambda)u+o(1)\) up to \(u=1/2\) and \(k+2\lambda+o(1)\) thereafter. The first slope lies below \(2y-1/40\), and \(y-k-2\lambda>1/10\). Partial summation, the square root and Parseval on the long side give \(O_\eta(Y X^{-u_1/80+\eta})\) per pairing. The use of \(+\eta\) permits the unrounded half of the slope saving. [Huxley, equation (1.1)](https://doi.org/10.4064/aa-26-4-435-444)

For \(u\le u_1\), (18) gives \(\sum Y^{-u}=O(1)\) over the contributing ordinates, including any real zero if counted. Indeed the regular weighted sum integrates an exponential of slope at most .11 against decay of slope \(y>.56\). The part below \(M_0/L\) has at most one zero. This is why treating **every** sparse zero at unit weight would give an unnecessarily small rate. Sharp-interval inversion leaves AP4 (13),
\[
 {\cal P}=\sum_m \nu(m)W_G(m)e(a_0m/q)
        W_F(z-m)(z-m)^{-u+i\gamma},\qquad z=X+O(Y).
 \tag{22}
\]
The accompanying kernel \(\int_I e((z-n)\xi)d\xi\) has \(L^1\)-norm \(O(1+L)\) over the supporting \(z\)'s. We claim \({\cal P}\ll Y^{1-u}X^{-\omega/9}\) uniformly. Write \(G=|\gamma|\).

In a Type I row freeze the additive twist and mask by splitting the free integer into classes modulo \(q r\), or \(q\) in the unmasked case. A class has natural length \(D=Y/(dqr)\gg X^{1/16}\), since \(d\ll X^{\alpha_0}\) and \(r\le P_c\). Its logarithmic phase has fixed-sign derivative of size \(\asymp_j G/D^j\). The smooth real weights cost \(O(Y^{-u})\) in total variation. The normalized estimates below apply uniformly to subintervals. Summing the classes and the divisor-bounded outer coefficient costs \(O_\eta(Y X^\eta)\) before saving.

In a Type II row orient \(M_1N_1\asymp X\) with \(M_1\ge N_1\), after comparison separation. No size or smoothness ordering of the original factors is needed. Put
\[
       K=Y/M_1\gg X^{\omega/2},\qquad
       D=Y/N_1\gg X^{y-1/2}\gg X^{1/16}.
\]
Multiplicativity absorbs the mask into the separate coefficients. Partial summation in the product reduces the physical support to a sharp interval of length \(O(Y)\), at cost \(O(Y^{-u})\). Cauchy in \(m\asymp M_1\) removes that coefficient. The expanded variables are \(n',n'+d'\asymp N_1\) with \(|d'|\ll K\). The common \(m\)-interval has length \(O(D)\). The diagonal and \(|d'|\le K X^{-\omega/4}\) cost \(O_\eta(Y^2 X^{-\omega/4+\eta})\) before restoring \(Y^{-2u}\), since \(K X^{-\omega/4}\gg1\) and \(M_1N_1KD\asymp Y^2\). For the other shifts put \(G'=G|d'|/K\). The \(j\)-th derivative of the difference of the log phases has constant sign and size \(\asymp_j G'/D^j\). Explicitly the log derivative of order \(j\) is a constant times \((n'/(z-mn'))^j\). The derivative of the ratio in \(n'\) is \(z/(z-mn')^2\asymp X/Y^2\). All intermediate products remain in the same support range. The additive phase is linear in \(m\).

In either row the phase scale \(G'\) (use \(G\) for Type I) is between \(X^{2\omega/3}\) and \(X^{3/5}\) for all large \(X\). For \(G'\le X^{1/16}\) use the second derivative bound
\[
              D^{-1}\big|\sum e(f)\big|\ll \sqrt{G'}/D+1/\sqrt{G'}.
\]
This gives \(O(X^{-\omega/3})\), including the inner edge of \(A\). Otherwise (9) with \(j=12\) gives a normalized bound \(O(X^{-1/20000})\), since the three exponent margins before the small power loss are at least \((12/16-3/5)/132,\ (1/16)/132,\ 2/(16\cdot12\cdot132)\). Dyadic constants do not affect these strict bounds. Type II therefore saves \(X^{\omega/8-o(1)}\) after the square root. All divisor and comparison losses can be taken smaller than the gap between \(\omega/8\) and \(\omega/9\). Type I has more room. This proves (22)'s asserted bound. In particular the high derivative order is independent of \(a\). Before orientation the shortest **shift** can have exponent tending to zero. The **sum being differentiated** still has length \(\gg X^{1/16}\).

Summing the two deficit ranges gives \(|R_A(n)|\ll Y X^{-g}\) on every target. Both inequalities \(u_1/80>4\lambda+g\) and \(\omega/9>4\lambda+g\) are strict. The Siegel mask was retained through all the estimates.

## 7. Counting, quantitative comparison and verification

A translate and dilate of a nonnegative squared sinc majorizes the block indicator with Fourier kernel of height \(O(H)\) supported at \(\|\alpha-\beta\|\le1/(2H)\). In the squared integral for \(\mathfrak m\), bound twice the four-factor product by \(|S_F(\alpha)S_\nu(\beta)|^2+|S_F(\beta)S_\nu(\alpha)|^2\). The center of each short integral lies outside \(M\). Equation (3) and long-slot Parseval give
\[
     \sum_{X<n\le X+H}|R_{\mathfrak m}(n)|^2
               \ll_a HY^2 X^{-\lambda/2}L^{O(1)} .
\]
If \(n\) has no two-prime representation, the full convolution is \(O(\sqrt Y L^3)\), since the short summand must be a proper prime power to contribute to the positive upper bound using \(\nu(m)\le L1_{\mathbb P}(m)\). There are \(O(\sqrt Y\log Y)\) such short powers and each determines its partner. On retained even targets this cost and the annular bound are \(o(YD_c)\). The central lower bound therefore charges at least a constant times \(Y^2D_c^2\) per retained exception. The remaining bound is \(O_\eta(H X^{-\lambda/2+g+\eta})\). Combine with (21). The two exponents \(g\) and \(\lambda/2-g\) are maximized in minimum at \(g=\lambda/4=d\). This yields (2) on a block of length \(\lfloor X^b\rfloor\). Tiling with these blocks at successive integer starts \(z\in[X,2X]\) costs \(O(1+X^{\theta-b})\), allowing one final overshoot. For real starts use \(\lfloor X\rfloor\) and at most two extra right-endpoint integers. This proves Theorem 1.

For a rational-valued choice on the entire open range, take \(a\) to be the largest dyadic power of \(1/2\) at most \(\min(1/128,\theta-\theta_*)\). Thus \(d(\theta)=\min(1/800000000,a/64000)\). The uniform plateau starts as soon as \(a\ge1/12500\). Where \(a\) is still small the saving is linear to within a factor two in \(\theta-\theta_*\). For the nine requested benchmarks the same block already fits and the same numerical conductor cap is active.

| \(\theta\) | \(a\) | Certified \(d\) in \(X^{\theta-d+\epsilon}\) |
|---:|---:|---:|
| \(1/9\) | \(1/256\) | \(1/800000000\) |
| \(23/200\) | \(1/128\) | \(1/800000000\) |
| \(7/60\) | \(1/128\) | \(1/800000000\) |
| \(3/25\) | \(1/128\) | \(1/800000000\) |
| \(1/8\) | \(1/128\) | \(1/800000000\) |
| \(1/6\) | \(1/128\) | \(1/800000000\) |
| \(1/5\) | \(1/128\) | \(1/800000000\) |
| \(1/4\) | \(1/128\) | \(1/800000000\) |
| \(1/3\) | \(1/128\) | \(1/800000000\) |
| \(1/2\) | \(1/128\) | \(1/800000000\) |

The plateau is \(1.25\cdot10^{-9}\). AP4's \(j^2 2^j\) denominator and its unspecified final numerical cap on the conductor are both absent. No optimality is claimed for this numerical \(d\). Above \(7/12\) the separate localized AN2 estimate allows every \(d'<\min(81/1000,\tfrac23(\theta-7/12))\). One can use whichever estimate gives the larger saving there. All nine benchmark windows lie outside that AN2 range. [AN2, Theorem 2](../wave20_1plus1_effective_sub57/THEOREMS.md)

**Effectivity.** The weights and their seminorms can be computed. The near-line comparisons with a fixed absolute tolerance were made with numerical prefactors in §5. Constants in the detector contour shifts, dyadic partitions, zero-detecting polynomials, large-value estimates, derivative bounds and harmonic localization elsewhere are used with strict power slack. For a prescribed positive loss their proofs use finite inequalities, ordinary divisor bounds, effective zero counts and finite-order smooth estimates. Scales can be increased effectively until the displayed dominance inequalities hold, using the effective remainders in those estimates. The exceptional character uses an individual effective real gap and repulsion. No ineffective lower bound of Siegel type enters.

**Scope of computation.** The [stdlib verifier](sub17150_short_lab.py) checks the real linear implications by exact Fourier–Motzkin elimination. It checks the balanced contact, arbitrary higher monomial degrees by monotonicity, both detector budgets and all schedule margins. Clearing the positive denominator \(y\) makes the latter affine on each side of \(a=1/12500\), so the verifier checks the endpoints of both segments, including the limit at zero. Verification recomputes and compares [results.json](results.json). The [Lean package](../../lean/Sub17150PowerSavingShort1Plus1/Sub17150PowerSavingShort1Plus1.lean) checks rational exponent arithmetic, the genuine exception predicate, finite block charging, tiling and rational-power floors. Its counting theorem takes the analytic block bounds as hypotheses. The variant `maskedWindowWithLoss` incorporates a positive rational loss before rounding the saving power. The new bound (7), the zero estimates and the analytic realization of the blocks have manuscript proofs. Their independent analytic review remains open.

The following commands reproduced the certificate, built the package, audited every project declaration, and replayed the proofs with Lean 4.36.0. Run the first command in this track directory and the remaining commands in the package root.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub17150_short_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub17150PowerSavingShort1Plus1
~~~

The [audit](../../lean/Sub17150PowerSavingShort1Plus1/VerifyAxioms.lean) checked 260 declarations, including 218 theorems. Their axiom dependencies are `propext`, `Classical.choice`, and `Quot.sound`. The manifest lists zero external packages. Fresh replay took 45.07 seconds with 358,772 KiB maximum process RSS. The systemd scope reported 113.1 MiB peak charged memory.
