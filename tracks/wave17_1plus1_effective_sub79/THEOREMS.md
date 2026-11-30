# Effective binary Goldbach exceptions with exponent 51/67

Let \(E_{\mathbb P}(Z)\) count the even integers \(4\le n\le Z\) without a representation \(n=p+q\) by primes, allowing \(p=q\). Write \(E(X,H)\) for the count on \(X<n\le X+H\).

**Global theorem.** There is an effectively computable absolute \(C\) such that
\[
 E_{\mathbb P}(Z)\le C Z^{51/67}\quad(Z\ge4),\qquad
 51/67<13/17<17/22<7/9.                                           \tag{1}
\]
**Window theorem.** Let \(3/5<\theta\le1\), \(H=\lfloor X^\theta\rfloor\), \(X\ge2\). Then \(E(X,H)\ll_{\theta,d,\mathrm{eff}}X^{\theta-d}\) for
\[
 0<d<\min\{3/20,\;2(\theta-3/5)/3,\;(19\theta-11)/45\}.            \tag{2}
\]
For example \(\theta=13/20\) permits \(E(X,H)\ll_{\rm eff}X^{621/1000}\). The outer prime-sum estimate here gives the same lower endpoint \(3/5\). The rate immediately above it increases from \((\theta-3/5)/2\) to \(2(\theta-3/5)/3\). The global bound also applies on each window.

The savings in (1) are \(R=16/67\). Three estimates matter at this value: a five-row grouped rectangle with \(M=33/8\), a fourth moment supported on multiples of the exceptional conductor, and two different estimates for the Fourier coefficients on its exceptional progression. One of the latter uses the multiplicity of rational arc centers after multiplication by the progression step. The other retains the factor \(1/b^2\) from the squared angular coefficient of conductor \(b\). All the displayed exponent comparisons have rational certificates. The analytic theorems used below are classical inputs to the manuscript; the final Lean theorems take analytic evidence as hypotheses.

## 1. Circle method, analytic inputs and the constant-height targets

Use \(Y/2<n\le Y\), \(L=\log Y\), \(A=12/5\), \(u=1-\Re\rho\). Take a nonnegative smooth weight \(W\le1\) supported on \([1/8,1]\), equal to one on \([3/16,3/4]\); fixed sufficiently differentiable polynomial transitions suffice. Set
\[
 S(\alpha)=\sum_m\Lambda(m)W(m/Y)e(m\alpha),\quad
 B_\rho(\xi)=Y^\rho\int W(t)t^{\rho-1}e(Y\xi t)dt .
\]
The nested arcs \(\mathfrak M(Q)\) have reduced centers \(a/q\), \(q\le Q\), and \(|\xi|=|\alpha-a/q|\le Q/(qY)\). All integration is on the unit circle. Arc levels in this proof stay at or below \(Y^{2/5}\). Test real primitive characters for a zero \(1-\delta\) with \(\Delta=\delta L<h\) up to conductor **\(Y^{1/2}\)**. The test uses the effective zero-free region and uniqueness for the product of primitive functions at that cap. It does not extend an arc formula to that cap. When the test succeeds the character \(\chi_1\) is real quadratic of conductor \(r\), the zero is simple, and \(\Delta^{-1}\ll \sqrt r L\). All other zeros in the height/conductor ranges used for repulsion have \(u>\delta\) by that same region, on decreasing \(h\). Bounded conductors are excluded eventually by the effective lower bound. [Thorner–Zaman, Lemma 2.3 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4)

For a regular primitive character \(\psi\) of conductor \(d\) and a zero at ordinate \(\gamma\), put \(D=(r^2d\,\operatorname{cond}(\chi_1\bar\psi)(2+|\gamma|)^2)^{3/8}\). For \(\delta<u<1/7\), the effective repulsion bound is
\[
 \Delta\gg_\epsilon (1-6u)(L/\log D)D^{-(1+\epsilon)u/(1-6u)}.       \tag{3}
\]
The statement for regular zeros includes \(\psi=1,\chi_1\). Bounded \(D\) forces bounded \(r\). Write \(c=\log_Y r\), \(g=\min(-\log_Y\Delta,c/2)\), so \(\Delta\le Y^{-g}\) and \(\Delta^{-1}\ll Y^gL\). If \(\log_Y D\le k+o_\epsilon(1)\), and \(g\ge g_0>0,\ k>g\), the zeros satisfy \(u\ge g/(k+6g)-o_\epsilon(1)\). Errors in this notation tend to zero by decreasing the fixed height, bin and density losses and increasing \(Y\). If only \(c\le C,\ g\le G\) is known, the price per unit depth for one inverse gap in a regular family is at most \(k+6G+o_\epsilon(1)\) through depth \(1/5\), and \(5G+o_\epsilon(1)\) above. Switch estimates at \(G/(k+6G)<1/7\). Near zero use (3) itself, retaining its bounded prefactor. [Pintz, Theorem 4 and its proof](https://arxiv.org/pdf/1804.05552)

For the count at depth \(u\le v\le1/5\), Jutila gives slopes \((2+\epsilon)v\) on the bases \(Q^2T\) for primitive conductors \(\le Q\), and \(qT\) at a fixed modulus. Huxley gives \((Q^2T/j)^{Av+\epsilon}\) for primitive conductors divisible by \(j\), up to \(v=1/2\). For a set of primitive characters of conductors \(\le D_1\) whose pairwise quotient conductors are \(\le D_2\), at \(v<1/5\) use
\[
 N(v)\ll_\epsilon
 (D_1^{1/(1-2v)}D_2^{1/((1-2v)(1-4v))}T^{2/(1-4v)})^{(3/4+\epsilon)v}. \tag{4}
\]
The effective local zero count for an individual character in a unit ordinate interval is \(O(\log(2d(2+|\gamma|)))\). At positive depth its multiplicity loss is absorbed in an arbitrary exponent loss. At depth tending to zero, Pintz's local count in a disk of radius \(v\) is \(O(1+v\log(2QT))\), absorbed by a slope loss; set aside the simple exceptional zero. These log-free estimates are needed in the scalar inner-arc argument. [Jutila, (1.7)–(1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Huxley, (1.1)](https://doi.org/10.4064/aa-26-4-435-444) · [Pintz, Theorem 1 and §3](https://arxiv.org/pdf/1804.05552)

At \(a/q+\xi\) let \(a_0,a_1\) be \(\tau_q(\bar\chi)\chi(a)/\varphi(q)\) for the principal and exceptional induced characters, zero when absent. Write \(M_p=a_0B_1,\ M_e=-a_1B_{1-\delta},\ V=S-M_p-M_e\). For a primitive angular conductor \(d\), the Gauss sum vanishes unless \(q=dm\), \(m\) squarefree, \((m,d)=1\), and otherwise has magnitude \(\sqrt d\). The smoothed explicit formula expresses \(V\) through regular zeros, with multiplier magnitude \(\ll_\epsilon q^{-1/2}Y^\epsilon\). Two estimates for each transform are
\[
 |B_\rho(\xi)|\ll Y^{1-u}(1+Y|\xi|)^{-1/2},\qquad
 \|B_\rho\|_2\ll Y^{1/2-u}.                                         \tag{5}
\]
For the first apply the second derivative test in \(\log t\); for the second apply Plancherel. For \(|\gamma|>16\max(Y^s,1+Y|\xi|)\) integrate by parts repeatedly; \(s>0\) can be arbitrarily small and the differentiability order is then fixed. The real transforms decay faster than any fixed power of \(1+Y|\xi|\). A fixed integrated column at conductor \(d\) can be truncated at \(16\max(Y^s,Q/d)\). The contour and induction errors are \(O(\sqrt q L^{O(1)})\) in supremum and \(O(Q^3 L^{O(1)}/Y)\) in squared norm. The derivation applies also with a twist by \(\chi_1\): the angular conductor refers to the original character and the zero conductor to the twisted one. The contour shifts to \(-9/2\); omitting the nonunits of \(qr\) costs \(O(L^2)\) per character before angular Cauchy. [Wave 16, §2, including the truncation and induction estimates](../wave16_1plus1_effective_sub45/THEOREMS.md)

In particular a sublist of ordinary regular zeros contributes to \(\int |V|^2\) at most \(Y^{1+\epsilon}\sum_{d,\rho}Y^{-2u}\), plus the squared error. Sum the angular square over reduced numerators to diagonalize characters; the weight of one primitive character is \(\sum_{q\le Q,d\mid q}d/\varphi(q)\ll Y^\epsilon\). On extending its squared integral to the line, the kernel in the difference of ordinates is \(O((1+|\gamma-\gamma'|)^{-2})\); its row sums are \(O(L)\). This follows by integration by parts after Plancherel. The same calculation with restricted denominators is used in §4. For a dyadic annulus \([a,b]\) (levels \(Y^a,Y^b\)), one has \(Y^a<q(1+Y|\xi|)\le2Y^b\). With \(C\ge c\) set \(K(C,b)=3(3C+2b)/8\). The fixed-modulus density slopes, before multiplying by the depth, are \(2b,Ab\) and the total-count exponent above depth \(1/2\) is \(b\). The integrated analogues are \(4b,2Ab,2b\). To see the latter, bin \(d\asymp Y^t\) in arbitrarily fine exponent bins: the base \(D_1^2T_d\) has exponent at most \(2b+O(s)\) plus the bin width loss. In each use \(\log_Y D\le K(C,b)+O(s)\) on the chosen list.

Write \(r^*=\prod_{p\mid r,\ p\ge5}p\); \(r/r^*\le24\). Let \(\mathfrak S(n)\ge1\) be the ordinary Goldbach singular series for even \(n\). On \(r^*\mid n\) the completed real coefficient for \(S^2\), divided by \(\mathfrak S(n)\), is the weighted integral of \(1+\kappa y^{-\delta}(n-y)^{-\delta}\), where \(\kappa\in\{-1,0,1\}\). For the convolution of \(S\) with
\[
 F(\alpha)=\sum_{(m,r)=1}\tfrac12(1+\chi_1(m))\Lambda(m)W(m/Y)e(m\alpha)
\]
the corresponding density is \((1-y^{-\delta})(1-\kappa(n-y)^{-\delta})/2\). Indeed average over \(x,n-x\) units modulo \(r\). Both character signs have mean zero on this progression. The correlation at odd \(p\mid r\) is \(\chi_p(-1)\) if \(p\mid n\) and \(-\chi_p(-1)/(p-2)\) otherwise, by the quadratic Jacobi sum. At \(2^e\Vert r\) it is \(\chi_2(-1)c_{2^e}(n)/\varphi(2^e)\), by primitive Fourier orthogonality. These identities follow also by convolving the unit weights on each residue ring. Thus the only attenuated class is \(r^*\mid n,\ \kappa=-1\). Both models there have height \(\gg\mathfrak S(n)Y\Delta\), since the two weights overlap for an interval of length \(\gg Y\) and \(1-y^{-\delta}\asymp\Delta\) on it. The real model for \(F\) is \(M_F=(a_0+a_1)(B_1-B_{1-\delta})/2\), with a factor \(\Delta\) in every frequency decay estimate. For the ordinary real model the completion cost to level \(P\) is \(O_\epsilon(Y^{1+\epsilon}(r,n)/P)\). For \(M_F M_h\) with cuts \(P_p,P_e\), their combined completion costs \(O_\epsilon(Y^{1+\epsilon}\Delta(P_p^{-1}+r/P_e))\). The mixed angular factor vanishes at every modulus on this progression. For the square at \(r\) the primary coefficient is at most \(r(r,n)/\varphi(r)^2\); the additional squarefree \(m\) has factor \(c_m(n)/\varphi(m)^2\). A real width or omitted modulus tail costs \(O(Y\min(1,q/P))\) before the angular factor. Bound the minimum by \((q/P)^{1-\epsilon'}\) and multiply the absolutely convergent Euler factors off \(n\), absorbing divisors of \(n\) by a small power loss. [Wave 16, §3, (9)–(12)](../wave16_1plus1_effective_sub45/THEOREMS.md) · [Pintz I, §7](https://arxiv.org/pdf/1804.05561)

Use the prime-only major-arc formula with \(X'=2Y\), initial level \(Y^{2/5}\), adjustable selected-level loss \(e'>0\), and fixed zero-depth and ordinate/quotient cutoffs \(H_0,T_0\). This places the entire block in its prescribed \([X'/4,X'/2]\). Errors in units of \(\mathfrak S(n)n\) are \(O_{e'}(e^{-c_{e'}H_0})+O(\log(T_0)/\sqrt{T_0})+o(1)\), effectively. In the close case fix the cutoffs for small constant error, then reduce \(h\). Equation (3) excludes all regular candidates in the finite rectangle. Off \(r^*\mid n\) the absolute exceptional square has ratio at most \(1/3\) and the two one-slot means cost at most \(2\sqrt{3/r}\). On \(r^*\mid n,\kappa\ge0\) the mixed terms vanish and the square is nonnegative. These bounds also hold when the formula omits a real slot, including when \(r\) is beyond its cap. Vaughan's outer bound \(\sup |S|\ll (Y^{1-w/2}+Y^{4/5})L^4\) off \(\mathfrak M(Y^w)\) applies to the prime-only truncated sum by partial summation and removal of proper powers. Bessel and the elementary \(L^2\) bound leave \(O_\epsilon(Y^{3/5+e'+\epsilon})\) constant-height exceptions. [Pintz I, Theorem 1, Lemma 4.10 and §§5, 7](https://arxiv.org/pdf/1804.05561)

## 2. Five-row rectangle at unrestricted Burgess exponent

Suppose the first defect \(\lambda=(1-\Re\rho)\log q\) in a fixed enlarged rectangle satisfies \(\lambda_1\ge b_0>0\). Partition the characters into cosets whose within-coset quotient conductors are bounded by a fixed constant. For \(M=33/8\), \(S_i=\sum_{\rho\in i}e^{-M\lambda}\), we prove, effectively in the fixed parameters,
\[
             \sum_i S_i^2\le1-\min(b_0/2,7/50).                     \tag{6}
\]
The zero-free lower bound concerns all characters entering the estimates. Write \(T_i(l)=\sum_{\rho\in i}e^{-M\max(\lambda,l)}\), \(H_i=S_i-T_i(l)\), \(T=\sum_i T_i, H=\sum_i H_i\). Everywhere \(\phi=1/3\). For \(a\le\lambda_1\) and detector parameters \((x_1,y,z)\), put
\[
 B(t)=\frac{\phi(1-e^{-2(l+a)t})}{2(l+a)}
 +\frac{1-e^{-lt}}{l(l+a)}
 +\frac{e^{-2(l+a)t}-e^{-lt}}{(l+a)(l+2a)},\qquad
 C_l=\frac{1+10^{-6}}{x_1 z}\left(\frac12+\frac{\phi+x_1}{y}\right)
         \sqrt{B(\phi+x_1+y)B(z)}.
\]
The clipped sum is at most \(C_l e^{-(M-k)l}\) where \(k=2(2\phi+3x_1+y+z)\) globally and \(k=2(\phi+3x_1+y+z)\) within a coset. Use \((.10,.24,.18)\) globally and \((.07,.16,.13)\) in one coset. For a count or head use the kernel \(G(s)=\int_0^2 (32-40t^2+20t^3-t^5)e^{-st}dt/30\),
\(\psi(v)=G((v-a)/x)/G(-a/x)\), \(\xi=(16\phi x/30)/G(-a/x)\), \(D(v)=\psi(v)-\xi\).
A coset has \(N_i(v)\le1/(D(v)^2-10^{-6})\) when \(D(v)>\sqrt{10^{-6}}\) and \(x\ge4a/5\). For \(l<7/4\) use
\[
 T_i(l)\le N_i(7/4)(e^{-Ml}-e^{-7M/4})
       +N_i(5/2)(e^{-7M/4}-e^{-5M/2})+T_i(5/2).                    \tag{7}
\]
The two count scales are 1 and \(3/2\). Each slot satisfies (7) by splitting its clipped exponential at the two boundaries. For the early row use the group detector directly at \(l=3.08\). [Zhao, Lemmas 2.2–2.4, 3.1, 3.3](https://arxiv.org/pdf/2511.05631v2)

A single slot contributes at most \(e^{-Ma}\) to the head in the first three rows. In the other two write \(U(v)=e^{-Mv}-e^{-Ml}\), \(C_s=U(s)/(\psi(s)-\psi(l))\). The ratio \(Me^{-Mv}/(-\psi'(v))\) decreases since the rates in the positive exponential mixture for \(-\psi'\) are at most \(2/x<M\). Thus \(U\) as a function of \(\psi\) is convex. Its chord on \([s,l]\) gives a majorant; for the at most two earlier slots the maximum extrapolation excess is at an endpoint. Zhao (3.24) gives
\[
 H\le C_s(1-\xi)/(2D(l))+2\max(0,U(a)-C_s(\psi(a)-\psi(l))).
\]
The calculation checks \(D(l)>\sqrt\xi+10^{-6}\) and \(D(l)^2>\xi+10^{-6}\). With nonnegative heads and tails,
\(\sum_i S_i^2\le H^2+(2H+T)\max_i T_i\). The last four entries are upper bounds rounded upwards in millionths. The slot counts use Zhao's Lemma 2.4 and Pintz II, Theorem F.

| First defect | \(l\) | Head scale and slot threshold | \(H\) | \(T\) | \(\max T_i\) | Squares |
|---|---:|---|---:|---:|---:|---:|
| [.025,.10] | 3.08 | one slot | 902015 | 170652 | 12172 | 837664 |
| [.10,.30] | 1.58 | one slot | 661994 | 2011993 | 83645 | 717272 |
| [.30,.40] | 1.29 | one slot | 290109 | 3121878 | 121498 | 533960 |
| [.40,.60] | 1.25 | .75, .92 | 510185 | 3255945 | 130556 | 818586 |
| [.60,∞) | 1.30 | .80, .702 | 422782 | 2846742 | 115043 | 603515 |

For \(0<t=\lambda_1\le1/40\) use \((.06,.14,.13)\). The undamped clipped bound at \(a=0,l=1\) is \(<52\); \((27/25)(M-k)>2\). Every other slot has defect at least \((27/25)\log(1/t)>1\). The triple-log cap in the repulsion theorem exceeds this quantity effectively once \(t\ge b_0\). The total regular tail is at most \(52t^2\). Convexity between 0 and \(1/40\), where \(e^{-M/40}+52/40^2<1-1/80\), gives total mass at most \(1-t/2\); its square is no larger. An empty rectangle has zero mass. This proves (6). The finite-height detector and logarithmic derivative estimates are effective after fixing the height and quotient bound, while the gap in (6) is independent of them. All five rows allow arbitrary cubefull divisors. For inverse primitive characters modulo \(3^e\), \(3^e\mid n\), the normalized local magnitude can equal one, so an extra conductor saving from that local factor alone would be unjustified. [Pintz II, Theorems E–G, §§5–8](https://arxiv.org/pdf/1804.09084v2) · [Wave 16, §4, fixed-parameter effectivity](../wave16_1plus1_effective_sub45/THEOREMS.md)

In the no-close branch choose \(0<\eta\le R\). The finite candidate list of Pintz I has effectively bounded length by log-free density; \(D_0=\mathrm{lcm}(1,\ldots,\lfloor T_0\rfloor)\). Every retained conductor divides \(D_0n\) by the conductor/gcd entry in its parameter. For each subset with conductor lcm \(D>X'^\eta\), discard the multiples of \(D/(D,D_0)\). On every remaining target the retained lcm \(D\le X'^\eta\) divides \(q=D\lfloor X'^\eta/D\rfloor\in[X'^\eta/2,X'^\eta]\). Lifts to \(q\) are unique. A retained pole/regular pair forces bounded conductor and is excluded effectively at bounded physical height. For the other pairs the product character has conductor dividing \(D_0\), so the classes modulo the subgroup pulled back from \((q,D_0)\) pair with their conjugates. The normalized absolute beta factor is \(\le1+o(1)\), the completed series ratio is \(\le1\), and \(M\eta\le MR=66/67<1\). Thus the zero terms cost at most \((1+o(1))\sum_i S_i S_{\bar i}\le (1+o(1))\sum_i S_i^2\). One may fix \(b_0=\min(1/50,h\eta/2)\) independently of the fixed rectangle height: non-exceptional zeros use the fixed-height effective region and the only possible real candidate uses the no-close test. Choose \(H_0,T_0\) for an error smaller than the gap in (6) and then increase \(Y\). This gives constant height and the outer count of §1, apart from effectively boundedly many progressions of step \(\gg X'^\eta\). In the close case with \(r>Y^\eta\), the remaining progression itself has step \(\ge r/24\). [Pintz I, (1.20)–(1.22) and Theorem 1](https://arxiv.org/pdf/1804.05561) · [Wave 16, §4, application to the prime-only formula](../wave16_1plus1_effective_sub45/THEOREMS.md)

## 3. Ordinary close-zero branch, \(c\le R,\ g\le G=1/20\)

Work on the attenuated progression. Set \(w=.26,\ e=.30,\ w_2=.35\), \(\tau=10^{-6},\ U_0=1-\tau,\ \nu=1+2\tau,\ \mu=\nu/2,\ t_0=.001\). Retain the pole square to \(w_2\), and all real pairings involving the exceptional slot to \(e\). Complete them with the bounds of §1; \(e>R+G\). Absorb \(V^2\) and \(2M_pV\) pointwise as Fourier coefficients up to \(w\), and \(2M_eV\) up to \(e\). This is an exact splitting of \(S^2\) with the remaining terms specified below.

For the quadratic scalar error the three Gram tests are
\[
 4w+\nu(K(R,w)+6G)<2U_0,\quad 2Aw+5\nu G<2U_0,\quad 2w+\nu G<1 .
\]
The regular list at depth \(u>t_0\) has squared norm \(\ll Y^{1-\zeta}\Delta^\nu\) for some effective \(\zeta>0\). At \(u\le t_0\) the same estimate with \(Y^{1+\epsilon}\) suffices for its cross with the deeper list. For a pair of shallow slots sum its angular coefficient before taking absolute values; the sum of its absolute modulus contributions is \(\ll\mathfrak S(n)\). Bound the product integral by (5) and Cauchy. The slope from (4), binning \(d\asymp Y^t\) and using \(T_d\ll Y^{w-t+s}\), is at most \(w J(v)\), where
\[
 J(v)=3(3-4v)/(4(1-2v)(1-4v)).
\]
The pair test \(wJ(v)+\mu K(R,w)/(1-6v)<U_0\) holds on \([0,t_0]\). Log-free partial summation gives \(\sum_{\rm shallow}Y^{-u}\ll\Delta^\mu\); consequently the pair error is \(O(Y\mathfrak S(n)\Delta^\nu)\). In this use the terminal boundary term in partial summation pays the same damping as the integral. [Pintz I, Main Lemma 1](https://arxiv.org/pdf/1804.05561) · [Wave 16, §5, inner Gram and scalar estimates](../wave16_1plus1_effective_sub45/THEOREMS.md)

For the linear terms let \(h_1=1,r\) be the real conductor, and \(d=k b'\) the other angular conductor, \(k=(d,h_1)\). In the exceptional pairing on \(r^*\mid n\) the character must match \(\chi_1\) at every prime in \(r^*\): the local additive phase is constant, so the angular product must be principal there. Thus \(r^*\mid k\mid r\), with boundedly many ramified choices. For the pole pairing take \(k=1\). The absolute series in either case is \(\ll\mathfrak S(n)\) and \(\ll_\epsilon \mathfrak S(n)Y^\epsilon/b'\). The real transform first restricts to \(|Y\xi|\le Y^s\) and then regular heights \(\ll Y^s\) by integration by parts. In a bin \(b'\asymp Y^t\) individual conductors are \(\ll Y^{R+t}\), and quotient conductors \(\ll Y^{2t}\) for each fixed ramified choice; allow arbitrarily small bin losses here and below. The price in (3) is at most \(9R/8+3t/4\). The pole uses \(\operatorname{cond}(\chi_1\bar\psi)\le rd\); in the exceptional pairing the fixed ramified part cancels.

Use the larger linear width \(e\) throughout. At \(u\le t_0\) and \(t\le.01\), use the constant series bound, (4), and the gap charge \(\nu\). At \(v=t_0\) their total slope is
\[
 \tfrac34[(R+.01)/(1-2v)+.02/((1-2v)(1-4v))]
             +\nu(9R/8+.0075)/(1-6v)<U_0 .
\]
Every term is increasing in \(v\). For larger \(b'\), \(Y^{-.01+\epsilon}\) pays for the whole shallow list \(Y^{4et_0+\epsilon}\) and \(Y^{\nu K(R,e)t_0/(1-6t_0)+\epsilon}\). For deeper regular slots, put \(x=G/(9R/8+6G),\ z=19/125,\ m=1/3\). The six exact tests are
\[
\begin{array}{ll}
[t_0,x]:& 3R/(4(1-2v))+9\nu R/(8(1-6v))<U_0,\quad vJ(v)+3\nu v/(4(1-6v))<1,\\
[x,z]:&3R/(4(1-2v))+\nu G/v<U_0,\quad vJ(v)<1,\\
[z,m]:& Ae/(2-Av)+\nu G/v<U_0,\\
[m,1/2]:&Ae+\nu G/v<U_0 .
\end{array}                                                          \tag{8}
\]
In the first two rows (4) after weighting has slope \(3R/(4(1-2v))+t(J(v)-1/v)\). For the third, the weighted count exponent is bounded by \(t\) using all characters and by \(A(e+t)v-t\) using Huxley with divisor \(k\), since \(kb'\le Y^e\). Taking a convex combination eliminates \(t\). For the fourth use the fixed-conductor count before summing \(1/b'\). Above depth \(1/2\) the remaining bound is \(e+\nu G<1/2\); the induction cost fits since \(3e/2+\nu G<1\). Thus both scalar linear errors have cost \(O(Y\mathfrak S(n)\Delta^\nu)\). The constants are independent of sufficiently small \(h\), so decrease it until the real height absorbs them. On a strip meeting zero only slope losses are allowed; bin widths and the height exponent in (4) contribute slope losses. In all other strips positive depth converts additive losses to slope losses.

On intermediate annuli use the following rows.

| \(a\) | \(b\) | \(\ell\) |
|---:|---:|---:|
| .26 | .28 | .45 |
| .28 | .30 | .40 |
| .30 | .32 | .30 |
| .32 | .35 | .25 |

The sufficient supremum tests for \(V\) are
\[
 2b+\ell(K(R,b)+6G)<U_0,\qquad Ab+5\ell G<U_0,\qquad b+\ell G<1/2.
\]
Double these for the squared Gram estimate. Equations (3) and (5) then give \(\sup|V|\ll_\epsilon Y^{1-a/2+\epsilon}\Delta^\ell\) and \(\int |V|^2\ll_\epsilon Y^{1+\epsilon}\Delta^{2\ell}\). The remainders fit by \((a+b)/2+\ell G<1\), \(3b+2\ell G<2\). For \(V^2\) and \(M_p V\), Bessel at height \(Y\Delta\) gives savings \(a-(2-4\ell)G\) and \(2a-(2-2\ell)G\), respectively. The second uses \(|M_p|\ll Y^{1-a+\epsilon}\). Both exceed \(R\) on all four rows.

For the discarded exceptional part beyond \(P_e=Y^e\) we have
\[
 \int_{\mathfrak M(Y^{w_2})\setminus\mathfrak M(P_e)}|M_e|^4
        \ll_\epsilon Y^{3+\epsilon}r/P_e^2 .                          \tag{9}
\]
Only multiples \(q=rm\) contribute. After the numerator sum and frequency integral the coefficient is at most \(Y^{3+\epsilon}r^2q^{-3}\min(1,(q/P_e)^4)\), using rapid decay on the tails at \(q\le P_e\). Summing over \(m\) proves (9), including the boundary \(q\asymp P_e\). Dividing (9) by \((Y\Delta)^2\) gains \(2e-R-2G>R\). Hölder handles \(M_e V\) against the preceding fourth moment of \(V\); the mixed real coefficient \(M_e M_p\) vanishes on the progression even on each truncated modulus. The outer ordinary saving is \(w_2-2G>R\). This proves the required count for the entire ordinary branch.

## 4. The sparse projection and folded arcs when \(g\ge1/20\)

An elementary upper bound suffices for the selected sign at **every** gap:
\[
                          \|F\|_2^2\ll Y\Delta L^{O(1)}
                         \qquad(c\le R).                             \tag{10}
\]
The function \(1*\chi_1\) is nonnegative on prime powers and multiplicative. Its value at a split prime is two. Hyperbola summation, splitting the character divisor at \(D_0=\sqrt{Yr}\), gives
\[
 \sum_{n\le Y}(1*\chi_1)(n)=Y L(1,\chi_1)+O(D_0+Yr/D_0).
\]
Indeed the short side costs \(O(D_0)\) in floor errors; periodic cancellation bounds the other side and the harmonic tail by \(O(Yr/D_0)\). On \([1-\delta,1]\), truncate \(L'(s,\chi_1)\) at \(r^2\) and use periodic cancellation on the tail to get \(\ll\log^2(2r)\), since \(r^{2\delta}=O(1)\). Integrating from its real zero gives \(L(1,\chi_1)\ll\delta\log^2(2r)\). Parseval, the \(O(\sqrt Y L)\) proper powers and \(c+2g<1\) now give (10). This proof requires no asymptotic for sparse primes at conductor \(r\).

Use the product \(FS\); its outer squared error at level \(Y^{2/5}\) has count \(\ll_\epsilon Y^{1-2/5+g+\epsilon}\) by Vaughan and (10). On its major arcs expand \(FS=FV+FM_p+FM_e\). We first treat \(FV\). Set \(k=(q,r^*)\), \(j=\log_Y k\), \(\lambda=1/20\). Call a denominator small-overlap if \(k\le r^*Y^{-\lambda}\). For one such fixed \(k\), if a function \(A_k\) is supported on these arcs up to \(Q\) with \(2r^*Q^2<Y\), then
\[
 \sum_{r^*\mid n}|\widehat A_k(n)|^2\le (k/r^*)\int |A_k|^2.         \tag{11}
\]
Indeed the projection onto these modes is the average of the \(r^*\) translates by \(1/r^*\). Under multiplication by \(r^*\), an arc center has reduced denominator \(q/k\). Distinct image centers do not overlap: their spacing is at least \(k^2/(qq')\) for fixed \(k\), whereas the sum of their image half-widths is at most \(r^*Q(q+q')/(Yqq')\). Even at \(k=1\) the displayed strict hypothesis suffices. Equal images force equal denominators, and a numerator congruence modulo \(q/k\) has at most \(k\) lifts. Each individual lifted arc has at most one translate covering a given point (its length is less than \(1/r^*\)). Thus at most \(k\) terms of the average are nonzero at a point. Cauchy, integration and Parseval give (11). There are at most \(\tau(r^*)\ll_\epsilon Y^\epsilon\) choices of \(k\).

On small-overlap denominators use the unrestricted core of width \(w=.20\). On the complementary denominators use the larger core \(b=.27\), where \(j\ge c-\lambda-O(1/L)\). Here is the estimate that permits the larger core. For every fixed \(k\mid r^*\) and every angular conductor \(d\), summing the Gram weight over \(k\mid q,d\mid q\) costs
\[
 \sum_{[k,d]\mid q,\ q\le Q}d/\varphi(q)\ll_\epsilon Y^\epsilon (k,d)/k .
\]
We may truncate its zeros at \(T_{d,k}=16\max(Y^s,Q/[k,d])\); only \([k,d]\le Q\) occurs. Termwise removal of extra zeros at individual \(q\) is unnecessary: use this common cutoff for that column. If \(m=(k,d)\), then
\[
 d\operatorname{cond}(\chi_1\bar\psi)\le rd^2/m\le r[k,d]^2/k .
\]
Consequently \(\log_Y D\le 3(3c+2b-j)/8+O(s)+o(1)\). In a conductor bin \(d\asymp Y^t\) at this height the all-conductor density base has exponent at most \(2b\) up to adjustable losses. For fixed \(m\mid k\), use Huxley's divisor \(m\), then the weight \(m/k\). At \(v\le1/A\), summing over \(m\mid k\) gives total weighted exponent at most \(A(2b-j)v+\epsilon\), since \(m^{1-Av}\le k^{1-Av}\). For the full count the unit-interval bound, \(T_{d,k}\ll Y^{b+s}/d\) and the elementary count of multiples of \(m\) give \(Y^{2b-j+\epsilon}\). Hence for \(v\ge1/A\) the same upper exponent \(A(2b-j)v\) remains valid to small loss.

Write \(f=2b-c+\lambda\), \(k'=3(2c+2b+\lambda)/8\). The sufficient shallow, bulk and total tests for the two cores are respectively
\[
\begin{array}{lll}
 4w+K(c,w)+3c<2,& (2-2Aw)/5>c/2,&1-2w>c/2,\\
 Af+k'+3c<2,&(2-Af)/5>c/2,&1-f>c/2.
\end{array}                                                          \tag{12}
\]
For example, in the second shallow range the norm saves at least \((2-Af)g/(k'+6g)>g\) in its exponent. For the first use Jutila through \(1/5\); in the second Huxley suffices throughout. The bulk starts at \(1/5\), the total at \(1/2\). All margins are affine in \(c\), checked at \(c=1/10,R\). All regular zeros have depth bounded away from zero since \(g\ge1/20\). There is therefore an effective uniform \(\zeta'>0\) such that \(\int_{\text{core}}|V|^2\ll Y^{1-\zeta'}\Delta\) on the union of the two cores. Sum over \(k\) with the exponent reserve. Cauchy with (10) makes every core coefficient of \(FV\) equal to \(o(Y\Delta)\).

For the rest, on an annulus \([a,b]\) the fixed-modulus estimate from §1 gives
\[
 \sup|V|\ll_\epsilon Y^{1-a/2-\min\{(1-2b)g/(K(R,b)+6g),\ (1-Ab)/5,\ 1/2-b\}+\epsilon}.
\]
Keep the actual \(g\) in the shallow term. On the small-overlap sector up to .27, (11) gives the additional saving \(\lambda\); its spacing condition holds since \(R+2(.27)<1\). Above .27 ordinary Bessel suffices for all denominators.

| Consecutive levels (every adjacent pair is one row) | Additional saving \(s_f\) |
|---|---:|
| .20, .21, .23, .25, .27 | .05 |
| .27, .274, .282, .295, .31, .33, .35, .38, .40 | 0 |

After (10) and division by the squared height the three tests are
\[
 (a+s_f-R-g)(K(R,b)+6g)+2(1-2b)g>0,\qquad
 a+s_f+2(1-Ab)/5>3R/2,\qquad a+s_f+1-2b>3R/2.                      \tag{13}
\]
The first expression is concave in \(g\), so the endpoints \(1/20,R/2\) suffice. The recorded twelve rows all have strict reserves, as does the outer estimate \(2/5>3R/2\). This bounds \(FV\) on the entire arc domain.

## 5. Deep linear terms with a squared conductor weight

Cut the pole at \(a_p=.19\) and the real exceptional slot at \(a_e=\min(.31,c+.19)\), with \(P_h=Y^{a_h}\). Beyond the respective cut, \(|M_h|\ll Y^{1-a_h+c_h/2+\epsilon}\), with \(c_p=0,c_e=c\), by Gauss magnitude and real frequency decay. By (10) the two tail savings are \(2a_h-c_h-g>R\). On the retained arcs \(M_FM_h\) completes at cost \(o(Y\Delta)\) since \(a_e>c\) and \(a_p>0\). The induction error in \((F-M_F)M_h\) is \(O_\epsilon(P_h^{3/2}Y^\epsilon)=o(Y\Delta)\): the real slot has squared norm \(O_\epsilon(Y^{1+\epsilon})\) by angular orthogonality, and the squared induction error is \(O_\epsilon(P_h^3Y^{-1+\epsilon})\). Rapid decay restricts \(|Y\xi|\le Y^s\) and then regular heights \(\ll Y^s\) to arbitrarily small power error.

Fix one of the at most 24 residue classes modulo \(r\) in the progression \(r^*\mid n\). The angular factor at a common inducing modulus is
\[
 \frac{\tau_q(\bar h)\tau_q(\bar\chi)}{\varphi(q)^2}
          \sum_{(a,q)=1}(h\chi)(a)e(-na/q).
\]
Here \(h=1\) or \(\chi_1\) (also write \(h\) for its conductor in lcms). Split the angular conductor as \(d=k b\), \(k=(d,r)\), and the inducing modulus as \(q=[h,d]m\). The Gauss rule forces \((m,[h,d])=1\) and \(m\) squarefree. For the pole \(q\) is squarefree; at \(p\mid r^*,\ p\mid q\) the angular character is principal by the numerator sum. Thus \(k\mid 6\). For the exceptional slot the character must match \(\chi_{1,p}\) at each \(p\mid r^*\); \(r^*\mid k\mid r\). The other ramified choices at 2,3 are bounded. In both cases \((b,r)=1\), \(b\) is squarefree, and its angular character \(\chi_b\) is primitive. Therefore
\[
 b\le P_p\ \ (h=1),\qquad b\le P_e/r\ \ (h=r),\qquad b\le Y^{.19}.   \tag{14}
\]
At primes dividing \(b\), the other slot is principal and the primitive Gauss identity gives a factor of magnitude \(p/(p-1)^2\) times a primitive character of \(n\), including its zero on nonunits. The product on \([h,k]\) is fixed on the chosen residue class with magnitude \(\le[h,k]/\varphi([h,k])\). The remaining factor is \(c_m(n)/\varphi(m)^2\). CRT scalings can introduce phases independent of \(n\). This description preserves the character of \(n\) until *after* applying the dual sieve. [Wave 16, §6, (22)–(25) and its CRT derivation](../wave16_1plus1_effective_sub45/THEOREMS.md)

The column of \(F-M_F\) is a sum from either the ordinary character or its twist by \(\chi_1\). For each fixed ramified choice and twist, in a bin \(b\asymp Y^t\) their individual conductors are \(\ll Y^{c+t}\), their pairwise quotient conductors \(\ll Y^{2t}\), and
\[
 d_\psi\operatorname{cond}(\chi_1\bar\psi)\ll r b^2,\qquad
 \log_Y D\le K_t+O(s+\iota)+o(1),\qquad K_t=9c/8+3t/4,              \tag{15}
\]
where \(\iota\) is the exponent bin width. Indeed away from 2,3 one of the paired primitive conductors contains the fixed ramified quadratic character and the other does not. Consequently the real-zero test at \(Y^{1/2}\) covers the individual characters: \(R+.19<1/2\).

Set
\[
 v=g+(R-c)/2+10^{-7},\quad t_*=.083c,\quad
 v_{\max}=R/2+10^{-7},\quad \alpha=.987,\quad \beta=4.77 .
\]
For \(0\le t\le t_*\), the certificate proves
\[
                  P=g-(K_{t_*}+6g)v>0.                              \tag{16}
\]
For fixed \(c\) the polynomial is concave in \(g\), with quadratic coefficient \(-6\). On \(g=1/20,c/2\) its cubic Bernstein coefficients in \(1/10\le c\le R\) are all strictly positive. Since \(v<1/7\), (3) rules out every regular zero through \(v\). Each individual coefficient after extracting the factors above is then \(\ll_\epsilon Y^{1-v+O(s)+\epsilon}/b\). Here and below one may choose a slightly smaller exponent gain in a strict depth exclusion to absorb height and bin errors.

For \(t\ge t_*\), keep the square of \(1/b\) in the sum over primitive angular characters. At fixed \(\xi,m\) and ramified/twist data the coefficient apart from the real transform is \(O_\epsilon(Y^{1+\epsilon}b^{-1}\sum_\rho Y^{-u})\). The number of zeros at this height for any one character is \(O(Y^{O(s)}L)\). By Cauchy its squared zero sum is at most this factor times \(\sum_\rho Y^{-2u}\), allowing multiplicities. For \(u>v\) sum trivially, using \(\sum_{b\le B}\varphi(b)/b^2\ll\log(2B)\). For the shallower list (4) has slope at most \(\alpha c+\beta t\) up to adjustable loss, since \(\alpha>3/(4(1-2v_{\max}))\) and \(\beta>J(v_{\max})\). Regular zeros satisfy \(u\ge g/(K_t+6g)-o_\epsilon(1)\). The damping \(2-\alpha c-\beta t\) stays positive up to \(t=.19\). Thus squared mass \(\ll_\epsilon Y^{2-2v+\epsilon}\) follows by partial summation if
\[
 B(t)=(2t-2v)(K_t+6g)+(2-\alpha c-\beta t)g>0 .                    \tag{17}
\]
At \(t=t_*\), (17) is the sum of \((K_{t_*}+6g)(2t_*-(\alpha c+\beta t_*)v)\) and \((2-\alpha c-\beta t_*)P\). Both are positive by \(2(.083)>(\alpha+.083\beta)v_{\max}\) and (16). For \(t\ge t_*\), the increment divided by \(t-t_*\) is
\[
 9c/4+(12-\beta)g-3v/2+3(t+t_*)/2>0 .
\]
This proves (17) on the continuum. The finite number of conductor bins can start at \(t_*\) for each \(c\); estimating at their upper or lower endpoints costs \(O(\iota)\) uniformly. Compactness and the positive explicit reserves in (16)–(17) absorb these losses. The part at \(u>v\) can retain an adjustable loss less than \(10^{-7}\). This is where using only a single uniform depth at the largest angular frequency would fail.

For completeness, put \(n=r^*j\) and apply the dual character large sieve for \(b\le B=Y^{.19}\) on the \(j\)-interval of length \(N\ll Y/r+1\). The factor \(\chi_b(r^*)\) is constant. After fixing \(n\bmod r\), extend the norm to the whole interval in \(j\). A primitive Gauss expansion followed by orthogonality at each \(b\) turns coefficients \(z_\chi\) into additive coefficients with total square \(\sum_b (\varphi(b)/b)\sum_{\chi_b}|z_\chi|^2\). The reduced frequencies are \(B^{-2}\)-separated; their interval Gram entries are at most \(\min(N,O(1/\|a/b-a'/b'\|))\) in magnitude. Row summation and \(2|xy|\le |x|^2+|y|^2\) give norm-square cost \(O(N+B^2\log(2B))\). This includes the conductor 1. The second term fits inside \(O(Y/r)\) since \(2(.19)<1-R\). At fixed \(m,\xi\), the coefficient masks \(q\le P_h\), \(|\xi|\le P_h/(qY)\) are independent of the target. The extracted \(c_m(n)/\varphi(m)^2\) costs at most \(1/\varphi(m)\) in norm and \(e(-n\xi)\) has modulus 1. Minkowski, \(\int (|B_1|+|B_{1-\delta}|)\,d\xi\ll1\) and \(\sum_{m\le Y}1/\varphi(m)\ll L\) now give total squared norm \(\ll_\epsilon (Y/r)Y^{2-2v+\epsilon}\) on the progression. Dividing by \((Y\Delta)^2\) yields exponent
\[
                          1-c+2g-2v=1-R-2\cdot10^{-7}.              \tag{18}
\]
Together with (12)–(14) this proves the count for the deep branch. The simple single-character repulsion test used here has a limitation even at \(t=0,\ c=R,\ g=c/2\): a strict depth above \(R/2\) requires \((33/8)R<1\). At \(R=1/4\) this test misses by \(1/32\). This is a limitation of that test, not an optimality assertion for (1).

## 6. Counting and localization

If an even target has no prime pair, every term of the full weighted convolution has a proper prime power on at least one side. There are \(O(\sqrt Y L)\) such powers, and both individual weights are \(O(L)\). The exceptional coefficient is therefore \(O(\sqrt Y L^3)=o(Y\Delta)\) on the retained close branch. On the prime-only branch the full coefficient is zero. Absorb this and all pointwise errors into the height on their own class. Bessel, (11) and the character sieve bound the remaining exceptional counts via the squared norms divided by the squares of those heights. A finite sum of residuals costs only a constant; the divisor partitions in §4 cost \(Y^\epsilon\) against a strict reserve. For the global result choose \(\eta=R\) in §2. Every discarded progression costs \(O(Y^{1-R}+1)\), including at equality. All other counts have a strict exponent reserve. Summing dyadic blocks and bounding the effective finite prefix by its length proves (1).

For (2) choose a rational conductor cap \(d<C<3/20\) with
\[
       3/5+C/2<\theta-d,\qquad 11/19+26C/19<\theta-d.               \tag{19}
\]
Take \(Y=X+H\), so the entire window is in the block. Choose \(\eta=C\) in the constant-height argument; discard the exceptional progression when \(r>Y^C\). Each progression contributes at most \(H/q+1\) for period \(q\), by taking the difference of two floors. The remaining constant-height exceptions cost \(O(Y^{3/5+e'+\epsilon})\). For \(c\le C\), choose a single core with width exponent \(w=2/5\) when \(C<4/165\); otherwise take \(w=8/19-33C/38-\epsilon'\) with arbitrarily small fixed \(\epsilon'>0\). In either case \(1-w+C/2<\theta-d\). On the adaptive part of the range,
\(4\bar w+K(C,\bar w)+3C=2\) for \(\bar w=8/19-33C/38\); the subtraction gives a strict Gram reserve. The other two Gram tests are strict even at \(\bar w\).

* If \(g\le C/4\), use the ordinary scalar argument on this core. The hypotheses for its scalar estimates allow the more conservative charge \(G=C/2\). The outer ordinary fourth moment divided by the squared height costs only \(Y^{1-w+C/2+\epsilon}\), using the actual \(2g\le C/2\).
* If \(g\ge C/4\), use \(FS\). The Gram tests at this core, together with the positive lower bound on \(g\), give \(\int |V|^2\ll Y^{1-\zeta'}\Delta\). Indeed every shallow regular zero has depth bounded away from zero by (3), and the first test is \(4w+K(C,w)+3C<2\). The bulk and total tests are \(2Aw+5C/2<2\) and \(2w+C/2<1\). Norm (10) bounds all core coefficients of \(FV\) by \(o(Y\Delta)\). The outer sparse count costs \(Y^{1-w+g+\epsilon}\). On the core truncate \(FM_p,FM_e\) separately at \(a_p=w/2+.001,\ a_e=(w+c)/2+.001\). Both lie inside the core, with \(a_e>c\); the scalar completions gain a power and both discarded real-slot counts cost \(\ll Y^{1-w+g-.002+\epsilon}\).

Here are details of the scalar input in the first case. The corresponding inner scalar lemma, including its local conductors and marking, is proved in Wave 16 §7; its hypotheses do not involve the outer fourth moment. For \(C<4/165\), take \(\tau=(4/165-C)/100\). The first Gram reserve follows from \(4(2/5)+K(4/165,2/5)+3(4/165)=2\) and the slope \(33/8\) in \(C\). In (8) use \(e=w\), \(R\) replaced by \(C\), \(G=C/2\), \(m=1/3\); the crossover is constant at \(4/33\). The low-conductor shallow pair and linear slopes for \(a=1/8,v=t_0\) are at most
\[
 \tfrac34[3a/((1-2v)(1-4v))+2(w-a)/(1-4v)],\quad
 9a/(4(1-2v)(1-4v)),
\]
to which one adds \(\mu K(C,w)/(1-6v)\) or \(\nu K(C,w)/(1-6v)\) respectively. For each larger shallow conductor mark multiples of every divisor exceeding \(Y^{1/16}\). There are \(O(Y^{1/500})\) marked progressions by Jutila and the divisor estimate. Off them the conductor/gcd bound of Pintz I saves \(Y^{-1/32+\epsilon}\) on such pairs, enough to pay for the two shallow lists and the gap. The window cost is \(O(Y^{1/500}(HY^{-1/16}+1))\). On the adaptive branch use instead \(a=2C+.015\) for the shallow quadratic cut, and mark divisors above \(Y^{C+.003}\); the gain per pair is \((a-C-.003)/2>2/500+\nu C/2\). If \(a\ge w\) the marked list is empty. For the low linear terms use the matched split at .01 from §3. When \(\bar w\) meets the Gram boundary choose \(0<\tau\le\min(10^{-6},\epsilon'/100)\). The remaining margins and the cleared strip polynomials at \(\bar w\) are affine in \(C\), strictly positive at \(4/165,3/20\); decreasing the width slightly preserves them. The script checks the endpoint polynomials, scalar tests and both marking budgets. [Wave 16, §7, fixed and adaptive inner cores](../wave16_1plus1_effective_sub45/THEOREMS.md) · [Pintz I, estimate for absolute singular series](https://arxiv.org/pdf/1804.05561)

The second case still requires an estimate for the linear terms on the retained sparse core. Here \(t\le.201\) in (14), since \(a_p\le.201\) and \(a_e-c\le a_p\). Normalize \(z=c/C,\ h'=g/C\), giving \(1/2\le z\le1\), \(1/4\le h'\le z/2\). Put \(v_w=g+(C-c)/2+.001C\). It is less than \(1/7\). A sufficient uniform repulsion test at every linear frequency is
\[
 h'-\big[(3/20)(9z/8+6h')+3(.201)/4\big]\big[h'+(1-z)/2+.001\big]>0. \tag{20}
\]
At \(h'=1/4,z/2\) the branch polynomials in \(z\) have strictly positive Bernstein coefficients; the expression is concave in \(h'\). Hence (3) excludes regular zeros through \(v_w\) with a power reserve for the fixed \(C\). The individual squared masses sum to \(O_\epsilon(Y^{2-2v_w+\epsilon})\) by the \(1/b^2\) weight. Apply the same progression sieve on the **window**, now of length \(O(H/r+1)\) in \(j\). Its term \(B^2\log(2B)\) fits, since \(2(.201)+3/20<3/5<\theta\). The scaled squared norm costs \(\ll_\epsilon H Y^{-c+2g-2v_w+\epsilon}=H Y^{-C-.002C+\epsilon}\). This fits strictly by \(d<C\). The zero-free test covers all columns since \(C+.201<1/2\). Equations (19)–(20) prove (2). Constants are computable from the strict input margins; the finite prefix and real window endpoints cost at most an effective constant and two targets, respectively.

## 7. Verification and formal scope

The rational record certifies the inequalities at the stated exponent. It does not certify optimality among analytic methods. Its exponential enclosure takes the alternating degree-13 and degree-14 Taylor bounds at \(v/16\) and raises them to the sixteenth power. The kernel moment of order \(j\) is \(2^{j+6}/((j+1)(j+3)(j+4)(j+6))\); Taylor degree 24 and a remainder \((8/9)81(2|z|)^{25}/25!\) enclose \(G(z)\) for \(|z|\le2\). Rounding is outward, including square roots. For a polynomial of degree at most three use values \(a,b,c,d\) at four equally spaced points. Its cubic Bernstein coefficients are \(a,(2m-n)/18,(2n-m)/18,d\), with \(m=27b-8a-d, n=27c-a-8d\). The nonnegative basis sums to one. The symbolic interpolation identity and positivity throughout each closed strip are kernel-checked. The independent finite CRT checks cover 651 quadratic local targets and 90 progression angular targets in three complete periods. Counts of folded fibers are also enumerated for two composite steps. These examples check implementations; the general CRT and spacing proofs are in §§1, 4 and 5. [Exact rational lab](effective_sub79_lab.py) · [Generated record](results.json)

The standalone package uses Lean 4.36.0 with no external libraries. It defines integer primality by divisibility, proves that the executable target counts precisely the even integers lacking a pair of genuine primes, and proves the proper-power identity for two independently weighted factors. The interval computations, five grouped rows, polynomial strips, ordinary and deep exponent comparisons, folded-fiber and finite dual-sieve inequalities, and dyadic/window counting transfers are formal. In particular the global transfer concludes \(E(Z)^{67}\le C^{67}Z^{51}\) from effective dyadic discard, main height and energy data. The window transfer specifies the floor exactly for rational exponents. The kernel does not construct the torus integrals, zeros, density theorems or their application to actual primes. Their derivation of the analytic evidence is the mathematical proof above. The audit enumerates declarations by originating module and allows only the standard logical axioms. [Counting transfer](../../lean/SubSevenNinthsEffective1Plus1/SubSevenNinthsEffective1Plus1/Transfer.lean) · [Window transfer](../../lean/SubSevenNinthsEffective1Plus1/SubSevenNinthsEffective1Plus1/Localization.lean) · [Numeric schedule](../../lean/SubSevenNinthsEffective1Plus1/SubSevenNinthsEffective1Plus1/Schedule.lean) · [Axiom audit](../../lean/SubSevenNinthsEffective1Plus1/VerifyAxioms.lean)

The four checks below exited successfully under the 12 GB memory limit. The axiom audit covered 1,166 declarations in ten nonempty library modules. Run them from the standalone package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 ../../tracks/wave17_1plus1_effective_sub79/effective_sub79_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubSevenNinthsEffective1Plus1
~~~
