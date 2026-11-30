# An effective \(15/19\) bound for the binary Goldbach exceptional set

Let \(E_{\mathbb P}(Z)\) count the even integers \(4\le n\le Z\) with no representation \(n=p+q\) by two primes. Allow \(p=q\). Write \(E(X,H)\) for the same count on \(X<n\le X+H\).

**Global bound.** There is an effectively computable absolute \(C\) such that
\[
                         E_{\mathbb P}(Z)\le C Z^{15/19}\qquad (Z\ge4).
\tag{1}
\]
**Window bound.** For \(3/5<\theta\le1,\ H=\lfloor X^\theta\rfloor,\ X\ge2\), and
\[
                  0<d<\min\{(38\theta-22)/109,(\theta-3/5)/2\},
\tag{2}
\]
one has \(E(X,H)\ll_{\theta,d}X^{\theta-d}\) effectively. In particular \(E(X,\lfloor X^{13/20}\rfloor)\ll_{\rm eff}X^{313/500}\). The same conclusion holds whenever the six-row test (27) in §7 applies. It gives \(E(X,\lfloor X^{9/10}\rfloor)\ll_{\rm eff}X^{61/80}\). One can also apply (1) to any window with \(H\le X\).

We give the analytic deduction from the cited density, repulsion and explicit-formula theorems. The accompanying kernel proofs verify its finite certificates and the final counting implication with explicit analytic hypotheses. The distinction matters here. Two proposed intermediate claims are false, including the sign of the sparse prime sum. The argument for (1) uses the unrestricted Burgess exponent and the positive-character projection on a specified set of residues. The quarter-exponent rectangle is a separate calculation.

## 1. Local conductor factors and prime padding

At an inducing modulus \(q\), the angular coefficient for a pair of primitive slots is
\[
 \frac{\tau_q(\overline{\chi_i})\tau_q(\overline{\chi_j})}{\varphi(q)^2}
             \sum_{(a,q)=1}(\chi_i\chi_j)(a)e(-na/q),
 \qquad e(t)=e^{2\pi i t}.
\tag{3}
\]
Characters in (3) are lifted to \(q\). A primitive character of conductor \(d\) has a nonzero unit Gauss sum at \(q\) only when \(q/d\) is squarefree and prime to \(d\). Its Gauss magnitude is then \(\sqrt d\).

Suppose \(v_p(d_i)=e\ge3\). A nonzero term requires \(v_p(q)=e\). If \(0<v_p(d_j)<e\), the induced local Gauss sum vanishes. If \(p\nmid d_j\), its local Gauss sum is \(\mu(p^e)=0\). A larger exponent on the second side also precludes a common inducing modulus. If both exponents equal \(e\), the first two Gauss magnitudes multiply to \(p^e\). Write \(p^a\) for the conductor of the local product. For \(a>0\), splitting the last sum over lifts modulo \(p^a\) gives zero unless \(v_p(n)=e-a\), and otherwise gives magnitude \(p^{e-a/2}\). The local coefficient magnitude in that case is \(p^{2e-a/2}/\varphi(p^e)^2\). For \(a=0\) the last sum is \(c_{p^e}(n)\), with respective values \(\varphi(p^e),-p^{e-1},0\) as \(p^e\mid n,\ p^{e-1}\Vert n,\ p^{e-1}\nmid n\). Relative to the ordinary factor \(p/(p-1)\) when \(p\mid n\), the nonzero magnitudes are **1** and \(1/(p-1)\).

In particular, for inverse primitive characters of conductor \(d=3^e\) and \(d\mid n\), all five entries of Pintz's parameter
\[
 U=\max\{(d_i/k)^2,(d_j/k)^2,d_i/(d_i,n),d_j/(d_j,n),
                    \operatorname{cond}(\chi_i\chi_j)\},\quad k=(d_i,d_j)
\]
equal 1. The choice \(n=2d^5\) even puts \(d\) below the arc cap at this scale. This refutes a uniform deduction about possible explicit-formula slots from \(U\le T_0\). It requires no assertion about existence of near-one zeros. At \(d=27\), take the character with \(\chi(2)=e(1/18)\). Since \(2^6=10\bmod27\), it distinguishes the congruent residues \(1,10\bmod9\). The magnitude at \(27\mid n\) is \(3/2\), with normalized ratio 1 in place of the proposed upper bound \(1/18\). [Pintz I, (1.20)–(1.22) and §7](https://arxiv.org/pdf/1804.05561)

Bertrand's theorem supplies an integer prime in the indicated factor-two interval when its upper end is at least 4. It does not ensure coprimality to the square divisors of \(D\). For instance \(D=225\) and \(X'^\eta=6D\) permit only 3 and 5, both of which create a cube. Taking \(D\) to be the product of the squares of all primes in \([T/2,T]\) gives collisions at arbitrarily large primes. Any pre-existing cube in \(D\) also persists. If the product \(v\) of the full prime powers of exponent at least three in the *actual modulus* is bounded, Heath-Brown's Burgess estimate does have the extra factor \(v^{(3k-1)/(4k^2)}\) at moment \(k\). This is bounded for each chosen \(k\). Equivalently, factor the character across coprime \(v,q/v\), split into residues modulo \(v\), and use the invertible change of variable in the cubefree factor. Extra Euler factors can be removed by inclusion-exclusion. At fixed parameters a bounded multiplicative constant has logarithmic cost \(O_v(1/\log q)\). The usual adjustable exponent loss in Burgess is still present. Zhao fixes \(\phi=1/3\) before Lemma 2.1. An application of the quarter calculation below requires the improved input throughout the detector and its quotient-character bounds. The preceding arithmetic test provides no such hypothesis. [Heath-Brown, Lemmas 2.1–2.5](https://doi.org/10.1112/plms/s3-64.2.265) · [Zhao, §§2–3](https://arxiv.org/pdf/2511.05631v2)

For clarity about the restricted quarter hypothesis, if \(v(q)\le V_0\) then \(v(d)\le V_0\) for every \(d\mid q\), including conductors of all quotient characters. In Heath-Brown's derivation (2.2)–(2.4), insert his Lemma 2.3 and split the Dirichlet series at \(d^{(k+1)/(4k)}\) and \(d\). For \(1-1/k\le\sigma\le1+\log\log q/\log q\) the result for each nonprincipal lift is
\[
 |L(\sigma+it,\chi)|\ll_{V_0,k,\epsilon}
      q^{(1-\sigma)(1+1/k)/4+\epsilon}(1+|t|).
\]
For \(\sigma\ge1/2\) the omitted Euler factors have absolute product \(\ll_\epsilon q^\epsilon\). Above 1 the short extension costs a power of \(\log q\), also absorbed. In the circle integral in Heath-Brown (3.5) the extra constant contributes \(O_{V_0,k,\epsilon}(1/\log q)\) after normalization at fixed radius. His Lemmas 5.2–5.3 thus give the quarter version of Zhao (2.9), and the algebra (2.14)–(2.18) gives the quarter \(\mathcal B\). For the detector, Pintz II moves (5.9) to \(\Re(s+\rho)=1-1/k\). The factor \(q^{\phi/k}\) in (5.10) comes from the bound just displayed; the \(O(1/k^2)\) and freely chosen losses are absorbed by the strict margin (5.11). In (5.16)–(5.19) the same shift uses the quotient character, which is covered by the same hypothesis. Principal quotients retain their original diagonal term. This gives Zhao's (3.3)–(3.5) with the quarter input. In (3.24)–(3.25) the conductor-dependent term is the normalized logarithmic-derivative bound \(\phi f_x(0)/2\) used for the individual and off-diagonal nonprincipal columns in Pintz II §§7–8. The principal estimate and the transform positivity conditions on \(x\) are unchanged. The isolated-slot estimates of Zhao Lemma 2.4 already hold on this subclass by restriction; the table uses their original widths. Thus \(v(q)\le V_0\) suffices for the restricted calculation. Section 1 shows why it cannot be inferred for the retained moduli. [Heath-Brown, §§2, 3, 5](https://doi.org/10.1112/plms/s3-64.2.265) · [Pintz II, §§5, 7, 8](https://arxiv.org/pdf/1804.09084v2) · [Zhao, Lemmas 2.1–2.4, 3.1, 3.3](https://arxiv.org/pdf/2511.05631v2)

## 2. Analytic inputs and ordinary arc estimates

Use a block \(Y/2<n\le Y\), \(L=\log Y\), \(R=4/19\), \(A=12/5\), and \(u=1-\Re\rho,\ \gamma=\Im\rho\). Count zeros with multiplicity. All adjustable small losses below are positive and effective. We use these results.

* Jutila's log-free counts at \(u\le v\le1/5\) have bases \(Q^2 T\) for all primitive conductors up to \(Q\), and \(qT\) for the characters of one modulus, each with exponent \((2+\epsilon)v\). Huxley's divisor-restricted count through \(1/2\) for \(k\mid d,\ d\le Q\) is \(\ll_\epsilon (Q^2T/k)^{Av+\epsilon}\). At one conductor take \(k=Q\). The number of zeros per unit ordinate interval for one character is \(O(\log(2d(2+|t|)))\). [Jutila, (1.7)–(1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Huxley, (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf)
* A primitive family with individual conductor at most \(Q\), pairwise quotient conductor at most \(K'\), and ordinate at most \(T\) has count at \(u\le v<1/5\) bounded by
\[
 \ll_\epsilon
 [Q^{1/(1-2v)}(K')^{1/((1-2v)(1-4v))}T^{2/(1-4v)}]^{(3/4+\epsilon)v}.
\tag{4}
\]
Use Pintz's Theorem 1 and its proof. His local multiplicity loss \(O(1+v\log(2QT))\) fits an adjustable slope loss. For the separation hypothesis in (3.21), set aside the one possible real exceptional zero. The effective zero-free region gives \(u\gg1/\log(2QT)\) for the others and (3.45) gives \(\log X_{\rm detector}\ge(3/8)\log(QT)\). Restoring one exceptional zero costs a constant. [Pintz, Theorem 1 and §3](https://arxiv.org/pdf/1804.05552)
* Test for an exceptional real zero \(1-\delta\) at conductor \(r\le Y^{2/5}\), with \(\Delta=\delta L<h\), for a small fixed effective \(h\). It is unique and simple, \(r>400000\), and its character \(\chi_1\) is real primitive quadratic. For such a zero
\[
 \Delta\ge 100L/(\sqrt r\,\log^2r).
\tag{5}
\]
For a regular zero of \(\psi\) of conductor \(d\), write
\[
 D=(r^2 d\operatorname{cond}(\chi_1\bar\psi)(|\gamma|+2)^2)^{3/8}.
\]
At \(\delta<u<1/7\), for effectively large \(D\), Pintz's Theorem 4 gives
\[
 \delta\ge(1-\epsilon)(1-6u)\log(2)\,
                      D^{-(1+\epsilon)u/(1-6u)}/\log D .
\tag{6}
\]
The proof covers the principal and exceptional characters for their regular zeros. The explicit region, with denominator \(9.645908801\log\max(Q,Q|\gamma|)\) at conductor cap \(Q\), gives \(u>\delta\) in the ranges used here by reducing \(h\). A bounded \(D\) implies bounded \(r\), then (5) excludes \(\Delta<h\) eventually with an effective threshold. [Thorner–Zaman, Lemma 2.3 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4) · [Pintz, Theorem 4 and §4](https://arxiv.org/pdf/1804.05552)
* We use the prime-only major-arc explicit formula of Pintz I, Theorem 1, and its absolute singular-series estimate in §7. For the fixed-modulus rectangle we use the zero estimates of Zhao and Pintz II, detailed in §4. We do not invoke an exceptional-set theorem with an ineffective constant. [Pintz I, §§2, 7, 10](https://arxiv.org/pdf/1804.05561) · [Pintz II, §§4–8](https://arxiv.org/pdf/1804.09084v2) · [Zhao](https://arxiv.org/pdf/2511.05631v2)

Take \(0\le W\le1\) supported on \([1/8,1]\), equal to 1 on \([3/16,3/4]\). Its transitions can be normalized integrals of a fixed high power of \(t(1-t)\). Write
\[
 S(\alpha)=\sum_m\Lambda(m)W(m/Y)e(m\alpha),\quad
 B_\rho(\xi)=Y^\rho\int W(t)t^{\rho-1}e(Y\xi t)\,dt .
\]
Use the nested disjoint arcs \(\mathfrak M(Q)\) with reduced centers \(a/q,\ q\le Q,\ |\xi|\le Q/(qY)\), \(Q\le Y^{2/5}\). On them the multiplier of an angular character \(\chi\bmod q\) is \(a_\chi=\tau_q(\bar\chi)\chi(a)/\varphi(q)\). Write \(a_0,a_1\) for the multipliers of the primitive principal and exceptional characters, setting a missing multiplier to zero. Let \(M=M_p+M_e=a_0B_1-a_1B_{1-\delta}\), \(V=S-M\).

The same angular expansion applies after multiplying the prime weight by \(\chi_1\). The multiplier is still \(a_\chi\); the Mellin column is that for the primitive character inducing \(\chi\chi_1\). Removing nonunits and the extra prime divisors on inducing costs \(O((\omega(q)+\omega(r))L)\) per column. Indeed only prime powers above those primes occur. Unit orthogonality gives \(\sum_{\chi\bmod q}|\tau_q(\chi)|^2=\varphi(q)^2\); Cauchy gives combined error \(O(\sqrt q L^2)\). Among two twisted columns the quotient conductor is bounded by the product of the two original angular conductors. This assertion concerns two columns with the same twist.

For a precise cutoff, shift the Mellin integral of \(-L'/L\) to \(-9/2\). The functional equation and absolute convergence on \(11/2\) bound the logarithmic derivative there by \(O(\log(2d(2+|t|)))\). Two integrations by parts bound the line integral by \(O(Y^{-9/2}(1+Y|\xi|)^2L^{O(1)})\); the finitely many trivial residues cost \(O(1)\). The unit-interval count supplies horizontal sides away from zeros, and the Mellin transform decays on them. In the variable \(\log t\) the oscillatory second derivative has size \(\asymp Y|\xi|\), giving
\[
 |B_\rho|\ll Y^{1-u}(1+Y|\xi|)^{-1/2},\qquad
 \|B_\rho\|_2\ll Y^{1/2-u}.
\tag{7}
\]
The latter follows from Plancherel. For real \(\rho\) the frequency decay is arbitrarily rapid. When \(|\gamma|>16\max(1,Y|\xi|)\), integration by parts gives \(O_j(Y^{1-u}|\gamma|^{-j})\). Choose fixed small rational \(s>0\), and smoothness \(j>30/s+10\). Pointwise truncate at \(16\max(Y^s,1+Y|\xi|)\). For integrated ordinary columns of conductor \(d\) truncate at \(T_d=16\max(Y^s,Q/d)\). Each truncation costs \(O(Y^{-10})\) per column. The squared norm of the total induction and contour error is \(O(Q^3L^{O(1)}/Y)\). Against a full sum of norm \(O(\sqrt Y L)\) this costs \(O(Q^{3/2}L^{O(1)})\).

For any sublist of the integrated ordinary regular zeros let \(V_0\) be its contribution. Sum over reduced \(a\) to diagonalize characters and extend the squared column integrals to the line. The weight for one primitive character is \(\sum_{m\le Q/d,(m,d)=1}d\mu(m)^2/\varphi(dm)\ll_\epsilon Y^\epsilon\). This follows from \(\sum_{m\le x}1/\varphi(m)\ll\log(2x)\), by the squarefree divisor expansion of \(m/\varphi(m)\). After Plancherel the absolute inner product is \(O(Y^{1-u-u'}(1+|\gamma-\gamma'|)^{-2})\) by two integrations by parts. Its unweighted ordinate kernel has row sums \(O(L)\). Use symmetry and \(2Y^{-u-u'}\le Y^{-2u}+Y^{-2u'}\) to obtain
\[
             \int_{\mathfrak M(Q)} |V_0|^2
         \ll_\epsilon Y^{1+\epsilon}\sum_{d\le Q,\,|\gamma|\le T_d}Y^{-2u}.
\tag{8}
\]

For \(r\le Y^C,\ d(|\gamma|+2)\ll Y^{b+s}\) the geometric coefficient of (6) is \(K(C,b)=3(3C+2b)/8\), up to \(O(s)\). Suppose also \(\Delta^{-1}\ll Y^G L\). On a nonempty sublevel \(u\le v\), the inverse gap therefore has slope cost at most \(K+6G\) per unit \(v\) through \(1/5\), with adjustable slope loss, and \(5G\) from \(1/5\) onwards. Indeed switch from \(K/(1-6v)\) to \(G/v\) at \(G/(K+6G)<1/7\) when \(K>G\). The logarithm in (5) is first used at positive depth. The factor \(L/\log D\) in (6) is bounded below. At depth tending to zero use the log-free estimate, without a factor \(Y^\epsilon\), whenever a scalar bound requires a uniform constant. Partial summation integrates \(L Y^{-mv}N(v)\) for the appropriate weighted sublevel count, with damping \(m=1,2\). A strict slope reserve gives a bounded integral, and a power saving on bands bounded away from zero. This explains every use of a gap price below.

## 3. Completed coefficients and the sign of the projection

For even \(n\) put
\[
 \mathfrak S(n)=\prod_{p\mid n}\frac p{p-1}
               \prod_{p\nmid n}\frac{p(p-2)}{(p-1)^2}\ge1 .
\]
The inequality follows by comparison with \(2\prod_{m\ge2}(1-1/m^2)=1\). For slots of conductors \(h_1,d\) write \(\mathcal A\) for the sum of the absolute values of (3) over inducing moduli. Pintz's §7 and the five entries of \(U\) give, with \(k=(h_1,d)\),
\[
 \mathcal A\ll\mathfrak S(n),\quad
 \mathcal A\ll_\epsilon\mathfrak S(n)Y^\epsilon/(d/k),\quad
 \mathcal A\ll_\epsilon\mathfrak S(n)Y^\epsilon((d,n)/d)^{1/2}.
\tag{9}
\]
The first estimate has an absolute constant. It applies also to truncated modulus sums with variable frequency widths after taking absolute column integrals. [Pintz I, Main Lemma 1](https://arxiv.org/pdf/1804.05561)

Set \(r^*=\prod_{p\mid r,\ p\ge5}p\). Quadratic primitivity gives squarefree odd part and 2-part at most 8, hence \(r/r^*\le24\) and \(r^*>1\). For \(r^*\mid n\), at \(p\mid r^*\) a pair with first angular slot \(\chi_1\) requires \(v_p(q)=1\) and the second character to equal the local quadratic character, by summing the product character against the constant additive phase. A pair with the pole in that slot requires a principal second character at each such \(p\) when \(p\mid q\).

The normalized completed real coefficients can be evaluated by averaging over the residues \(x\bmod r\) with \(x,n-x\) units. Indeed summing (3) with additive orthogonality at a ramified prime gives the convolution of the two unit weights, divided by the corresponding convolution of two ordinary unit weights. More explicitly, at a prime power \(p^e\Vert r\) these are the finite Fourier transforms on \(\mathbb Z/p^e\), with additive frequencies grouped by their reduced denominator. This groups each local divisor of \(p^e\) exactly once. The unramified Euler factors cancel in the ratio. Let \(X_1=\chi_1(x),\,X_2=\chi_1(n-x)\) in this average. Both means vanish on \(r^*\mid n\) since any \(p\mid r^*\) admits all \(p-1\) possibilities with nontrivial quadratic mean. The correlation \(\kappa=\mathbb E X_1X_2=\mathfrak S_{11}(n)/\mathfrak S(n)\) factors as follows.

* At odd \(p\mid r\), the factor is \(\chi_p(-1)\) if \(p\mid n\). If \(p\nmid n\), the sum \(\sum_x\chi_p(x(n-x))=-\chi_p(-1)\) and the number of allowed \(x\) is \(p-2\). The sum follows by completing the square and counting \((z-t)(z+t)=a\) for \(a\ne0\). This includes \(p=3\).
* At \(2^e\Vert r,\ e=2,3\), all odd \(x\) are allowed for even \(n\). The primitive quadratic Gauss identity gives \(\chi_2(-1)c_{2^e}(n)/\varphi(2^e)\). The Ramanujan ratio is respectively \(1,-1,0\) according as \(2^e\mid n,\ 2^{e-1}\Vert n,\ 2^{e-1}\nmid n\).

Thus \(\kappa\in\{-1,0,1\}\) on \(r^*\mid n\). Off that progression \(|\kappa|\le1/3\). The one-slot mean is zero unless \(r\) is odd squarefree and \((r,n)=1\). On its support its absolute value is at most \(\prod_{p\mid r}1/(p-2)\le\sqrt{3/r}\). [Montgomery–Vaughan, §§5–6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz I, §7](https://arxiv.org/pdf/1804.05561)

Write \(A_y=y^{-\delta}\), \(B_y=(n-y)^{-\delta}\). Against \(W(y/Y)W((n-y)/Y)\,dy\) the ordinary real density on \(r^*\mid n\), in units of \(\mathfrak S(n)\), is \(1+\kappa A_yB_y\). This follows by multiplying \(1-X_1A_y,1-X_2B_y\) and using the means. For the projection
\[
 F_s(\alpha)=\sum_{(m,r)=1}\frac{1+s\chi_1(m)}2\Lambda(m)W(m/Y)e(m\alpha),
                         \qquad s\in\{-1,1\},
\]
the completed density of \(F_s S\) on this progression is
\[
       \mathbb E[{\bf1}_{X_1=s}(1-X_1 A_y)(1-X_2 B_y)]
                 =\tfrac12(1-s A_y)(1-s\kappa B_y).
\tag{10}
\]
Indeed \(\mathbb P(X_1=i,X_2=j)=(1+ij\kappa)/4\). This includes all four pole/zero pairings, also the zero of the twisted sum at \(q=1\) and the pole in the twisted sum at moduli inducing \(\chi_1\). At \(q=1\) the real column of the twist is \(-B_{1-\delta}\). Consequently \(F_-\) is abundant and \(F_+\) is sparse. Section 6 gives a quantitative second-moment check.

On the common support both \(1-A_y\) and \(1-B_y\) are \(\asymp\Delta\) for \(0<\Delta<h\), uniformly for large \(Y\). The window integral without the zero factors is \(\ge Y/16\), by \(|y-n/2|\le Y/32\). The ordinary coefficient has height \(\gg \mathfrak S(n)Y\Delta\) on \(r^*\mid n\), and height \(\gg\mathfrak S(n)Y\) there if \(\kappa\ge0\). The sparse coefficient has height \(\gg\mathfrak S(n)Y\Delta\) for \(\kappa=-1\). When \(\kappa=1\) its height is only of order \(\mathfrak S(n)Y\Delta^2\).

Ordinary real completion at \(P\) costs \(O_\epsilon(Y^{1+\epsilon}(n,r)/P)\). To see this, every missing width tail or missing full line costs at most \(O(Y\min(1,q/P))\) before the angular coefficient, by rapid decay. Bound the minimum by \((q/P)^{1-\lambda}\), \(\lambda>0\) small. In the square of the exceptional slot the primary modulus \(r\) has coefficient of magnitude at most \(r(n,r)/\varphi(r)^2\); the mixed term, where nonzero, has primary bound \(r/\varphi(r)^2\). The additional squarefree \(m\) coprime to \(r\) contributes \(|c_m(n)|/\varphi(m)^2\). Its weighted Euler increments are \(O(p^{-1-\lambda})\) off \(n\) and \(O(1)\) on \(n\). Their product is \(O_{\lambda,\epsilon}(Y^\epsilon)\) by the divisor estimate. The pure pole uses primary modulus 1. In the sparse completion the real column of \(F_+\) is
\[
                 M_F=(a_0+a_1)(B_1-B_{1-\delta})/2 .
\tag{11}
\]
The frequency transform in parentheses gains \(\Delta\) with arbitrarily rapid decay. Indeed \(1-(Yt)^{-\delta}\) and every required derivative on the support are \(O_j(\Delta)\). On \(r^*\mid n\) the mixed angular coefficient vanishes at each modulus by the local orthogonality above. If the second factor's pole and exceptional slot are cut at \(P_p,P_e\) respectively, the completion cost is therefore
\[
                  O_\epsilon(Y^{1+\epsilon}\Delta(P_p^{-1}+r/P_e)).
\tag{12}
\]

## 4. A rectangle using bounded quotient conductors

Let \(\lambda=(1-\Re\rho)\log q\), with physical ordinates and \(\lambda\) restricted to a fixed rectangle. The principal character contributes no zeros here for effectively large \(q\), by the effective zeta region. Suppose all zeros in a fixed enlarged rectangle have \(\lambda\ge b_0>0\). Partition the nonprincipal characters into sets with pairwise quotient conductors bounded by a fixed constant. Write \(S_i=\sum_{\rho\ {\rm in}\ i}e^{-M\lambda}\). At \(M=19/4\), for sufficiently large \(q\) effectively,
\[
                      \sum_i S_i^2\le1-\min(b_0/2,\,3/10).
\tag{13}
\]
Only the stated \(b_0\)-range for a nonempty small-first case matters. The bound is uniform in the fixed height and quotient bound after enlarging the effective threshold.

Here is the finite calculation. Use the full-family estimates with \(\phi=1/3\). At a depth cutoff \(\Lambda\), let \(T=\sum e^{-M\max(\lambda,\Lambda)}\) and \(H=\sum_{\lambda<\Lambda}(e^{-M\lambda}-e^{-M\Lambda})\); restrict by group to define \(T_i,H_i\). For \(a\le\lambda_1\) put
\[
 \mathcal B(t,l,a)=
 \frac{\phi(1-e^{-2(l+a)t})}{2(l+a)}
 +\frac{1-e^{-lt}}{l(l+a)}
 +\frac{e^{-2(l+a)t}-e^{-lt}}{(l+a)(l+2a)} .
\]
For \(x_1,y,z>0\) take \(k=2(2\phi+3x_1+y+z)\) for the whole family and \(k=2(\phi+3x_1+y+z)\) within one group. Zhao's Lemmas 2.2–2.3 and 3.1 give
\[
 T\le e^{-(M-k)\Lambda}
 \frac{1+10^{-6}}{x_1z}\Big(\frac12+\frac{\phi+x_1}{y}\Big)
 \sqrt{\mathcal B(\phi+x_1+y,\Lambda,a)\mathcal B(z,\Lambda,a)}.
\tag{14}
\]
The same formula applies to \(T_i\) with the group \(k\). It follows by multiplication of the estimate at \(k\); in all uses \(M>k\).

Put \(G(v)=\int_0^2(32-40t^2+20t^3-t^5)e^{-vt}\,dt/30\),
\(\psi(v)=G((v-a)/x)/G(-a/x)\), \(\xi=\phi(16x/15)/(2G(-a/x))\) and \(D=\psi(\Lambda)-\xi\).
For \(x\ge4a/5,\ D>\sqrt\xi+10^{-6},\ D^2>\xi+10^{-6}\), (3.24) bounds \(\sum_{\lambda\le\Lambda}(\psi(\lambda)-\psi(\Lambda))\) by \((1-\xi)/(2D)\). With \(U(v)=e^{-Mv}-e^{-M\Lambda}\), let \(C_s=U(s_1)/(\psi(s_1)-\psi(\Lambda))\). The derivative ratio \(Me^{-Mv}/(-\psi'(v))\) decreases in \(v\) since \(-\psi'\) is a positive mixture of exponentials of rates at most \(2/x<M\). Thus \(U\) is convex in the decreasing coordinate \(\psi\). The chord on \([s_1,\Lambda]\) majorizes \(U\) there, and its extrapolation deficit on \([a,s_1]\) is largest at an endpoint. If at most \(m_1\) slots are below \(s_1\), this gives
\[
 H\le C_s(1-\xi)/(2D)+m_1\max(0,U(a)-C_s(\psi(a)-\psi(\Lambda))).
\tag{15}
\]
When a single slot is allowed through the cutoff use \(H\le e^{-Ma}\). At a larger group cutoff \(B=5/2,\ x=3/2\), Zhao's (3.25) gives \(N_i(B)\le1/(D(B)^2-10^{-6})\), since \(D(B)>\sqrt{10^{-6}}\). Consequently \(T_i(\Lambda)\le N_i(B)e^{-M\Lambda}+T_i(B)\).

Use \((x_1,y,z)=(1/10,6/25,9/50)\) in (14). The bounds in the last four columns are upper endpoints rounded up in millionths.

| First zero | \(\Lambda\) | \(x\) | \(s_1,m_1\) | \(H\) | \(T\) | \(\max T_i\) | \(\sum S_i^2\) |
|---|---:|---:|---|---:|---:|---:|---:|
| \([.1,.3]\) | 1.58 | single slot | 1.58, 1 | 621886 | 749481 | 30556 | 447647 |
| \([.3,\infty)\) | 1.19 | .70 | .702, 2 | 608455 | 1758547 | 95533 | 654470 |

The slots are Zhao's Lemma 2.4 and Pintz's Theorem F. Since all contributions are nonnegative,
\(\sum(H_i+T_i)^2\le H^2+\max_iT_i(2H+T)\). Already \(H<5/8,\ T<9/5,\ \max T_i<1/10\) imply a bound \(<7/10\). If \(\lambda_1\le1/10\), every other zero has \(\lambda\ge(27/25)\log(1/\lambda_1)\) by Pintz II, Theorems E and G. The triple-log cap in G exceeds the required bound effectively since \(\lambda_1\ge b_0\). At \(a=0,\Lambda=1,(x_1,y,z)=(1/12,1/4,1/6)\) the undamped right hand side of (14) is \(<25,\ k=8/3\). All other zeros contribute at most \(25\lambda_1^2\) since \((M-k)27/25>2\). Convexity and evaluation at 0 and \(1/10\) give \(e^{-Mt}+25t^2\le1-t/2\) on this interval. The sum of squares is bounded by the square of the total. An empty list contributes zero. This proves (13). [Zhao, (1.7), Lemmas 2.4, 3.1, 3.3](https://arxiv.org/pdf/2511.05631v2) · [Pintz II, Theorems E–G](https://arxiv.org/pdf/1804.09084v2)

For comparison, under the stronger quarter-exponent transform and detector hypotheses the **whole-family** sum at \(M=9/2\) is at most \(1-\min(b_0/2,.03)\). Take \((x_1,y,z)=(.09,.215,.157)\) and the same conservative isolated-slot thresholds. In the small-first case the previous small parameters give \(k=7/3\) and coefficient \(<18\). Use \(e^{-Mt}+18t^2\le1-t/2\). For the first row below the repulsion threshold exceeds 1.70 since \((27/25)\log5>1.70\). The remaining slot widths are 1.58, 1.29, .92 and .702 from the unrestricted estimates; improvement of those widths is unnecessary.

| First zero | \(\Lambda\) | \(x\) | \(s_1,m_1\) | \(H\), ppm | \(T\), ppm | total, ppm |
|---|---:|---:|---|---:|---:|---:|
| \([.10,.20]\) | 1.70 | single slot | 1.70, 1 | 637629 | 323888 | 961516 |
| \([.20,.30]\) | 1.58 | single slot | 1.58, 1 | 406570 | 428089 | 834659 |
| \([.30,.40]\) | 1.54 | .90 | 1.29, 1 | 294570 | 463004 | 757573 |
| \([.40,.60]\) | 1.55 | .92 | .92, 2 | 391964 | 441904 | 833867 |
| \([.60,\infty)\) | 1.56 | .96 | .702, 2 | 280521 | 413231 | 693751 |

For these fixed rectangles the underlying analytic constants come from Burgess, effective log-free density and the finite logarithmic-derivative estimates. The quotient-controlled detector uses Pintz II (5.10)–(5.19), and the finite tests use (7.12), (7.18), (8.3). If a boundary ordinate avoiding zeros is required, enlarge fixed height \(T_*\) to \([T_*+1,T_*+2]\). Effective log-free density bounds the number \(N\) of near-one zeros there. One of \(3N+3\) equal cells has midpoint at distance at least half a cell from their absolute ordinates. Separation in physical height gives an effective \(O_{T_*}(1/\log q)\) in the finite transform bounds. The zero lower bound covers the enlarged rectangle. These choices explain why (13) gives a gap independent of the height after increasing \(q\). [Heath-Brown, §§2, 5, 8–13](https://doi.org/10.1112/plms/s3-64.2.265) · [Pintz II, §§5–8](https://arxiv.org/pdf/1804.09084v2)

**Application to the prime-only formula.** Put \(X'=2Y\), choose small \(e'>0\) with \(2/5+e'<4/9\), and use \(P_0=Y^{2/5}\). Pintz selects \(P'\in[P_0 X'^{-e'},P_0]\) in his Theorem 1, with prime weights \(\log p\) on \(X'^{1-\epsilon_0}<p\le X'\). On our block the pole-pole term is \(\mathfrak S(n)n\). The further terms are signed ordered pole/zero pairs with \(u\le H_0/\log X'\), \(|\gamma|\le T_0,\ U\le T_0\), and conductor lcm at most \(P'\). Their factors are the signed completed series times
\[
 \operatorname{Beta}(\rho_i,\rho_j)n^{\rho_i+\rho_j-1}.
\]
The errors are \(O_{e'}(\mathfrak S(n)X'e^{-c_{e'}H_0})+
O(\mathfrak S(n)X'\log(T_0)/\sqrt{T_0})+O_{e'}(X'^{1-\epsilon_0})\). Part I specifies effectivity before (2.9). In units of \(n X'^{-u_i-u_j}\) the magnitude of the beta factor with its powers is at most \(1+O(H_0/\log X')\) by the absolute beta integral.

First fix \(H_0,T_0\) for an error small compared with \(\mathfrak S(n)n\). In the close-zero case (6) excludes every regular candidate once \(h\) is small enough, since \(u\log X'\le H_0,\ \log D\ll L\). Off \(r^*\mid n\) the absolute cost of all retained non-pole terms is at most \((1/3+2\sqrt{3/r}+o(1))\mathfrak S(n)n\) by §3. On \(r^*\mid n,\ \kappa\ge0\), the mixed terms vanish and the retained exceptional square has nonnegative sign. Thus both these classes have constant height even when the formula omits some slots. Constants for the normalized \(O(\Delta^\nu)\) bounds in §5 are independent of \(h\); reduce \(h\) to absorb them as well.

In the no-close case let \(0<\eta\le R\) be fixed. Use a fresh choice of \(H_0,T_0\) below. The candidate-zero list has at most \(K_0(H_0,T_0)\) elements by log-free density. Write \(D_0=\operatorname{lcm}(1,\ldots,\lfloor T_0\rfloor)\). Each retained conductor \(d\mid D_0 n\). For every subset of the candidate list with conductor lcm \(D>X'^\eta\), discard the multiples of \(D/(D,D_0)\). There are at most \(2^{K_0}\) progressions, each with step \(>X'^\eta/D_0\). For each remaining target the retained lcm \(D\le X'^\eta\); take \(q=D\lfloor X'^\eta/D\rfloor\). Then \(X'^\eta/2\le q\le X'^\eta\), and each retained primitive character lifts uniquely. A non-pole pairing with the pole requires \(d^2\le T_0\); at bounded conductor and height every zero is excluded effectively in the shrinking defect range by the region and (5).

In the character group modulo \(q\) take cosets of the subgroup pulled back from modulus \((q,D_0)\). Quotients in each coset have conductor dividing \(D_0\). Since \(U\le T_0\), each retained product character belongs to this subgroup. Thus each contributing pair has its two slots in conjugate cosets. If \(S_i\) is the full damped sum in the coset, the absolute bilinear contribution in normalized units is bounded by \((1+o(1))\sum_i S_iS_{\bar i}\le(1+o(1))\sum_i S_i^2\), using \(|\mathfrak S_{ij}|\le\mathfrak S(n)\) and \(M\log q\le\log X'\). Include all zeros of the padded modulus within a fixed rectangle containing the candidates. In any fixed enlarged rectangle \(\lambda\ge b_0=\min(1/50,h\eta/2)>0\) eventually, by the effective zero-free region and the no-close test up to \(Y^{2/5}\). Apply (13). Its gap depends on \(b_0\) alone, so one can now take \(H_0,T_0\) effectively large for the two formula errors, then take \(Y\) sufficiently large. This proves constant height on the remaining no-close targets. [Pintz I, Theorem 1](https://arxiv.org/pdf/1804.05561) · [Zhao, Theorem 1.2 and the estimates of §3](https://arxiv.org/pdf/2511.05631v2)

On the outer complement of \(\mathfrak M(Y^w)\), Dirichlet approximation gives \(Y^w\ll q\ll Y^{1-w}\) with error at most \(q^{-2}\). Vaughan's estimate and partial summation give \(\sup |S|\ll(Y^{1-w/2}+Y^{4/5})L^4\). The same estimate holds for the differenced prime-only sum by removing proper powers. For \(w\le2/5\), ordinary outer fourth moment is \(O(Y^{3-w}L^{10})\), since \(\|S\|_2^2\le YL^2\). Thus genuine-prime exceptions on any constant-height class just proved cost \(O_\epsilon(Y^{3/5+e'+\epsilon})\). The full prime-only coefficient is exactly zero on them. [Pintz I, Lemma 4.10 and §5](https://arxiv.org/pdf/1804.05561)

## 5. The ordinary close-zero estimate with two independent caps

On \(r^*\mid n\) write \(C\) for the bound on \(\log_Y r\), and \(G\) for an exponent such that \(\Delta^{-1}\ll Y^G L\). Use \(\tau=10^{-6},\ \nu=1+2\tau,\ \mu=\nu/2,\ U_0=1-\tau,\ t_0=.001,\ w=.257\). The regimes are
\[
 (C,G,w_2)=(37/200,37/400,.397)\quad(r\le Y^{37/200}),
 \qquad (4/19,.09,.395)\quad(r\le Y^{4/19},\ \Delta\ge Y^{-.09}).
\tag{16}
\]
In the first regime use (5). Retain \(M^2\) through \(\mathfrak M(Y^{w_2})\). The inner scalar error on \(\mathfrak M(Y^w)\) will be \(O(Y\mathfrak S(n)\Delta^\nu)\). Complete the real model at \(w_2\); (16) gives \(w_2>C+G\).

On an intermediate annulus with levels \(Y^a<Y^b\), one has \(Y^a<q(1+Y|\xi|)\le2Y^b\). Hence \(|M|\ll_\epsilon Y^{1-a+C/2+\epsilon}\). The following rows, with the last endpoint given by (16), have the specified gain \(\ell\).

| \(a\) | \(b\) | \(\ell\) |
|---:|---:|---:|
| .257 | .260 | .49 |
| .260 | .270 | .46 |
| .270 | .290 | .39 |
| .290 | .320 | .32 |
| .320 | .360 | .24 |
| .360 | \(w_2\) | .10 |

We claim \(\sup |V|\ll_\epsilon Y^{1-a/2+\epsilon}\Delta^\ell\) and
\(\int |V|^2\ll_\epsilon Y^{1+\epsilon}\Delta^{2\ell}\) on each row. For the supremum the multiplier is \(\ll_\epsilon Y^\epsilon q^{-1/2}\); combine with (7). The fixed-modulus list has \(qT\ll Y^{b+s}\), hence slopes \(2b,Ab\) through \(1/5,1/2\), and total exponent \(b\) thereafter. For (8) bin \(\log_Y d\in[t,t+\iota]\). Then \(T_d\ll Y^{b-t+s}\); the bases \(Q_d^2T_d\) have exponent at most \(2b+2\iota+s\). The corresponding slopes and total exponent are \(4b,2Ab,2b\), with doubled damping. From §2 the three supremum tests are
\[
       2b+\ell(K(C,b)+6G)<U_0,\quad Ab+5\ell G<U_0,\quad b+\ell G<1/2 .
\tag{17}
\]
Double (17) for the integrated tests. The remainders fit because \((a+b)/2+\ell G<1,\ 3b+2\ell G<2\). Squaring \(2MV+V^2\), integrating and dividing by \((Y\Delta)^2\) gives savings over exponent 1 of at least \(2a-C-(2-2\ell)G\) and \(a-(2-4\ell)G\) up to arbitrarily small losses. Each exceeds \(R\). The ordinary outer saving is \(w_2-2G>R\). All strict margins for both sets of six rows are in the certificate.

For the inner coefficient first split the regular list at \(u=t_0\). The integrated tests at \(w\) are
\[
 4w+\nu(K(C,w)+6G)<2U_0,\quad 2Aw+5\nu G<2U_0,\quad 2w+\nu G<1 .
\tag{18}
\]
For \(u>t_0\) they give squared norm \(O(Y^{1-\zeta}\Delta^\nu)\), \(\zeta>0\); the shallow squared norm is \(O_\epsilon(Y^{1+\epsilon}\Delta^\nu)\). Thus the cross term is power saving. For two shallow slots use (7), (9) after summing the angular coefficient. Their scalar cost is \(O(Y\mathfrak S(n)(\sum_{\rm shallow}Y^{-u})^2)\). By (4) the full-height shallow slope in a conductor bin is at most
\[
 \tfrac34[t(3-4v)/((1-2v)(1-4v))+2(w-t)/(1-4v)]\le w F(v),
 \qquad F(v)=\frac{3(3-4v)}{4(1-2v)(1-4v)} .
\]
The test \(wF(v)+\mu K(C,w)/(1-6v)<U_0\) for \(0\le v\le t_0\) gives \(\sum_{\rm shallow}Y^{-u}\ll\Delta^\mu\). No logarithm from (8) enters this scalar estimate.

For \(MV\) restrict \(|Y\xi|\le Y^s\) by real-model decay and then truncate regular zeros at \(O(Y^s)\). The omitted portion is power saving by the smoothness choice, even after summing all columns at their trivial total bound. Each pair integral is \(O(Y Y^{-u})\) by (7). For a real slot of conductor \(h_1=1,r\), write \(k=(d,h_1),\ d=k b'\). For \(h_1=r\), the matching of §3 forces \(r^*\mid k\mid r\), leaving at most 24 choices. The character on \(r^*\) is fixed and the remaining conductor divides \(24 b'\). For \(h_1=1\) take \(k=1\). On \(b'\asymp Y^t\), in bins of exponent width \(\iota\), there are \(O(b')\) characters per \(b'\), individual conductor \(\ll Y^{C+t+\iota}\), and pairwise quotient conductor \(\ll Y^{2t+2\iota}\). In (6) the geometric price is bounded by \(9C/8+3t/4+O(s+\iota)\), using cancellation of the fixed quadratic character when \(h_1=r\). For \(h_1=1\) use \(\operatorname{cond}(\chi_1\bar\psi)\le rd\).

For shallow linear slots with \(b'\le Y^{.01}\), drop the weight by the constant bound (9). At \(v=t_0\),
\[
 \frac34\left(\frac{C+.01}{1-2v}+\frac{.02}{(1-2v)(1-4v)}\right)
 +\frac{\nu(9C/8+.0075)}{1-6v}<U_0 .
\]
All terms increase with \(v\), so log-free partial summation down to zero gives \(O(\Delta^\nu)\). For \(b'>Y^{.01}\), (9) saves \(Y^{-.01+\epsilon}\); the whole shallow list has size \(O_\epsilon(Y^{4wt_0+\epsilon})\) and (6) costs at most \(Y^{\nu K(C,w)t_0/(1-6t_0)+O(s+\epsilon)}\) on its support. The resulting exponent is negative.

For \(v\ge t_0\), use (9) with weight \(Y^{-t+\epsilon}\). Equation (4) gives a weighted count with exponent divided by \(v\) at most \(3C/(4(1-2v))+t(F(v)-1/v)\), to adjustable loss. Put \(x=G/(9C/8+6G)\), \(z=19/125\), and \(m=1/4\). The following are sufficient tests; they are also used in §7 with its own \(C,G,w,m,\nu,U_0\).
\[
\begin{array}{ll}
[t_0,x]:&3C/(4(1-2v))+9\nu C/(8(1-6v))<U_0,\quad
                      vF(v)+3\nu v/(4(1-6v))<1,\\
[x,z]:&3C/(4(1-2v))+\nu G/v<U_0,\quad vF(v)<1,\\
[z,m]:& Aw/(2-Av)+\nu G/v<U_0,\\
[m,1/2]:& Aw+\nu G/v<U_0 .
\end{array}
\tag{19}
\]
The first two rows make the coefficient of \(t\) nonpositive. For the third, the weighted count exponent \(h'\) is at most \(t\) by the number of characters and the bounded linear height \(O(Y^s)\). Huxley's divisible-conductor count gives \(h'\le A(w+t)v-t\) as \(k b'\le Y^w\). Adding \(1-Av\ge0\) copies of the first bound gives \(h'/v\le Aw/(2-Av)\). For the fourth use fixed-conductor Huxley before summing \(1/b'\), which then costs a logarithm. Above \(1/2\) the weighted total has exponent \(w+O(s+\epsilon)\), and \(w+\nu G<1/2\). Equations (18)–(19) and \(3w/2+\nu G<1\) prove the asserted inner error including the induction error.

For all depth inequalities clear positive denominators. The resulting polynomials have degree at most three and positive Bernstein coefficients on their closed intervals. The tables include the two transition strips for the coefficient of \(t\). In positive-depth rows absorb any additive density, bin, or height loss out of the strict reserve times \(t_0\). In scalar rows reaching zero use (4), (6), and the constant bound in (9). Their small parameter losses multiply \(v\). In (4) binning the conductor adds \(O(\iota+s)\) to its slope, with only a fixed number of bins. These rules allow all losses to be chosen by rational bisection inside the recorded margins. For \(h\) sufficiently small the scalar \(O(\mathfrak S(n)Y\Delta^\nu)\) is smaller than half the real height. Bessel's inequality at that height, applied to the residual on the intermediate and outer arcs, proves the required \(O(Y^{1-R})\) count in (16). The removal of proper powers is quantified below. [Wave 15 arc construction, §§2–6](../wave15_1plus1_effective_sub56/THEOREMS.md)

## 6. The deep-zero branch on the attenuated progression

Assume \(Y^{37/200}<r\le Y^R,\ \Delta<Y^{-.09}\), and write
\[
 c=\log_Y r,\qquad g=\min\{-\log_Y\Delta,c/2\},\qquad .09\le g\le c/2.
\]
Then \(\Delta\le Y^{-g}\) and \(\Delta^{-1}\ll Y^gL\), including the case where (5) has a logarithmic loss. Section 4 covers all targets except \(r^*\mid n,\ \kappa=-1\). On this last class take \(F=F_+\).

**The signed mass.** Apply the smooth explicit formula at frequency zero to \(W^2\) and each of \(\zeta,L(s,\chi_1)\). Take \(s_0=.001,\ v_0=.11\). In both cases \(d\operatorname{cond}(\chi_1\bar\psi)=r\), and at height \(O(Y^{s_0})\) the exponent of \(D\) in (6) is at most \(K_*=9R/8+3s_0/4+o(1)\). The strict inequality \((1+s_0)K_*v_0/(1-6v_0)<.09\) excludes every regular zero with \(u\le v_0\). The individual ordinate count is \(O(Y^{s_0}L)\), so regular contributions are \(O(Y^{1-v_0+s_0}L)=o(Y\Delta)\), since \(v_0-s_0-R/2=71/19000>0\). At large heights increase the smoothness for this fixed cutoff. Omitting the prime divisors of \(r\) costs \(O(L^2)\). For \(I=\int W(y/Y)^2dy\), \(I_\beta=\int W(y/Y)^2 y^{-\delta}dy\), the principal and twisted main terms are respectively \(I\) and \(-I_\beta\). Here \(I\asymp Y,\ I-I_\beta\asymp Y\Delta\). On primes in the support \(\log p=L+O(1)\) and proper powers contribute \(O(\sqrt Y L^3)\) even with a squared logarithm. Parseval therefore gives
\[
                  \|F_+\|_2^2\asymp Y\Delta L,\qquad
                  \|F_-\|_2^2\asymp YL .
\tag{20}
\]
In particular the claimed factor of \(\Delta\) in the second moment of \(F_-\) has the wrong sign.

Take \(w_0=9/25,\ Q_0=Y^{w_0}\). Outer \(|FS|^2\) is bounded by \(\sup|S|^2\|F\|_2^2\), which after division by \((Y\Delta)^2\) costs \(O_\epsilon(Y^{1-w_0+g+\epsilon})\), with \(w_0>3R/2\). On \(\mathfrak M(Q_0)\) first split \(FS=FV+FM_p+FM_e\).

For \(FV\), set \(a_i=9/40\). On \(\mathfrak M(Y^{a_i})\), (8) gives \(\int |V|^2\ll Y^{1-\zeta}\Delta\) for some effective \(\zeta>0\). Indeed (18) with charge 1, \(C=R,\ G=R/2,\ U_0=1\) is strict there, and (6) with \(\Delta<Y^{-.09}\) puts the entire list at depth bounded away from zero. The squared remainder also fits by \(3a_i+R/2<2\). Cauchy and (20) now give \(o(Y\Delta)\) for each Fourier coefficient of this inner product. For the rest split at \(.225,.25,.28,.32,.36\). On a row \([a,b]\), (6) puts the list at \(u\ge v_b-o_\epsilon(1)\), \(v_b=.09/(K(R,b)+6\cdot .09)\), where losses tend to zero with the chosen density and height parameters. The fixed-modulus slopes used in (17) give
\[
 \sup |V|\ll_\epsilon Y^{1-A_b+\epsilon},\quad
 A_b=a/2+\min\{(1-2b)v_b,\ (1-Ab)/5,\ 1/2-b\}.
\tag{21}
\]
Here the three terms come from \(u\le1/5,\ 1/5<u\le1/2,\ u>1/2\) respectively; the physical angular factor saves \(a/2\) by (7). The \(O(\sqrt q L^{O(1)})\) remainder is smaller. Each of the three savings on every row is strictly greater than \(3R/4\) after adding \(a/2\). Equation (20) thus makes the count from \(FV\) on these annuli \(O(Y^{1-R-\zeta'})\) for some \(\zeta'>0\).

Truncate the two real slots of \(S\) separately. For the pole take \(a_p=(R+g)/2+1/2000\); for the exceptional slot take \(a_e=.27\). Write \(P_h=Y^{a_h}\), with \(h=1,r\) respectively. On \(\mathfrak M(Q_0)\setminus\mathfrak M(P_h)\), \(|M_h|\ll_\epsilon Y^{1-a_h+c_h/2+\epsilon}\), \(c_1=0,\ c_r=c\), by rapid frequency decay. With (20) the savings \(2a_h-c_h-g\) both exceed \(R\). On the retained arcs the coefficient of \(M_F M_h\) completes by (12) with \(a_e>R,\ a_p>0\). Its sum over the two slots has the height in (10). It remains to estimate \(M_h(F-M_F)\) on these retained arcs. A global supremum bound for this term would lose the required saving.

**Linear coefficient on the progression.** For each angular character \(\chi\) in \(F\), let \(d\) denote its primitive angular conductor. The underlying regular zero character \(\psi\) is induced by either \(\chi\) or \(\chi\chi_1\). The first term of \(F\) uses the principal modulo \(r\), which changes only the induction error. Nonstationary decay of the real slot restricts \(|Y\xi|\le Y^s\), with error \(O(Y^{-5})\) by the same argument as in §5. Truncate the regular list there at \(O(Y^s)\); the looser \(Y^{2s}\) may be used throughout. Real-model times induction errors cost \(O_\epsilon(P_h^{3/2}Y^\epsilon)=o(Y\Delta)\) per coefficient. For example, the squared norm of a real angular slot on its arcs is \(O_\epsilon(Y^{1+\epsilon})\) by diagonalization and (7), and the induction error has the norm in §2.

At a common nonzero inducing modulus \(q\), the Gauss rule gives \(q=[h,d]m,\ (m,[h,d])=1,\ m\) squarefree. Write \(d=kb,\ k=(r,d)\). If \(h=1\), \(q\) is squarefree. At \(p\mid r^*\) a nontrivial angular character would vanish after summing against the constant additive phase. Thus \(k\mid6\), with a bounded number of choices for its character. If \(h=r\), every \(p\mid r^*\) must match \(\chi_{1,p}\) and its angular exponent is one. Then \(r^*\mid k\mid r\) and the remaining ramified character choices at 2 and 3 are bounded. In either case \((b,r)=1\), \(b\) is squarefree and the angular factor on \(b\) is a primitive \(\chi_b\). Moreover
\[
       b\le P_p\ (h=1),\qquad b\le P_e/r\ (h=r),\qquad
       d_\psi\operatorname{cond}(\chi_1\bar\psi)\ll r b^2 .
\tag{22}
\]
For the last inequality one of the two characters equals, away from 2 and 3, the fixed ramified quadratic character times the character on \(b\), the other just a character on \(b\). Quadratic twisting interchanges the two conductor bounds. Notice \(a_e-37/200<a_p\), and \(R+\max a_p<2/5\) for all actual \(g\). Thus the exceptional-zero test covers each individual character in (22).

Fix one of the at most 24 residue classes of \(n\bmod r\) with \(r^*\mid n\). Formula (3) and the Chinese remainder theorem give the following dependence on \(n\), before taking absolute values. At \(p\mid b\) the other slot is principal, so the local term is a constant of magnitude \(p/(p-1)^2\) times the primitive character of \(n\) or its conjugate, including zero on \(p\mid n\). At \(p\mid [h,k]\) it is constant on the chosen residue class. Its product there is \(O_\epsilon(Y^\epsilon)\): at \(p^e\Vert[h,k]\) the two Gauss magnitudes are at most \(p^{e/2}\) and the last sum at most \(\varphi(p^e)\), giving at most \(p^e/\varphi(p^e)\). At \(m\) both characters are principal and the factor is \(c_m(n)/\varphi(m)^2\). To see the character dependence explicitly, split all three sums at relatively prime factors of \(q\); in the last (twisted) Gauss sum at a prime in \(b\), the substitution \(a\mapsto(-n)a\bmod p\) supplies the only dependence on the unit \(n\bmod p\). The unit scalings from the other CRT factors can contribute phases depending on \(q,\chi\) alone. This proves the representation, with a coefficient of magnitude \(O_\epsilon(Y^\epsilon/b)\) after extracting the character and the \(m\)-factor. The conditions on angular width and the cutoff on \(q\) are independent of \(n\).

There is a uniform repelled depth for these linear slots. Set
\[
 v=g+(R-c)/2+1/100000,\qquad
 P(c,g)=g(1-6v)-(9c/8+3a_p/4)v .
\tag{23}
\]
On \(37/200\le c\le R,\ .09\le g\le c/2\), \(v\le R/2+1/100000<1/7\) and \(P(c,g)>0\). For fixed \(c\), the \(g^2\) coefficient is \(-51/8\). Thus it suffices to test \(g=.09,c/2\). On the full \(c\)-interval the four cubic Bernstein coefficients of *each* boundary polynomial are positive. The two-dimensional reserve is uniform by compactness. For (22) at this height, \(\log D/L\le9c/8+3a_p/4+O(s)+o(1)\). If a regular zero had \(u\le v\), (6) would contradict \(\Delta\le Y^{-g}\), by (23) and a sufficiently small choice of \(s,\epsilon\). Each individual regular list thus has total contribution \(O_\epsilon(Y^{1-v+O(s)+\epsilon})\) in absolute value by (7) and the individual ordinate count.

At a fixed \(\xi,m,h\), ramified part, twist and residue class, pull out \(e(-n\xi)\), the real transform and \(c_m(n)/\varphi(m)^2\). What remains is a sum over primitive \(\chi_b\) for \(b\le B=Y^{a_p}\) with coefficients independent of \(n\) and of magnitude
\[
                 O_\epsilon(Y^{1-v+O(s)+\epsilon}/b).
\tag{24}
\]
Zero coefficients impose all the cutoff masks. Over all such \(\chi_b,b\), the sum of squared coefficients is \(O_\epsilon(Y^{2-2v+O(s)+\epsilon})\), since \(\sum_{b\le B}\varphi(b)/b^2\ll\log(2B)\).

For precision, the required dual character sieve with interval length \(N\) has constant \(O(N+B^2\log(2B))\). To prove it, express each primitive character at \(j\) by its Gauss expansion in \(e(aj/b)\), with denominator of magnitude \(\sqrt b\). At fixed \(b\) orthogonality gives additive coefficient square sum \(\varphi(b)/b\) times the multiplicative coefficient square sum. The fractions are reduced and mutually spaced by \(B^{-2}\) on the circle. The Gram matrix over an interval of \(N\) consecutive integers has diagonal \(N\), and off-diagonal absolute entries \(\ll1/\|a/b-a'/b'\|\) by summing a geometric progression. A row has absolute sum \(O(N+B^2\log(2B))\) by spacing in either direction. Symmetry and \(2|xy|\le|x|^2+|y|^2\) give the asserted inequality. This proof includes \(b=1\). The finite expansion of the complex squared norm and its bound from the individual Gram entries and the coefficient square sum are also proved in Lean. [Finite progression sieve](../../lean/SubFourFifthsEffective1Plus1/SubFourFifthsEffective1Plus1/Gram.lean)

Write \(n=r^* j\). Coprimality in (22) makes the factor \(\chi_b(r^*)\) constant. After fixing the ramified residue class, extend the squared norm in \(j\) to all integers in its interval, of length \(O(Y/r+1)\), since \(r/r^*\le24\). The sieve cost is \(O(Y/r)\), as \(2\max a_p<1-R\). Multiplication by the extracted \(m\)-factor costs at most \(1/\varphi(m)\) in norm, and multiplication by \(e(-n\xi)\) has norm 1. Apply the triangle inequality for the Euclidean norm first in \(\xi\), then over \(m\) and the bounded ramified choices. The real transform has \(\int |B_1|\,d\xi+\int|B_{1-\delta}|\,d\xi\ll1\), and \(\sum_{m\le Y}1/\varphi(m)\ll L\). Summing squared norms over the at most 24 classes gives
\[
  \sum_{\substack{Y/2<n\le Y\\r^*\mid n}}
  |\text{retained regular linear coefficient}(n)|^2
                \ll_\epsilon (Y/r) Y^{2-2v+\epsilon}.
\tag{25}
\]
Here the induction and rapid-decay errors were already bounded pointwise, and \(s\) can be made small in terms of \(\epsilon\). Dividing (25) by \((Y\Delta)^2\) gives count exponent
\[
                   1-c+2g-2v+\epsilon=1-R-2/100000+\epsilon .
\tag{26}
\]
The fixed reserve permits absorption of every logarithm. Combine (12), (20)–(26) by Cauchy or the union bound over the fixed number of residuals. Only the regular linear coefficient uses the progression-restricted sieve; the global Fourier residuals use ordinary Bessel. This proves the deep-zero estimate on the remaining \(\kappa=-1\) targets.

## 7. Global and short-interval counting

If \(n\) has no two-prime representation, any nonzero summand of the full convolution \(S^2\) or \(F_+S\) has a proper prime power on at least one side. There are \(O(\sqrt Y L)\) such powers up to \(Y\), since \(k\le\log_2Y\) and \(p\le\sqrt Y\) for \(p^k,\ k\ge2\). Each fixes the other summand and both weights have size at most \(L\). The full convolution is \(O(\sqrt Y L^3)=o(Y\Delta)\) by (5) in each retained range. The projection vanishes identically on nonunits of \(r\). This converts the main-coefficient lower bounds into lower bounds for the absolute residual Fourier coefficients at every retained exception. Everywhere that a squared norm was used, the inequality applied to each exception is \(H^2\le|\widehat{\mathrm{error}}(n)|^2\) up to an absolute constant, with that class's own height \(H\).

In the no-close case take \(\eta=R\) in §4; \((19/4)R=1\) exactly. Each discarded progression costs \(O(Y^{1-R}+1)\), with an effective constant independent of \(Y\). In the close case §4 covers the constant-height targets. When \(r>Y^R\), the remaining progression costs at most \(24Y^{1-R}+1\). When \(r\le Y^R\), (16) and §6 exhaust the conductor and gap cases, including the boundary values. All Fourier counts have a strict exponent reserve. The spacing estimate at equality has no logarithm. Summing the block estimates on dyadic blocks gives (1); the effective starting segment is bounded by its length.

For the window in (2), first assume \(d<4/165\) and choose a rational \(c_0\) with
\[
                   d<c_0<4/165,\qquad 3/5+c_0<\theta-d.
\]
Such a choice exists since \(2d<\theta-3/5\). Set \(Y=X+H\le2X\); the window belongs to \([Y/2,Y]\). Use \(\eta=c_0\) in the no-close argument. Its progressions cost \(O(HY^{-c_0}+1)\) each. On the close branch with \(r>Y^{c_0}\), the same bound, with factor 24, covers multiples of \(r^*\).

For \(r\le Y^{c_0}\) use one core with \(w=2/5,\ C=c_0,\ G=c_0/2\) and set
\(\tau=(4/165-c_0)/100,\ \nu=1+2\tau,\ U_0=1-\tau\). The first condition of (18) is strict for this choice: at the endpoint \(c_*=4/165\) one has \(4w+K(c_*,w)+3c_*=2\), and the reduction in \(K+3C\) per unit \(c_*-c_0\) is \(33/8\). The cost of the varying \(\tau\) is at most \(2(1+K(c_*,w)+3c_*)/100<33/8\). The other two conditions of (18), the bulk linear test \(w+\nu c_0/2<1/2\), real completion and induction all hold even at \(C=c_*,\tau=1/4000\). For (19) use \(m=1/3\). The crossover \(x=4/33\) is constant when \(G=C/2\); all tests are monotone in \(C,\tau\) on the given intervals. The certificate verifies the endpoint majorants.

For \(u\le t_0\) separate conductors at \(Y^{a}\), \(a=1/8\). For smaller conductors the full-height bound used after (18) has slope at most
\[
 D_0'=\tfrac34[3a/((1-2t_0)(1-4t_0))+2(w-a)/(1-4t_0)] .
\]
This follows by increasing the upper conductor-bin endpoint to \(a\) in the increasing affine expression of §5, before rounding its numerator. At the shortened linear height the bound is \(D_1'=9a/[4(1-2t_0)(1-4t_0)]\). The inequalities \(D_0'+\mu K(C,w)/(1-6t_0)<U_0\) and \(D_1'+\nu K(C,w)/(1-6t_0)<U_0\) give low-conductor sums \(O(\Delta^\mu), O(\Delta^\nu)\) respectively, by log-free partial summation and (9).

For every shallow conductor \(d'>Y^{1/8}\), mark multiples of every divisor \(j\mid d'\) with \(j>Y^{1/16}\). Since \(4wt_0<1/500\), Jutila and the divisor estimate give \(O(Y^{1/500})\) marked progressions, including bin and height losses. At an unmarked target \((d',n)\le Y^{1/16}\), so (9) saves \(Y^{-1/32+\epsilon}\) in any such pair, including a linear pair. Counting the shallow list twice gives total normalized cost \(O_\epsilon(Y^{2/500-1/32+\epsilon})=o(\Delta^\nu)\). On the window the marking costs
\[
             O\big(Y^{1/500}(HY^{-1/16}+1)\big)=O(X^{\theta-d}).
\]
Here \(1/16-1/500>4/165\), and \(1/500<3/5-4/165\). The exact count of multiples of \(j\) is \(\lfloor(X+H)/j\rfloor-\lfloor X/j\rfloor\le H/j+1\). The remaining ordinary outer residual has count \(O_\epsilon(Y^{3/5+c_0+\epsilon})\); this fits by choice of \(c_0\), as do the constant-height costs after choosing \(e',\epsilon\) sufficiently small. Adjusting a real window endpoint to an adjacent integer costs at most two targets. The finite prefix is effective. This proves the fixed-width range with cap \(4/165\), improving the predecessor's \(1/100\). [Wave 15, Theorem 2 and §5](../wave15_1plus1_effective_sub56/THEOREMS.md)

**Varying the core with the conductor.** For \(d\ge4/165\) under (2), choose rational \(d<C<3/20\) with \(11/19+71C/38<\theta-d\). This is possible since (2) gives the strict inequality at \(C=d\), and \((38\theta-22)/109\le16/109<3/20\). Use the preceding discard at cap \(C\). For smaller conductors take \(G=C/2\) and core width \(w=\bar w-\eta'\), where \(\bar w=8/19-33C/38\le2/5\) and \(\eta'>0\) is as small as needed. Then \(1-w+C<\theta-d\). In the shallow quadratic term take the low-conductor cutoff exponent \(a=2C+.015\) and mark divisors of high conductors above \(Y^j,\ j=C+.003\). If \(a\ge w\) the high list is empty. At unmarked targets the pair gain from (9) is \(Y^{-(a-j)/2+\epsilon}\), sufficient since \((a-j)/2>2/500+\nu C/2\). Marking fits the window since \(j>C+1/500\). For the low pair use the same bound \(D_0'\) with this \(a,w\). Even when \(a>w\), substitution of \(a\) still majorizes the affine slope at \(t_0\), which is increasing in the conductor exponent. For the low-height *linear* terms use the matched-character split at \(b'=Y^{.01}\) from §5; it bounds the entire shallow linear list.

With \(w=\bar w\) the first Gram condition (18) meets equality at \(\nu=U_0=1\) throughout the interval. Decreasing \(w\) by \(\eta'\) gives a reserve \(19\eta'/4\); take \(0<\tau\le\min(10^{-6},\eta'/100)\) for this test. For the other tests first take \(w=\bar w,\ \tau=10^{-6}\). Each remaining scalar inequality above, the other two Gram tests, the induction and completion tests, and the two shallow-linear tests in §5 have affine margins in \(C\). In (19) \(x=4/33,\ m=1/3\) for all \(C\), so each cleared polynomial at fixed \(v\) is affine in \(C\) as well. At \(C=4/165,3/20\) all the scalar margins and all strip Bernstein coefficients are strictly positive. Interpolation proves the assertions throughout the interval, with a uniform reserve for sufficiently small \(\eta'\). Smaller \(\tau\) improves these bounds. This proves (2), including \(d=4/165\) whenever allowed by its strict inequalities.

**Two-tier window bound.** For \(0<d<37/200\) a second sufficient condition is
\[
 \begin{split}
 d&<(\theta-.603)/2,\\
 d&<(\theta-1+a)/(2-2\ell),\qquad
 d<(\theta-1+2a)/(3-\ell)\quad\text{for every row }(a,b,\ell)\text{ of §5}.
 \end{split}
\tag{27}
\]
Indeed choose \(d<c\le37/200\) so close to \(d\) that \(.603+c\), \(1-a+(1-2\ell)c\), and \(1-2a+(2-\ell)c\) are all \(<\theta-d\). Use the window discard at \(c\). For \(r\le Y^c\) apply the small-conductor schedule of (16). Its scalar and density constants already cover this smaller range. In its final squared estimates use the actual geometric cap \(c\) for \(M\) and the actual gap cost \(c/2\) for the remaining negative powers of \(\Delta\). This gives exactly the three count exponents just displayed, including the outer level .397. Bessel on a window only reduces a sum of nonnegative squares. At \(\theta=9/10,\ d=11/80\) one may take \(c=.139\); the certificate gives a positive margin for each cost. The range afforded by these arguments is the union of (2) and (27), with the independent global bound (1) also available. None of the schedules uses an outer exponent beyond the Vaughan range.

## 8. Exact verification and formal scope

The certificate uses rational arithmetic. To enclose \(e^{-v}\), bracket it at \(v/16\in[0,1]\) by alternating Taylor sums of degrees 13 and 14, then take four successive squares. The moment of degree \(j\) of the nonnegative kernel in §4 equals \(2^{j+6}/((j+1)(j+3)(j+4)(j+6))\) by integration of its four monomials. For \(G(z), |z|\le2\), integrate its degree 24 exponential approximation with remainder bounded by \((8/9)81(2|z|)^{25}/25!\), since \(e^4<81\). Products use all signed endpoints, inversions require a positive lower endpoint and square-root ceilings use integer arithmetic. The script rounds intervals outwards. The Lean calculations can use coarser certified output majorants.

A polynomial of degree at most three on \([l,h]\) is determined by samples \(s_i\) at \(l+i(h-l)/3\), \(0\le i\le3\). With \(m=27s_1-8s_0-s_3,\ n=27s_2-s_0-8s_3\), its Bernstein coefficients are \(s_0,(2m-n)/18,(2n-m)/18,s_3\). Positive coefficients give strict positivity throughout the interval by the nonnegative basis, whose sum is one. For (23) this univariate argument is followed by concavity in \(g\), including the endpoints. Finite residue checks enumerate 651 even targets for local quadratic factors, with both primitive characters at 8, and the complex inverse-pair witness at 27. A separate test recomputes the numerator of (3) directly as \(\sum_{x,y\in U_q}\bar h(x)\bar\chi(y)c_q(x+y-n)\) using Gaussian integers. At \(q=15,105,420\) it checks the predicted cofactor and primitive-character dependence in (24) on all 90 progression targets of the three periods. These finite checks supplement the general CRT argument. [Certificate generator](effective_sub45_lab.py) · [All exact margins](results.json)

The dependency-free Lean package pins version 4.36.0. It defines primality by divisibility, proves the executable exception test equivalent to \(4\le n\le Z,\ \mathrm{Even}(n),\ \neg\exists p,q,\mathrm{Nat.Prime}(p)\land\mathrm{Nat.Prime}(q)\land p+q=n\), and proves the convolution identity on that set for two independently chosen prime/prime-power weights. Its kernel proofs cover the interval arithmetic and rectangle margins, bounded-quotient group inequality, local algebra, all depth strips, both ordinary annulus schedules, the deep progression depth polynomial, finite Fourier projection with remainder, asymmetric integrated product estimate, Gram inequality, counting on progressions and dyadic summation. For the global result the integer power form is \(E(Z)^{19}\le C^{19}Z^{15}\). [Prime predicate and exact target](../../lean/SubFourFifthsEffective1Plus1/SubFourFifthsEffective1Plus1/PrimePairs.lean) · [Finite certificates](../../lean/SubFourFifthsEffective1Plus1/SubFourFifthsEffective1Plus1/Schedule.lean) · [Grouped rectangle](../../lean/SubFourFifthsEffective1Plus1/SubFourFifthsEffective1Plus1/Clusters.lean)

The exported global and local counting theorems require analytic evidence. In particular the torus estimates, smooth explicit formula for Dirichlet \(L\)-functions, density and repulsion theorems, and the instantiation of the character large sieve in (25) are supplied in the mathematical argument above. The package contains no unconditional Lean construction of those objects or estimates. The axiom audit scans every declaration introduced by all library modules, including declarations outside the package namespace, and accepts only the three standard logical axioms. [Global transfer](../../lean/SubFourFifthsEffective1Plus1/SubFourFifthsEffective1Plus1/Transfer.lean) · [Window transfer](../../lean/SubFourFifthsEffective1Plus1/SubFourFifthsEffective1Plus1/Localization.lean) · [Axiom audit](../../lean/SubFourFifthsEffective1Plus1/VerifyAxioms.lean)

From the Lean package directory the following commands reproduce the four checks.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 ../../tracks/wave16_1plus1_effective_sub45/effective_sub45_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubFourFifthsEffective1Plus1
~~~
