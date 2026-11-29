# Two-prime Goldbach, coherent zero correlations and the exceptional set

Write \(E_{\mathbb P}(Y)=\#\{4\le n\le Y:2\mid n,\ n\ne p+p'\text{ for all primes }p,p'\}\). Pairs can have equal addends. Our Bessel estimate uses \(\Lambda\) internally and charges every representation containing a proper prime power before drawing a conclusion about \(E_{\mathbb P}\).

| Assumption | Dyadic conclusion on \((X,2X]\) |
|---|---|
| Dirichlet GRH and the finite base in Track K | The published-in-project all-cutoff bound is \(4.859\sqrt Y(\log Y)^3\) at cutoff \(Y\). Its local proof uses a different window. |
| Languasco–Perelli \(\mathrm{GMC}(\theta)\), including GRH | \(O_\varepsilon(X^{1-2\theta+\varepsilon})\), hence \(O_\varepsilon(X^\varepsilon)\) at \(\theta=1/2\). |
| GRH and the **calibrated logarithmic coherent variance** (3) on the whole Farey dissection, \(C=1\) | At most \(\frac{7143424}{9}(\log X)^9\) exceptions. The cumulative bound at every real \(Y\ge4\) is \(\frac{14286848}{9}(\log Y)^{10}\). Both statements use the published finite base. |
| The one-sided signed spectral inequality (18) at every even target and verification below its threshold | \(E_{\mathbb P}(Y)=0\) for all \(Y\). The pointwise inequality is open. |

The two numerical constants in the third row belong to the explicit hypothesis (3). The unspecified constants in the published correlation hypothesis cannot be assigned those values. [Track K](../../lean/ExceptionalSetGRH/SHARPENED_H1.md) · [Languasco–Perelli (1996), pp. 349–352](https://www.research.unipd.it/retrieve/e14fb267-6015-3de1-e053-1705fe0ac030/%5B3%5D.pdf)

## 1. What the 1996 theorem assumes

Put \(e(t)=\exp(2\pi it)\), \(\tau(\chi)=\sum_{r\bmod q}\chi(r)e(r/q)\), \(b_\chi(a)=\chi(a)\tau(\bar\chi)\). In a conjugation-safe form the paper's \(F\) is the nonnegative integral
\[
 F(X,T;q,a)=\int_{\mathbb R}e^{-2|v|}
 \left|\sum_{\chi\bmod q} b_\chi(a)
 \sum_{|\gamma_\chi|\le T}(Xe^v)^{i\gamma_\chi}\right|^2\,dv .       \tag{1}
\]
The ordinates belong to the inducing primitive \(L\)-function, with multiplicity and both signs. Expanding the square gives \(4/(4+(\gamma-\gamma')^2)\), a conjugate on the second character coefficient, and terms with \(\chi\ne\chi'\). Theorem 1 has main term \(\varphi(q)^2 T\log X/\pi\) for \(X\log X\le T\le X^A,\ q\le X/\log^4 X\), with \(A>1\) fixed. In these unnormalized Gauss coordinates the elementary bound on p. 349 has the additional factor \(q\). Under GRH, \(\mathrm{GMC}(\theta)\) assumes \(F\ll_\varepsilon q^2TX^\varepsilon\) for all reduced \(a\), \(q\le X^\theta\), \(X^{1-\theta}/q\le T\le X\), with fixed \(0<\theta\le1/2\). These powers depend on the normalization of the Gauss sums.

With Farey order \(Q_{\rm LP}=X^\theta/2\), Theorem 3 bounds the integral of the squared **linear** exponential-sum error on \(|\beta|\le1/(qQ_{\rm LP})\) by \(O_\varepsilon(X^{1+\varepsilon}/(qQ_{\rm LP}))\). Theorem 2 converts this estimate into \(O_\varepsilon(X^\varepsilon)\) exceptions in an interval of length \(4Q_{\rm LP}^2\). Corollary 1 gives both exponents in the table. The authors' log-power variant on p. 352 assumes a log power in place of \(X^\varepsilon\) in the corresponding hypotheses. They specify neither its resulting exponent nor an explicit constant. A bound for every fixed \(\varepsilon>0\) allows, for example, \(\exp(\sqrt{\log X})\), which exceeds every fixed log power. Their Farey dissection has maximum denominator \(Q_{\rm LP}\), including on the minor arcs. [Original paper, Theorems 1–4, Corollaries 1–2 and equation (11)](https://www.research.unipd.it/retrieve/e14fb267-6015-3de1-e053-1705fe0ac030/%5B3%5D.pdf)

**Which second moment?** Let \(\phi=\varphi(q)\) and \(g_a(\chi)=b_\chi(a)/\phi\). Unit-group Fourier inversion gives \(\sum_\chi|g_a(\chi)|^2=1\). For a vector of zero sums \(z_\chi\), the diagonal statistic \(\sum_\chi|z_\chi|^2\) contains no relative character phases. In fact \(z_\chi=\sqrt\phi\,\overline{g_a(\chi)}\) has trace \(\phi\) and \(|\sum_\chi g_a(\chi)z_\chi|^2=\phi\). In coordinates \(\sqrt\phi\,g_a(\chi)\) that last square equals \(\phi^2\). This example also works for a rank-one covariance matrix integrated over any interval. A trace bound of scale \(\phi\) cannot supply the desired scale \(\phi\) for the **coherent** square in those coordinates. Orthogonality after summing over numerators can give an averaged second moment, while the fourth power can concentrate on a single numerator.

Track K bounds the absolute contribution of each character and also handles oscillation in \(\beta\). Its \(qB\ll\sqrt Y\) and Mellin estimate give an amplitude \(Y^{3/4}\log Y\). Squaring that amplitude and multiplying by the linear energy \(O(Y\log Y)\) leaves \(\sqrt Y\log^3Y\) after division by \(Y^2\). A change to the character trace alone does not remove the dependence on the width of each arc. [Track K, §§2–6](../../lean/ExceptionalSetGRH/SHARPENED_H1.md)

## 2. A calibrated hypothesis at the necessary scales

For the explicit constants take \(X\ge2^{60}\), \(L=\log X\), Farey order \(F=\lfloor\sqrt X\rfloor\), major denominator cutoff \(P=\lfloor\sqrt X/L\rfloor\). Use the circle \(\mathbb R/\mathbb Z\). The mediants between successive order-\(F\) fractions partition it into cells. The cell at \(a/q\) lies in \(|\beta|\le h_q=1/(qF)\) and contains \(|\beta|\le h_q/2\). Indeed the distance to a mediant boundary is \(1/[q(q+s)]\) for an adjacent denominator \(s\le F<q+s\). Our major set consists of these symmetric inner intervals for \(q\le P\). The complement includes their collars and the other cells.

Let \(s(t)=10t^3-15t^4+6t^5\). The real weight \(w\) rises as \(s(8x-1)\) on \([1/8,1/4]\), is one on \([1/4,3/2]\), falls as \(s(4-2x)\) on \([3/2,2]\), and is zero elsewhere. This \(C^2\) weight is monotone on each ramp, has variation 2, and takes values in \([0,1]\). Use \(w_0=w\), \(w_1(x)=xw(x)/2\). Set
\[
 \begin{split}
 S_j(\alpha)&=\sum_n\Lambda(n)w_j(n/X)e(n\alpha),\\
 V_j(s,\beta)&=\int_0^\infty w_j(x/X)e(\beta x)x^{s-1}dx,\quad
 M_j(\beta;q)=\mu(q)V_j(1,\beta)/\phi,\\
 R_j(\beta)&=S_j(a/q+\beta)-M_j(\beta;q),\qquad
 z_{j,\chi}(\beta)=\sum_{\rho_{\chi^*}}V_j(\rho_{\chi^*},\beta).
 \end{split}                                                       \tag{2}
\]
In particular \(R_0'=4\pi iX R_1\). The second weight supplies derivative control for the fourth moment. For a general error on a unit interval, a spike of height \(\eta^{-1/2}\) on a set of measure \(\eta\) has squared integral 1 and fourth integral \(1/\eta\). An integrated second moment at a single resolution permits such concentration.

**Hypothesis \(\mathrm{DPC}_4(C)\).** Assume Dirichlet GRH. Fix \(C\ge0\). For each indicated modulus, every reduced numerator, both \(j=0,1\), and every \(1/X\le t\le \max(1/X,h_q)\), assume
\[
 \frac1{2t}\int_{-t}^{t}
 \left|\sum_{\chi\bmod q}\sqrt\phi\,g_a(\chi)\,z_{j,\chi}(\beta)\right|^2d\beta
 \ \le\ C\,\phi X L^4 .                                            \tag{3}
\]
All \(X\ge2^{60}\) are quantified. This is a uniform, smoothed, cross-character upper bound on the zero spectrum, with an absolute calibration. An expansion of (3) contains the covariance of each pair of characters. It is formulated directly for the Mellin kernels in (2). Neither an unfolded GUE spacing limit nor the published \(X^\varepsilon\) bound proves (3).

Here is the correction needed to apply (3) to \(\Lambda\). The primitive explicit formula gives \(R_j=-\sum_\chi g_a(\chi)z_{j,\chi}+H_j\). For the trivial zeros, the sum of the absolute contributions per primitive character is at most
\(\int_{X/8}^{2X}dx/(x-1)\le2\log16<6\), by summing a majorant over the real points \(s=0,-1,-2,\dots\). A conductor-one pole at 1 contributes the main term. Removing imprimitive Euler factors costs at most \(\omega(q)\log(2X)\) per character. Adding back the terms with \(p\mid q\) costs at most the same amount once. Each \(p\mid q\) contributes at most \(\log(2X)\) from its powers. Since \(\sum|g_a|\le\sqrt\phi\), these give
\[
 |H_j|\le6\sqrt\phi+(1+\sqrt\phi)\omega(q)\log(2X)
       \le8\sqrt q\,L^2\le\sqrt X\,L^2\quad(q\le X/64).
\]
This modulus range includes \(F\). The explicit formula here can be obtained by smoothing \(w_j\) in a fixed compact subinterval of \((1/X,\infty)\), and then passing to the limit. For fixed \(X,\beta\), two integrations by parts in log coordinates give summable \(O_{X,\beta}((1+|\gamma|)^{-2})\) against the unit-height zero count. The constants are uniform on each bounded \(\beta\)-interval. The trivial-zero series is geometric on the support. These observations justify (2) and the spectral products below. [Explicit formula and prime-power corrections in Track D, §3](../zero_explicit_bridge/THEOREMS.md) · [Track K, §2](../../lean/ExceptionalSetGRH/SHARPENED_H1.md)

Consequently with \(D_0=2(C+1)\) and \(W=D_0XL^4\),
\[
 A_j(t):=\int_{-t}^t|R_j|^2d\beta\le2tW.                         \tag{4}
\]
Indeed divide (3) by \(\phi\) and use \(|u+v|^2\le2|u|^2+2|v|^2\). This division is the cancellation visible in the Lean statement. A right side proportional to \(\phi^2\) would leave \(\phi\) in the normalized variance.

## 3. Integrating the squared quadratic error

Write \(M=M_0,\ R=R_0,\ S=S_0\). For \(1/X\le t\le h_q\), comparison to a point of at most average square, followed by integration of \((|R|^2)'\), gives
\[
 \sup_{[-t,t]} |R|^2\le W+2\|R\|_2\|R'\|_2
 \le (1+16\pi Xt)W\le53XtW .
\]
The same formula holds at \(t=1/X\) if this is the only scale tested. At \(h=h_q\ge1/X\) the resulting local estimates are
\[
 \int_{-h}^h |R|^4\le106Xh^2W^2,\qquad
 \int_{-h}^h |M R|^2\le16XW\,\frac{\mu^2(q)}{\phi^2}.            \tag{5}
\]
For the second inequality, \(|V_0(1,\beta)|\le2\min(X,|\beta|^{-1})\) by total variation and support. Integration of \(\min(X^2,|\beta|^{-2})\) against \(dA_0\) gives
\(h^{-2}A_0(h)+\int_{1/X}^h2t^{-3}A_0(t)dt\le4WX\).
Testing all the radii down to \(1/X\) matters for this term.

There are \(\phi\) numerators. The elementary bounds used in the sum are
\[
 X/F^2\le4,\qquad
 \sum_{q\le F}\phi/q^2\le 2L,\qquad
 \sum_{q\le F}\mu^2(q)/\phi\le4L^2 .
\]
Indeed \(q/\phi\le\omega(q)+1\le1+\log_2 q\le2L\): the \(i\)-th distinct prime is at least \(i+1\) and the product of \((i+1)/i\) telescopes. Also \(\sum_{q\le F}1/q\le1+\log F\le2L\). The sums of (5), divided by \(X^2\), are bounded respectively by \(848D_0^2 L^9\) and \(64D_0 L^6\). These estimates hold on any subset of the cells for which (3) is supplied.

On the major arcs, \(|S^2-M^2|^2\le8|MR|^2+2|R|^4\). At \(C=1\) we obtain
\[
 \boxed{\int_{\mathfrak M}|S^2-M^2|^2
    \le X^2(2048L^6+27136L^9)\le 29184X^2L^9 .}                 \tag{6}
\]
For (6), (3) is needed only for \(q\le P\). The same upper bound holds if \(P\) is any cutoff at most \(F\). In particular it applies to \(\lfloor\sqrt X/L^B\rfloor\) for every fixed \(B\ge0\). There is no residual power of \(X\) after normalizing by the squared main-term scale.

**Complement.** If (3) holds on all denominators \(q\le F\), assign each minor point the model of its own Farey cell. For \(q\le P\), the collar satisfies \(|M|\le2qF/(\pi\phi)\). For \(q>P\), \(|M|\le2X/\phi\le4\sqrt X L^2\). Hence \(\sup_{\mathfrak m}|M|^2\le16XL^4\). Plancherel on the full real line gives \(\int |V_0(1,\beta)|^2d\beta=X\int w^2\le2X\), so \(\int_{\rm cells}|M|^2\le8XL^2\) and \(\int_{\mathfrak m}|M|^4\le128X^2L^6\). Use \(|S|^4\le8(|R|^4+|M|^4)\) there. Core and complement share one summed fourth-moment budget. With \(M_{\rm core}=M1_{\mathfrak M}\),
\[
 \begin{split}
 \int_{\mathbb T}|S^2-M_{\rm core}^2|^2/X^2
 &\le512D_0 L^6+6784D_0^2L^9+1024L^6\\
 &\le111616 L^9\qquad(C=1).                                     \tag{7}
 \end{split}
\]
Thus absorption is proved from additional coherent **second moments on the complement** and ordinary analysis. For general \(B\ge0\) the last term on the first line can be replaced by \(1024L^{2B+4}\); use \(|M|\le4\sqrt X L^{B+1}\) there. The numerical all-cutoff theorem uses \(B=1\).

**What Vaughan supplies.** The classical unconditional linear bound at a reduced approximation \(|\alpha-a/q|\le q^{-2}\) is \(O((Xq^{-1/2}+X^{4/5}+\sqrt{Xq})\log^{5/2}(2X))\); partial summation handles this weight. Even at \(q\asymp\sqrt X\), the displayed amplitude has exponent \(4/5\). On the usual complementary denominators between \(\sqrt X\) times reciprocal and positive fixed log powers, using this bound in \(\sup |S|^2\int |S|^2\) gives \(O(X^{13/5+\varepsilon})\), or \(O(X^{3/5+\varepsilon})\) after normalization. Here \(\int |S|^2\ll X\log^2 X\) suffices. The familiar \(O(X^{1/2+\varepsilon})\) exceptional-set estimate uses GRH. The minor-arc sup bound \(O(X^{1/2+\varepsilon})\) in the 1996 paper uses its additional correlation hypothesis. Treating these as the same estimate would put the wrong exponent on the wrong quantity. [Montgomery–Vaughan, §17.2](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf) · [Languasco–Perelli, p. 352, equation (6)](https://www.research.unipd.it/retrieve/e14fb267-6015-3de1-e053-1705fe0ac030/%5B3%5D.pdf)

### Larger denominators and the exact integral

For clarity, let the Farey order now be an arbitrary integer \(F\ge1\), and sum only through \(D\le F\). There is an exact integral for the specified arcs, without a correlation conjecture. Define \(f(x)=w(x/X)\) and
\[
 d\Delta_{qa}(u)=
 \sum_{m,n}\Lambda(m)\Lambda(n)f(m)f(n)e(a(m+n)/q)\,\delta_{m+n}(du)
 -(\mu(q)/\phi)^2(f*f)(u)\,du .
\]
For the cell \([-\ell,r]\) around \(a/q\), put
\(J_{\ell,r}(t)=(\ell+r)e^{\pi i(r-\ell)t}\operatorname{sinc}(\pi(\ell+r)t)\), with \(\operatorname{sinc}(z)=\sin(z)/z\) and value 1 at 0. The integral through any \(D\), including \(\lfloor X^{1-\delta}\rfloor\) when it is at most the order, equals
\[
 \sum_{q\le D}\sum_a^*\iint J_{\ell_{qa},r_{qa}}(u-v)\,
             d\Delta_{qa}(u)\,d\overline{\Delta}_{qa}(v).          \tag{8}
\]
This follows by expanding \(|\widehat\Delta|^2\); all measures here are finite and compactly supported. Symmetric boxes have \(\ell=r=h_q\). Summing overlapping boxes counts their intersections with multiplicity. An upper-bound hypothesis cannot determine the value of (8).

Here is the explicit dependence of the *upper envelope* on the two cutoffs. Suppose (3) is supplied for these denominators and \(D\le X/64\). For \(q>X/F\), \(h_q<1/X\). The bound on the larger interval at \(t=1/X\) yields \(\sup |R|^2\le53W\), so the fourth moment on the actual box is at most \(5618 h_qW^2\). The mixed estimate in (5) still applies by enlargement. For \(q\le X/F\) use (5) directly. Summing now gives the following bound on (8) divided by \(X^2\):
\[
 128D_0L^4\sum_{q\le D}\frac{\mu^2(q)}{\varphi(q)}
 +212D_0^2L^8\,\frac X{F^2}\sum_{q\le\min(D,X/F)}\frac{\varphi(q)}{q^2}
 +\frac{11236D_0^2L^8}{F}\sum_{X/F<q\le D}\frac{\varphi(q)}q .    \tag{9}
\]
At \(F=D=\lfloor X^{1-\delta}\rfloor\), \(0<\delta<1\) fixed, the second prefactor \(X/F^2\) is of order \(X^{2\delta-1}\); the last totient sum divided by \(F\) is at most 1. At \(\delta>1/2\) the last sum is empty. At \(\delta<1/2\) the formal expression is polylogarithmic, but its joint uniform hypothesis actually fails on this enlarged family. In particular a factor depending on a single \(q/X\) does not describe the sum.

**Obstruction to that extrapolation.** Suppose \(F/\big(\sqrt X L^2\big)\to\infty\), with \(F=o(X)\), and impose (3) on all its cells. Take a prime \(r\in[100X/F,200X/F]\) by Bertrand's theorem (integer rounding is immaterial). Choose \(F/2\le q\le F\) with \(q\equiv-1\bmod r\), possible since \(r=o(F)\). Put \(a=(q+1)/r\). This reduced fraction satisfies \(a/q=1/r+1/(rq)\), with \(1/(rq)\le1/(50X)\). Both centers have the \(1/X\) test. At the high denominator it gives \(|S(a/q)|\ll\sqrt X L^2+(X/F)L\). At the low prime denominator, the identical frequency has \(|M|\ge X/(2r)\gg F\): on the support of \(w\) the cosine exceeds \(1/2\), and the plateau has length \(5X/4\). Its error is \(O(\sqrt X L^2)\) by the same local Sobolev bound. The two estimates contradict one another. This rules out the extension as formulated here for every fixed \(\delta<1/2\), even with an arbitrary fixed \(C\). It concerns (3), including its resolution scale, and makes no assertion of inconsistency for the actual LP hypothesis. Likewise \(F=X/P\asymp\sqrt X L^B\) is a new range; it is unnecessary in (7). For \(B>2\) the same obstruction applies to this proposed uniform extension.

## 4. From arc energy to actual exceptions

Return to \(F=\lfloor\sqrt X\rfloor,\ P=\lfloor\sqrt X/L\rfloor\). Write \(c_q(n)=\sum_a^*e(an/q)\) and \(A_q=\mu^2(q)c_q(n)/\varphi(q)^2\). For even \(X\le n\le2X\), let \(\mathfrak S(n)=\sum_{q\ge1}A_q\). The convergent Euler product gives \(\mathfrak S(n)\ge1\); already \(2\prod_{j=2}^\infty(1-j^{-2})=1\) bounds the prime product below. We use the elementary, explicitly certified estimate
\[
 \sum_q q^{3/4}|A_q|\le60 n^{1/16}\mathfrak S(n).                 \tag{10}
\]
This is precisely the arithmetic moment in Track K, independent of its trapezoid and GRH. [Track K, §5, equation (9)](../../lean/ExceptionalSetGRH/SHARPENED_H1.md)

For \(1\le t\le2\), the interval \([t/2-1/4,t/2+1/4]\) and its reflection both lie in the plateau. Thus \((w*w)(t)\ge1/2\). On the symmetric cores the truncated transform integral is independent of the numerator. Sum in \(a\) first to obtain \(c_q(n)\). Fourier inversion of \(V_0(1,\cdot)^2\) on the full line gives \(X(w*w)(n/X)\). The integrated tails beyond \(h_q/2\) cost at most \(4qF/\pi^2\le qF\) by \(|V_0(1,\beta)|\le1/(\pi|\beta|)\). Hence
\[
 \frac{\Re\widehat{M_{\rm core}^2}(n)}{X}
 \ \ge\ \mathfrak S(n)\,[\,\tfrac12(1-t_0)-a_0\,],\quad
 t_0=60(2X)^{1/16}P^{-3/4},\quad
 a_0=60(2X)^{1/16}FP^{1/4}/X .                                  \tag{11}
\]
Here \(t_0\) bounds the omitted sum over moduli relative to \(\mathfrak S\); \(a_0\) bounds the tails of the retained transforms. At \(X\ge2^{60}\), \(L\le X^{1/8}\) by monotonicity of \(X^{1/8}/\log X\), and \(P\ge X^{3/8}/2\). It follows that \(t_0\le120 X^{-7/32}<1/16\) and \(a_0\le120 X^{-5/16}<1/16\). In particular the normalized floor in (11) is at least \(13/32\). These bounds also hold if the symmetric cores include every \(q\le F\).

Every proper prime power at most \(u=2X\) has exponent \(2\le j\le\log_2 u\). Counting squares and all higher powers gives at most \(\sqrt u+(\log_2 u)u^{1/3}\le2\sqrt u\), since \(\log_2 u\le u^{1/6}\) at and beyond \(2^{60}\). At a true-prime exception each nonzero term of \(\widehat{S^2}(n)\) includes such a power. There are two positions and each pair weighs at most \(\log^2(2X)\). Its normalized mass is therefore at most
\[
 4\sqrt{2X}\log^2(2X)/X\le24L^2/\sqrt X\le24 X^{-1/4}<1/32.    \tag{12}
\]
The coefficient gap is at least \(gX=(3/8)X\) at each exception. Bessel on the full circle and (7) give
\[
 \boxed{E_{\mathbb P}(2X)-E_{\mathbb P}(X)
 \ \le\ \frac{64}{9}\big(512D_0+6784D_0^2+1024\big)L^9
 \ =\ \frac{7143424}{9}L^9\quad\text{at }C=1.}                 \tag{13}
\]
The major energy alone contributes at most \((1867776/9)L^9\) to the additive Bessel budget at \(C=1\). If counting frequencies by a major coefficient with threshold \(gX/2\), that count instead costs four times as much. The full exceptional-set assertion uses (7); individual frequencies can have errors from both arc sets.

The verified computations through \(4\cdot10^{18}\) include every even integer up to \(2^{61}\). They cover the smaller dyadic blocks. For the cumulative bound, \(a=\log X\ge0,\ b=\log(2X)\ge a+1/2\) imply \(2b^{10}\ge2ba^9\ge2a^{10}+a^9\). Together with (13), descent by halving gives
\[
 E_{\mathbb P}(Y)\ \le\ \frac{14286848}{9}(\log Y)^{10},
 \qquad Y\ge4 .                                                     \tag{14}
\]
All endpoint counts use \((X,2X]\), even for real \(X\). A log power is lost on summing the blocks. [Oliveira e Silva, Herzog and Pardi, finite verification](https://sweet.ua.pt/tos/bib/4.12.html) · [Lean reduction and verification boundary](../../lean/ZeroCorrelation1Plus1/README.md)

## 5. The sharp statistical limitation and a fixed-target condition

**Counting lemma.** For a finite family of coefficient errors \(d_n\), if every bad index requires \(|d_n|\ge g>0\) and \(\sum |d_n|^k\le V_k\), its cardinality is at most \(\lfloor V_k/g^k\rfloor\), for every \(k>0\). This is sharp whenever the family is large enough: set exactly that many entries to \(g\) and the rest to zero. One entry equal to \(g\) is even compatible with normalized means tending to zero for *every* fixed \(k\) as the family size increases. Bessel realizes the same concentration for an abstract Fourier error \(g\,e(n_0\alpha)\). Thus a moment budget even slightly above the cost of one bad index permits one. A budget strictly below that cost would imply zero exceptions. For limiting spacing statistics, a common translation of a finite spectrum preserves all functions of pairwise differences at every order, whereas its linear phase at \(N\) acquires the factor \(\exp(it\log N)\) for translation by \(t\). These statements identify what averaging and phase-insensitive statistics discard. They do not prove logical independence of an arbitrarily specified zero conjecture about the actual Dirichlet functions from Goldbach. For example, a quantitative hypothesis uniform enough to bound every fixed-target loss would settle it.

Track D's Theorem 6 constructs target-dependent weights on true primes that can erase a reflected pair convolution while preserving certain character and uniformity tests. Those weights can double selected prime weights and change Euler factors. Track G's G1c obtains rigidity on a subsequence under a unit bound and the specified character tests. Neither construction replaces the actual Dirichlet zeros or contradicts a theorem for the actual \(\Lambda\). [Track D, Theorem 6](../zero_explicit_bridge/THEOREMS.md) · [Track G, G1c and G3](../wave2_true_prime_rigidity/THEOREMS.md)

**Full-circle formula at a fixed even \(N\).** Use scale \(X=N\), \(F=\lfloor\sqrt N\rfloor\). In each full Farey cell write \(\alpha=a/q+\lambda/N\), \(\lambda\in J_{qa}\). Put
\[
 U(s,\lambda)=\int w(x)x^{s-1}e(\lambda x)dx,\quad
 K_{qa}(s,t)=\int_{J_{qa}}U(s,\lambda)U(t,\lambda)e(-\lambda)d\lambda .
\]
The local expansion of \(S\) is \(P_{qa}-Z_{qa}+H_{qa}\) where
\[
 P_{qa}=N\mu(q)U(1,\lambda)/\phi,\qquad
 Z_{qa}=\sum_{\chi\bmod q}g_a(\chi)\sum_{\rho_{\chi^*}} N^\rho U(\rho,\lambda).
\]
\(H_{qa}\) consists of the signed trivial-zero, imprimitive Euler-factor and nonunit corrections of §2. Explicitly, for the inducing primitive character subtract its sum \(N^{-j}U(-j,\lambda)\) over trivial zeros \(-j\), with \(j=0\) only for a nonprincipal even character. Combine with \(g_a(\chi)\), and add
\(\sum_{p\mid q,k\ge1}(\log p)w(p^k/N)e(\lambda p^k/N)[e(ap^k/q)-\sum_\chi g_a(\chi)\chi^*(p^k)]\).

The signed double-zero term of the full convolution is
\[
 D_N=\Re\sum_{q\le F}\sum_{\chi,\psi\bmod q}
 \sum_{\rho_{\chi^*},\,\sigma_{\psi^*}} N^{\rho+\sigma-1}
 \sum_a^* e(-Na/q) g_a(\chi)g_a(\psi)K_{qa}(\rho,\sigma).          \tag{15}
\]
Each character modulo \(q\) is indexed equivalently by a primitive character of a conductor dividing \(q\). The two conductors can differ. On GRH the power equals \(\exp(i(\gamma+\nu)\log N)\). Squaring the forward Fourier sum gives an ordinate **sum** here, whereas (1) involves ordinate differences. For fixed \(N\) the finite cells and the decay in §2 justify the indicated order of summation.

For a kernel independent of \(a\), the inner coefficient, without the kernel, is exactly
\[
 G_{q,N}(\chi,\psi)=\phi^{-2}\sum_{u,v\bmod q}^{*}
 \overline{\chi(u)\psi(v)}\,c_q(u+v-N).                            \tag{16}
\]
For a full Farey cell the kernel depends on its adjacent fractions. There is also an exact Ramanujan form in this case. Extend \(a\mapsto K_{qa}\) by zero on nonunits, and take its finite Fourier coefficients \(\widetilde K_q(h)=q^{-1}\sum_a K_{qa}e(-ah/q)\). Replace \(c_q(u+v-N)K_q\) in the constant-kernel formula by \(\sum_{h\bmod q}\widetilde K_q(h)c_q(u+v+h-N)\). Finite Fourier inversion proves the identity. This accounts for the dependence on the numerator even in a complete tiling.

Let \(A_N=\Re\widehat{M_{\rm core}^2}(N)\) using all symmetric inner intervals \(q\le F\). Let \(J_N\) be the real \(N\)-th Fourier coefficient, integrated on the full circle, of
\[
 (P^2-M_{\rm core}^2)-2PZ+2(P-Z)H+H^2 .
\]
Thus \(J_N\) includes the pole on the collars and both linear and arithmetic errors. If any zero sum is truncated, its omitted terms must be restored or bounded with their signs. For the ordered weighted convolution define \(B_N\) as its exact mass with at least one proper prime power. The identity and a usable upper bound are
\[
 R_{\Lambda,w}(N)=A_N+J_N+D_N,\qquad
 B_N\le U_N:=2\big(\lfloor\sqrt N\rfloor+
     \lfloor\log_2 N\rfloor\lfloor N^{1/3}\rfloor\big)(\log N)^2.   \tag{17}
\]
Counting both possible positions proves the latter. Subtracting \(B_N\) leaves only products of two true primes. Consequently \(D_N>B_N-A_N-J_N\) is **necessary and sufficient for positivity of this weighted prime convolution**. For full-support weights positive on all the prime lattice points it is equivalent to existence of a prime pair. Such a weight can be smooth at each fixed \(N\), for example equal to one on \([2/N,1]\) with support compactly contained in \((1/N,2)\). Its own main term and errors must be used. Our fixed plateau weight gives a sufficient test for Goldbach, since it need not see pairs with a very small addend.

For the fixed weight used in (11), put \(F_N=N\mathfrak S(N)[(1-t_0)/2-a_0]\) with the all-core parameters. For \(N\ge2^{60}\), \(A_N\ge F_N\ge13N/32\). Either of the following one-sided tests suffices:
\[
 \boxed{\quad -(D_N+J_N)<F_N-U_N;\qquad
      J_N\ge-j_N\ \text{ and }\ D_N>U_N-F_N+j_N .\quad}           \tag{18}
\]
In particular a two-sided estimate strictly below that positive margin suffices. The first inequality controls the total signed loss. The second isolates the double-zero sum (15) and allocates a separate allowance to every other term. An equality at the exact threshold in (17) gives zero weighted prime mass, so strictness matters. A proof for each even \(N\ge N_0\), together with prime-pair verification on \(4\le N<N_0\), gives \(E_{\mathbb P}(Y)=0\) for every \(Y\). There is no such uniform spectral estimate in (3) or in the computation below.

## 6. Measured cross-character and cross-modulus phases

The experiment uses (15) on disjoint symmetric arcs \(|\lambda|\le1/8\) at **every** reduced numerator of moduli \(1,\ldots,60\). All 16 targets are even, \(N=4096+502j\), \(0\le j<16\); these moduli are at most \(\sqrt N\). The equal widths give the coefficient (16). The arcs have disjoint interiors since two distinct reduced fractions here are at least \(1/60^2\) apart. There are 662 primitive characters and 1,102 character occurrences after induction. For each primitive character the scan selects the first two *detected sign changes* on a mesh of width \(1/4\). FLINT subsequently verifies opposite Hardy-\(Z\) signs at both exact dyadic endpoints of all 1,324 brackets at 128-bit precision. The intermediate value theorem certifies at least one genuine critical-line zero per bracket. We use each midpoint and obtain the negative ordinates by conjugating the character. This certification does not assert multiplicity, isolation or completeness of the low spectrum. [FLINT Hardy \(Z\)](https://flintlib.org/doc/acb_dirichlet/index.html) · [Exact dyadic brackets](zero_brackets.json)

There are 494,112 ordered mode pairs before removing zero coefficients, of which 476,480 use distinct characters of the current modulus. For a term \(T_j=c_j e^{i\theta_j}\), the unit-amplitude statistic is \(|\sum T_j/|T_j||/\sqrt m\) on the \(m\) terms with \(|c_j|\ge10^{-9}\). The weighted independent-term scale is \((\sum|c_j|^2)^{1/2}\). The same primitive zero recurs across induced characters, a pair and its reversal have equal phases, and conjugation reverses a phase. To preserve these dependencies, replace each distinct *positive primitive zero label* by a unit phase and each negative label by its inverse. Collect equal Laurent monomials to obtain \(\sum_m b_m u^m\). For independent uniform phase variables, the exact mean is \(b_0\) and the centered RMS is \((\sum_{m\ne0}|b_m|^2)^{1/2}\) by torus orthogonality. All signed statistics use the real value. The separate modulus statistic centers each modulus by its own \(b_{q,0}\) and divides the sum by \((\sum_q |D_q-b_{q,0}|^2)^{1/2}\).

| Statistic across the 16 targets | Minimum | Maximum | Sample RMS |
|---|---:|---:|---:|
| Unit-amplitude sum / \(\sqrt m\), all character pairs | 0.300 | 3.262 | 1.590 |
| Weighted sum magnitude / independent ordered-term RMS | 0.178 | 4.244 | 2.078 |
| Signed centered sum / grouped primitive-phase RMS | −2.063 | 3.088 | 1.382 |
| Same grouped statistic, restricted to distinct characters | −2.304 | 2.693 | 1.314 |
| Signed centered sum across moduli / modulus RMS | −2.395 | 3.063 | 1.448 |

The unit-amplitude comparison uses 337,264 to 419,856 retained terms. At \(N=11124\), the observed signed sum is \(64.4386\); its grouped mean is \(-3.0691\) and its grouped RMS is \(21.8595\). At \(N=10622\) the corresponding numbers are \(-46.9401,-5.4264,20.1211\). These are measurements of a specified low-zero contribution, with an independent-phase reference scale. They do not measure the missing heights, the other arcs, \(J_N\), or a GUE law.

**Precision and independent checks.** The code checks unit-group orthogonality, conjugate labels, and inversion of the additive character at every modulus. A separate integer divisor-sum calculation of the Ramanujan coefficient (16) agrees with the Gauss evaluation to within 3.0 × 10⁻¹⁵ over all targets and moduli. One computation integrates the square directly for each numerator; another first sums in the numerator and groups the ordered double terms. They agree within \(1.05\cdot10^{-12}\). Increasing the quadrature orders on the three \(x\)-intervals and the \(\lambda\)-interval from \((64,24)\) to \((96,36)\) changes any pair kernel by less than \(2.0\cdot10^{-15}\). These are floating-point checks. The midpoint ambiguity alone in the raw signed sum is below 0.003: \(\int w(x)x^{-1/2}dx<3\), the derivative of \(N^{i\gamma}U\) with respect to \(\gamma\) is bounded by \(3\log(2N)\), and the sum of absolute Gauss-pair weights over the four selected modes per character is at most \(16\sum_{q\le60}\varphi(q)^2=494112\). Multiply by the width \(1/4\), the two derivative contributions and the maximum midpoint error \(2^{-33}\). No interval certificate is claimed for the floating-point quadrature.

The local environment is in the ignored .venv directory. For a fresh checkout, create a virtual environment and install [the numerical dependencies](requirements.txt). The default run rechecks the saved endpoints before evaluating any phases. The last command also regenerates the brackets.

~~~sh
python3 -m venv .venv
.venv/bin/python -m pip install -r requirements.txt
OPENBLAS_NUM_THREADS=1 .venv/bin/python -B zero_correlation_lab.py
OPENBLAS_NUM_THREADS=1 .venv/bin/python -B zero_correlation_lab.py --find-zeros
~~~

The optional argument **--plot phase_comparison.png** regenerates the figure if Matplotlib is available.

[Numerical implementation](zero_correlation_lab.py) · [Per-target results](results.json) · [Signed phase comparison](phase_comparison.png) · [Lean package](../../lean/ZeroCorrelation1Plus1/README.md)
