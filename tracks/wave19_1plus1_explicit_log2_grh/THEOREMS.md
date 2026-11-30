# Laplace smoothing and the logarithm in the binary Goldbach exceptional set

Let \(E(X)\) count even integers \(4\le N\le X\) without primes \(p,q\) satisfying \(p+q=N\). Let \(E_{\rm tot}(X,H)=E(X+H)-E(X)\). Let \(E_{\rm cent}(X;H)\) count even \(X<N\le 2X\) without such a pair satisfying \(|p-N/2|,|q-N/2|\le H\). Repeated primes are allowed. All cutoffs and widths in these definitions are real. All logarithms are natural. GRH below includes every primitive Dirichlet character, including the Riemann zeta function. Set \(X_*=4\cdot10^{18}\).

**Results.** Under GRH and the published finite verification, the existing cubic-log segment bound gives the two estimates below.

\[
\begin{aligned}
 E_{\rm tot}(X,H)&\le \frac{431}{500}\,
       \frac{X^{3/2}\log^2 X}{H}
       &&(X\ge4,\ 0<H\le X/\log X),\\
 E(X)&\le 207.182\,\sqrt X\log^2 X
       &&(4\le X\le X_*(40/33)^{32}).
\end{aligned}                                                    \tag{1}
\]

The first estimate also holds for all \(X\ge4,\ 0<H\le X^{91/100}\). The second has coefficient \(36.747\) on \(4\le X\le X_*(40/33)^2\). Separately, elementary counting gives \(E_{\rm cent}(X;H)\le(3/5)X^{3/2}\log^2 X/H\) on \(X\ge4,\ 0<H\le\sqrt X\log^2 X\). The range restriction in each statement is essential to its proof. The finite input concerns unrestricted summands. [Oliveira e Silva, Herzog and Pardi](https://sweet.ua.pt/tos/bib/4.12.html) · [Cubic segment bound, §6](../../lean/ExceptionalSetGRH/SHARPENED_H1.md)

For the Laplace kernel itself we prove two-sided estimates on the *absolute* zero sum, a fully explicit contour remainder, and a uniform Farey approximation with error \(3X^{3/4}\log X\). The fourth-moment estimate required for a global all-range \(C_1\), or for a centered \(C_2\) up to \(H=X/4\), remains unproved. The verified constants in (1) have different domains from those requested constants.

## 1. What the cited smoothing argument proves

The quoted pages of *Proceedings of the AMS* 138 belong to two unrelated papers. Pages 3849–3862 concern closure operations, and pages 3863–3876 concern lineability. The relevant Languasco–Perelli paper is *A pair correlation hypothesis and the exceptional set in Goldbach's problem*, **Mathematika 43 (1996), 349–361**. Cambridge posted it online in 2010. [First AMS record](https://doi.org/10.1090/S0002-9939-2010-10417-3) · [Second AMS record](https://doi.org/10.1090/S0002-9939-2010-10420-3) · [Mathematika publication record](https://doi.org/10.1112/S0025579300011827)

In §5, (25) bounds the integral of the squared error of **one character sum** over \(|\eta|\le1/(qQ)\) by an unspecified constant times \(X\log^2 X/(qQ)\). Their next displayed bound, (26), controls a sum of squared **Goldbach coefficient errors** at totals in \([X,X+H]\) by an unspecified constant times \(H^{1/2}X^2\log^3 X\). The authors use the exponential weight in both statements. Their definition of exceptions restricts the totals. The restriction on the distance of a summand from \(N/2\) is absent. Their stronger corollary in §1 assumes the extra zero pair-correlation hypothesis \(\mathrm{GMC}(\theta)\). [Authors' paper, §§1 and 5, especially (25)–(26)](https://www.research.unipd.it/retrieve/e14fb267-6015-3de1-e053-1705fe0ac030/%5B3%5D.pdf)

The repaired Kaczorowski–Perelli–Pintz corollary has exceptional count \(\ll\sqrt H\log^3 X\) for short totals with \(H/\log^6 X\to\infty\), \(H\le X\). Neither this corollary nor (26) gives an explicit coefficient for (1). [Original paper](https://doi.org/10.1007/BF01301533) · [Corrigendum](https://doi.org/10.1007/BF01293671) · [Languasco's account, p. 327](https://seminariomatematico.polito.it/rendiconti/cartaceo/53-4/325.pdf)

The similarly titled 1993 short-interval article is by Perelli and Pintz. Languasco and Perelli's 1994 paper proves, under RH, existence of **a** Goldbach number in an interval of length \(C\log^2 X\) for sufficiently large \(X\). Existence in each interval does not bound the total number of missing even integers by \(C\sqrt X\log^2 X\). [Perelli–Pintz](https://doi.org/10.1112/jlms/s2-47.1.41) · [Languasco–Perelli, 1994](https://www.numdam.org/articles/10.5802/aif.1399/)

## 2. The Laplace coefficient and the zero sum

Write \(e(t)=\exp(2\pi i t)\) and extend arithmetic weights by zero at 0. For any \(X>0\), any sequences \(a,b\), and integer \(N\ge0\),
\[
 \sum_{m+n=N}a(m)e^{-m/X}b(n)e^{-n/X}
   =e^{-N/X}\sum_{m+n=N}a(m)b(n).                              \tag{2}
\]
Every summand on the left has the same exponential factor. In particular the coefficient for two von Mangoldt weights is \(e^{-N/X}R(N)\), with **one** copy of \(e^{-N/X}\). Taking the two prime indicators instead gives a positive coefficient exactly when \(N\) is a genuine sum of two primes. No convergence issue occurs in (2). The Laplace weight gives positive mass to every positive summand, including those far from \(N/2\).

Cutting both sequences at \(2X\) preserves their coefficients for \(N\le2X\), since each summand is at most its total. It changes the Fourier series and replaces the complete Gamma transform by a truncated integral. A weight on the total index alone also cannot select centered pairs. At total 14 it assigns the same factor to \(7+7\) and \(3+11\).

Set
\[
 z=X^{-1}-2\pi i\xi,\quad v=2\pi X|\xi|,\quad U=1+v,\quad
 \theta=\arctan(2\pi X\xi),\quad \delta=\pi/2-|\theta|.
\]
Use the principal logarithm of \(z\). For a primitive character of conductor \(d\), count all nontrivial zeros with multiplicity, including possible central zeros. Under GRH write \(\rho=1/2+i\gamma\). Define \(Z_{\rm abs}(d,\chi;z)=\sum_\rho|\Gamma(\rho)z^{-\rho}|\).

**Proposition 1.** For all \(X>0\) and \(\xi\in\mathbb R\),
\[
 Z_{\rm abs}(d,\chi;z)\le 3\sqrt{XU}\left(2+\tfrac12\log(dU)\right).
                                                                    \tag{3}
\]
For every \(d>1\) and \(\xi=0\),
\[
 Z_{\rm abs}(d,\chi;1/X)\ge \frac{\sqrt X}{32}(\log d-40)_+ .       \tag{4}
\]
Here \(a_+=\max(a,0)\). In particular even the complete collection of low-lying zeros of actual primitive characters rules out replacing \(\log d\) in an absolute-sum bound at \(\xi=0\) by \(\sqrt{\log d}\) uniformly in \(d\).

**Proof of (3).** Gamma reflection on the critical line gives the exact identity
\[
 |\Gamma(\rho)z^{-\rho}|=\sqrt{\frac{\pi}{\cosh\pi\gamma}}\,
 |z|^{-1/2}e^{-\gamma\theta}.
\]
For \(\gamma\xi<0\) the resulting exponential envelope is \(e^{-\delta|\gamma|}\). For the other sign the decay is faster. For \(v>0\), \(\delta=\int_v^\infty(1+t^2)^{-1}dt\) lies between \(1/(1+v)\) and \(1/v\). The lower bound also holds at \(v=0\). The decay length on the slow side grows with \(U\). Since \(2(1+v^2)\ge(1+v)^2\),
\[
 |\Gamma(\rho)z^{-\rho}|\le 2^{1/4}\sqrt{2\pi X/U}\ e^{-|\gamma|/U}.
                                                                    \tag{5}
\]
[NIST DLMF, (5.4.4)](https://dlmf.nist.gov/5.4.E4)

For \(U\ge1,\ \sigma=1/2+U\), let \(\epsilon\in\{0,1\}\) be the parity. At real \(\sigma\) the completed logarithmic derivative gives
\[
 P_U:=\sum_\gamma\frac{U}{U^2+\gamma^2}
 ={\bf1}_{d=1}\left(\frac1\sigma+\frac1{\sigma-1}\right)
  +\tfrac12\log(d/\pi)+\tfrac12\psi((\sigma+\epsilon)/2)
  +\Re(L'/L)(\sigma,\chi).                                        \tag{6}
\]
For precision regarding complex characters, use the entire completion
\(\Xi(s)=[s(s-1)]^{{\bf1}_{d=1}}(d/\pi)^{(s+\epsilon)/2}
\Gamma((s+\epsilon)/2)L(s,\chi)\).
Center its order-one canonical product at \(1/2\), and remove the central power of order \(m\). The resulting \(G(u)=u^{-m}\Xi(1/2+u)\) satisfies \(G(u)=\omega\overline{G(-\bar u)}\) with \(|\omega|=1\). The linear exponential coefficient therefore has real part \(\Re(G'(0)/G(0))=0\). Every noncentral factor contributes \(U/(U^2+\gamma^2)\) to the real derivative. The removed power contributes \(m/U\). The paired derivative differences converge absolutely by the genus-one product. This proves (6) without a symmetry assumption on the ordinates of a single complex character. [Dirichlet functional equation](https://dlmf.nist.gov/25.15) · [Davenport, *Multiplicative Number Theory*, ch. 12](https://doi.org/10.1007/978-1-4757-5927-3)

For \(x>0,\ \psi(x)\le\log x\) by Jensen applied to the logarithm of a Gamma\((x,1)\) variable, using Euler's integral for its expectation. For \(\sigma\ge3/2\), the Euler product gives
\[
 |L'/L(\sigma,\chi)|\le -\zeta'(3/2)/\zeta(3/2)
 \le \frac{4+(5/2)\log 2}{2+\sqrt 2}<7/4 .
\]
Indeed bound the numerator \(\sum_{n\ge2}(\log n)n^{-3/2}\) by its term at 2 plus the integral from 2, and the denominator by \(1+\int_2^\infty t^{-3/2}dt\). The numerator integrand decreases from 2 because \(\log2>2/3\). For \(d>1\), \(\sigma+\epsilon\le(5/2)U<2\pi U\). For \(d=1\), \(\epsilon=0\), \(\zeta'/\zeta(\sigma)<0\), and the pole contribution is at most \(8/3\). Now \(\sigma/(2\pi)\le U/4\) and \(8/3-\log 2<2\). In both cases
\[
 P_U\le 2+\tfrac12\log(dU).
                                                                    \tag{7}
\]
For \(s\ge0\), \((1+s^2)e^{-s}\le1\) because its derivative is \(-(s-1)^2e^{-s}\). Hence \(\sum e^{-|\gamma|/U}\le U P_U\). Equation (5) proves (3), since \(8\pi^2<81\).

In particular, for \(b=1/(qK)>0\), integrating the square of (3) gives the explicit bound
\[
 \int_{-b}^b Z_{\rm abs}(d,\chi;X^{-1}-2\pi i\xi)^2\,d\xi
 \le 18Xb(1+\pi Xb)
       [2+\tfrac12\log(d(1+2\pi Xb))]^2 .
\]
The factor \(1+\pi Xb\) comes from integrating \(1+2\pi X|\xi|\). The stronger signed mean square in the authors' (25) uses more than this pointwise integration.

**Proof of (4).** Apply Bennett–Martin–O'Bryant–Rechnitzer, Corollary 1.2, with \(T=3/2\). Their counting function includes both signs and their term \(0.247\log(dT)+6.894\) is admissible for \(T\ge5/7\). In its lower bound the coefficient of \(\log d\) is \(T/\pi-0.247>9/40\). The subtracted constant is at most
\[
 \tfrac12(1+2)+0.247/2+6.894<9 ,
\]
using \(T/\pi<1/2,\ \log(2\pi/T)<2,\ \log T<1/2\). Thus \(N(3/2,\chi)\ge(9/40)(\log d-40)_+\). Each such zero at \(\xi=0\) weighs at least \(\sqrt X\sqrt\pi\,e^{-3\pi/4}>\sqrt X(5/36)\), using \(\sqrt\pi>5/3,\ 3\pi/4<12/5,\ e^{12/5}<12\). Multiplication proves (4). Nonprincipal characters modulo arbitrarily large primes supply unbounded conductors. [BMOR, Corollary 1.2 and definition (1.2)](https://arxiv.org/pdf/2005.02989)

## 3. An explicit contour remainder and Farey estimate

**Proposition 2.** For a primitive character of conductor \(d\) and \(z,U\) as above,
\[
 \sum_{n\ge1}\Lambda(n)\chi(n)e^{-nz}
   = {\bf1}_{d=1}/z-\sum_\rho\Gamma(\rho)z^{-\rho}+\mathcal R_\chi(z),
\]
\[
 |\mathcal R_\chi(z)|\le 8+\tfrac32\log d+|\operatorname{Log}z|
 +\sqrt{|z|}\,[13+\log(d(3+U))](3+\log U).                        \tag{8}
\]
The next argument spells out the residue at zero and the shift, since constants in this formula affect rational-arc estimates.

Mellin inversion on \(\Re s=2\) uses the integrand
\((-L'/L)(s)\Gamma(s)z^{-s}\) with measure \(ds/(2\pi i)\).
The absolutely convergent Dirichlet series and Gamma decay permit interchange there. The inversion for complex \(z\) follows from positive real \(z\) by analytic continuation in \(\Re z>0\), uniformly on compact subsets by the rotated Gamma integral below. Shift to \(\Re s=-1/2\). The pole at 1 and the nontrivial zeros give the displayed main terms, with multiplicity. The only other residue crossed is at zero.

For \(d>1\), the difference of the two completed logarithmic derivatives at 1 and \(3/2\) is bounded by \(P_1\). For each zero its derivative difference has modulus at most
\(\frac12[(1/4+\gamma^2)(1+\gamma^2)]^{-1/2}\le(1+\gamma^2)^{-1}\).
On the real interval between the two gamma arguments,
\(\psi'(x)=\sum_{n\ge0}(n+x)^{-2}\le6\) for \(x\ge1/2\), by integral comparison. The gamma contribution to the difference is at most \(6/8\). The Euler bound and (7) now give
\[
 |(L'/L)(1,\bar\chi)|\le 9/2+\tfrac12\log d .
\]
The functional equation in logarithmic derivatives is
\[
 -L'/L(s,\chi)=\log(d/\pi)+\tfrac12\psi((s+\epsilon)/2)
   +\tfrac12\psi((1-s+\epsilon)/2)+(L'/L)(1-s,\bar\chi).
\]
Using \(\psi(1)=-\gamma_E,\ \psi(1/2)=-\gamma_E-2\log2\), the residue at 0 for odd characters is \(\log(d/(2\pi))-\gamma_E+(L'/L)(1,\bar\chi)\).
For even nonprincipal characters there is a double pole of the integrand. The pole and constant terms of \(\Gamma(s)z^{-s}\) are \(1/s-\gamma_E-\operatorname{Log}z\). The residue is \(\log(d/(2\pi))+(L'/L)(1,\bar\chi)+\operatorname{Log}z\). For \(d=1\) it equals \(-\log(2\pi)\) by the values of \(\zeta,\zeta'\) at zero. All three are bounded by the first three terms of (8), using \(0\le\gamma_E\le1,\ \log(2\pi)<2\). [Digamma identities](https://dlmf.nist.gov/5.4) · [Zeta at integers](https://dlmf.nist.gov/25.6)

For \(\Re w>0\), the convergent digamma series gives
\[
 |\psi(w)|\le 3+|w|^{-1}+\log(1+|w|).
\]
In the series \(-\gamma_E-1/w+\sum_{n\ge1}w/[n(n+w)]\), use \(|n+w|\ge\max(n,|w|)\), split at \(K=\lceil |w|\rceil\), and use \(|w|\sum_{n>K}n^{-2}\le1\). On \(\Re s=-1/2\), shift the first gamma argument by one when its real part is negative, using \(\psi(w)=\psi(w+1)-1/w\). The two digamma moduli are bounded by \(11+\log(3+|t|)\) and \(7+\log(3+|t|)\), respectively. The Euler bound at \(1-s\) and \(|\log(d/\pi)|\le\log d+2\) yield
\[
 |(L'/L)(-1/2+it,\chi)|\le 13+\log(d(3+|t|)).
\]
Reflection and recurrence give
\(|\Gamma(-1/2+it)|\le\sqrt{2\pi}e^{-\pi|t|/2}/\sqrt{1/4+t^2}\).
Write \(B=13+\log(d(3+U))\). In the integral over positive heights, the regions \([0,1]\) and \([1,U]\), after extracting \(\sqrt{|z|}\), cost at most \(2B\) and \(B\log U\). In the tail put \(t=Us\), use \((B+\log s)/s\le B\) for \(s\ge1\), and integrate \(e^{-s}\). Both signs together have prefactor \(\sqrt{2\pi}/\pi<1\). This proves the last term of (8). [Digamma series, (5.7.6)](https://dlmf.nist.gov/5.7.E6)

For completeness, the horizontal sides vanish with an explicit majorant. From (6)–(7), \(N(W,\chi)\le P(W):=W(4+\log(dW))\) for \(W\ge1\). For each integer \(k\ge4\) remove intervals of radius \(\eta=1/[4(P(k+2)+1)]\) around the ordinates of height at most \(k+2\). The total removed length is less than \(1/2\). Choose a remaining height on each side with \(k\le|T|\le k+1\). Its distance from every ordinate is at least \(\eta\). With \(W=2(k+2)\), the genus-one derivative difference from \(3/2\) has modulus at most
\[
 (k+3)\big[P(W)/\eta+8+2\log d\big].
\]
Indeed, the terms \(|(s-\rho)(3/2-\rho)|^{-1}\) with \(|\gamma|\le W\) are at most \(1/\eta\). The rest are at most \(4/(1+\gamma^2)\). Here \(-1/2\le\Re s\le2\). The Euler bound at \(3/2\), the pole factors of the completion, and the digamma difference add at most \(20+\log(k+6)\). To see this, shift the moving digamma argument by one, using \(|\Im s|\ge4\). The fixed argument has real part at least \(3/4\). Call the resulting bound for \(|L'/L(s)|\) \(D_k\).

Set \(\phi=(\pi/2+|\theta|)/2\). Rotate the Euler integral for \(\Gamma(s+1)\) by \(\operatorname{sgn}(T)\phi\) and divide by \(s\). The positive real gamma integral for \(1/2\le\Re(s+1)\le3\) is at most \(4\) by splitting at 1 and using the majorants \(t^{-1/2}\) and \(t^2e^{-t}\). The absolute integrand on a horizontal side is consequently at most
\[
 \frac{4D_k\max(|z|^{1/2},|z|^{-2})}{k(\cos\phi)^3}
   e^{-\delta k/2}.
\]
Each side has length \(5/2\). This expression tends to zero for every fixed \(z\) in the right half-plane. Equation (3) gives absolute convergence of the resulting zero series.

**Corollary 3.** Write \(S_X(\alpha)=\sum_{n\ge1}\Lambda(n)e^{-n/X}e(n\alpha)\). If \(X\ge X_*\), \(1\le q\le\sqrt X,\ (a,q)=1,\ |q\xi|\le1/\sqrt X,\ L=\log X\), then
\[
 \left|S_X(a/q+\xi)-\frac{\mu(q)}{\varphi(q)z}\right|
           \le 3X^{3/4}L .                                         \tag{9}
\]
Such a rational exists at each frequency because the \(\lfloor\sqrt X\rfloor+1\) points \(j\alpha\) on the unit circle have two with circular separation at most \(1/(\lfloor\sqrt X\rfloor+1)\). Take their difference and reduce the fraction.

On units modulo \(q\), expand \(e(an/q)\) in Dirichlet characters. The squared moduli of the coefficients sum to 1, hence their absolute sum is at most \(\sqrt{\varphi(q)}\). The principal coefficient is \(\mu(q)/\varphi(q)\) by the Ramanujan sum. For \(p\mid q\) the powers up to \(X\) cost at most \(\log X\) in Mangoldt mass. In the remaining powers the exponential damping costs at most \(\log p\sum_{k\ge0}e^{-(k+1)}<\log p\). Removing imprimitive factors or adding the nonunits therefore costs at most \(D(q)=(1+L/\log2)\log q\) each before the respective coefficient sum.

Here \(qU<8\sqrt X\), \(X^{-1}\le |z|<8/\sqrt X<1\), and \(L>42\). Thus \(2+\frac12\log(qU)\le L/3\) and (3) after the character sum costs at most \(\sqrt8 X^{3/4}L\). In (8), \(|\operatorname{Log}z|\le L+2\), the part outside the product is at most \(2L\), and both factors in brackets are at most \(L\), using \(q(3+U)\le11\sqrt X\). Also \(D(q)\le L^2\). All remainder and nonunit costs together are at most \(4X^{1/4}L^2\). Since \(L/\sqrt X\) decreases here, \(4L/\sqrt X\le4\cdot43/(2\cdot10^9)<1/6\). Finally \(\sqrt8<17/6\). This proves (9).

## 4. The remaining logarithm

**Proposition 4.** Under RH, for \(X\ge X_*\),
\[
 \int_0^1 |S_X(\alpha)|^2\,d\alpha \ge X\log X/40 .                 \tag{10}
\]
By Parseval the left side is \(\sum_n\Lambda(n)^2 e^{-2n/X}\). Keep only primes \(X/2<p\le X\). This gives the lower bound \(e^{-2}\log(X/2)[\vartheta(X)-\vartheta(X/2)]\). Schoenfeld's (6.3) gives \(|\vartheta(y)-y|<\sqrt y\log^2 y/(8\pi)\) for \(y\ge599\) under RH. Consequently
\[
 \vartheta(X)-\vartheta(X/2)\ge X\left(\tfrac12-
                    \frac{L^2}{4\pi\sqrt X}\right)>2X/5 .
\]
The ratio \(L^2/\sqrt X\) decreases for \(L>4\). At the left endpoint use \(L_*<43,\ \sqrt{X_*}=2\cdot10^9\). Finally \(e^2<8\) and \(\log(X/2)\ge L/2\). This proves (10). [Schoenfeld, Theorem 10](https://doi.org/10.1090/S0025-5718-1976-0457374-X)

The relevant Bessel step for a circle model \(M\) and a finite frequency set \(I\) is
\[
 \sum_{N\in I}|\widehat{S_X^2-M^2}(N)|^2
 \le\int |S_X-M|^2|S_X+M|^2 .
\]
An amplitude upper bound \(A X^{3/4}L\) and an energy upper bound \(BXL\) give the **upper budget** \(A^2B X^{5/2}L^3\). At an exceptional coefficient with gap at least \(gX\), division by \(g^2X^2\) gives \((A^2B/g^2)\sqrt X L^3\). The global baseline already has a trapezoidal window and the single-log amplitude bound in its (6). Its (8) explicitly multiplies the squared amplitude by the prime energy. The centered baseline likewise has amplitude scale \(L\sqrt{h\sqrt X}\) and energy scale \(hL\), where \(h=H/2\). After normalizing by \(h^2\), this gives \(\sqrt X L^3\) per block before summing approximately \(X/h\) blocks. [Global proof, §§3–6](../../lean/ExceptionalSetGRH/SHARPENED_H1.md) · [Centered proof, §§5–6](../../lean/ShortIntervalGoldbach/SHORT_INTERVAL_GRH.md)

There is an exact obstruction to inferring the stronger fourth moment from these two scalar bounds alone. On a unit probability interval take \(F=X^{3/4}L\) on a set of measure \(1/(\sqrt X L)\), and zero elsewhere, with \(X\ge4\). Then \(\int F^2=XL\) and \(\int F^4=X^{5/2}L^3\) identically. This example concerns the scalar inference. It does not rule out additional cancellation in the prime coefficients. In (4) a full conductor logarithm occurs in an actual absolute zero sum. Equation (10) exhibits it in the full-circle prime energy. Neither lower bound is a lower bound on the exceptional set.

A sufficient missing estimate for this route would be an explicit \(K\) in
\(\sum_{N\in I}|\widehat{S^2-M^2}(N)|^2\le K X^{5/2}L^2\)
on each global segment with a positive coefficient gap \(gX\). For a centered block one instead needs a normalized coefficient budget of order \(\sqrt X L^2\), together with control of the discarded singular-series tails. A frequency-averaged product estimate could suffice even if both individual scalar inputs have the sizes above. The available estimates do not yield that product bound.

### Compact support and the two-prime gap

For comparison take \(w(t)=(1-(4t-2)^2)_+^3\) on the line. It is supported in \([1/4,3/4]\). The value and first two derivatives vanish at both ends. A cosine-squared bell with ordinary quadratic endpoint zeros would have only a \(C^1\) zero extension. Here substitution \(x=4t-2\) gives \(\int w=8/35,\ \int w^2=512/3003\), by integrating the binomial powers. If \(|s-1|\le1/8\), then throughout \(|t-s/2|\le1/16\) both \(w(t)\) and \(w(s-t)\) are at least \((3/4)^3\). Thus \((w*w)(s)\ge729/32768\).

With \(u=2\pi X\xi\) the phase in the critical-line Mellin integral is \(\gamma\log t+ut\). Its stationary ordinates as \(t\) runs through the support fill the interval with endpoints \(-u/4,-3u/4\). The interval length is \(|u|/2\). An explicit off-frequency bound follows in \(v=\log t\) from two integrations by parts. For \(F(v)=\sqrt t\,w(t)e^{iut}\),
\[
 F''(v)=\sqrt t e^{iut}
 \big[(1/4+2iut-u^2t^2)w+(2t+2iut^2)w'+t^2 w''\big].
\]
Direct differentiation gives \(|w'|\le24,\ |w''|\le480\). Since \(\int_{1/4}^{3/4}dt/\sqrt t=\sqrt3-1<1\), the Mellin modulus is bounded by
\[
 \sqrt X\min\{1,\ 529(1+|u|)^2/\gamma^2\}
\]
with the first bound at zero. A pair from this support has \(|p-N/2|=|p-q|/2\le X/4\). Shorter windows \(H=o(X)\) require a scale that varies with \(H\). In particular, \(16=3+13\), but no representation of 16 lies within 1 of its midpoint, since the available addends are \(7,8,9\). Thus an unrestricted finite verification cannot serve as a centered finite verification.

The von Mangoldt coefficient in (2) also includes proper prime powers. At an exceptional \(N\) each nonzero contributing pair has such a power in at least one position. There are at most
\(\sqrt N+N^{1/3}\log N/\log2\) possibilities for the power, by separating exponent 2 from larger exponents. For \(N\ge X_*\), \(N^{1/6}/\log N\) increases and already \(X_*^{1/6}\ge1000>\log X_*/\log2\). Hence the total contribution for any weights in \([0,1]\) is at most \(4\sqrt N\log^2 N\) whenever the supported prime pairs are absent. This includes the centered exception only for a weight supported inside its required window.

The singular-series lower bound can be certified independently of the missing fourth moment. At even \(N\) the factor at 2 is 2. At each odd prime the local factor is \(1-(p-1)^{-2}\) for \(p\nmid N\), and \(1+1/(p-1)\) for \(p\mid N\), from the prime Ramanujan sum. In particular
\[
 \mathfrak S(N)\ge 2\prod_{p>2}(1-(p-1)^{-2})
 \ge \frac{138444686287894277582877}{104856800000000000000000}
 >1.32032.                                                        \tag{11}
\]
For the finite product through \(B=2^{18}\), sieve by each prime up to \(\sqrt B\) starting at its square. This enumerates 22,999 odd primes. Start with \(2\cdot10^{18}\) and round down after multiplying by each local factor, keeping denominator \(10^{18}\). Writing \(p=2j+1\), the sum of omitted decrements is at most \(\sum_{j\ge B/2}1/[4j(j-1)]=1/(2B-4)\). Their product is at least one minus that sum, by induction on finite products and passage to the limit. The verifier also encloses the product from above and selects the first sufficient cutoff among \(2^{10},\ldots,2^{20}\). Improving (11) changes the gap constant. It does not reduce the exponent of \(L\).

## 5. Consequences for actual exceptional counts

The two non-elementary counting inputs for (1) are the verification \(E(X_*)=0\) and the inherited estimate
\[
 E(Y)-E(\rho^2Y)\le s\sqrt Y(\log Y)^3,\qquad
 s=\frac{8502741}{10^7},\quad \rho=\frac{33}{40},\quad Y>X_*.
                                                                    \tag{12}
\]
The analytic derivation of (12) from GRH is the existing cubic-log proof. The Laplace estimates above have an independent proof. [Cubic segment theorem, §6](../../lean/ExceptionalSetGRH/SHARPENED_H1.md) · [Published finite verification](https://sweet.ua.pt/tos/bib/4.12.html)

**Short totals.** Write \(Y=X+H\). If \(Y\le X_*\), the count vanishes. Otherwise, \(H\le X/\log X\le X\), so \(X>X_*/2\) and \(L>42\). Then \(Y\le(43/42)X\), which gives \(\rho^2Y\le X\) and \(\sqrt Y\le(85/84)\sqrt X\) by squaring. Also
\[
 \log Y\le L+H/X\le L+1/L\le(1765/1764)L .
\]
The interval \((X,Y]\) lies inside the single segment in (12). In the resulting cubic bound use \(HL\le X\) once. The coefficient is at most
\[
 s\frac{85}{84}\left(\frac{1765}{1764}\right)^3
 =\frac{706463093074141}{819695407104000}<\frac{431}{500}.
\]
This is a saving for the specified width range obtained from the factor \(X/H\). For \(H\le X^{91/100}\), the finite case still applies when \(Y\le X_*\). Otherwise \(L>42\). Since \(e^{0.09\cdot42}>42\) and \(e^{0.09L}/L\) increases there, \(H\le X/L\). An estimate for all \(H\le X\) would in particular control \(E(2X)-E(X)\) at \(H=X\). Summing the dyadic bounds would give the global squared-log order.

**Finite global horizons.** Put \(\Delta=2\log(40/33),\ L_*=\log X_*,\ L_m=L_*+m\Delta\). For \(X\) in the \(k\)-th block above \(X_*\), \(k\le m\), apply (12) at \(X,\rho^2X,\ldots,\rho^{2(k-1)}X\) and use the finite verification at the bottom. Dividing by \(\sqrt X L^2\), the upper bound is \(s\sum_{j<k}\rho^j(L-j\Delta)^3/L^2\). Each term increases with \(L\) on \(L>j\Delta\), since its derivative apart from the positive fixed factor is \((L-j\Delta)^2(L+2j\Delta)/L^3\). Passing to \(L_m\) and adding the remaining nonnegative terms gives
\[
 E(X)\le B_m\sqrt X\log^2 X,\qquad
 B_m=s\sum_{j=0}^{m-1}\rho^j
       \frac{(L_*+(m-j)\Delta)^3}{(L_*+m\Delta)^2},
 \qquad 4\le X\le X_*(40/33)^{2m}.                              \tag{13}
\]
The sequence increases strictly because the old terms increase and the new term is positive. It grows without bound because the \(j=0\) term alone is \(sL_m\). Solving the finite cutoff optimization in (13) gives the following horizons.

| Strict cap on \(B_m\) | Largest number of whole blocks | Certified coefficient on that horizon |
|---:|---:|---:|
| 20 | 0 | 0 through the verified cutoff |
| 50 | 1 | \(36.746780284\) |
| 208 | 16 | \(207.181610885\) |

For the last row \(X_{\max}=4\cdot10^{18}(40/33)^{32}>1.88\cdot10^{21}\). At \(m=17\), \(B_{17}>210.25\). A failed cap means only that (13) exceeds it. For any hypothetical global coefficient \(C\), comparison of the two bare squared- and cubic-log right sides is strictly favorable precisely when \(C<4.859\log X\). At \(X_*\) the latter value lies in \([208.124701704,208.124701705]\). Below the finite cutoff both bounds can instead use the exact answer zero.

The Lean transfer for 16 blocks uses the slightly wider rational brackets \(L\le A=48.988727,\ \Delta\ge d=0.38474378\). After \(j\) steps the square root contracts by \(\rho^j\). The remaining logarithm is at most \((1-jd/A)L\), by induction from \(dL/A\le d\). Before the finite cutoff it is positive. Therefore each normalized increment costs at most \(sA\,\rho^j(1-jd/A)^3\). After the finite cutoff it costs zero. The sum of these 16 rational budgets is less than \(207.182\). The package proves this transfer for every real cutoff on the stated horizon, with (12), the finite input and the elementary scale laws explicit in its signature.

**Centered narrow widths.** Put \(n=\lfloor X\rfloor\). The number of possible midpoints in \((X/2,X]\) is \(n-\lfloor n/2\rfloor\). For \(n\ge4\) this is at most \(3n/5\), using parity (the smallest odd case is 5). For \(0<H\le\sqrt X L^2\) this gives \(H E_{\rm cent}(X;H)\le (3/5)X^{3/2}L^2\). This bound uses no distribution of primes. Conversely, any centered estimate on the full baseline width range would include \(H=X/4\) for all sufficiently large \(X\). Since each unrestricted exception in \((X,2X]\) is centered-exceptional, the dyadic block would then contribute at most \(4C_2\sqrt X L^2\). Summing those blocks gives the global squared-log order. [Existing centered theorem and its width range](../../lean/ShortIntervalGoldbach/SHORT_INTERVAL_GRH.md)

## 6. Verification and scope of formalization

The [exact optimizer](explicit_log2_grh_lab.py) rebuilds [results.json](results.json) with integers and rational fractions. It uses range reduction by powers of two for \(\log x\). On \(1\le x\le2\), use \(u=(x-1)/(x+1)\) and the first \(n=27\) terms of \(2\sum u^{2j+1}/(2j+1)\). The positive tail is bounded by \(2u^{2n+1}/[(2n+1)(1-u^2)]\). Exponential bounds use Taylor terms through degree 28 and a geometric majorant for the remaining term ratios. The Machin identity with alternating-series endpoints bounds \(\pi\). For (13), evaluate every numerator with lower (upper) logarithm endpoints and divide by the squared upper (lower) denominator. All rounding is outwards. The unbounded target constants are null in the JSON.

The [standalone Lean module](../../lean/ExplicitLogSquaredGRH1Plus1/ExplicitLogSquaredGRH1Plus1.lean) uses Lean 4.36.0 and Std. Its finite convolution proof specializes to the Laplace exponential using its addition law. Prime-indicator convolution positivity is equivalent to two natural primes adding to the target. It proves finite Bessel by successive orthogonal projections. Two real coordinates represent a complex coefficient. The block-divisor theorem interchanges the actual half-open block with a finite list of divisors and uses the exact endpoint floor difference. The geometric summation retains the factor \(1-\rho^m\). Other kernel proofs cover the scalar moment example, rational budgets, the first finite global block, the restricted short-total transfer, and the elementary centered estimate.

The logarithm, root and floor in the real-cutoff transfers have their stated elementary laws as parameters. The transfers take the upstream **cubic** segment estimate and finite verification as named inputs. The 16-block transfer also uses the logarithm law for products and two fixed endpoint-log inequalities certified in Python. Both the finite summation and its rational rounding to \(207.182\) are kernel-checked. The complex-analytic estimates, published numerical verification and prime-product sieve are outside the Lean proof. The axiom audit covers every public theorem. The three package checks and the read-only verifier can be reproduced with the commands below from the indicated directories.

~~~sh
# lean/ExplicitLogSquaredGRH1Plus1
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh ExplicitLogSquaredGRH1Plus1
# tracks/wave19_1plus1_explicit_log2_grh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 explicit_log2_grh_lab.py --verify
~~~
