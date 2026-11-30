# Two explicit bounds for exceptions to binary Goldbach

Let \(E(x)\) count the even integers \(4\le n\le x\) for which there are no primes \(p,q\) with \(p+q=n\). The primes may coincide. Put \(E(x,h)=E_{\rm tot}(x,h)=E(x+h)-E(x)\). Endpoints and lengths are real, logarithms are natural, and GRH refers to all primitive Dirichlet \(L\)-functions, including the Riemann zeta function.

**Theorem 1.** Under GRH and the published verification through \(x_*=4\cdot10^{18}\), for every \(x\ge4\),
\[
                  E(x)\le {2\over3}\sqrt x\log^3x .
\]

**Theorem 2.** Under GRH, for every \(x\ge4\) and \(1\le h\le x\),
\[
                  E(x,h)\le 60\,000\,000\,000\,000\sqrt h\log^3 x .
\]
The large coefficient in Theorem 2 comes from an explicit local second moment. The finite verification is unnecessary for this theorem. No pair-correlation hypothesis enters either proof. These are manuscript results. Section 11 specifies exactly what the companion Lean package checks.

The main saving in Theorem 1 is in the order of the character sum and the explicit formula. We majorize the absolute Gauss coefficients by a common ceiling **before** applying the explicit formula to the average of zero measures. The prime terms of that average have a favorable sign for a specific hyperbolic secant test. Theorem 2 instead keeps the low zeros together inside a local Plancherel integral. Taking their absolute values first would lose the dependence on the window length.

## 1. The two historical corrections

The original paper is by J. Kaczorowski, A. Perelli and J. Pintz, *Monatshefte für Mathematik* **116** (1993), 275–282. Its corollary concerns exceptional **totals** in \((x,x+h]\), with \(h\le x\) and \(h/\log^6 x\to\infty\). The power in the count is three. The publisher provides the original statement. Its online rendering corrupts the infinity symbol. Languasco's account on p. 327 gives the asymptotic condition. The 1993 source available for this audit was the publisher's abstract and bibliographic record, not its subscription-only proof pages. The two corrections below were checked against their full texts. [1993 paper](https://link.springer.com/article/10.1007/BF01301533) · [Languasco, p. 327](https://seminariomatematico.polito.it/rendiconti/cartaceo/53-4/325.pdf)

* The 1995 corrigendum replaces the beginning of §3 on p. 281, at (18). The sharp interval estimate there loses a factor \(\log h\). Goldston's replacement majorizes its indicator by \((2m-|k|)_+/m\). Its Fourier transform is nonnegative and decays quadratically away from zero. Local intervals then carry summable inverse-square weights. Section 9 below proves a numerical form of this argument. [Corrigendum, pp. 215–216](https://link.springer.com/content/pdf/10.1007/BF01293671.pdf)
* Languasco and Perelli identify a separate error in KPP Lemma 1 at (7). Applying Gallagher's lemma to the sharply truncated sum also clips the summation interval at both endpoints. The two endpoint integrals do not allow the stated Saffari–Vaughan smoothing. The general bound in that lemma loses two powers, from \(L^2\) to \(L^4\). Their §5 uses an exponentially weighted generating function. Equation (25) recovers a single-character arc integral of order \(NL^2/(qQ)\) for \(q\le Q\le N\). Equation (26) controls the squared **corrected** coefficient discrepancy, including its auxiliary term \(F\), by \(O(\sqrt h\,N^2 L^3)\). The full correction restores the cubic logarithm under GRH. Their pair-correlation condition belongs to their stronger, separate results. None of these displayed big-O estimates supplies the coefficient in Theorem 2. [Languasco–Perelli, pp. 359–360](https://www.research.unipd.it/retrieve/e14fb267-6015-3de1-e053-1705fe0ac030/%5B3%5D.pdf)

We give an independent compact-weight version of the signed local estimate. This also avoids a uniform approximation of the *full* singular series at small Farey cutoffs.

## 2. Arithmetic and Fourier conventions

Write \(e(t)=e^{2\pi it}\). The circle has mass one, and \(\widehat F(k)=\int F(\alpha)e(-k\alpha)d\alpha\). For either weight \(f\) below write \(S(\alpha)=\sum\Lambda(n)f(n)e(n\alpha)\), \(V(\beta)=\int_0^\infty f(x)e(x\beta)dx\). On a symmetric, disjoint core about a reduced \(a/q\) put \(M=\mu(q)V(\beta)/\varphi(q)\), and set \(M=0\) elsewhere. With \(c_q(k)=\sum_a^*e(ak/q)\), set \(A_q=\mu^2(q)c_q(k)/\varphi(q)^2\). The real-line contribution to \(\widehat{M^2}(k)\) from a completed core is \(A_q(f*f)(k)\). This follows by first summing in \(a\), then Fourier inversion. Both transforms used below have integrable squares.

For even \(k\), factor each squarefree \(q=dj\) uniquely with \(d\mid\operatorname{rad}(k)\) and \((j,k)=1\). The Ramanujan sum at a prime is \(p-1\) if \(p\mid k\), and \(-1\) otherwise. Hence
\[
 A_{dj}=\frac1{\varphi(d)}\frac{\mu(j)}{\varphi(j)^2}.
\]
Here and in the inner sums below, \(j\) is squarefree and odd. Write \(P=\prod_{p>2}(1+(p-1)^{-2})\). Separating 3 and bounding the remaining sum by \(\tfrac14\sum_{k\ge2}k^{-2}\le3/16\) gives \(P\le(5/4)e^{3/16}<8/5\). Thus every nonempty initial inner signed sum (starting at 1) is at least \(2-P>2/5\), and its sum of moduli is at most \(8/5\). For the half moment, \(\sqrt{2k+1}\le(7/4)\sqrt k\) and \(\sum_{k\ge1}k^{-3/2}\le3\) give
\[
 \prod_{p>2}(1+\sqrt p/(p-1)^2)\le e^{21/16}<4.
\]
Consequently the inner tail after \(j>z\) has absolute sum at most \(4/\sqrt z\). The infinite inner signed sum is at least \(C_2=\prod_{p>2}(1-(p-1)^{-2})\), since omitting primes dividing \(k\) increases the product. In particular the full singular series is at least \(2C_2\). Multiplying odd-prime factors through 2047 with downward rounding at each step on scale \(10^{10}\), starting from 2, gives numerator 13203987106. Beyond that cutoff the sum of deficits is at most \(\tfrac14\int_{1023}^{\infty}t^{-2}dt=1/4092\). The product is at least one minus the sum of its deficits. This proves \(2C_2>33/25\).

An entirely discrete version of the tail calculation will be useful for the certificate. For \(i\ge1023\), the deficit at \(p=2i+3\) is at most \(1/[4(i+1)^2]\), including when \(p\) is composite. This is at most \(1/(4i)-1/(4(i+1))\). Every finite tail therefore has product at least \(1-1/4092\). The exact rounded prefix times this bound is \(27008755625323/20460000000000>1.32001\). This leaves strict slack above \(33/25\) after taking the limit.

Finally \(q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)\). The product \(\prod_p(1+1/(p(p-1)))\le(7/4)e^{3/16}<9/4\). Summing the divisor identity, first directly and then after division by \(q\), gives
\[
 \sum_{q\le t}q/\varphi(q)\le9t/4,\qquad
 \sum_{q\le t}1/\varphi(q)\le(9/4)(1+\log t).
 \tag{1}
\]
For \(q\ge2\) with \(m\) prime divisors, they are at least 2 and then \(2j-1\) for the \(j\)-th, \(j\ge2\). Squaring the factors and telescoping via \(((2j-1)/(2j-2))^2\le(2j-1)/(2j-3)\) gives \((q/\varphi(q))^2\le 8\log q/\log 2\). Also \(\sqrt q/\varphi(q)\le\sqrt2\) by multiplication over prime powers.

## 3. A positive Fourier test for the average zero measure

Take \(Y\ge Y_0=2\cdot10^{18}\), \(L=\log Y\), \(z=Y^{-1}-2\pi i\beta\), \(v=2\pi Y\beta\), \(W=\sqrt{1+v^2}\), \(\theta=\arctan v\). We use \(L>42\), \(\sqrt Y\ge 1.4\cdot10^9\) and \(Y^{1/4}\ge37000\). For a zero \(1/2+i\gamma\), Gamma reflection gives
\[
 |\Gamma(1/2+i\gamma)z^{-1/2-i\gamma}|
   =\sqrt{\pi Y/W}\,e^{-\theta\gamma}/\sqrt{\cosh\pi\gamma}.
\]
Put \(a=5/7\), \(b=1-a\), \(s(t)=\operatorname{sech}(\pi t/2)\),
\[
 h(t)=e^{-\theta t}(a s(t)+b s(t)^3),\qquad
 D=a+\tfrac b2(1-4\theta^2/\pi^2),\quad D_0=6/7 .
\]
The factor after the square root is bounded by \(h(\gamma)\). Indeed \(1/\sqrt{\cosh\pi t}=s(t)/\sqrt{2-s(t)^2}\). The convex function \((2-x)^{-1/2}\) lies below its endpoint chord on \([0,1]\), and \(a\ge1/\sqrt2\).

In angular Fourier units \(\mathcal Fh(u)=\int h(t)e^{-iut}dt\), with \(w=u-i\theta\),
\[
 \mathcal Fh(u)=\frac{2}{\cosh w}
       \left[a+\frac b2\left(1+4w^2/\pi^2\right)\right],
 \qquad \int h=2DW .                                               \tag{2}
\]
For completeness, put \(y=e^{\pi t}\) in the transform of \(s(t)\). The beta integral \(\int_0^\infty y^{v-1}/(1+y)dy=\pi/\sin(\pi v)\) gives \(2/\cosh u\). The identity \(s''=(\pi/2)^2(s-2s^3)\) gives the cubic transform. Exponential decay permits the shift to \(w\). The real part of (2) is nonnegative for every real \(u\). The bracket has positive real part and imaginary part proportional to \(-u\theta\). The imaginary part of \(1/\cosh w\) has the sign of \(u\theta\). Its real part is positive.

Here is the explicit-formula normalization. For a primitive character of conductor \(d\) and parity \(\epsilon\), the sum of \(h(\gamma)\) over all nontrivial zeros with multiplicity is
\[
 \delta_d[h(i/2)+h(-i/2)]+\frac1{2\pi}\int h(t)
  \left[\log(d/\pi)+\Re\psi((1/2+\epsilon+it)/2)\right]dt
 -\frac1\pi\Re\sum_{n\ge2}\frac{\Lambda(n)\chi(n)}{\sqrt n}
             \mathcal Fh(\log n).                                    \tag{3}
\]
Here \(\delta_d=1\) for the zeta function only. Choosing the opposite Fourier convention conjugates the transform in the prime term and gives the same sign argument below. One derivation integrates the logarithmic derivative of \((d/\pi)^{(s+\epsilon)/2}\Gamma((s+\epsilon)/2)L(s,\chi)\) against \(h((s-1/2)/i)\) on \(\Re s=5/4,-1/4\). The test is analytic for \(|\Im t|<1\). The functional equation reflects the left line into the conjugate character on the right. Moving the gamma integrals to the center gives the real digamma integral. On the right line the Euler series converges absolutely and shifting each test integral to the real axis gives the prime term. The completed zeta poles at 0 and 1 give the first term. On any closed substrip used here the test decreases exponentially for fixed \(|\theta|<\pi/2\). Equation (2) gives \(O_\theta((1+u^2)e^{-|u|})\) for its transform. These estimates justify the shifts and the prime series. Admissible horizontal heights are detailed in §5. [Dirichlet functional equation](https://dlmf.nist.gov/25.15) · [Guinand–Weil formula for primitive characters](https://ntnuopen.ntnu.no/ntnu-xmlui/bitstream/handle/11250/3117518/ChirreSimonicHagenBoundsForDirichletLfunctions_Reviewed.pdf?sequence=1)

Average (3) over **all** characters modulo \(q\), using their inducing primitive characters \(\chi^*\) in the formula. For a prime power \(p^j\), write \(q=p^e m\), \((p,m)=1\). If \(e>0\), a nonprincipal local component modulo \(p^e\) gives \(\chi^*(p^j)=0\). Among the remaining characters the sum of the values is \(\varphi(m)\mathbf1_{p^j\equiv1\pmod m}\), by orthogonality. The same formula holds for \(e=0\). The mean is real and nonnegative, also when \(m=1\). Thus the entire prime term in the average is nonpositive. Only one character contributes a pole, of modulus at most \(2\sqrt2(2-a)<4\) before dividing by \(\varphi(q)\).

For \(\Re w=x\ge 1/2\) we use \(\Re\psi(w)\le\log|w|\). Integrate the trapezoid error for \(1/(w+t)\) over unit intervals in the digamma series. It gives \(|\psi(w)-\log w+1/(2w)|\le\tfrac14\int_0^\infty|w+t|^{-3}dt=1/[4|w|(|w|+x)]\le1/(4|w|^2)\). The real part of \(1/(2w)\) dominates the error. For \(x=1/4\), shift once by the recurrence and drop the negative real part of \(-1/w\). For both parities this bounds the digamma term by \(\log((5/2+|t|)/2)\). Set \(\delta=\pi/2-|\theta|\). Since \(h(t)\le2e^{-\pi |t|/2-\theta t}\), \(\delta\ge\sin\delta=1/W\) and \(D\ge a\),
\[
 \frac{\int |t| h(t)dt}{\int h} \le
 \frac{\delta^{-2}+(\pi/2+|\theta|)^{-2}}{aW}
 \le\frac{1+4/\pi^2}{a} W\le2W .
\]
Jensen's inequality for the logarithm bounds the archimedean bracket, after averaging against \(h\), by \(\log(qW(9/2)/(2\pi))\).

The anisotropy in (2) matters for the rational approximation. With \(u=v^2/(1+v^2)\) and \(c=2b/(\pi^2D_0)\), we have \(D/D_0\le 1-cu\) since \(|\theta|\ge|\sin\theta|\). Convexity gives \((1-cu)^4\le 1-u+(1-c)^4u\). With \(\lambda=7/8\), \((1-c)^2\le\lambda\), so
\[
 D^2 W\le D_0^2\sqrt{1+\lambda^2v^2}.                              \tag{4}
\]
All finite bounds in this proof are rounded outwards. In particular the verifier bounds \(\pi\) by the alternating arctangent series in Machin's identity.

## 4. Global rational arcs and amplitudes

Take \(f(n)=e^{-n/Y}\), so \(V=1/z\). On the units modulo \(q\), expand \(e(an/q)\) in characters. The coefficients have magnitudes \(|\tau(\chi)|/\varphi(q)\) and squared magnitudes summing to one. The principal coefficient is \(\mu(q)/\varphi(q)\). Each Gauss sum has magnitude at most \(\sqrt q\): for a primitive character modulo \(d\) the magnitude is \(\sqrt d\) by character orthogonality and Parseval. For an induced character, insertion of the unit condition by Möbius inversion gives its primitive Gauss sum times \(\mu(q/d)\chi^*(q/d)\), up to conjugation. Only the term with complementary modulus \(d\) survives the additive complete sum. These facts hold for \(q=1\).

Use the two-dimensional lattice \((q,2\pi\lambda Y(q\alpha-a))\), \((q,a)\in\mathbb Z^2\). A shortest vector of length \(l\) satisfies \(l^2\le 2\det/\sqrt3\). Indeed it is primitive and extends to a basis. Reduce the projection of the other basis vector to length at most \(l/2\); its perpendicular component is then at least \(\sqrt3\,l/2\). Here a vector with \(q=0\) is too long. Changing sign gives a reduced rational with
\[
 q\sqrt{1+\lambda^2v^2}\le2.52\sqrt Y .
\]
Use a separate rational on the core. Put \(h_0=1/100, u_0=2/125, T=\lfloor h_0\sqrt Y\rfloor\); the cores have \(q\le T\), \(|\beta|\le u_0/(q\sqrt Y)\). They are disjoint since \(2h_0u_0<1\). On a core its own bound is \(q\sqrt{1+\lambda^2v^2}\le0.089\sqrt Y\). Both choices have \(qW\le2.88\sqrt Y\). Consequently the archimedean average in (3), divided by \(\int h\), before its factor \(1/(2\pi)\), costs at most \(L/2+3/4\).

The individual zero sums enter with absolute Gauss coefficients. Replacing each by \(\sqrt q/\varphi(q)\) is legal because each sum of \(h(\gamma)\) is nonnegative. Applying (2)–(4) shows that the contribution apart from the pole, in units \(Y^{3/4}L\), is at most
\[
 \frac{D_0}{\sqrt\pi}\sqrt{Q}\left(\frac12+\frac{3}{4L}\right),
 \qquad Q=2.52\ \hbox{or}\ 0.089.                                 \tag{5}
\]
Specifically the preceding bound for the sum including the pole is
\(\sqrt{\pi Y/W}\sqrt q[4/\varphi(q)+(DW/\pi)(L/2+3/4)]\).
The pole costs at most \(16/(Y^{1/4}L)\) in the same units.

For the other remainders use §5. The deletion of Euler factors at primes dividing \(q\), or the restoration of nonunits, each costs at most \(2L^2\) before the respective character coefficient. For each such prime the powers below \(Y\) cost at most \(L\); the later powers cost at most \(\log p\sum_{k\ge0}e^{-(k+1)}<\log p\), by geometric growth of their arguments. Use \(q\le2.52\sqrt Y\le Y\) and \(\omega(q)\le L/\log2\). In (7) below, \(W/Y\le2.88/\sqrt Y\), \(|\operatorname{Log}z|\le L+2\), \(q(3+1+|v|)\le14\sqrt Y\), and \(1+|v|\le4.1\sqrt Y\). The two bracketed factors in (7) are at most \(L\). Thus (7) costs at most \(4L^2\). The sum of the absolute coefficients is at most \(\sqrt{\varphi(q)}\le2Y^{1/4}\) by Cauchy–Schwarz. All costs including the pole, beyond (5), are at most \(16/(Y^{1/4}L)+20L/\sqrt Y<0.00002\); \(L/\sqrt Y\) decreases on this range.

Outside the cores the residual principal term must also be charged. If \(q>T\), use \(|V|\le Y\); otherwise use \(|V|\le1/(2\pi|\beta|)\) and \(|\beta|>u_0/(q\sqrt Y)\). From §2, \((q/\varphi(q))/L\le 2/5\) for \(q\le2.52\sqrt Y\), with \(q=1\) immediate. The extra normalized cost is at most \((2/5)\max(1/h_0,1/(2\pi u_0))/37000\). Adding these positive margins to (5) gives
\[
 \frac{|S-M|}{Y^{3/4}L}\le
 \begin{cases}19/250 &\text{on a core},\\ 2/5 &\text{outside}.\end{cases}       \tag{6}
\]

## 5. Explicit-formula remainders used in the proof

Here are details of the shifts and the numerical inputs. Write \(\epsilon\) for parity, \(d\) for primitive conductor and \(\delta_d=\mathbf1_{d=1}\). Under GRH, with \(s=\sigma+it\) and \(\eta=\sigma-1/2>0\), the completed logarithmic derivative gives
\[
 \sum_\gamma\frac{\eta}{\eta^2+(t-\gamma)^2}
 =\delta_d\Re(1/s+1/(s-1))+\tfrac12\log(d/\pi)
   +\tfrac12\Re\psi((s+\epsilon)/2)+\Re(L'/L)(s,\chi).
\]
This follows by removing the central power in the order-one Hadamard product centered at \(1/2\). The functional equation gives zero real part for the remaining linear logarithmic derivative there. Each other zero contributes the displayed Poisson kernel. This reasoning includes complex characters without requiring symmetry of an individual multiset of ordinates.

At \(s=2+i(j+1/2)\) each zero in the closed interval \([j,j+1]\) contributes at least \(3/5\). The pole costs at most \(3/2\), the Euler series at most \(\sum_{n\ge2}n^{-3/2}\le2\), and the digamma estimate in §3 applies. In particular there are at most \(8+\log(d(|j|+4))\) zeros in that unit interval. This also bounds a half-open unit cell with either choice of included endpoint. At real \(s=3/2\), \(|L'/L|\le-\zeta'/\zeta(3/2)\le7/4\). Integral comparison from 2 gives \(\sqrt2\sum_{n\ge2}(\log n)n^{-3/2}\le4+(5/2)\log2\) and \(\sqrt2\sum_{n\ge1}n^{-3/2}\ge2+\sqrt2\). For \(d>1\) the Poisson sum \(P=\sum(1+\gamma^2)^{-1}\le2+\tfrac12\log d\). For zeta it is at most \(8/3\), using \(\zeta'/\zeta<0\) and \(\psi(3/4)\le\log(3/4)\).

For \(U=1+|v|\), Mellin inversion gives
\[
 \sum_{n\ge1}\Lambda(n)\chi(n)e^{-nz}
 =\delta_d/z-\sum_\rho\Gamma(\rho)z^{-\rho}+R,\qquad
 |R|\le 8+\tfrac32\log d+|\operatorname{Log}z|
  +\sqrt{|z|}[13+\log(d(3+U))](3+\log U).                         \tag{7}
\]
Integrate \((-L'/L)(s)\Gamma(s)z^{-s}\) with measure \(ds/(2\pi i)\) from the line 2 to \(-1/2\). On the first line the Euler series converges absolutely. Rotating the gamma integral gives Mellin inversion for \(\Re z>0\). Besides the pole and the nontrivial zeros there is a residue at 0. For odd nonprincipal characters it is \(\log(d/(2\pi))-\gamma_E+(L'/L)(1,\bar\chi)\); for even nonprincipal characters it is \(\log(d/(2\pi))+(L'/L)(1,\bar\chi)+\operatorname{Log}z\). These follow by expanding the digammas in the functional equation and \(\Gamma(s)z^{-s}=s^{-1}-\gamma_E-\operatorname{Log}z+O(s)\). For zeta it is \(-\log(2\pi)\). In the nonprincipal case the difference of completed logarithmic derivatives at 1 and 3/2 costs at most \(P\), because for each zero its modulus is at most \(1/(1+\gamma^2)\). The digamma difference after its factor \(1/2\) costs at most \(6/8\), from \(\psi'(x)\le6\) for \(x\ge1/2\) by its series. Thus \(|(L'/L)(1,\bar\chi)|\le9/2+(\log d)/2\).

For \(\Re w>0\), the series
\(\psi(w)=-\gamma_E-1/w+\sum_{j\ge1}w/[j(j+w)]\) gives \(|\psi(w)|\le3+1/|w|+\log(1+|w|)\) by splitting at \(\lceil |w|\rceil\). The functional equation on the new line, shifting the gamma argument with negative real part by one, gives \(|L'/L(-1/2+it)|\le13+\log(d(3+|t|))\): the two digamma moduli are at most \(11+\log(3+|t|)\) and \(7+\log(3+|t|)\), and each carries a half. Gamma recurrence and reflection give \(|\Gamma(-1/2+it)|\le\sqrt{2\pi}e^{-\pi|t|/2}/\sqrt{1/4+t^2}\). Since \(\pi/2-|\theta|\ge1/U\) (integrate \((1+t^2)^{-1}\) from \(|v|\) or use its derivative against \(1/(1+|v|)\)), split the positive-height integral at 1 and \(U\). With \(J=13+\log(d(3+U))\), the three contributions cost \(2J,J\log U,J\). For the last use \((J+\log r)/r\le J\) after \(t=Ur\). The prefactor including both signs is \(\sqrt{2\pi}/\pi<1\). This proves (7).

For the horizontal integrals in both contour arguments choose heights from consecutive positive and negative unit intervals, at distance \(\gg_d(1+\log(|t|+3))^{-1}\) from the ordinates. This follows by deleting intervals about the zeros in the three adjoining unit intervals using the unit count just proved. On bounded vertical strips at these heights the completed logarithmic derivative grows at most polynomially: subtract its value at 3/2 in the canonical product, bound the \(O_d(T\log(T+3))\) zeros up to height \(2T+4\) by their inverse separation times \(O(T+1)\), and bound the rest by \(O(T+1)\sum(1+\gamma^2)^{-1}\). Recurrence controls the gamma logarithmic derivative. The test in (3) decreases exponentially there. For (7) rotate Euler's integral for \(\Gamma(s+1)\) by a fixed angle strictly between \(|\arg z|\) and \(\pi/2\) with sign chosen for the height, and divide by \(s\). This gives exponential decay even after multiplication by \(z^{-s}\). The horizontal integrals therefore tend to zero. For the unit count and density arguments the chosen heights may depend on the fixed character.

At \(z=1/t\), \(d=1\), \(t\ge10^{18}\), \(\sqrt{\cosh\pi u}\ge1+u^2\) by the constant, quadratic and quartic Taylor terms. The absolute zero sum is then at most \(\sqrt{\pi t}(8/3)<6\sqrt t\), and (7) costs at most \(10+2\log t\). Consequently
\[
                  \sum\Lambda(n)e^{-n/t}\le1.001t.                   \tag{8}
\]
The relative errors decrease from the stated endpoint. [Gamma identities](https://dlmf.nist.gov/5.4) · [Prior Laplace computation, §§2–3](../wave19_1plus1_explicit_log2_grh/THEOREMS.md)

## 6. Global mass, the Fourier gap, and descent

Set \(B=37/20\). For \(BY/4<k\le BY\), write \(A=(k/Y)e^{-k/Y}\); at both endpoints of \([B/4,B]\) this function exceeds \(0.29\), and its only interior critical point is a maximum. Since the exponential is multiplicative in an additive convolution, the continuous main coefficient is exactly \(YA\). Each pair in \(\widehat{S^2}(k)\) likewise carries a single factor \(e^{-k/Y}\).

For \(q\le T\), write \(J_q\) for the core Fourier integral of \(V^2\), divided by \(Y\), without its Ramanujan coefficient. It is real by reflection. Extending to the whole line costs
\[
 |J_q-A|\le q/(2\pi^2 u_0\sqrt Y).
\]
Indeed \(|V|\le1/(2\pi|\beta|)\), and both tails begin at \(u_0/(q\sqrt Y)\). Group the resulting signed sum by \(d\) as in §2. Before the positive factor \(1/\varphi(d)\), each group's lower bound is \(A(2/5)-(8/5)h_0/(2\pi^2 u_0)>0\). We may keep just \(d=1,2\). For each of these the truncated inner sum is at least \(C_2-4\sqrt{d/T}\). Its total arc-extension error is at most
\[
 \frac{d}{2\pi^2 u_0\sqrt Y}
 \sum_{j\le T/d}\frac{j\mu(j)^2}{\varphi(j)^2}
 \le \frac{4\sqrt{dT}}{2\pi^2u_0\sqrt Y}
\]
where the sum is restricted to \((j,k)=1\). Since \(\sqrt T\ge3700\), \(4(1+\sqrt2)<10\), and \(\sqrt{h_0}=1/10\), this proves
\[
 \widehat{M^2}(k)/Y\ \ge 0.29(1.32-10/3700)-\frac{1}{2\pi^2u_0\,37000}.
 \tag{9}
\]
No average assumption on the singular series of exceptional integers was made.

At an exceptional even \(k\) at least one summand in each nonzero Mangoldt pair is a proper prime power. Up to \(t\le 2Y\) their number is bounded by \(\sqrt{2Y}+(\log(2Y)/\log2)(2Y)^{1/3}\le2\sqrt{2Y}\). The last inequality holds at \(Y_0\) and persists since \(t^{1/6}/\log t\) increases here. Count both positions; each pair weighs at most \(\log^2(2Y)\). Thus \(0\le\widehat{S^2}(k)/Y\le4\sqrt{2Y}(L+1)^2/Y<10^{-5}\), using monotonicity of \((L+1)^2e^{-L/2}\). The same estimate holds for any weight between zero and one supported up to \(Y\). From (9) the normalized discrepancy at an exceptional total is at least \(g=0.3819\).

The total squared norm of \(S\) is at most \(0.501YL\). By Parseval use \(\Lambda(n)^2\le(\log n)\Lambda(n)\), \(\log n\le L-1+n/Y\), and \((n/Y)e^{-2n/Y}\le e^{-1}e^{-n/Y}\). Equation (8) at \(Y/2,Y\) now gives the claim, since \(e^{-1}<1/2\). The core model satisfies
\(\|M\|_2^2\le(Y/2)\sum_{q\le T}1/\varphi(q)\le(9/16)YL\), by (1), because \(1+\log T\le L/2\).

Write \(U=2/5,V_c=19/250\). In units \(\sqrt{YL}\), let \(p,t\) be the core norms of \(S,M\), and \(a_0\) the squared outside norm of \(S\) in units \(YL\). Apply Bessel to \(S^2-M^2\), factor it on the core, and use (6). The normalized bound on the sum of squared coefficient errors, in units \(Y^{5/2}L^3\), is
\[
 U^2a_0+V_c^2(p+t)^2
 \le U^2\left[a_0+p^2+\frac{V_c^2}{U^2-V_c^2}t^2\right]
 \le U^2\cdot0.523 .                                                \tag{10}
\]
The first inequality follows by completing a square in \(p\). Each exception costs \(g^2Y^2\). With \(x=BY>x_*\), \(\sqrt B\ge34/25\) and \(L\le\log x\), the exact check
\[
 U^2(0.523)\le g^2(34/25)(17/40)
\]
gives \(E(x)-E(x/4)\le(17/40)\sqrt x\log^3x\). Our scale satisfies \(x_*/B>Y_0\). Descend from the given real \(x\) by successive divisions by four to the first cutoff at most \(x_*\). The endpoint is included in the smaller block. The terminal count vanishes by the published finite verification, and the square roots form a geometric series of sum at most \(2\sqrt x\). This gives the single-block coefficient 17/20. [Oliveira e Silva, Herzog and Pardi](https://doi.org/10.1090/S0025-5718-2013-02787-1)

Relative to the previous all-cutoff proof, that proof already used a lower bound 1.316 for the singular series, optimized its geometric ratio for its trapezoid, and treated core and outside errors separately. Its outer amplitude was 0.4898509 and its descent multiplier was \(1/(1-33/40)\). The exponential coefficient, the sign in (3), and the new segment with ratio four change both the variance and the descent. Replacing 1.316 alone by the twin-prime product would not account for this improvement. [Wave 3, §§3–6](../../lean/ExceptionalSetGRH/SHARPENED_H1.md)

### Using fifteen lower cutoffs in the same spectrum

To prove the sharper stated constant, set \(B=13/8\), \(Y=x/B\) for \(x>x_*\). All the amplitude and mass estimates above hold at this scale. For \(j=15,\ldots,29\), let \(r_j=j/48\). The entries in the second row are integer lower bounds on the discrepancy in units \(Y/1000\) for every exceptional \(r_j^2x<k\le x\).

| \(j\) | 15 | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| \(g_j\) | 178 | 198 | 218 | 239 | 259 | 280 | 300 | 319 | 338 | 356 | 373 | 389 | 404 | 418 | 421 |

Here is an exact way to check every entry. Put \(p(t)=\sum_{i=0}^9(-t)^i/i!\). Taylor's remainder gives \(p(t)\le e^{-t}\) for \(t\ge0\). Take \(t_j=B r_j^2\) and \(a_j=\min(t_jp(t_j),Bp(B))\). Unimodality gives \(A\ge a_j\) throughout that cut. With \(\pi_- = 3.14159\), the following two rational inequalities hold in each column:
\[
 \frac25 a_j\ge \frac{8h_0}{10\pi_-^2u_0},\qquad
 \frac{g_j}{1000}+10^{-5}\le
 a_j(1.32-10/3700)-\frac1{2\pi_-^2u_0\,37000}.
\]
The first right-hand side equals \((8/5)h_0/(2\pi_-^2 u_0)\). Thus all omitted divisor groups are nonnegative as in (9). The second inequality subtracts both the retained groups' lost integral and the proper powers. No validity of (9) outside its original interval is being assumed without checking the new lower endpoint.

Set \(g_{14}=0\), \(d_j=g_j^2-g_{j-1}^2\). For one exceptional total the sum of all active \(d_j\) is at most its squared discrepancy in units \((Y/1000)^2\), since the active indices form an initial segment. The right endpoints of consecutive bands are handled by the strict lower cutoff. Sum over frequencies and use (10) **once**. With \(W_x=\sqrt x\log^3x\), \(\sqrt{13/8}\ge637/500\) and \(10^6 U^2(0.523)\le65700(637/500)\), this gives
\[
             \sum_{j=15}^{29}d_j[E(x)-E(r_j^2x)]\le65700W_x.
\]
The squared gaps increase, so every \(d_j\) is positive. Direct integer summation gives \(\sum d_j=177241\) and \(\sum j d_j=3757844\). If the desired bound holds at each smaller cutoff, \(E(r_j^2x)\le(2/3)r_jW_x\). Substitution proves it at \(x\), because
\[
                  65700\le\frac23\left(177241-\frac{3757844}{48}\right).
\]
The induction applies to all real cutoffs: start with \([4,x_*]\), then prove the assertion on \([4,x_*+n]\) by integer induction. For \(x>x_*\) all fifteen smaller cutoffs exceed 4 and are at most \((3/4)^2x<x-1\). This proves Theorem 1.

## 7. A signed arc mean square from compact support

For the short theorem take \(Y=2x\) and \(L=\log Y\). The analytic case will have \(Y>x_*\). Let \(w\) be the continuous trapezoid with support \([1/16,13/16]\), height one on \([1/8,3/4]\), and linear ramps of slope \(\pm16\). Set \(f(t)=w(t/Y)\). Fix integers \(1\le q\le Q\le\sqrt Y\) and put \(b=1/(qQ)\), \(A=Yb\ge1\). We prove uniformly for every reduced numerator
\[
 \int_{-b}^b |S(a/q+\beta)-\mu(q)V(\beta)/\varphi(q)|^2d\beta
                  \le 3\,000\,000\,Y L^2/Q .                         \tag{11}
\]

For primitive \(\chi\), Mellin inversion of the compact test \(f(t)e(t\beta)\) gives its principal integral, minus the critical-line zero transforms, plus a remainder of modulus less than 32. Here are details covering the nonsmooth corners. First smooth the test in log coordinates with a compact approximate identity. With \(M_g(s)=\int g(t)t^{s-1}dt\), the inversion integral of \(M_g(s)/(s-h)\) on \(\Re s=2\) is \(M_g(h)\) for \(\Re h<2\), since the support lies above 1. This follows from the Laplace integral for \(1/(s-h)\) and Fourier inversion in \(\log t\). Insert the genus-one logarithmic derivative and the digamma series on this line. The subtracted constants integrate to \(g(1)=0\). One may subtract the value of each logarithmic derivative at 2 first: the zero terms then have denominators \((s-\rho)(2-\rho)\), and the digamma terms have the analogous absolutely summable difference. For fixed height \(t\), splitting at \(2|t|+4\) and using the unit count of §5 bounds their sums by a polynomial in \(|t|+2\), so rapid decrease justifies integration. The remaining elementary terms give
\[
 \sum_n\Lambda(n)\chi(n)g(n)
 =\delta_d M_g(1)-\sum_\rho M_g(\rho)+\delta_d M_g(0)
                -\sum_{j\ge0}M_g(-\epsilon-2j).
\]
The last terms have total absolute value bounded by \(2\int_{Y/16}^{Y}dt/(t-1)<32\): use \(t^{-1}/(1-t^{-2})\le1/(t-1)\) for \(t>1\). In the limit the supports stay a positive distance from 1; for fixed \(Y,\beta\), the log-coordinate second derivatives have uniformly bounded total variation as measures. Two integrations by parts and the unit count give summable domination for the nontrivial zeros. The trivial terms converge geometrically. This proves the formula for the stated trapezoid.

Put \(T=\lceil32A\rceil\). A unit integer cell meeting \([-T,T]\) has at most \(2L\) zeros by §5, since \(d(T+6)\le39Y\) for \(d\le q\). Thus there are at most \(6TL\) low zeros. For a fixed low \(\gamma\), in each unit cell at distance \([j,j+1)\) on each side there are at most \(4L\) low zeros, by covering with two integer cells (intersect with the low range first). Since \(\sum_{j\ge0}(1+j^2)^{-1}\le3\),
\[
       \sum_{|\gamma'|\le T}(1+(\gamma-\gamma')^2)^{-1}\le24L.
\]
Keep the low sum signed. Full real-line Plancherel in \(\beta\) bounds its restricted squared norm by
\[
 \int w(e^v)^2\left|\sum_{|\gamma|\le T}Y^{i\gamma}e^{i\gamma v}\right|^2dv
 \le 64(24L)(6TL)\le 552^2 A L^2 .
\]
The inverse-transform amplitude was \(f(t)t^{-1/2}\); squaring cancels the dilation in \(dt/t\). For the inequality use \(w(e^v)^2\le32e^{-|v|}\), supported originally on \([-3,0]\), and the transform \(2/(1+u^2)\) of \(e^{-|v|}\). Multiplicities are included in both sums.

For a high zero the integral divided by \(\sqrt Y\), up to a unit phase, is \(\int b_0(v)e^{i\Phi(v)}dv\), with \(b_0=e^{v/2}w(e^v)\), \(\Phi=\gamma v+2\pi\beta Ye^v\). On its support \(|\Phi'|\ge|\gamma|/2\), \(|\Phi''|,|\Phi'''|\le |\gamma|/2\). We have \(\|b_0\|_1\le3,\|b_0'\|_1\le51,\|b_0''\|_{\mathrm{TV}}\le164\). Indeed the ordinary second derivative off the corners is \(\sqrt s(w/4+2s w')\), \(s=e^v\), bounded by 33; the four jumps of the first derivative cost at most 64. Two integrations by parts including the jumps cost at most
\[
 (4\cdot164+12\cdot51+16\cdot3)/\gamma^2\le 2000/\gamma^2.
\]
This bound is uniform throughout \(|\beta|\le b\). For integer \(j\ge T\) a unit cell on each side of height \(j\) contains at most \(2L+\log(j/T)\) zeros, using \(d(j+6)\le d(T+6)j/T\). The sum over one side of these bounds divided by \(j^2\) is at most \(5L/T\), by the initial term and the integral of this decreasing majorant. Thus the high zero sum is bounded by \(20000\sqrt Y L/T\). Its local norm is at most \(884\sqrt{Yb}\,L\), since \(T\ge32\).

Use the character expansion of §4 and Minkowski's inequality. Its absolute coefficients sum to at most \(\sqrt q\). Each deletion of imprimitive powers and each nonunit correction costs at most \(2L^2\) before its coefficient, because the support ends below \(Y\). The compact remainder and these corrections cost together at most \(10\sqrt q L^2\) pointwise, or \(20\sqrt{qYb}L\) in local norm since \(L^2\le Y\). The low and high pieces together with that remainder cost at most \((552+884+20)\sqrt{qYb}L\). Squaring and using \(qb=1/Q\) proves (11).

## 8. A short-window main term without a divisor-function loss

Assume \(h\ge1024\), and put \(Q=\lfloor\sqrt h/16\rfloor\). Then \(\sqrt h/32\le Q\le\sqrt Y/16\). Use the symmetric cores \(|\beta|\le1/(2qQ)\) for all \(q\le Q\). Distinct reduced fractions have spacing at least \(1/(qq')\); these cores have disjoint interiors. The compact transform has \(|V(\beta)|\le1/(\pi|\beta|)\) by integration by parts and total variation two. Completing to the real line costs at most \(4qQ/\pi^2\) per denominator before its Ramanujan coefficient. Using \(|c_q(k)|\le\varphi(q)\) and (1), the entire error is at most \((9/\pi^2)Q^2\le Y/256\).

For every even \(k\in(x,x+h]\), \(k/Y\in[1/2,1]\). The intersection of the plateau \([1/8,3/4]\) with its reflection about \(k/(2Y)\) has length at least \(1/4\), as is seen at the two endpoints and by its piecewise linear tent shape. Thus \((f*f)(k)\ge Y/4\). The truncation \(\sum_{q\le Q}A_q\) is at least \(2/5\) for **every** such \(k\): retain the \(d=1\) group in §2, all others being nonnegative. This step needs no inequality comparing \(Q\) with a power of \(k\). Together with the proper-power bound from §6,
\[
         \Re\big[\widehat{M^2}(k)-\widehat{S^2}(k)\big]/Y\ge 9/100
                    \qquad (k\text{ exceptional}).                  \tag{12}
\]

## 9. Fejér localization and the short count

Take \(m=\lceil h\rceil\). On any circle interval \(J\) of length \(1/m\),
\[
                      \int_J |S-M|^2\le 20\,000\,000\,YL^2/Q .        \tag{13}
\]
To see this, use the Farey partition of order \(Q\), with boundaries at the mediants of consecutive centers. The distance of either boundary from \(a/q\) is \(1/[q(q+q')]\) with \(Q<q+q'\le2Q\). These standard neighbor identities follow by starting with \(0/1,1/1\) and inserting a mediant when the order reaches the sum of the denominators: the determinant stays one, and between two fractions of determinant one any reduced denominator is at least the sum of theirs (expand the integer vector in their unimodular basis). Use periodic lifts across zero. Thus each cell lies within the arc of (11) and contains its symmetric core. The interval \(J\) meets at most three cells in positive length: all cells except two boundary cells have their centers inside \(J\), and distinct centers are at least \(1/Q^2>1/m\) apart. In the portion of a cell outside its core the extra term \(|\mu(q)V/\varphi(q)|\le2Qq/(\pi\varphi(q))\le2QL\), by the pointwise totient bound of §2. Squaring with \(|u+v|^2\le2|u|^2+2|v|^2\), the three (11) costs and the extra integral total at most \(18\,000\,000\,YL^2/Q+8Q^2L^2/m\), proving (13).

Let \(A=S-M\), \(B_1=S+M\). By Parseval \(\|S\|_2^2\le L\psi(Y)\le4YL\), since \(\psi(Y)\le e\sum\Lambda(n)e^{-n/Y}\) and (8) applies. The real-line Plancherel norm of \(V\) is at most \(Y\) in square. By (1) and \(Q\le\sqrt Y/16\), \(\|M\|_2^2\le2YL\); hence \(\|B_1\|_2^2\le12YL\).

Write \(t(j)=(2m-|j|)_+/m\). Its Fourier polynomial \(K=|\sum_{r=0}^{2m-1}e(r\alpha)|^2/m\) satisfies \(0\le K\le\min(4m,1/(4m\|\alpha\|^2))\) by the geometric series and \(|\sin\pi t|\ge2\|t\|\). For \(n_0=\lfloor x\rfloor\), every integer in the target window has \(t(n-n_0)\ge1\). Expand the weighted sum of squared Fourier coefficients as a double integral, and discard its translating phase by absolute values. In its integrand use
\[
 2|A(u)B_1(u)A(v)B_1(v)|\le |A(u)B_1(v)|^2+|A(v)B_1(u)|^2 .
\]
Symmetry and nonnegativity of \(K\) now give
\[
 \sum_{x<n\le x+h}|\widehat{S^2-M^2}(n)|^2
 \le \|B_1\|_2^2 \sup_v\int K(v-u)|A(u)|^2du .
\]
Around each \(v\), partition the distance coordinate in \([-1/2,1/2]\) by intervals of length \(1/m\) centered at \(j/m\), clipping the two ends. The central bound is \(4m\). The others cost at most \(m/j^2\), since their distance is at least \((|j|-1/2)/m\). The sum of these majorants is at most \(8m\). Equation (13) therefore bounds the coefficient energy by
\[
 12\cdot8\cdot20\,000\,000\,(m/Q)Y^2L^3 .
\]
Here \(m/Q\le64\sqrt h\) and \(\log(2x)\le(3/2)\log x\) for \(x\ge4\). Divide by \((9Y/100)^2\) from (12). The resulting coefficient is at most \(6\cdot10^{13}\).

This argument applies whenever \(h\ge1024\) and \(x+h>x_*\), since then \(Y=2x>x_*\). In general the number of even integers in the window is exactly \(\lfloor(x+h)/2\rfloor-\lfloor x/2\rfloor\le\lceil h/2\rceil\le h\) for \(h\ge1\). For \(h<1024\), use \(\sqrt h\le32\); for \(x+h\le x_*\), use \(\sqrt h\le 2\cdot10^9\). These elementary estimates finish Theorem 2 under GRH alone. They also imply that parity suffices everywhere \(\sqrt h\le C_{\rm KPP}\log^3x\).

## 10. Comparison on common domains

The AM7 coefficient \(431/500\) applies on \(0<h\le x/\log x\), and separately on \(0<h\le x^{91/100}\). Within its domains and ours, Theorem 2 has the smaller right-hand side precisely when
\[
             (h/x)^{3/2}<\frac{431}{500 C_{\rm KPP}\log x}.
\]
The global theorem gives \(E(x,h)\le C_0\sqrt{x+h}\log^3(x+h)\) by monotonicity. Theorem 2 improves this bound precisely when
\[
 \frac{h}{x+h}<\left(\frac{C_0}{C_{\rm KPP}}\right)^2
                 \left(\frac{\log(x+h)}{\log x}\right)^6 .
\]
In particular \(h/x<(C_0/C_{\rm KPP})^2\) suffices even for comparison with the smaller reference scale \(C_0\sqrt x\log^3x\). The coefficient in Theorem 2 makes its numerical advantage confined to very short relative lengths; a bound may win this comparison while still exceeding the parity count. In applications take the minimum of the valid right-hand sides and the exact parity count. [AM7, (1)](../wave19_1plus1_explicit_log2_grh/THEOREMS.md)

## 11. Certificates and proof boundary

The Python verifier recalculates rational enclosures with integer arithmetic. Positive Taylor series with a geometric omitted tail enclose the exponential, alternating series enclose the arctangents, and the Euler product is rounded down after every multiplication. It compares the entire result with the checked-in JSON. Equations (2) and (4) are analytic bounds uniform in the frequency, so no mesh of sampled zeros or frequencies enters the certificate.

The independent Lean package uses Init and Std on 4.36.0. It defines ordinary primality by the full divisor specification, counts actual exceptional even integers using floors, and allows repeated primes. It proves finite weighted Bessel, the positive symmetric kernel inequality, the \(8m\) cell-sum estimate, the two-position proper-power bound and the finite weighted convolution identity. The kernel checks the rational budgets and proves that the exponential and arctangent enclosures bound every subsequent partial sum used here. The rounded prime product and its tail inequality hold for arbitrarily long prefixes. The fifteen lower cutoffs are charged to a single energy sum.

The declarations goldbach_global and goldbach_short take the uniform Fourier estimates as arguments. They derive the exception bounds from those estimates and from the actual prime-power convolution. The global declaration also takes the historical finite verification. The ordered-field interface specifies the properties of the floor, square root and logarithm used in these reductions. The passages from Dirichlet GRH to the complex explicit formula, Fourier integrals and estimates (6) and (11) are analytic proofs in this manuscript. The Lean package has no formal derivation of these passages from Dirichlet GRH. [Lean theorem statements](../../lean/SubUnitAndKPPExplicitGRH1Plus1/SubUnitAndKPPExplicitGRH1Plus1/Interface.lean)

The four checks use the mandatory command prefix

```sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
```

Append `python3 -B subunit_kpp_lab.py --verify` in the track directory. In the Lean package append, in order, `lake build`, `lake env lean VerifyAxioms.lean`, and `lake env leanchecker --fresh SubUnitAndKPPExplicitGRH1Plus1`. The two trees share no build dependency.

All four commands passed on the delivered files. Python independently recomputed 125 exact inequalities. A clean Lean build completed all 30 jobs. The audit of 42 declarations reported only `propext`, `Classical.choice` and `Quot.sound`; the fresh kernel check exited successfully. The package manifest has an empty dependency list.
