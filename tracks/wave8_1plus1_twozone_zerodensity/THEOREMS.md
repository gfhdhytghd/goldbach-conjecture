# AB2. Three-zone zero density and the binary Goldbach exceptional set

For real \(Y\ge4\), define \(E_{\mathbb P}(Y)\) to count even integers \(4\le n\le Y\) with no representation \(n=p+q\) by two primes. Repetitions are allowed. Every exceptional-set bound below refers to this count.

| Conclusion | Exponent of \(Y\) | Justification |
|---|---:|---|
| AB2.1, effective | \(10550/10551\) | Smooth explicit formula, explicit repelled zero count, effective conductor bound and Vaughan mean square. More generally \(1-1/10550+\epsilon\). |
| AB2.2, Siegel-assisted | \(5275/5276\) | Same arcs, with Siegel's conductor bound. More generally \(1-1/5275+\epsilon\). Constants can be ineffective. |
| Existing unconditional, ineffective bounds | \(879/1000\) (Lu), \(18/25\) (Pintz) | These apply directly to two genuine primes. In particular Pintz implies \(19/24\) with no \(\epsilon\). |
| Wide-arc transfer at \(\varpi=41/200\) | \(1439/1600\) (Page), \(51/64\) (Siegel) | Kernel-checked implications from quantitative arc inputs. The required zero-sum bounds at this width are open in this argument. |
| Limit of the bulk-density and minor-arc exponent calculation | \(43/48+\epsilon\) (Page), \(19/24+\epsilon\) (Siegel) | Optimize strict inequalities at widths approaching \(5/24\) from below. This calculation does not establish the required major-arc positivity. |

The effective result improves the [AA2 bound](../wave7_1plus1_montgomery_vaughan/THEOREMS.md) using a shorter smooth truncation and a tighter numerical integration test. Here \(\varpi=1/5275\), compared with \(1/15116\) in AA2. None of the arguments uses RH or GRH. The strong published estimates use different information about the near-one terms. [Lu, *J. Number Theory* **130** (2010), 2359–2392](https://doi.org/10.1016/j.jnt.2010.03.017) · [Pintz, Part II, (1.8) and Theorem 1](https://arxiv.org/pdf/1804.09084)

## 1. Density estimates and their ranges

Let \(N^*(\sigma,D,T)\) count nontrivial zeros with real part at least \(\sigma\) and \(|\gamma|\le T\), with multiplicity, over primitive characters of conductor at most \(D\). Use zones I, II and III with cuts \(4/5\) and \(1-\eta_0=9/10\). The crossover *inside zone I* is \(3/4\).

* **Zone I.** The two classical functions \(A_L=3/(2-\sigma)\), \(A_R=3/(3\sigma-1)\) coincide when \(2-\sigma=3\sigma-1\), at \(3/4\). Their lower envelope increases to \(12/5\) and then decreases. At \(4/5\) the values are \(5/2\) and \(15/7\). Keeping \(A_L\) to \(4/5\) has supremum \(5/2\). The requested inequality there reads \(15\le72/5\). The weighted function \((1-\sigma)\min(A_L,A_R)\) has supremum **1 at \(1/2\)**. For the primitive family we use Huxley's actual (1.1) with \(q_0=1\), giving \((D^2T)^{(12/5)(1-\sigma)+\epsilon}\). This source suffices for the bulk calculation. Its (1.2) concerns \(\zeta\). The rational envelope calculation by itself supplies no Dirichlet-family estimate. [Huxley, *Large values of Dirichlet polynomials, III*, (1.1)–(1.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf) · [Guth–Maynard, (1.2)–(1.3)](https://arxiv.org/pdf/2405.20552)
* **Zone II.** Jutila's Theorem 1 applies for \(4/5\le\sigma\le1,\ T\ge1\). His (1.7) is the fixed-modulus result. His (1.8) is \(N^*\ll_\epsilon(D^2T)^{(2+\epsilon)(1-\sigma)}\). The coefficient \(2\) in the arithmetic lab is a limit. On the middle interval \(2(1-\sigma)\) has maximum \(2/5\). The comparison \(A_R=2\) occurs at \(5/6\). Only the verified family estimates enter the proofs. [Jutila, *On Linnik's constant*, p. 46](https://journals.msp.org/mscand/article/download/1943/1942/1974)
* **Zone III.** Jutila's (1.8) is log-free here too. Jutila explains on p. 47 that the proof avoids Siegel's theorem and can be made explicit. The constant in (1.8) depends on \(\epsilon\); the displayed estimate supplies neither a numerical margin nor a factor proportional to an extracted zero's distance from 1. His Theorems \(1'\) and 2 have different quantifiers, including a common modulus in the repulsion result. For AB2.1 we use the quantitative primitive-family repulsion of Thorner–Zaman in one joint box. This also avoids accumulating a separate near-one error in every dyadic conductor box. [Jutila, pp. 46–47](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Thorner–Zaman, Propositions 6.2–6.4](https://arxiv.org/pdf/2208.11123)

**Guth–Maynard and the hybrid aspect.** Guth–Maynard's Theorem 1.2 counts zeros of \(\zeta\) in the height aspect. An individual character twist is allowed by their large-value theorem, but substituting it leaves the sum over conductors to be estimated. For **one modulus \(q\)**, Chen–Gupta–Li's Theorem 1.2 bounds the sum over characters by
\[
 (qT)^{o(1)}\left[(q^{7/3}T^2)^{1-\sigma}
                   +(qT)^{(30/13)(1-\sigma)}\right],
 \qquad 1/2<\sigma<1 .
\]
The first power is at most the second whenever \(q\le T^{12}\), by taking logarithms. Their theorem also gives the second power alone for every \(T\)-smooth \(q\). In particular \(q\le T\) suffices. Direct summation for \(D\le T\) gives \(D(DT)^{(30/13)(1-\sigma)+o(1)}\). At \(\sigma=3/4\) the ratio of its leading powers to the desired \((D^2T)^{(30/13)(1-\sigma)}\) is \(D^{11/26}\). This loss is absorbed into \(T^{o(1)}\) for \(D=T^{o(1)}\); it costs a fixed power for polynomial \(D\). The boxes with \(D\asymp P\) and small \(T\) in our dissection also have a different aspect ratio. [Guth–Maynard, Theorems 1.1–1.2](https://arxiv.org/pdf/2405.20552) · [Chen–Gupta–Li, Theorem 1.2, v2](https://arxiv.org/pdf/2507.08296v2)

## 2. Which height belongs to a conductor?

On a block \(X/2<n\le X\), use a fixed smooth weight \(0\le w\le1\), supported on \([1/8,1]\), equal to 1 on \([3/16,3/4]\). AA2's explicit \(C^{12}\) cutoff suffices for the numerical theorem. For an arbitrarily small padding exponent below one can instead use a fixed \(C^\infty\) cutoff with the same support and plateau. Write
\[
 \alpha=a/q+v,\quad q\le P,\quad |v|\le1/(qQ_0),\quad
 b=Xv,\quad P_2=X/Q_0.
\]
Distinct reduced fractions are separated by \(1/(qq')\) or more. Thus \(2P<Q_0\) suffices for disjoint arcs, including the wraparound at zero. A primitive character of conductor \(d\mid q\) sees \(|b|\le P_2/q\le P_2/d\). In particular \(d|b|\le P_2,\ d^2|b|\le PP_2\) **exactly**.

The transform of a zero \(\rho=\sigma+i\gamma\) is
\[
 M_\rho(v)=X^\rho\int_{1/8}^1 w(y)y^{\sigma-1}
                 \exp(i(\gamma\log y+2\pi by))\,dy .
\]
A stationary point satisfies \(\gamma=-2\pi by\). With the opposite Mellin sign the interval is reflected. For example, \(y=1/2,\ \gamma=-\pi b\) is stationary inside the plateau. As \(y\) varies over the support, the stationary band has length comparable to \(|b|\). Smoothness supplies decay outside that band; it does not give a narrow neighborhood of \(2\pi b\) or compact support in \(\gamma\).

In the coordinate \(z=\log y\), if \(|\gamma|\ge16\max(1,|b|)\), the first phase derivative has magnitude at least \(|\gamma|/2\) and all its higher derivatives are \(O(|\gamma|)\). Integrating by parts \(k\) times with the full phase yields
\[
 |M_\rho(v)|\le C_{w,k} X^\sigma |\gamma|^{-k}.
 \tag{1}
\]
Each adjoint derivative of the amplitude divided by the first phase derivative gains \(O(|\gamma|^{-1})\); boundary terms vanish. These constants are effective for AA2's piecewise polynomial. By contrast, a sharp cutoff has boundary terms, and a Perron truncation for \(\psi(x,\chi)\) has its own \(x/T\) error. MV §5 proves arithmetic lemmas. In Lemma 4.3 they take **\(T=P^6\)** in place of Gallagher's \(P^5\) for effectivity. Their §7 uses a short-interval mean value. Pintz I, Lemma 4.15, illustrates a different sharp-cutoff choice. [Montgomery–Vaughan, pp. 356–358, 366–367](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz I, Lemma 4.15](https://arxiv.org/pdf/1804.05561)

For \(P\asymp X^\varpi,\ P_2\asymp X^\nu\), choose \(s>0\) and retain zeros to
\[
 T_d=16\max(P_2/d,X^s).
\]
At \(D/2<d\le D\le P\), one rectangular density box suffices with \(T=16\max(2P_2/D,X^s)\). Its volume satisfies
\[
 D^2T\ll \max(DP_2,D^2X^s)
       \ll X^{h},\qquad h=\max(\varpi+\nu,2\varpi+s).
 \tag{2}
\]
The floor \(X^s\) permits negligible tails after summing over characters. At \(d\asymp P=P_2\) the stationary scale is \(O(1)\), yet \(T_d\) grows. An exact inequality \(dT_d\le P_2\) is false for this truncation. A common rectangle with \(D=P,T=P_2\) instead has volume \(P^2P_2\). There is a historical conductor-dependent height in Li's (2.1) and (3.1). In his notation \(D=Y^{1+\epsilon}\), and he counts primitive characters at \(q\le Y\) with \(|t|\le D/q\). His Lemma 2 uses \(q(1+|t|)\le Y^{1+\epsilon}\). These statements verify the height saving with the stated padding in that proof. [Li, §§2–3](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf)

More precisely, the unit-height zero count and (1) give a pointwise omitted sum \(\ll X T_d^{1-k}\log(2dT_d)\) per character for \(k\ge2\). The square root of the interval length in its normalized \(L^2\) norm is \(O(\sqrt{P_2/d}/X)\) after division by \(\sqrt X\). Since there are at most \(d\) primitive characters at \(d\), the normalized sum of these tails is
\[
 \ll_{w,k} X^{-s(k-1)}\sqrt{P_2}\log(2X)\sum_{d\le P}\sqrt d
 \ll_{w,k} X^{3\varpi/2+\nu/2-s(k-1)}\log(2X).
\]
For a required budget \(o(X^{-\ell})\), a fixed smooth weight with \(k\) derivatives suffices when \(s(k-1)>3\varpi/2+\nu/2+\ell\). This quantifies the tradeoff between the padding in (2) and the decay after summing over conductors.

For the bulk, partial summation or a fixed sufficiently fine real-part mesh bounds the normalized absolute zero weight from a strip at \(u=1-\sigma\) by the power \(X^{-u(1-hA(\sigma))+O(\epsilon)}\). More explicitly, a cell \([\sigma,\sigma+\ell]\) costs at most its count at \(\sigma\) times \(X^{\sigma+\ell-1}\). If \(u\ge\eta_0>0\) and \(hA\le1-\xi\) for fixed \(\xi>0\), take both mesh width and epsilon small compared with \(\eta_0\xi\). This absorbs every fixed logarithm and the dyadic conductor sum. At \(\sigma=1-O(1/\log X)\), that argument gives no such saving. Even away from 1, an absolute power saving need not be small compared with the exceptional gap. At \(\varpi=\nu=1/5,\ \sigma=3/4\), the unpadded Huxley exponent gives decay \(1/100\). The Page threshold at \(\eta=\varpi/2\) can cost \(1/20\).

## 3. Major-arc coefficients, including imprimitive characters

Take \(S(\alpha)=\sum_m \Lambda(m)w(m/X)e(m\alpha)\). On an arc expand the unit sum in characters by finite Fourier inversion. Replacing a character induced to \(q\) by its primitive lift inside its weighted Mangoldt sum changes only powers of primes dividing \(q\). Their total weight is \(O(\omega(q)\log X)\), also a bound for the nonunits removed before expansion. The coefficient \(\tau_q(\bar\chi)/\phi(q)\) has numerator of magnitude at most \(\sqrt q\), by the induction formula. Summing this error over the \(\phi(q)\) characters costs \(O(\sqrt q\log^2(2X))\) pointwise. Since \(S\ll X\log(2X)\) and the major arcs have measure \(O(PP_2/X)\), the resulting error in a Fourier coefficient of the square is
\[
 O(P^{3/2}P_2\log^C(2X)).
 \tag{3}
\]
Here and below \(C\) in a logarithm denotes a fixed absolute power. This treatment leaves proper prime powers in the full convolution for exact stripping at the end.

For primitive conductors \(r,s\), the coefficient after summing the reduced numerators is
\[
 A_q(n;\chi,\psi)=
 \frac{\tau_q(\bar\chi)\tau_q(\bar\psi)G_{q,\chi\psi}(-n)}
 {\phi(q)^2},\qquad [r,s]\mid q ,
\]
where all three characters on the right are induced to \(q\), and \(G\) is the complete character sum at the indicated frequency. For a primitive character of conductor \(d\), the induced unit-frequency Gauss sum at \(q=dk\) equals \(\mu(k)\chi(k)\tau_d(\chi)\), with conjugations chosen consistently. Thus each surviving factor has magnitude \(\sqrt d\). The free \(k\)-sum cannot be replaced by a second unconstrained conductor sum. The phase convention changes the mixed signs according to the character, and the bounds below retain both mixed terms.

Let \(\mathfrak S(n)\) be the usual binary singular series and let \(B_p=1+c_p(n)/(p-1)^2\) be its local factor. For even \(n\), \(\mathfrak S(n)\ge1\), by the factor 2 at 2 and the telescoping lower bound \(\prod_{j\ge2}(1-j^{-2})=1/2\). CRT gives absolute local factors for \(A_q\). At \(p^b\Vert[r,s]\), only the exact exponent \(b\) can survive. Both Gauss factors have magnitude at most \(p^{b/2}\). If \(p\mid n\), bound the last sum by \(\phi(p^b)\) to get a factor \(\le B_p\). If \(p\nmid n\), the last sum has unit frequency and magnitude \(\le p^{b/2}\); the ratio to \(B_p\) is at most \(p^{1-b/2}/(p-2)\). This is \(\le1\) for \(p\ge5\), and \(<2\) at 3. Outside the fixed conductors the absolute local sum divided by \(B_p\) is 1 at \(p\mid n\), and \(1+2/[p(p-2)]\) at \(p\nmid n\). Consequently
\[
 \sum_{[r,s]\mid q}|A_q|\le2 e^{3/2}\mathfrak S(n)<16\mathfrak S(n).
 \tag{4}
\]
The sum in the exponent is bounded by \(\sum_{j\ge3}2/[j(j-2)]=3/2\). [AA2, uniform coefficient bound and equations (1)–(3)](../wave7_1plus1_montgomery_vaughan/THEOREMS.md) · [Montgomery–Vaughan, Lemmas 5.1–5.5](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

Write \(V_\chi(v)\) for the primitive residual after extracting the principal pole and, when present and in range, the single real exceptional zero. Use the **conductor-dependent** norms
\[
 W=X^{-1/2}\sum_{d\le P}\sum_{\chi\bmod d}^{*}
       \|V_\chi\|_{L^2(|v|\le P_2/(dX))}.
\]
Each actual \(q\)-arc is a subinterval for both inducing characters. Plancherel gives \(\|M_\rho\|_2/\sqrt X\le 8X^{\sigma-1}\) for \(0\le\sigma\le1\). The pole and exceptional transforms separately have norm \(\le\sqrt X\) because \(X/8\ge1\). Cauchy–Schwarz on the actual intervals, followed by (4), gives a regular error at most \(16\mathfrak S(n)X(4W+W^2)\). The factor four allows two possible extracted transforms in either slot. This calculation accounts for the square roots from all Gauss sums.

For the completed main terms let \(J=\int w(y/X)w((n-y)/X)\,dy\), and insert \(y^{\beta_1-1}\) in one slot or both to obtain \(J_{01},J_{11}\). We have \(J\ge X/16\) on the block by \(|y-n/2|\le X/32\). For \(X\ge64\), the support gives \(y(n-y)\ge X^2/64\ge X\). With \(g=\min(1,(1-\beta_1)\log X)\),
\[
 0\le J_{01},J_{11}\le J,\qquad J-J_{11}\ge gJ/2 .
\]
Write \(A=\mathfrak S(n)J\). The completed expression is \(A-2\mathfrak S_{01}J_{01}+\mathfrak S_{11}J_{11}\); without extraction it is \(A\). Put \(r=\mathrm{cond}\,\chi_1\) and \(r^*=\prod_{p\mid r,p\ge5}p\). For \(r^*\nmid n\) the absolute square ratio is at most \(1/3\), by the signed Euler factors in AA2. The mixed coefficient vanishes unless \(r\) is odd and \((n,r)=1\). In this latter case both absolute ratios are \(1/\prod_{p\mid r}(p-2)\); the product is at least \(\sqrt{r/3}\). The extracted conductor exceeds 400000, so all three losses together cost \(<A/3\) in the coprime case. The completed model is at least \(2A/3\) off the multiples of \(r^*\), and at least \(gA/2\) everywhere. Also \(r\le24r^*\) and \(r^*\) is odd, so at most \(12X/r\) even integers in \([1,X]\) are multiples of \(r^*\). [AA2, singular ratios and the conductor count](../wave7_1plus1_montgomery_vaughan/THEOREMS.md) · [Thorner–Zaman, Theorem 2.6](https://arxiv.org/pdf/2208.11123)

Put \(P_*=\min(P,P_2)\). Completing the integrals costs \(O(X\min(1,q/P_2))\) per modulus before multiplication by its arithmetic coefficient, by one integration by parts on each pole transform and its \(L^2\) bound. Completing the series for \(q>P\) uses the full \(O(X)\). The combined weight is bounded by \(O(X\min(1,q/P_*))\). For every fixed \(\epsilon>0\) the completed pole approximation has error
\[
 O_\epsilon(X^{1+\epsilon}(n,r)/P_*) .
 \tag{5}
\]
Use \(r=1\) without extraction. Indeed majorize the modulus weight by \((q/P_*)^{1-h}\) for positive small \(h\). At the fixed \(r\), the square coefficient is \(\le r(n,r)/\phi(r)^2\) and the mixed coefficient is \(\le r/\phi(r)^2\) when nonzero. The factor \(r^{1-h}r/\phi(r)^2\) is \(O_\epsilon(X^\epsilon)\) with an arbitrarily small exponent. The free squarefree \(k\)-sum has coefficients \(|c_k(n)|/\phi(k)^2\). Its weighted Euler product has factors \(1+O(p^{-1-h})\) away from \(n\), and factors at most 3 at \(p\mid n\). Absorb \(3^{\omega(n)}\) and the small power \(P_*^h\) into the original \(\epsilon\). Bounding the finitely many small primes separately makes this effective. Formula (5) shows why counting multiples of \(r^*\) alone does not pay every truncation cost. [Montgomery–Vaughan, §6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

## 4. A width with a quantitative near-one proof

Set \(B=5275,\ Y_0=X^{1/B},\ P=P_2=Y_0/16\), and \(T_d=16\max(P/d,\sqrt P)\). All retained zeros have conductor and height at most \(Y_0\). We extract the exceptional zero at this **joint** scale only if its conductor is \(\le P\). In the other cases put \(g=\Delta=1\). When extracting, use \(\Delta=(1-\beta_1)\log Y_0\le g\). Thorner–Zaman give effective constants \(a=1/20,\ K=10^{103},\ c=198\). The unextracted counted zeros satisfy \(u=1-\Re\rho\ge a/\log Y_0\), with cumulative count \(\le K\Delta Y_0^{cu}\). If the exceptional conductor lies outside the arc family, first remove its zero from the larger box and then enlarge the repulsion factor to 1. [Thorner–Zaman, Propositions 6.2–6.4, Theorem 2.6](https://arxiv.org/pdf/2208.11123)

Let \(Z_3\) be the sum of \(X^{-u}\) over the retained zone III zeros after extraction. Integrate \(X^{-u}=\int_u^\infty(\log X)X^{-v}\,dv\) against the counting measure. Above \(v=1\), the bound at 1 suffices. For \(B>c\) this gives
\[
 Z_3\le K\Delta\,{B\over B-c}\exp(-(B-c)/20).
 \tag{6}
\]
The multiplier is strictly decreasing. **5275 is the least integer \(B>198\) for which this particular majorant is below \(2^{-24}\Delta\).** The lab encloses positive Taylor series by their partial sum and a geometric tail. For example \(2.71828<e<2.71829,\ e^{17/20}>2.339,\ e^{4/5}<2.226\). The two integer comparisons after raising the bounds on \(e\) to the 253rd power appear in <code>joint_box_certificate</code>. They certify opposite signs at 5274 and 5275 without floating point. This optimality is for (6) and the stated tolerance.

Let \(Z_1+Z_2\) be the sum over the retained zeros with \(\Re\rho\le9/10\), including those left of \(1/2\) in \(Z_1\). In this narrow application even the effective elementary counting bound \(O(Y_0^3\log(2Y_0))\) suffices. It follows by the \(O(\log(2d(2+|t|)))\) local count per primitive character on a unit height interval. Thus \(Z_1+Z_2\ll X^{-1/10}Y_0^3\log(2Y_0)\). The explicit conductor lower bound gives \(\Delta\gg P^{-1/2}/\log(2X)\) when extracting. It follows that \(2^{25}(Z_1+Z_2)\le g\) effectively for large \(X\). The separate bulk proof does not require effectivizing any \(o(1)\) statement from the hybrid literature. [Thorner–Zaman, Lemma 2.8 and Theorem 2.6](https://arxiv.org/pdf/2208.11123)

For completeness, shift the smooth \(-L'/L\) Mellin integral from \(\Re s=2\) to \(-1/2\) as in AA2. Each nontrivial zero has residue \(-M_\rho\). The pole has residue \(+M_1\). A trivial zero at zero contributes \(O(1)\). The functional equation bounds the shifted logarithmic derivative by \(O(\log(2d(2+|t|)))\), and two integrations by parts on the amplitude bound the shifted integral by \(O(X^{-1/2}(1+P)^2\log(2d))\). Use heights separated from ordinates for the shift, then absolute convergence of the smooth zero sum. For each character the zeros above \(T_d\) cost \(O(XT_d^{1-k}\log(2dT_d))\) by (1) and the local count. After taking norms, dividing by \(\sqrt X\) and summing at most \(P^2\) characters on intervals of length at most \(2P/X\), their contribution is
\[
 O\big(P^{5/2}(16\sqrt P)^{1-k}\log(2X)\big).
\]
Take \(k=10\). This is \(O(P^{-2}\log(2X))\). The shifted line and trivial residues cost \(O(P^{5/2}X^{-1}(1+X^{-1/2}(1+P)^2\log(2X)))\) in the same normalization. All these quantities are effectively \(o(g)\). In particular the omitted contribution is at most \(2^{-17}g\) eventually. With \(Z_3\le2^{-24}g\), Plancherel yields
\[
 W\le8(Z_1+Z_2+Z_3)+2^{-17}g\le2^{-16}g,\qquad
 256(4W+W^2)<g/32 .
 \tag{7}
\]
The 256 accounts for (4) and \(J\ge X/16\), so the last expression bounds the regular error relative to \(A\). [AA2, smoothed explicit formula](../wave7_1plus1_montgomery_vaughan/THEOREMS.md)

**Why (2) alone cannot certify (7) at \(5/24\).** Take a test mass at \(u=1/\log P\) in a box \(d\asymp P,\ |\gamma|=O(1)\), in the branch without an exceptional zero. Its weight is \(e^{-1/\varpi}\) when \(P=X^\varpi\). At \(5/24\) and \(41/200\) this is \(>e^{-5}>3^{-5}>2^{-8}\). A bounded number of such masses obey the ordinary \(1/(20\log P)\) exclusion and a shape estimate \(C_\epsilon(D^2T)^{(2+\epsilon)u}\) with bounded prefactor. Conjugate/reflected masses can be included. This is a counterexample to the inference from those inequalities, not a purported list of actual Dirichlet zeros. A stronger argument could exploit signed coefficients, spacing or sharper numerical weighted counts. Taking \(\eta_0\) smaller but fixed does not remove \(u=1/\log P\). An exceptional-zero repulsion estimate cannot improve the no-exception branch. In the exceptional branch the surviving error must in addition scale with \(g\). For the explicit test (6), the proposed \(B\approx24/5\) does not even exceed \(c=198\).

## 5. Minor arcs, conductor split and both exponents

On the minor arcs Dirichlet approximation gives \(P<q\le Q_0\), \(|\alpha-a/q|\le q^{-2}\). For real \(Q_0\) one can use the \(\lfloor Q_0\rfloor+1\) points \(j\alpha\bmod 1\) on the circle to obtain \(\|q\alpha\|\le1/(\lfloor Q_0\rfloor+1)\). Vaughan's prime-sum bound, with partial summation on the fixed weight, gives
\[
 |S(\alpha)|\ll (Xq^{-1/2}+X^{4/5}+\sqrt{Xq})\log^4(2X)
 \ll X(P^{-1/2}+X^{-1/5}+P_2^{-1/2})\log^4(2X).
\]
Orthogonality gives \(\int |S|^2\ll X\log(2X)\), since \(\sum_{m\le X}\Lambda(m)\ll X\) effectively. For the Fourier coefficient \(R_{\mathfrak m}(n)\) of the minor part of \(S^2\), Bessel now yields
\[
 \sum_{X/2<n\le X}|R_{\mathfrak m}(n)|^2
 \ll X^{3-m}\log^9(2X),\qquad m=\min(\varpi,\nu,2/5).
 \tag{8}
\]
Symmetric arcs and real weights make the coefficients real. [Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Chapter 3, Theorem 3.1](https://www.cambridge.org/core/books/hardylittlewood-method/5B45E102D5AFAD6FADDD66E4B510E7FA) · [Pintz II, (2.2)–(2.6)](https://arxiv.org/pdf/1804.09084)

For \(n\) missing as a sum of two primes, the full coefficient equals exactly the weight of those pairs containing a proper prime power. For each exponent \(2\le j\le\log_2 X\), at most \(\sqrt X\) bases are possible. Allow either slot and bound each weight product by \(\log^2 X\). The stripping cost is \(O(\sqrt X\log^3(2X))\) per \(n\). A pair with two proper powers is subtracted once. For the widths below both this error and (3) are \(o(Xg)\) on the small-conductor branch, and \(o(X)\) on the large branch. No search for Goldbach representations at large \(n\) occurs here.

Use a common conductor and gcd cutoff \(U\asymp X^\eta\), and put \(p_*=\min(\varpi,\nu)\). The following inequalities explain all losses in the transfer.

1. Without extraction the pole has a fixed margin. Equations (3), (5), (7) and (8) give \(O(X^{1-m}\log^C X)\) genuine exceptions.
2. For \(r>U\), discard even multiples of \(r^*\) and all \(n\) with \((n,r)>U\). The second set has size at most \(\sum_{d\mid r,d>U}\lfloor X/d\rfloor\le X\tau(r)/U\). The classical elementary divisor bound is effective for each fixed exponent, by splitting primes at a computable threshold. The total discarded is \(O_\epsilon(X^{1-\eta+\epsilon})\). On the complement (5) is \(o(X)\) if \(\eta<p_*\), and the completed main term is \(\ge2A/3\).
3. For \(r\le U\) no gcd discard is needed. If \(g\gg X^{-\ell}\) with constants absorbed in slack, (5) is \(o(Xg)\) whenever \(\eta+\ell<p_*\), and the completed term is \(\ge gA/2\). A missing \(n\) has \(|R_{\mathfrak m}(n)|\gg Xg\) after stripping. Dividing (8) by the square of this threshold gives \(O_\epsilon(X^{1-m+2\ell+\epsilon})\).

In particular (3) and stripping impose \(3\varpi/2+\nu<1-\ell\) and \(1/2<1-\ell\) in the small branch. These hold at the specific narrow width and at the projected symmetric width. The geometric disjointness condition is \(\varpi+\nu<1\). These constraints are separate from the regular error (7).

**AB2.1 (effective).** Page's lower bound \(1-\beta_1\gg r^{-1/2}(\log r)^{-2}\) gives \(g\gg X^{-\eta/2}/\log(2X)\) for \(r\le U\). Allow logarithmic slack in \(\ell\). The pre-log saving is \(\min(\eta,m-\eta)\le m/2\) and equality occurs at \(\eta=m/2\). Here \(\eta+\ell\) approaches \(3m/4<p_*\). At the width of §4 this proves
\[
 E_{\mathbb P}(Y)\ll_{\epsilon,\mathrm{eff}}
 Y^{1-1/10550+\epsilon}.
\]
For a concrete exponent with no appended epsilon, \(E_{\mathbb P}(Y)\ll_{\mathrm{eff}}Y^{10550/10551}\). The multiplicative constant and starting threshold are computable, with no numerical evaluation of either.

**AB2.2 (Siegel-assisted).** For each fixed \(\kappa>0\), Siegel gives \(1-\beta_1\gg_\kappa r^{-\kappa}\). For a desired saving \(s_0<m\), take \(s_0<\eta<m\) and \(0<\ell<\min(p_*-\eta,(m-s_0)/2)\), then take \(\kappa\) small enough. Both discards and the small branch meet the requested saving. Letting \(s_0\) increase to \(m\) gives
\[
 E_{\mathbb P}(Y)\ll_{\epsilon}Y^{1-1/5275+\epsilon}
 \quad\text{and in particular}\quad E_{\mathbb P}(Y)\ll Y^{5275/5276}.
\]
The Siegel constant is ineffective. In both theorems sum the aligned dyadic estimates down to the fixed initial threshold and bound the finite initial range by length. For any fixed exponent \(0<\theta<1\) the geometric factor is \((1-2^{-\theta})^{-1}\). Real cutoffs follow by taking the integer floor. [Montgomery–Vaughan, Lemmas 4.1 and 4.3](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz I, Lemma 4.14 for Siegel's bound](https://arxiv.org/pdf/1804.05561)

**Relaxed optimization.** In the limit \(s\downarrow0\), strict bulk decay requires \((12/5)\max(2\varpi,\varpi+\nu)<1\) for the uniform Huxley input and this absolute-sum test. Since \(m\le\varpi\), this implies \(m<5/24\). Setting \(\nu=\varpi\uparrow5/24\) approaches the supremum. The strictness accounts for the positive height floor, density losses, and logarithms; equality is not an admissible bulk-decay assertion. Changing the fixed \(\eta_0\) only changes how much bulk slack can absorb these factors. The limiting Page exponent is \(43/48>0.88\); even a perfect near-one estimate within this optimization would not give an effective exponent below \(0.88\). The limiting Siegel exponent \(19/24\) is below \(0.879\). At \(\varpi=41/200\), granting (7) and the relative bulk inequality gives actual finite transfer implications with exponents \(1439/1600<0.90\) and \(51/64<0.879\). Neither grant was verified at this width.

**Historical comparison.** Chen and Pan's 1979 Shandong paper proves a saving \(0.0113\) (printed p. 2). They take \(Y=x^\lambda,\ \lambda=0.02261,\ Q=x/Y\), and arcs of half-width \(1/(qQ)\) on printed pp. 4–5. Lemmas 7–8 give a minor-arc second moment \(\ll x^{3-\lambda}\log^{35} x\) and an exception count \(\le x^{1-\lambda/2+3\epsilon}\) at threshold \(x^{1-\lambda/4-\epsilon}\). For the primitive residual norm, \(1/(dQ)\) on p. 17 is a frequency in the circle integral. Formula (48) on p. 19 contains **two** zero sums: the principal one reaches \(x^{\lambda+\epsilon}/d\), and the second reaches \(x^{4\lambda}\) with an extra small power of \(x\) in front. Thus their sharp-cutoff argument retains both a conductor-dependent height and a higher, damped tail. The no-exceptional-character case on p. 24 verifies \(R_1(n)\ge0.014x\). The exceptional case (61) carries \((n,\widetilde r)x^{1-\lambda+\epsilon}\); p. 25 counts the large gcds. The small-gap argument on p. 26 invokes the inverse-square-root conductor bound from Lemma 5. The separate small-modulus bound (57) on pp. 22–23 cites Prachar. These pages identify the input to the final gap estimate; a classification of every constant in Chen–Pan's proof would also require auditing that earlier estimate. [Chen–Pan, Shandong University archive, PDF pp. 9–35](https://lxbwk.njournal.sdu.edu.cn/CN/article/downloadArticleFile.do?attachType=PDF&id=180#page=9)

Lu published in *Journal of Number Theory* **130** (2010). Pintz II (1.8) specifies the ineffective threshold of Lu's \(0.879\) result. Pintz's Theorem 1 specifies one for \(0.72\). Thus \(E_{\mathbb P}(Y)\ll Y^{19/24}\) follows unconditionally by exponent comparison. Pintz I uses Siegel's theorem in its major-arc lower bound (11.11) and its final error (11.53). Pintz II records Chen–Liu's saving \(0.05\). Lu's publication, exponent and effectivity classification could be verified. The full text was unavailable through the publisher interfaces used, so Lu's internal choices of \(P,Q_0,T\) remain unverified here. [Lu](https://doi.org/10.1016/j.jnt.2010.03.017) · [Pintz II, §1 and Theorem A](https://arxiv.org/pdf/1804.09084) · [Pintz I, §11](https://arxiv.org/pdf/1804.05561)

In Li's proof the arcs use \(Y=x^{0.0862}, Q=x/Y\). Lemma 7 applies Chen–Pan's Lemma 8 to bound the number of large minor-arc coefficients. On the major arcs, the branch without an exceptional character already uses the numerical product bound \(I_1 I_2\le0.311\) in (5.4). In §6 the positive difference \(0.6601-2.0797\cdot0.311-10^{-9}>0.01\) supplies the margin. The exceptional branch (6.1) retains an error proportional to \(x^{1-0.0862+\epsilon}(n,\widetilde q)\). These are verified examples of the numerical and conductor constraints that a bare density exponent does not supply. The attribution to Chen–Pan concerns the minor-arc lemma as cited by Li. [Li, Lemma 7, (5.4), (6.1) and §6](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf)

Zhao's January 2026 preprint states an ineffective exponent \(7/10\) in Theorem 1.1. Its Theorem 1.2 bounds weighted near-one zeros grouped by characters of a single modulus subject to a conductor condition on each character quotient. This is additional information beyond the unrestricted family count in §1. The comparison and Lean transfer above already follow from Pintz's earlier result. [Zhao, v2, Theorems 1.1–1.2](https://arxiv.org/html/2511.05631v2)

## 6. Exact certificates and kernel boundary

The [standard-library Python lab](twozone_exponent_lab.py) regenerates [the exact JSON certificate](results.json). Linear-fractional derivatives have the sign of \(ad-bc\) for \((a\sigma+b)/(c\sigma+d)\) on a positive denominator. Endpoint comparisons certify the continuous rational optimizations. The conductor, rational-approximation, split and strip grids are additional regressions. No grid serves as a proof about zeros. The byte comparison in <code>--verify</code> is read-only.

The [standalone Lean package](../../lean/TwoZoneZeroDensity1Plus1/README.md) uses an executable predicate equivalent to the stated existential prime-pair definition. It reuses AA2's finite prime-power, local ratio and divisor-count proofs under the package's own namespace. The kernel derives the residual budget, Page's small-conductor loss, the discard mask, finite mean-square charging and aggregation. It computes the three zero masses from a supplied finite list, preserving multiplicities. The analytic inputs bound those masses and supply the primitive residual norm, signed pole terms and a mean-square estimate. Mellin inversion, actual \(L\)-functions, the named density estimates, the real Fourier integrals and their instantiation are proved or cited in the manuscript. The separate comparison with Pintz explicitly takes his exceptional-set theorem as its literature input.

For a schedule with period \(d\), the kernel sets \(x=2^k\), \(X=2x\), \(t=2^{\lfloor k/d\rfloor}\), \(U=t^{u}, H=t^\ell, M=t^m, S=t^s\). Here \(H\) is the inverse-gap scale, \(M\) is the energy saving, \(S\) is the count saving, and \(t\) pays logarithmic and divisor losses. Set the formal height to \(1/128\), normalize both Fourier coefficients by \(X\), and use weight \(\Lambda(j)w(j/X)/\sqrt X\). Then \(A/X\ge8/128\). The power identities tested in Lean give \(S t\le U,\ SH^2\le M\). In the Page case \(U t^2\le H^2\) transfers \(1\le g^2rt^2\) to \(1\le gH\) on small conductors. In the Siegel case choose \(\kappa\) so that \(1\le gt\) eventually. The strict inequalities for truncation and for \(M\) absorb all constants and logarithms. The floor in \(t\) changes the scales by bounded factors for each fixed schedule. This identifies the narrow schedules with the analytic proof.

The schedules at width \(1/5275\) have \(d=4\cdot5275j,\ s=2j-3\) or \(4j-3\) for every \(j\ge2\). The concrete choices \(j=15827,3957\) give AB2.1 and AB2.2. For the projected family use \(\varpi_j=(5j-1)/(24j)\); the kernel gives exponents \((86j+5)/(96j)\) and \((76j+7)/(96j)\) **conditional on that schedule's inputs**. A supplied analytic block constant \(C\) and starting block \(k_0\) give \(K=3C+24+(2^{k_0})^s\) and the explicit all-cutoff inequality
\[
 E_{\mathbb P}(Y)^d \le (dK\,2^d\,2^{d-s})^d Y^{d-s}\qquad(Y\ge4,\ Y\in\mathbb N).
\]
For a real \(Y\ge4\), take \(n=\lfloor Y\rfloor\). The kernel's <code>floor_coverage</code> identifies the same integers in both counts. Its <code>all_field_cutoffs</code> transports the power inequality using \(n\le Y<n+1\). No finite verification of the Goldbach conjecture is an input to the transfer. Build and audit commands appear in the package README.
