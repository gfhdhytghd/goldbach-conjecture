# Two-prime Goldbach exceptions above the short-interval exponent \(74/477\)

Let \(E(X,H)\) count even integers \(n\ge4\) in \((X,X+H]\) which have no representation \(n=p+p'\) by two primes. The primes can coincide.

**Theorem 1.** Let \(74/477<\theta\le1\). For any rational
\[
 0<a\le\min(1/100,\theta-74/477),\qquad d_a=\frac{a}{16\cdot10^{20}},
\]
there are computable \(C_a,X_a\) such that for all integers \(X\ge X_a\),
\[
 E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta-d_a}.                    \tag{1}
\]
In particular (1) holds at \(3/16,2/11,17/100,1/6,7/43\) and \(17/107\). An input certificate for a real \(\theta\) need only supply the displayed rational lower slack. One pair \(C_a,X_a\) works throughout its permitted range of \(\theta\).

Two estimates give this range. The local energy of the short prime sum admits \(h=\log_Y H>37/159\). At high ordinates we retain the Jacobian \(M/d\) for a difference of size \(d\) and integrate the log-ratio fourth moment in continuous time. At low ordinates we apply a large-values bound to the **square** of one character polynomial. On peripheral arcs we pair each sparse short zero with the long prime sum in physical space. A bilinear derivative estimate there admits \(Y=X^y\), \(y>2/3\). The intersection gives \((2/3)(37/159)=74/477\). Section 7 identifies the equality cases for these particular estimates. Neither individual large values nor a change in a zero-density slope alone gives (1).

We use the central arithmetic and the harmonic localization from [AH2, §§2–5](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md). We give the changes of parameters, the new moment and oscillation estimates, and the transfer below. The previous paired-zero argument and its critical-line endpoint are in [AG3, §§4,7](../wave13_1plus1_twoscale_subquarter_short/THEOREMS.md). Published reference points include [Matomäki's short-interval exceptional-set theorem](https://doi.org/10.1007/s00605-008-0561-1) and [Grimmelt's logarithmic exceptional-set estimate](https://arxiv.org/abs/1910.05187).

## 1. Dissection

Put \(L=\log X\) and use fixed effective smooth cutoffs \(W_F(x)=w_F(x/Y)\), \(W_G(x)=w_G((X-x)/Y)\). Their supports and unit plateaux in the scaled variable are \([1/4,3/4],[3/8,5/8]\) and \([1/8,7/8],[1/4,3/4]\), respectively. AH2 §1 gives an explicit choice with computable derivative bounds. Write \(S_i(\alpha)=\sum_m\Lambda(m)W_i(m)e(\alpha m)\), where \(e(z)=\exp(2\pi iz)\). Use
\[
\begin{gathered}
 c=37/159,\quad b=74/477+a,\quad y=2/3+a,\quad Y=X^y,\quad H=\lfloor X^b\rfloor,\quad h=b/y,\\
 \omega=a/10^8,\quad v=\omega/10^5,\quad \lambda=a/10^{20},\quad
 g=\lambda/8,\quad P_c=\lfloor X^\omega\rfloor,\quad P=\lfloor X^\lambda\rfloor,\quad
 Q_0=\lfloor X^{b-4\lambda}\rfloor .
\end{gathered}                                                           \tag{2}
\]
In particular \(c<h<1/4\), since \(b-cy=(1-c)a\). At each reduced \(a_0/q\), let \(\xi=\alpha-a_0/q\bmod1\). The central set \(C\) has \(q\le P_c,\ |\xi|\le P_c/(qY)\). The wide set \(M\) has \(q\le P,\ |\xi|\le1/(qQ_0)\). Set \(A=M\setminus C,\ \mathfrak m=\mathbb T\setminus(C\cup M)\). Fraction spacing \(1/(qq')\) proves disjointness within each system and rules out overlap with a different center across systems, since \(2P_c^2<Y,\ 2P<Q_0,\ P_c/Q_0+PP_c/Y<1\). Write \(R_B(n)=\int_B S_FS_G e(-n\alpha)d\alpha\); these coefficients are real on the symmetric sets used here.

For \(X<n\le X+H\) the physical convolution \(J(n)=\int W_F(x)W_G(n-x)dx\) lies in \([Y/4,Y]\) once \(H\le Y/8\). All inequalities of scales below hold beyond computable thresholds. Fixed constants in dyadic supports contribute \(O(1/\log Y)\) to exponents. Equivalently one can normalize the lengths against their actual total product, which differs from \(Y\) by a bounded factor. Each exponent inequality below is piecewise affine with bounded coefficients, so changing these coordinates within \(O(1/\log Y)\) costs only a fixed factor, including at shared faces.

## 2. Central zeros at the larger height

Write \(u=1-\Re\rho,\ Q=P_c,\ v_c=10^{-7},\ M_0=1/(50\omega)\). We use regular zeros of primitive characters of conductor \(\le Q\), including zeta, counted with multiplicity. Set aside the unique real zero \(1-\delta\) with \(\delta L<M_0\), if one exists. Put \(D=\min(1,\delta L)\) in that case and \(D=1\) otherwise. The new long central ordinate cutoff is at most \(32(X/Y)P_c<X^{0.34}\). AH2's bound for height \(X^{1/4}\) cannot be used unchanged here.

**Lemma 2.** For \(|\gamma|\le X^{0.34}\), every regular zero has \(uL\ge M_0\), and the cumulative regular count for \(M_0/L\le z\le v_c\) is at most \(\exp(.20zL)\). On this strip
\[
 D\ge\tfrac13 e^{-.70uL},\qquad
 D\ge\tfrac13 e^{-.01uL}\quad (|\gamma|\le32X^\omega).
\]
At heights \(T_F=32P_c,\ T_G=32(X/Y)P_c\) this implies in the respective slots, with \(s=y,1\),
\[
  \sum_{\mathrm{reg},\,|\gamma|\le T_i} X^{-su}
       \le 10^{-9}D^{21/20}+o(D).                                        \tag{3}
\]
All thresholds and implicit constants are effective.

*Proof.* The family zero-free region below height 10 and Khale's region above 10 give the stated exclusion except for the one possible primitive quadratic real character. At large heights the denominator of Khale's width is at most \(50\omega L\), effectively for fixed \(\omega\). In the exceptional case the conductor \(r>400000\) and \(\delta\ge100/(\sqrt r\log^2r)\). For \(D<1\) induce a regular and the exceptional character to their least common multiple \(q\le Q^2\). Jutila's repulsion gives
\[
 \delta\ge (1-6u)\{8\log B\}^{-1}B^{-2.01u/(1-6u)},\qquad B=q(1+|\gamma|).
\]
Here \(\log B/L\le .341\) and it is at most \(4\omega\) for the shorter height. The stated factors follow. If \(B\) lay below Jutila's effective starting point then \(r\) would also be bounded and the individual gap above would exclude \(D<1\) effectively. [Thorner–Zaman, §2 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4) · [Khale, Theorem 1.1](https://doi.org/10.1093/qmath/haae010) · [Jutila, *On Linnik's constant*, Theorem 2](https://journals.msp.org/mscand/article/download/1943/1942/1974)

For the numerical prefactor in the near-one count, use the detector in AH2 §2 with
\[
 h_c=10^{-4},\quad W=X^{.0025},\quad U=X^{.04},\quad V_c=UW,\quad
 Z=X^{.08},\quad B_0=U/L^2,\quad K_0(n)=e^{-n/Z}-e^{-n/B_0}.
\]
Here \(V_c\) is only a sieve cutoff. Write \(\Psi(n)=\sum_{i\mid n}\psi_i\), with \(\psi_i=\mu(i)\) up to \(U\), then \(\mu(i)\log(V_c/i)/\log W\) up to \(V_c\). Use \(\Theta(n)=\sum_{i\mid n,\ i\le W}\mu(i)\log(W/i)/\log W\). Extend the weights by zero. Graham's mean-square estimate gives \(\sum\Psi(n)^2K_0(n)/n\le100\), uniformly eventually. Indeed its partial summation bound is \(1+2(\log(Z/U)+3)/\log W\). The limiting mean of \({\bf1}_{(n,q)=1}\Theta(n)^2\) is nonnegative and at most \(2/\log W\), by comparison with the unrestricted square. It is the residue at 1 of its Dirichlet series. [Pintz, (3.14)–(3.38)](https://arxiv.org/pdf/1804.05552) · [Graham's mean-square estimate](https://doi.org/10.1016/0022-314X(78)90010-0)

For \(|t|\le 2X^{.34}+L^2\) the \(L\)-functions of modulus \(\le Q^2\) on the line \(1-h_c\) have size \(\le X^{.016h_c}\), eventually effectively. Ford's Hurwitz estimate after summing residue classes costs \(q^{h_c}\) and \((2+|t|)^{4.45h_c^{3/2}}\), apart from logs and a computable constant depending on \(h_c\). Summing the initial Hurwitz terms costs \(O_{h_c}(q^{h_c})\). Bounded heights follow by Euler summation. The exponent divided by \(h_c\) is at most \(2\omega+.341(4.45)/100+o(1)<.016\). [Khale, §2.2, (2.4)](https://arxiv.org/pdf/2210.06457)

For each selected zero of height \(>X^{2\omega}\), shift the Mellin integral for \(\sum\Psi\Theta\chi(n)n^{-\rho}e^{-n/Z}\) to Dirichlet real part \(1-h_c\). The zero cancels the Gamma pole. The possible zeta residue is exponentially small at these heights. The finite lcm sum costs \(O_{h_c}((V_cW)^{h_c})\), by summing over the gcd. At cutoff \(B_0\) the Dirichlet sum is \(1+o(1)\) because \(\Psi\) vanishes on \(1<n\le U\). In the Gram matrix of the detected sums use \(\sum\Theta(n)^2 K_0(n)\chi_i\bar\chi_j(n)n^{1-\rho_i-\bar\rho_j}\). On the shifted line the finite factor costs \(O_{h_c}(W^{2h_c})\) and the weight costs \(O_{h_c}(B_0^{2v_c-h_c})\). Gamma decay handles the tails \(|\Im s|>L^2\) in both shifts. The two error exponents in units of \(h_c\), before logarithms, satisfy
\[
 .08(v_c/h_c-1)+.045+.016<-.01,\qquad
 .04(2v_c/h_c-1)+.005+.016<-.01.
\]
Thus the detected modulus with weight \(K_0\) is at least \(1/2\). The Gram error is at most \(1/800\) per pair for large effective \(X\).

The Gram pole occurs only for identical primitive characters. By the residue bound for \(\Theta^2\), its modulus is at most
\[
 (2/\log W)Z^{2z}\min\big(\log(Z/B_0),\,2/|\gamma_i-\gamma_j|\big).
\]
This follows by integrating the difference of the two cutoff powers against the log-scale and using \(|\Gamma(1+w)|\le1\) for \(0\le\Re w\le2v_c\). For a single character, any ordinate bin of width \(1/L\) contains at most \(10(1+zL)\) selected zeros by Thorner–Zaman Lemma 2.9 with radius \(z+2/L\). For \(J_0\) selected high zeros, sum the preceding minimum over occupied bins on either side, isolating the nearest bins. The harmonic sum is at most \(2+\log(2J_0)\) per side apart from the factor \(2L\). With \(m=zL\), the resulting row sum is bounded by \(10^6(1+m)(1+\log(2J_0))e^{.16m}\). These estimates include repeated zeros.

Align phases of the detected sums. Cauchy–Schwarz gives \(J_0^2/4\le100\sum_{ij}|B_{ij}|\) for this Gram matrix, absorbing the uniform error on the left. For \(J_0\ge1\) we obtain \(J_0\le10^{10}(1+m)(1+\log(2J_0))e^{.16m}\). Using \(1+\log(2J_0)\le10J_0^{1/10}\) gives \(J_0\le e^{.19m}\) for \(m\ge10^4\) (substitute at \(10^4\), then differentiate). For \(|\gamma|\le X^{2\omega}\) Thorner–Zaman Theorem 1.2 gives at most \(10^{88}(10^{421}X^{198\omega})^z\le e^{.01m}\) for \(m\ge M_0\) eventually. Combining yields \(e^{.20m}\).

For (3) on \(u\le v_c\), divide the weights by \(D^{21/20}\). The remaining exponential decay exceeds .20 by more than .06 in the long slot and .40 in the short slot. Integrating the cumulative count from \(M_0\) bounds the normalized sum by \(10^{-9}\). On \(v_c<u\le1/5\) use Jutila (1.8) with slope \(2.01\log_X(Q^2(T_i+1))\). On \(1/5<u\le1/2\) use Montgomery's \(3/(1+u)\) slope times the same height exponent, at most \(2.5\log_X(Q^2(T_i+1))\), apart from logs. Beyond \(1/2\) count all \(O(Q^2(T_i+1)L)\) zeros. For the long slot the first two slopes are below .69 and .86, and the total-count exponent is below .35. For the short slot all three are below .01. Weighted partial summation in each strip therefore saves more than \(\omega/2\) even at its left edge; for the last strip compare the total count with \(X^{-s/2}\). The individual real gap gives \(D\gg X^{-\omega/2}/L\). This proves the claim. [Jutila, (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Montgomery's density bound in Pintz, Lemma 4.16](https://arxiv.org/pdf/1804.05561)

**Central coefficient.** We recall how (3) enters the arithmetic calculation to specify the dependence on the scales. Expand on units, induce primitive characters, and apply the smooth explicit formula. Nonunits and omitted Euler factors cost \(O(qL^2)\) per prime polynomial; the integrated central error is \(O(P_c^3 L^{O(1)})\). For conductor \(d\) retain ordinates up to \(16\max(P_c/d,\sqrt{P_c})\) in \(F\), and \(32(X/Y)\max(P_c/d,\sqrt{P_c})\) in \(G\). Integration by parts \(j\) times bounds the omitted tail by \(O_j(Y(X/Y)L^{O(1)}P_c^{-(j-1)/2})\), sufficient for any fixed power. The \(L^2(d\xi)\) norm of a regular transform is at most \(4\sqrt{Y}X^{-su}\) by Plancherel. Sum over centers at fixed modulus before absolute values. The arithmetic bound for the sum over common conductor multiples is \(4\sqrt3\,\mathfrak S(n)\) for each primitive character pair, where \(\mathfrak S(n)\ge1\) on even \(n\). Thus (3) bounds the regular terms by \(\mathfrak S(n)YD/1000\) eventually. The proofs of the Gauss-sum bound and the arithmetic completion only use \(H=o(Y),\ Y=o(X)\) and the supports in §1; all are valid here. [AH2, §3, (7)–(11)](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

For specificity, completion of the pole and real-zero slots costs \(O_\nu(Y X^\nu (n,r)/P_c)\), taking \(r=1\) when no zero is set aside. The mixed coefficient, if nonzero, has relative modulus \(<1/365\), as does the square coefficient on its support. With zero mixed coefficient the square ratio has modulus at most one. Its deficit against the pole is at least \((1-e^{-\delta L/2})J\ge DJ/4\); if some \(p\ge5\) dividing \(r\) fails to divide \(n\), the deficit is at least \(2J/3\). Discard \((n,r)>\sqrt{P_c}\), and for \(r>X^g\) also the multiples of \(r^*=\prod_{p\ge5,\ p\mid r}p\). The latter spacing is at least \(r/24\). For \(r\le X^g\), \(D\gg X^{-g/2}/L\) pays for completion. Otherwise there is a constant main-term margin. On retained even targets,
\[
 R_C(n)\gg YD\quad(r\le X^g\text{ and a selected zero}),\qquad
 R_C(n)\gg Y\quad\text{otherwise}.                                      \tag{4}
\]
The discard count is \(O_\nu(X^\nu(H P_c^{-1/2}+1)+24H X^{-g}+1)\), by the elementary progression count \(H/d+1\). All arithmetic constants and choices of \(\nu>0\) in this argument are effective.

## 3. Peripheral arcs against the physical prime sum

**Lemma 3 (a shifted logarithmic phase).** Suppose \(z\asymp X\), \(J\subset[X-Y,X]\) is an interval on which \(Y/4\le z-u\le3Y/4\), and
\[
 X^{3\omega/4}\le|\gamma|\le X,\qquad \alpha\in\mathbb R.
\]
Uniformly in these parameters,
\[
 \left|\sum_{u\in J}\Lambda(u)e(\alpha u)(z-u)^{i\gamma}\right|
                 \ll_a Y X^{-\omega/2000}.                               \tag{5}
\]

*Proof.* We use the following form of the eighth derivative test. If \(|f^{(8)}|\asymp F/L_1^8\), with constant sign on an interval of length \(O(L_1)\), the sum of \(e(f)\) on any subinterval is
\[
 \ll L_1\{L_1^{-1/128}+(F/L_1^8)^{1/254}+F^{-1/128}\}+O(1).
                                                                            \tag{6}
\]
The comparison constants in the derivative condition must be fixed. The constants in (6) are effective. To see uniformity for shorter subintervals, apply the test at their actual length with the same derivative bounds. After multiplication by that length all three terms are nondecreasing in it. Lengths \(\le9\) cost \(O(1)\). For \(L_1\ge X^{1/7}\) and \(X^{\omega/2}\ll F\ll X\), (6) costs \(O(L_1 X^{-\omega/300})\). [Arias de Reyna, explicit \(d\)-th derivative test, (2)](https://arxiv.org/pdf/2407.02094)

Use the order-five Heath-Brown identity at scale \(2X\), with dyadic boxes as in AH2 §5.2. The Möbius variables have upper bound \((2X)^{1/5}\). If a size exceeds \(X^{2/3}\), it is smooth. Group its complementary variables into a coefficient of size \(M\ll X^{1/3}\). For fixed integer \(m\asymp M\) the inner range in \(n\) has length \(O(L_1)\), \(L_1=Y/m\gg X^{1/3}\). The eighth derivative of \(\alpha mn+(\gamma/2\pi)\log(z-mn)\) has absolute size comparable to \(|\gamma|/L_1^8\); it has constant sign. Remove the optional log and the individual smooth cutoff by partial summation. Summing (6) over \(m\) gives \(O(Y X^{-\omega/300+2\epsilon})\) per box, with \(\epsilon=\omega/10^7\); grouped divisor coefficients cost at most \(O_\epsilon(X^\epsilon)\).

Every remaining box has a bilinear grouping \(MN\asymp X,\ X^{1/3}\ll M,N\ll X^{2/3}\). Use a single size in that range or multiply smaller sizes until crossing \(X^{1/3}\). All normalizing constants from a box are bounded. Orient the grouping with \(M\ge N\); thus \(N\ll \sqrt X\). Let \(K_1=Y/M\gg X^a,\ L_1=Y/N\gg X^{1/6}\). Both grouped coefficients are \(O_\epsilon(X^\epsilon)\). Cauchy in \(m\), then expansion of the inner square over \(n,n+d\), costs \(O_\epsilon(M X^{4\epsilon})\) times the sum, over \(n\asymp N,\, |d|\ll K_1\), of the absolute \(m\)-sum. The common \(m\)-support is an interval of length \(O(L_1)\). The grouped \(m\)-weights disappear by Cauchy, and the other two coefficients are independent of \(m\). The original cutoff \(mn\in J\) produces the intersection of two intervals.

The diagonal and \(|d|\le K_1X^{-\omega/4}\) contribute \(O_\epsilon(M N K_1 L_1 X^{4\epsilon-\omega/4})\); the \(+1\) is absorbed because \(K_1X^{-\omega/4}\gg1\). For larger \(|d|\), the difference phase has an added linear term \(\pm\alpha md\), and its eighth derivative has absolute value
\[
 \asymp |\gamma|\left|
 \left(\frac{n+d}{z-m(n+d)}\right)^8-
 \left(\frac{n}{z-mn}\right)^8\right|
 \asymp L_1^{-8}\,|\gamma|\, |d|/K_1.                                   \tag{7}
\]
Indeed the derivative in \(x\) of \(x/(z-mx)\) is \(z/(z-mx)^2\asymp X/Y^2\) between the endpoints. The two ratios have size \(\asymp N/Y\), and the sign of their difference is fixed by \(d\). Thus \(F=|\gamma||d|/K_1\gg X^{\omega/2}\) and \(F\ll X\). Apply (6). Since \(M N K_1 L_1=Y^2\), taking the square root and paying for the logarithmically many boxes gives (5). This calculation explains the use of a phase shifted by \(z\asymp X\): the numerator \(z\) in the derivative in \(x\) is essential. The unrestricted linear term also allows the original twist \(e(a_0u/q)\) on the long slot.

**Lemma 4.** \(R_A(n)\ll_a Y X^{-g}L^{O(1)}\), with a strict spare power, uniformly on the target block.

*Proof.* On each side of a center, divide the peripheral arc into dyadic, possibly clipped intervals \(I:\Xi\le|\xi|\le2\Xi\). Write \(X^k=Y\Xi\). Then
\[
 \omega-2\lambda\le k\le y-b+8\lambda.                                  \tag{8}
\]
Expand **only the short polynomial** on units into primitive character sums. The induced-character and nonunit error on the arcs is \(O(Y P^2 Q_0^{-1} L^{O(1)})\) after integration. Each character multiplier has modulus \(\le1\). There are at most \(O(P^4 L)\) terms even with the cruder pair count of AH2. In the short explicit formula, the wrong sign and all \(|\gamma|\) outside \([Y\Xi/10,32Y\Xi]\), including the pole and a real zero, have negligible total contribution apart from the \(O(1)\) trivial-residue error per sum. Repeated integration by parts in \(x/Y\) gives a bound \(O_j(Y^{1-u}(Y\Xi+|\gamma|)^{-j})\) there. By (8) an effective \(j\) pays for all tails. The \(O(1)\) error meets \(|S_G|\ll YL\) and the arc widths. [AH2, §§3–4, (12)–(14)](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

For a fixed short character the squared \(L^2(d\xi)\) norm of any subset of these zero transforms is \(\ll Y L^{O(1)}\sum_\rho Y^{-2u}\); in the coordinate \(\log(x/Y)\) the normalized Gram entries decay as \((1+|\gamma-\gamma'|)^{-2}\), with polylogarithmic row sums. Pair the part \(u>v\) with the whole long prime sum by Cauchy and periodic Parseval. In the short strips \(u\le1/5,\ 1/5\le u\le1/2\) the cumulative density slopes in \(X\)-units are \(\le2.01(k+2\lambda),\,2.5(k+2\lambda)\) up to logarithms. Both are \(\le 2y-1/25\). In fact the second deficit is \((5b-y)/2-25\lambda>1/25\) and \(k+2\lambda\ge0\). The total count past \(u=1/2\) has exponent \(k+2\lambda\le y-1/25\). Partial summation gives \(\sum_{u>v}Y^{-2u}\ll X^{-v/25}L^{O(1)}\). Half this exponent pays for the centers since \(v/50>4\lambda+g\).

The number of short zeros with \(u\le v\) is \(O_a(X^{2v})\) for each character by Jutila and (8). For one such mode put \(M_{\rho,F}(\xi)=\int W_F(x)x^{-u+i\gamma}e(\xi x)dx\) and \(K_I(s)=\int_I e(s\xi)d\xi\). Fubini and \(z=x+\ell\) give the exact expression, apart from a constant unit phase,
\[
 \int K_I(z-n)\sum_\ell \Lambda(\ell)W_G(\ell)e(a_0\ell/q)
                  W_F(z-\ell)(z-\ell)^{-u+i\gamma}\,dz .                 \tag{9}
\]
On its support \(z=X+O(Y)\). The product of the two weights and \((z-\ell)^{-u}\) has supremum plus total variation \(O(Y^{-u})\), uniformly in \(z\) and \(u\in[0,1]\). Apply partial summation and (5), since \(|\gamma|\ge X^{3\omega/4}\) eventually by (8), and \(|\gamma|\ll Y\Xi<X\). The integral of \(|K_I(z-n)|\le\min(|I|,1/(\pi|z-n|))\) over this \(O(Y)\) support costs \(O(L)\). Thus (9) is \(O_a(Y^{1-u} X^{-\omega/2000}L)\). Finally \(2v+4\lambda+g<\omega/2000\), proving the assertion.

The old short Gram condition at slope \(A_0>2\) reads \(2y>A_0(y-b)\), equivalently \(y<A_0 b/(A_0-2)\). The ratios for \(A_0=5/2,12/5,7/3,30/13\) are respectively \(5,6,7,15/2\). In AH2 the ratio 5 came from the Montgomery upper bound \(3/(1+u)\le5/2\) at the left edge \(u=1/5\) of the middle strip.

The \(30/13\) character slope is available here from a separate theorem. Guth–Maynard Theorem 1.2 counts zeros of zeta. Chen–Gupta–Li Theorem 1.2 gives, for \(0<u<1/2\), the fixed-modulus family estimate
\[
 \sum_{\chi\bmod q}N(1-u,T,\chi)
 \ll_\epsilon (qT)^\epsilon
 \big\{(q^{7/3}T^2)^u+(qT)^{30u/13}\big\}.
\]
The ratio of the first base to the second is \((q/T^{12})^{1/39}\). At either peripheral stationary height \(q\le P\ll T\) by (8), so the second term suffices. Summing this family result over \(q\le P\) costs at most \(P\), in addition to the existing powers of \(q\). In the bulk region \(u>v\) the epsilon can be chosen smaller than a prescribed fixed multiple of \(v\) times the slope margin. Thus this input really does allow the \(15/2\) short Gram ratio at zero perturbation. The uniform \(7/3\) exponent alone would give 7. [Guth–Maynard, Theorems 1.1–1.2](https://arxiv.org/pdf/2405.20552) · [Chen–Gupta–Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296#page=3)

In the old two-zero calculation, at \(u_2=1/2,\ X^t=X\Xi\), the long absolute exponent after curvature was \(t-1/2-(t-1+y)/2=(t-y)/2\). The limiting \(30/13\) slope at this edge exceeds the total-count exponent by \(2t/13\). The total count still gives the better bound and still requires \(1-b<y\) at the outer edge. Together with \(cy<b\) this forces \(b>37/196>3/16\), even with the improved short ratio. A zeta twelfth moment alone also does not yield a fixed-character or signed two-slot estimate at this edge. The proof of Lemma 4 uses (5) and the classical effective bulk bounds above, independently of the implied constant in the newer character-density theorem. [AG3, §7](../wave13_1plus1_twoscale_subquarter_short/THEOREMS.md)

## 4. Local energy outside the wide arcs

**Lemma 5.** Uniformly for \(\alpha\notin M\),
\[
 \int_{\|\xi-\alpha\|\le1/(2H)}|S_F(\xi)|^2\,d\xi
               \ll_a Y X^{-\lambda/2} L^{O(1)}.                           \tag{10}
\]
We use base \(Y\) in §§4–5. Put \(p=\lambda/y,\ V=Y^p,\ e_0=h-c\). Thus \(V\asymp P,\ e_0/p=(1-c)10^{20}\). In particular \(5(h-3p)>1,\ 4(h-3p)>2/3,\ 2/3<1-h,\ 2p<(1-h)/6\).

### 4.1. Reduction to Dirichlet polynomials

Dirichlet approximation of order \(P\) at the center gives \(q\le P,\ \alpha=a_0/q+\beta\) with
\[
 1/(qQ_0)<w=|\beta|\le1/(qP),\qquad qwH\gg V^4,\qquad B=wH\gg V^3.
\]
The lower inequality is a consequence of \(\alpha\notin M\). The separate approximation of order \(Q_0\) has denominator \(>P\); no estimate below uses that denominator in a character sum. Partition the support of \(W_F\) into a bounded number of smooth dyadic blocks. Remove the nonunit prime powers at cost \(O(L^2)\) in supremum norm. The arbitrary-parameter harmonic localization of MRT Proposition 5.1(i), with parameter \(P^{-1/3}\), and the unit-frequency Gauss sum expansion reduce (10) to bounding, on \(O(L)\) dyadic height intervals,
\[
 \mathcal I=\frac{1}{qB^2Y}\int_{|t|\asymp T}
     \left(\sum_{\chi\bmod q}\int_{t-B}^{t+B}|D(s,\chi)|\,ds\right)^2dt
          \ll_a V^{-1/2}L^{O(1)}.                                        \tag{11}
\]
Here \(D\) is the \(n^{-1/2-is}\)-normalized polynomial of a Heath-Brown box. The Gauss coefficient is \(\le\sqrt q/\varphi(q)\) and \(q/\varphi(q)\ll L\). The localization error relative to \(Y\) is \(O((P^{-1/3}+B^{-1})^2 L^2)\) by Cauchy on the moving box. Actual upper heights satisfy \(T\ll wY V^{1/3}\), and the enlarged range including all shifts satisfies
\[
  wYV^{-1/2}\ll T\ll wY V^{1/2},\qquad Y/H\ll T\ll Y.
\]
For the sharper upper limit, shifts \(O(B)+O(V)=o(wY V^{1/3})\) suffice. Fixed factors are immaterial. [MRT, Proposition 5.1, (70)](https://arxiv.org/pdf/1707.01315v3#page=42) · [AH2, §5.1](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

Use \(\Lambda=\sum_{j=1}^5(-1)^{j-1}\binom5j m_0^{*j}*{\bf1}^{*(j-1)}*\log\) on \([1,2Y]\), \(m_0=\mu\,{\bf1}_{n\le(2Y)^{1/5}}\). The omitted fifth convolution power has support above \(2Y\). Smoothly partition the factors, retaining the Möbius cutoff, and remove the product weight by Mellin inversion on the log scale. Its kernel is integrable, and beyond common shifts \(V\) integration by parts more than \(100/p\) times gives a negligible tail. A grouped polynomial of size \(N\) has unnormalized coefficients bounded by a fixed divisor function times \(O(L)\) and squared coefficient sum \(O(NL^{O(1)})\).

A grouped size in \([V^2,H/V^2]\) gives Type II. If all sizes avoid this range, multiply sizes below \(V^2\) until reaching \(V^2\), if possible; the product is then below \(V^4<H/V^2\). Otherwise the total small product has size \(N\ll V^2\). Each remaining size \(M_i\gg H/V^2\) is smooth since \(h-2p>1/5\). There are between one and four of them since \(5(h-2p)>1\). They satisfy \(N\prod M_i\asymp Y\); order them by size and put \(m_i=\log_Y M_i,\ m=m_1,\ \tau=\log_Y T\).

For Type II the short-window mean square followed by the full-height mean square gives \(O((qB+N)(qT+Y/N)B L^{O(1)})\) before division in (11). Indeed separate the two factors by Cauchy in the joint time/character integral and integrate the second factor by Fubini. The estimate for one size \(N\) on a time interval of length \(U\) is \(O((qU+N)L^{O(1)})\), by orthogonality and logarithmic frequency spacing within a residue class. After division the four terms have budgets \(qwV^{1/3},\,1/N,\,NV^{1/3}/H,\,(qwH)^{-1}\), each \(O(V^{-2/3})\).

For \(d_1,d_2\) apply the short-window mean to the \(N\)-factor and two smooth full-height fourth moments to the remaining factors (a missing factor can be 1). Each fourth moment summed over all characters is \(O_a(qT V^{1/12}L^{O(1)})\). For clarity, Jutila's estimate summed over \(R\) spaced intervals of length \(T_0=V^2\sqrt T\) is
\[
 \ll_\epsilon q(qT)^\epsilon\{R T_0+(RT)^{2/3}\}.
\]
Take alternate intervals covering the dyadic range with \(R\ll1+T/T_0\) and \(\epsilon=p/32\). Mellin inversion of the individual smooth cutoff expresses each normalized polynomial as an integrable rapidly decaying average of \(L(1/2+i(t+s),\chi)\), apart from a rapidly decaying principal residue. Bounded shifts \(|s|\le V\) preserve the hypotheses, and elementary polynomial growth and integration by parts give negligible tails. A logarithmic weight costs log factors. Thus the normalized bound for (11) is \(O_a(V^{1/12}(qwV^{1/3}+NV^{1/3}/H)L^{O(1)})\), below \(V^{-1/2}\). [Jutila, Theorem 3](https://doi.org/10.4064/aa-57-2-93-114) · [MRT, Proposition 2.13](https://arxiv.org/pdf/1707.01315v3#page=24) · [AH2, §§5.3,5.6, smooth Mellin transfer](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

### 4.2. Two estimates for the log-ratio polynomial

For \(d_3,d_4\) let \(A(t,\chi)\) denote the shortest normalized smooth factor and \(G(t,\chi)\) the product of all other factors. Write \(M=M_1,\ K=H/V^3\). The following reduction will be used at middle and high heights. Cauchy in (11) and overlap of the time windows bound its numerator by
\[
 \ll B\int\sum_\chi |G(t,\chi)|^2
          \left(\sum_\psi\int_{t-2B}^{t+2B}|A(s,\psi)|^2\,ds\right)dt .
\]
The parenthesis is at most \(L^{O(1)}(H/P+V^3 U(t))\), where, with fixed support constants,
\[
 U(t)=\frac K M\sum_{1\le d\ll M/K}
     \max_{J\subset[c_1M,c_2M]}
     \left|\sum_{r\in J}\exp\!\left(it\log\frac{r+d}{r-d}\right)\right|.
\]
Here \(r-d\) and \(r+d\) are positive on the relevant support (or restrict \(J\) accordingly). To obtain this, majorize the time window by a nonnegative smooth function at scale \(H/(qP)\) with compactly supported Fourier transform. Character orthogonality and division into classes modulo \(2q\) impose shifts of the indicated form. Each shifted smooth amplitude has total variation \(O(L^2/M)\), since \(d\ll M qP/H\); partial summation permits an interval maximum. Drop the divisibility condition on \(d\) after absolute values. The diagonal \(H/P\) in (11) gives \(O((T/(wYP)+1/(PqwM))L^{O(1)})=O(V^{-2/3}L^{O(1)})\). This step preserves the gain from \(q\) where the saving is only a small multiple of \(p\). In the new high-height estimate the remaining sum over \(\chi\) can be bounded by \(q\) times a fixed-character bound. [AH2, §5.4, (20)–(21)](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

**Lemma 6 (discrete and continuous fourth moments).** For \(\sqrt T\)-separated points in one dyadic interval,
\[
 \sum_i U(t_i)^4\ll_a Y^p(M^4+T M^{5/2}K^{-3/2}).                     \tag{12}
\]
Continuous ordinates give the different estimate
\[
 \int_{T}^{2T} U(t)^4dt\ll_a Y^p(K M^4+T M^{5/2}K^{-1/2}).             \tag{13}
\]
Both bounds apply at negative heights. The hypotheses are \(\sqrt T\gg M,\ T\gg M^2,\ T/K^5\ll1,\ M^2/K^4\ll1,\ M\ll Y^{1/3}\), all valid by (2).

*Proof.* For a dyadic shift range \(d\asymp D_1\le C M/K\), Jensen bounds the fourth power by \(\ll(K/M)\sum_d\) of the individual maximal fourth powers. The remaining dyadic sum costs log powers. Expand the phase through its cubic term; the omitted phase and its first derivative times \(M\) are \(O(T/K^5)\), so bounded variation removes it. Define
\[
 F(z,v')=\max_J\left|\sum_{r\in J}
          \exp\!\left(i(2zM/r+(2/3)v'M^3/r^3)\right)\right|.
\]
The first argument is \(z=td/M\), the second \(v'=(d/M)^2z\). Bounded perturbations of either argument cost only a fixed multiple by partial summation. For discrete ordinates the \(z\)'s have spacing \(\gg1\), so thickening each by a fixed interval costs a constant. For continuous ordinates **change variable exactly**, \(dt=(M/d)dz\). Consequently it suffices to estimate
\[
 I_D=\frac K M\sum_{d\asymp D_1}
     \int_{z\asymp TD_1/M} F(z,(d/M)^2z)^4\,dz ,
\]
with multiplier 1 for (12) and \(O(M/D_1)\) for (13).

Here are the common integral bounds to track that multiplier. Shorten the integral to \(z\in[0,C S]\), at cost \(O((T D_1/(MS))L^4)\); this is the positive fourth-moment comparison for arbitrary fixed frequencies, first with that particular \(d\). Restore the maximal truncation after shortening and thicken \(v'\) by a bounded interval. For \(M\ll S\ll\min(M^2,T D_1/M)\) the resulting double integral has prefactor \(KTD_1/(SM^2)\). For \(|v'|\ll1\) the multiplicity is \(O(D_1)\); at fixed \(v'\) use the reciprocal-monomial fourth moment \(O_\epsilon(Y^{2\epsilon} M^4)\) since \(S\ll M^2\). For larger \(v'\), on \(z\asymp A_0\le C S\) the multiplicity is \(O(1+M^2/(D_1A_0))\) and the \(v'\)-length is \(O(D_1^2 A_0/M^2)\). The second piece costs the same \(O_\epsilon(Y^{2\epsilon}D_1 M^4)\) per dyadic interval. This pays also for the first piece when \(A_0\ll M^2/D_1\).

For the unit multiplicity with \(M^2/D_1\ll A_0\ll S\), use the \(B\)-process at length \(M\), dual length \(D'=A_0/M\), factor \(O(M/\sqrt{A_0})\), error \(O(\sqrt M)\). For the phase \(c_1 zM/x+c_2v'M^3/x^3\), the transformed phase at dual frequency \(-k'\) is \(2\sqrt{c_1zM k'}+c_2v'M^3/(c_1 zM/k')^{3/2}\), up to a removable smooth error. Indeed the stationary equation is quadratic in \(x^2\), and expansion at \(v'=0\) has remainder \(O(A_0(v'/z)^2)\ll M^2/K^4\) also after one logarithmic \(k'\)-derivative. The stationary amplitude is removable by bounded variation at its displayed scale. The coordinates \(\sqrt{A_0z},\,v'(A_0/z)^{3/2}\) have Jacobian bounded above and below. At fixed second coordinate absorb the \(3/2\)-power in the coefficients and apply the square-root-monomial fourth moment at length \(D'\), with \((D')^2\ll A_0\). This costs \(O_\epsilon(Y^{2\epsilon}(D')^2 A_0)\). The factor to the fourth power times the new second-coordinate length gives \(O_\epsilon(Y^{2\epsilon}D_1^2 A_0^2)\), also the budget for the fourth power of the additive error. These maximal-interval and two monomial estimates are [MRT, Lemma 2.3 and §8, (118)](https://arxiv.org/pdf/1707.01315v3#page=67); the full change of variables is also detailed in [AH2, §5.5](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md).

It follows, up to \(Y^{2\epsilon}L^{O(1)}\), that
\[
 I_D\ll {KTD_1\over SM^2}(D_1 M^4+D_1^2 S^2)
     \ll K D_1 M^3+KT D_1^{5/2},
\quad S=\min(M^2/\sqrt{D_1},TD_1/M).
\]
Indeed the second term after multiplying out is \(\le KT D_1^{5/2}\); the first is either that term or \(K D_1 M^3\). This \(S\) is admissible because \(T\gg M^2,\ 1\le D_1\ll M/K\). For (12) insert \(D_1\ll M/K\) directly. For (13) first multiply each range by \(M/D_1\). This leaves \(K M^4+KTM D_1^{3/2}\), as required. Choose \(\epsilon=p/10\) and absorb the fixed logarithms in \(Y^p\). Empty shift ranges contribute zero. The Robert–Sargos monomial estimates are effective for fixed \(\epsilon\): their finite iteration takes an integer with \(1/(k+1)\le\epsilon\). [Robert–Sargos, Lemmas 3,5–7](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf)

## 5. Large values and the length/height faces

### 5.1. Three smooth factors at low heights

Suppose \(\tau\le49m/20\). Thus \(T\ll M_i^{49/20}\) for **each** smooth factor. We prove the fixed-character bound
\[
       \int_{|t|\asymp T}|F_i(t,\chi)|^6dt\ll_a M_i^3 Y^{-1/4000}.       \tag{14}
\]
Here \(F_i\) is normalized by \(n^{-1/2}\). Write \(M'=M_i\) and let \(D_i=(M')^{1/2}F_i\). On each class mod \(q\), apply (6) to \(t\log n/(2\pi)\) after changing the summation variable to the progression index. The natural length is \(M'/q\ge Y^{1/5}\) eventually and \(Y^{2/3}\ll T\ll Y\). The three exponents of the relative derivative bound are \(\le-1/640,\ -(8/5-1)/254,\ -(2/3)/128\). Thus \(|D_i|\le M'Y^{-1/2000}\) after summing the classes and removing the smooth normalized amplitude by partial summation. All estimates hold on the enlarged dyadic intervals required in (11).

Below \(|D_i|=(M')^{7/10}\) use the smooth fourth moment from §4.1. Multiplying by the remaining \(|F_i|^2\) costs \((M')^{2/5}\). The sixth moment on this set is \(\ll_a Y^{2p}(M')^{57/20}L^{O(1)}\). Above this cut dyadically write \(|D_i|\asymp (M')^\sigma\). A maximal 1-separated subset bounds the measure of such a set by twice its cardinality. Square the **same** polynomial. Its raw length is \(\asymp(M')^2\); a bounded number of dyadic pieces suffice. Its coefficients have magnitude \(O(d_2(n)L^2)\), so dividing by \(O_a(Y^p)\) gives admissible coefficients in Guth–Maynard Theorem 1.1. On at least one piece the level is \(\gg_a(M')^{2\sigma}Y^{-p}\); partition the points by this choice. Translate the heights, absorbing the translation into the coefficients. The three cardinality terms before the small losses are
\[
 (M')^{4-4\sigma},\qquad (M')^{36/5-8\sigma},\qquad
 T(M')^{24/5-8\sigma}.
\]
Writing \(m'=\log_Y M'\), \(s=\sigma m'\), their contributions to the normalized sixth moment have exponents
\[
 m'+2s,\qquad 21m'/5-2s,\qquad \tau+9m'/5-2s .
\]
The first is \(\le3m'-1/1000\) by the pointwise estimate (fixed dyadic constants cost only constants). The other two are \(\le14m'/5,\ 57m'/20\), respectively. Taking the \(T^{o(1)}\) factor with exponent \(p\), all three bounds survive a factor \(Y^{10p}L^{O(1)}\). This proves (14). [Guth–Maynard, Theorem 1.1, Proposition 3.1 and its reduction](https://arxiv.org/pdf/2405.20552)

**Effectivity of this use of large values.** Proposition 3.1 in that paper treats \(T=N^{6/5}\), \(7/10\le\sigma\le8/10\) and separated samples. Section 3 passes to Theorem 1.1 with a separation parameter chosen for the desired small loss. Its inputs include a finite matrix trace, Poisson summation, Heath-Brown's large-value inequality and the energy estimates of §§6–12. No Siegel-zero lower bound is used. Corollary 1.3 counts primes and is not the large-value input. To make the computability assertion here independent even of extracting a modulus of convergence for their \(o(1)\), the following elementary second proof gives a computable upper bound for precisely (14).

For \(|b_n|\le1,\ n\asymp N'\), 1-separated samples in a time interval of length \(T\) at level \(W'\gg\sqrt{N'}\) obey
\[
 R\ll \log(2T)\big((N')^2/(W')^2+T(N')^4/(W')^6\big).
\]
Indeed the Gram entry at ordinate difference \(u\ne0\) is \(O(N'/(1+|u|)+\sqrt{|u|})\) for \(|u|\ge1\). Use the first derivative test when \(1\le|u|\le cN'\), with a small absolute \(c\); otherwise the second derivative test gives \(O(\sqrt{|u|}+N'/\sqrt{|u|})=O(\sqrt{|u|})\). On a subinterval of length \(S\), the Gram row sum is \(O(N'\log(2T)+R_S\sqrt S)\). The squared coefficient-vector norm is at most \(O(N')\). The operator norm bounded by the maximal absolute row sum gives \(R_S(W')^2\ll N'(N'\log(2T)+R_S\sqrt S)\). Choose \(S\) a sufficiently small computable constant times \((W')^4/(N')^2\), truncate at \(T\), absorb and sum the subintervals. This is the classical reflection estimate also recorded in Guth–Maynard (1.1).

Split now at \(\sigma=3/4\). The fourth-moment part is at most \(Y^{2p}(M')^{59/20}L^{O(1)}\). For the square polynomial in the other part the first exponent is again \(m'+2s\); the reflected exponent is \(\tau+5m'-6s\le59m'/20\). The coefficient rescaling, the dyadic splitting and the log factors fit \(Y^{10p}L^{O(1)}\). This gives an effective (14) on the whole low cell, including the changeover. In particular no ineffective implied constant from a density corollary can enter (1).

Cauchy inside the time windows of (11), followed by Fubini, bounds \(\mathcal I\) by \(O(qY^{-1}\max_\chi\int|D|^2)\). By Hölder, the integral of \(|F_1F_2F_3|^2\) is at most the product of the cube roots of (14). The small factor has squared supremum \(O(NL^{O(1)})\), and \(N M_1 M_2 M_3\asymp Y\). This proves (11) on the low cell with ample room for \(q\le V\).

### 5.2. Intermediate heights and the fourth-factor pointwise estimate

For \(d_3\) in the cell \(49m/20\le\tau\le11c-5m\), use (12). On grid intervals of length \(T_0=V^2\sqrt T\), put \(A_J=\sum_\chi\int_J |G(t,\chi)|^2dt\). For \(R\) grid intervals, their total \(A_J\) is \(\ll_a V^5 L^{O(1)}(R T_0+(RT)^{2/3})\), by the two smooth fourth moments on selected intervals and the squared supremum of the small factor. Use alternate intervals for strict separation in Jutila's theorem. In the dyadic groups with \(A_J\) greater than a sufficiently large multiple of \(V^5 L^{O(1)}T_0\), this gives \(R A_J^3\ll_a V^{15}L^{O(1)}T^2\) for the common dyadic size. For smaller \(A_J\), summing cubes costs \(O_a(V^{15} L^{O(1)}T T_0^2)\). Therefore \(\sum A_J^3\ll_a V^{20}L^{O(1)}T^2\). A clipped end interval may be extended for an upper bound.

The exponents of (12) divided by \(H^4\sqrt T\), before losses of at most \(6p\), are
\[
 B_1=4m-4h-\tau/2,\qquad B_2=\tau/2+5m/2-11h/2 .
\]
Since \(m\le1/3\), \(\tau\ge49m/20\) implies \(4m-\tau/2\le37/40<4c\); the upper height gives \(\tau/2+5m/2\le11c/2\). Both \(B_i\le-4e_0\). Apply (12) to maximizing points in alternating grid intervals, then Hölder with exponents \(3,4,12/5\) to \(A_J,\sup_J U,1\). With \(\#J\ll\sqrt T\) this bounds \(\int\sum_\chi |G|^2U\) by \(O_a(H T Y^{-e_0+10p}L^{O(1)})\). The off-diagonal in (11) additionally costs at most \(V^3 HT/(qB Y)=V^3 T/(qwY)\ll V^{7/2}\) relative to this bound divided by \(HT\). Thus (11) holds.

For \(d_4\) in the cell \(\tau\le15c-10m\) use the classical exponent pair \((1/14,11/14)\) on the log ratio as a function of its summation variable. Its \(i\)-th derivative has absolute size \(\asymp_i Td/M^{i+1}\), \(Td/M^2\gg1\) for \(d\ge1\), \(d/M\ll1/K\). The normalized shift sum satisfies \(U(t)\ll_a V(T/K)^{1/14}M^{5/7}\). The hybrid mean square of the complementary product of length \(\asymp Y/M\) is \(O((qT+Y/M)L^{O(1)})\). Here \(Y/M\ll q wY V^{-2}\), by \(M\gg H/V^2,\ qwH\gg V^4\). After division in (11), the off-diagonal exponent is at most
\[
 6p+(\tau-h)/14+5m/7-h\ \le\ 6p-15e_0/14.
\]
This argument does not require a character sixth moment. [MRT, Lemma 7.2 and the treatment of \(d_4\)](https://arxiv.org/pdf/1707.01315v3#page=65)

### 5.3. Continuous fourth moment at high heights

For \(j=3,4\) use the remaining high cell,
\[
 \tau\ge11c-5m\ (j=3),\qquad \tau\ge15c-10m\ (j=4).
\]
Write \(x_+=\max(x,0)\) and
\[
      D_j=\sum_{i=2}^j(jm_i-\tau)_+ .
\]
For **each fixed character**,
\[
        \int |G(t,\chi)|^{8/3}dt
              \ll_a V^6 L^{O(1)}T\,Y^{D_j/3}.                            \tag{15}
\]
For \(j=3\), interpolate the full-height smooth fourth moment with the ordinary sixth moment \(\ll (T+M_i^3)L^{O(1)}\) to obtain \(\int |F_i|^{16/3}\le(\int|F_i|^4)^{1/3}(\int|F_i|^6)^{2/3}\). Cauchy on the two factors gives (15). For \(j=4\), use Hölder on the three factors, taking an eighth moment \(\ll (T+M_i^4)L^{O(1)}\) on each. The ordinary even moments follow by applying the mean value theorem to a power of the polynomial: the coefficients of that power have squared sum \(O(L^{O(1)})\) in the normalization used here, by elementary divisor estimates. The small factor costs \(O(V^{8/3}L^{O(1)})\) on the left of (15). The fourth moment in the first case costs at most \(q V^{1/12}T L^{O(1)}\) before interpolation. These costs fit the stated \(V^6\). This estimate retains the longer individual lengths in unbalanced boxes.

Apply Hölder directly in continuous time to \(|G|^2 U\), with exponents \(4/3,4\). By (13) and (15), the fourth power of this integral divided by \((HT)^4\) costs \(O_a(V^{22}L^{O(1)}(Y^{C_1}+Y^{C_2}))\), where
\[
       C_1=4m-\tau-3h+D_j,\qquad C_2=5m/2-9h/2+D_j .                    \tag{16}
\]
In particular the ordinary moments are needed only on these high cells. The \(K^{-1/2}\) term of (13) accounts for the \(9h/2\) in (16). The sum over \(\chi\) costs at most \(q\), which cancels the \(q\) in (11); the remaining off-diagonal conversion costs \(\ll V^{7/2}\) after taking the fourth root.

For triples let \(m=m_1\le m_2\le m_3,\ \sum m_i\le1\), with the harmless fixed comparability of §1. Then
\[
 D_3\le\max(0,\,3-6m-\tau,\,3-3m-2\tau).
\]
At \(h=c,\ \tau\ge11c-5m\), the three upper bounds for \(C_1\), in this order and after using \(m\le1/3\), are \(3-14c,\ 17/3-25c,\ 25/3-36c\), all negative. The three upper bounds for \(C_2\) are \(5/6-9c/2,\ 7/2-31c/2,\ 37/6-53c/2\). The last equals zero; the other two are negative. Increasing \(h\) to \(c+e_0\) saves at least \(3e_0\) in both inequalities. This covers also the faces \(3m_i=\tau\).

For quadruples, \(\tau\le1\) and \(\tau\ge15c-10m\) give \(m>31/125,\ \tau>49/50\), using \(m\le1/4\). Each of the three complementary exponents is \(\le1-3m\le32/125\). Hence \(D_4\le3(128/125-49/50)=33/250\), and both \(C_i<-1/4\) already at \(h=c\). The exact vertex enumeration keeps these terms separately. Every quadruple is covered by the pointwise or continuous cell. Every triple is covered by the low, intermediate or continuous cell. The proof uses weak inequalities on shared faces.

All structural margins in these cells exceed the stated overheads: \(e_0>10^6 p\), and the low-height fixed margin exceeds \(100p\). A common allowance of \(40p\) after the indicated moment normalizations dominates the factors above, including dyadic log powers absorbed when there is structural slack. The Type II, \(d_1,d_2\), and diagonal bounds retain their separate sharper budgets. The localization error is \(O(V^{-2/3}Y L^2)\). This proves (10) for the complete von Mangoldt sum.

## 6. Counting genuine two-prime exceptions

The Fejér-type majorant \(\operatorname{sinc}^2((n-X-H/2)/(2H))\), times an absolute constant, majorizes the target block. Poisson summation gives a kernel of size \(O(H)\) supported on \(\|\alpha-\beta\|\le1/(2H)\). Apply \(2|F_\alpha G_\alpha F_\beta G_\beta|\le|F_\alpha G_\beta|^2+|F_\beta G_\alpha|^2\) in the double integral with both frequencies in \(\mathfrak m\). By periodic Parseval for \(G\) and (10) we get
\[
 \sum_{X<n\le X+H}|R_{\mathfrak m}(n)|^2
               \ll_a H Y^2 X^{-\lambda/2} L^{O(1)} .                    \tag{17}
\]
The center of each local integral in this use of (10) lies outside \(M\); the estimate in (10) itself integrates the full local interval. [MRT, Proposition 3.1](https://arxiv.org/pdf/1707.01315v3#page=32)

For each \(n\), a proper prime power in either slot fixes the other integer. There are \(O(\sqrt X L)\) such powers up to \(2X\). Removing their weighted contributions costs \(O(\sqrt X L^3)\), below the gaps in (4). If the remaining coefficient vanishes because \(n\) is an even Goldbach exception, (4) and Lemma 4 force \(|R_{\mathfrak m}(n)|\gg YD\) in the small-exceptional-conductor branch and \(\gg Y\) otherwise, after arithmetic discards. Thus (17) charges at most \(O_a(H X^{-\lambda/2+g} L^{O(1)})\) retained exceptions, since \(D\gg X^{-g/2}/L\) in the branch needing it. Add the count after (4), taking \(0<\nu<\min(g-d_a,\omega/2-d_a,b-d_a)/10\) and small enough for central completion. Since \(0<d_a<\min(g,\lambda/2-g,\omega/2,b)\) the result on this block is \(O_a(X^{b-d_a})\).

Tile \((X,X+\lfloor X^\theta\rfloor]\) by complete blocks of length \(\lfloor z^b\rfloor\) with starts \(X\le z\le2X\). The last block may overshoot. They have lengths \(\asymp X^b\), so at most \(O(1+X^{\theta-b})\) are needed. Each contributes \(O_a(X^{b-d_a})\) and \(b\le\theta\). This proves (1).

For the [formal transfer](../../lean/SubSixthPowerSaving1Plus1/SubSixthPowerSaving1Plus1/Transfer.lean), fix \(H_\theta=\lfloor X^\theta\rfloor\) and \(S=\lfloor X^{d_a}\rfloor\) throughout the tiling. Every local length \(l=\lfloor z^b\rfloor\) is positive and \(l\le 2^{1/4}(H_\theta+1)\le2H_\theta\) for \(H_\theta\ge2\). Take the block gap to be one fourth of the applicable lower bound in (4). The signed annulus and the higher-power mass are eventually bounded in magnitude by that gap. The discard estimate gives \(\#\mathrm{discard}\cdot S\le D_0 l\). Equation (17) gives \(\sum |R_{\mathfrak m}|^2 S\le A_0 l\,\mathrm{gap}^2\), since \(S\le z^{d_a}\) and the strict margins above absorb the logarithms in both conductor cases. The computable integer ceilings \(D_0,A_0\) work for every start \(z\); the gap may depend on the block. One can take the finite prime-mass support to be all integers \(p\le 2z\), with weight at the target \(n\) given by the two logarithms and the physical cutoffs. This supplies the finite hypotheses used by the transfer theorem.

**Computability.** Choose the smooth switches, rational margins and differentiation orders at the start, for example the switches specified in AH2 §1. In (3) the \(B_0\) contour errors first satisfy an absolute threshold; they are absorbed before counting the detected zeros. The density prefactor near the line one is numerical. Jutila proves repulsion and density without appealing to Siegel's theorem, and the exceptional conductor has its individual effective gap. The Graham bounds use untwisted integer sieve weights, the ordinary zeta function and effective divisor estimates. At prescribed rational \(\epsilon>0\), \(d_j(n)\ll_{j,\epsilon} n^\epsilon\) has computable constant (separate the finitely many small primes and bound the prime-power factors). Harmonic localization is an integral inequality with smooth integration by parts. Jutila's selected-interval fourth moment follows from the approximate functional equation and exponential-sum estimates; the Robert–Sargos fourth moment has a finite iteration as noted after (13). The independent row-sum proof of (14) gives an effective constant for the only use here of the individual GM estimate. The derivative estimate (6) has explicit constants. The weight derivative bounds and all cutoff, partial-summation and dyadic losses can therefore be bounded successively in terms of \(a\). The remaining comparisons reduce to computable constants times log powers versus a fixed strict power of \(X\), and the explicit zero-free comparison \((\log\log X/\log X)^{1/3}\to0\). Beyond their derivative turning points the relevant ratios decrease, so doubling the log threshold terminates. Taking the maximum of the resulting thresholds and block constants yields computable \(X_a,C_a\). No practical numerical size for either constant is asserted.

## 7. Equality faces and interpretation

At \(m_1=m_2=m_3=1/3,\ \tau=142/159\), the second term of the discrete test and the second term of the continuous test have exponents
\[
 \tau/2+5/6-11h/2,\qquad 5/6-9h/2+2(1-\tau).
\]
They vanish simultaneously at \(h=37/159\) and are nonnegative for smaller \(h\). The low-height sixth-moment test excludes this point since \(\tau>49/60\). This balanced box occurs in the order-five identity by taking the \(j=3\) summand with unit Möbius variables. For any sufficiently small positive modulus exponent \(p\), the center \(\alpha=Y^{\tau-1}\) lies outside every wide arc when \(h\) is near \(c\). Indeed \(\alpha P=o(1)\) and \(\alpha Q_0\to\infty\); at positive numerators with \(q\le P\) the distance is at least \(1/(2q)\). The admissible approximation \(0/1\) has stationary height \(T\asymp Y^\tau\). Thus the intersection is in the actual frequency range, independently of harmless dyadic constants. With \(K=H/V^3\) the corresponding second terms have additional positive multiples of \(p\) in their exponents. The calculation establishes the precise cutoff of the stated envelope, with the other branches exactly as specified.

For (5), the balanced triple of physical sizes \(X^{1/3}\) has a grouped length \(X^{2/3}\). The available number of shifts \(K_1\asymp X^{y-2/3}\) reaches exponent zero at \(y=2/3\); the diagonal charge ceases to save a power. Treating a single smooth variable directly in this same box also leaves natural length of exponent \(y-2/3\). Eliminating \(y\) between \(y>2/3\) and \(b>cy\) gives precisely \(b>74/477\). Conversely \(y=2/3+a,\ b=74/477+a\) supplies strict slack for all \(a\) in Theorem 1. In particular the endpoint \(74/477\) and a lower bound for \(E\) are both outside the result. These obstructions apply to the displayed upper-bound tests.

| \(\theta\) | Consequence of the estimates |
|---|---|
| \(74/477\) | No strict budget at the limiting intersection |
| \(17/107,\ 7/43,\ 1/6\) | Positive effective power saving |
| \(17/100,\ 2/11,\ 3/16,\ 8/41\) | Positive effective power saving |

## 8. Verification scope

The [rational lab](subsixth_powersaving_lab.py) enumerates vertices by solving every full-rank choice of active constraints over the fractions. Each bounded nonempty polytope is the convex hull of its vertices; maxima of the affine tests on each listed cell are therefore exact. The input domain includes \(\sum m_i\le1\) and the larger height interval \([2/3,1]\). It includes the positive-part switch faces for all complementary factors, and tests both switch levels in the fixed-character proof. The factor-grouping argument is combinatorial. The [certificate](results.json) stores the vertices, maximizing witnesses, continuous and discrete shift budgets, central shifts, peripheral strip corners and exact target rates. Near the outer endpoint it includes positive slack \(10^{-36}\).

The [standalone Lean package](../../lean/SubSixthPowerSaving1Plus1/SubSixthPowerSaving1Plus1.lean) checks the exponent covers for arbitrary rational lengths, the ordered-field short-strip inequalities, the old critical-line identity, the new boundary obstruction and the finite block-tiling argument. It defines \(\mathrm{Nat.Prime}\) by its divisor characterization, proves equivalence with the executable finite predicate, and counts exceptions to the exact sum of two primes. The final transfer takes the block arc identity, pointwise estimates, discard count and energy bound as hypotheses. For rational powers it computes integer floors by bisection, proves their defining inequalities and uniqueness, and proves (1) with denominators cleared. Its ordered-field version yields \(E\,V\le 6(D+A)W\) for the target scale \(W=X^\theta\) and the saving scale \(V=X^{d_a}\) from their floor inequalities and the same finite estimates. The complex-analytic inputs, including their effectivity, are proved in the manuscript. The package uses only Init/Std.

Verification on Lean 4.36.0 completed under a 12 GiB cap per command. The regenerated lab certificate matched all 18 closed cells, 141 vertex incidences and 120 Type II, one-factor, two-factor and diagonal corner checks. The build and fresh kernel checker exited successfully. The combined audit of the public theorems reported only `propext`, `Classical.choice` and `Quot.sound`.

Run the lab from the track directory and the three Lean checks from the package root.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 subsixth_powersaving_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubSixthPowerSaving1Plus1
~~~
