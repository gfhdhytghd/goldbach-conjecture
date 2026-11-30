# A principal-character obstruction and Heath–Brown boxes for short-window binary Goldbach

Wave 22, track AP6 · 30 November 2026

## 1. Genuine-prime result and scope

Let \(X\) be sufficiently large, \(Y=\lfloor X^y\rfloor\), \(I=(Y,2Y]\), \(H=\lfloor X^\theta\rfloor\), and \(L=\log Y\). Count
\[
 r_Y(n)=\#\{p\in I:p\ \text{prime},\ n-p\ \text{prime}\}.
\]
For \(y<1\), the two prime ranges are disjoint for large \(X\).

**Theorem 1 (inherited).** For the fixed exponents in either row below there is a \(c>0\) such that, for each \(A>0\), every sufficiently large window \((X,X+H]\) contains at most \(O_A(H(\log X)^{-A})\) even integers with \(r_Y(n)<cY/(\log X)^2\).

| Inputs | Small-prime scale | Window | Strict infimum over \(y\) |
|---|---|---|---|
| Peer-reviewed results | \(21/40<y<1\) | \(y/9<\theta\le1\) | \(7/120\) |
| With Runbo Li v8, Theorem 3 | \(13/25<y<1\) | \(y/9<\theta\le1\) | \(13/225\) |

**Proof.** Apply AM6, Theorems 1–2, with the indicated \(y,\theta\). In that localized deduction a cover by windows of length \(h=Y^{1/9+2\epsilon}\), with \(1/9+2\epsilon<\theta/y\), has total length at most \(2H\). In each window Grimmelt's short minorant on the *same* \(I\) supplies the local Fourier estimate. On the long side the reduced progression lower bound on a common core of length \(\asymp Y\) comes from Grimmelt's BHP–Harman long minorant, or from tiling with Li's progression theorem. AM6 §4 gives log-weighted convolution \(\gg Y\) outside \(O_A(hL^{-A})\) evens. Each pair has weight at most \(\log^2(3X)\). Sum the exception counts and choose \(b<y<\min(1,9\theta)\) for an infimum, with \(b\) as in the table. The dyadic multiplicity assertion uses this localized deduction. [AM6 §§1–4](../wave19_1plus1_sub055_almostall_short/THEOREMS.md) · [Grimmelt, published paper](https://journals.sns.it/index.php/annaliscienze/article/view/5433) · [Lemmas 3.3 and 5.1 and (29)](https://arxiv.org/pdf/1910.05187v2) · [Baker–Harman–Pintz](https://doi.org/10.1112/plms/83.3.532) · [Li v8, Theorem 3](https://arxiv.org/html/2308.04458v8#S7)

The new results of this track concern the proposed short-side replacement. Put \(h=Y^{2a}\), \(q\le Y^a\), \(\ell=\lfloor qY^a/3\rfloor+1\), \(w_t=\#(I\cap(t-\ell,t]\cap\mathbb Z)\). With \(\delta_\chi=1_{\chi=\chi_0}\), the required family estimate is
\[
 \sum_{\chi\bmod q,\ \chi\notin E_q}\sum_{t\in\mathbb Z}
 \left|\sum_{t-\ell<n\le t}\nu(n)\chi(n)-\delta_\chi c_\nu w_t\right|^2
 \ll_B Y\ell^2L^{-B-1},\qquad |E_q|\ll_B\sqrt q\,L^{-2B}.                 \tag{1}
\]
The same rough minorant \(\nu\le1_I\Lambda'\) must supply the positive \(c_\nu\) and (1), for arbitrary precision \(B\). Here \(\Lambda'\) is \(\log p\) on primes and zero elsewhere.

* **Actual counterexample for the proposed weight.** Theorem 2 proves a lower bound \(\gg Y\ell^2/L^2\) for AO6's raw minorant with **any** constant center. It already holds for the principal character modulo 1. This obstruction holds for every \(0<a\le1/18\), independently of any decomposition or large-values theorem.
* **Corrected centering.** Proposition 3 constructs one locally normalized prime minorant and compatible principal models across the full modulus range. This proves macroscopic calibration at arbitrary logarithmic precision. The remaining fluctuations on intervals of length \(\ell\) are an additional analytic problem.
* **Heath–Brown test.** Theorem 5 gives nonzero four-smooth and eight-factor terms from genuine semiprime rows. At every \(0<a\le1/18\) the displayed termwise estimates admit an explicit simultaneous amplitude obstruction. On one length profile Theorem 6 decides the strict-power test for **all** nonzero gap tuples. Its sharp boundaries are \(2a=1/8\) with the published tests and \(2a=3/26\) with the preprint family test.
* **Goldbach thresholds.** No value \(2a<1/9\) for a full minorant is proved here. \(21/400\) and \(13/250\) are the products at \(2a=1/10\) if a suitable weight satisfies (1). The sharp threshold for genuine prime pairs remains undetermined.

## 2. The principal density of the complete raw weight

Use exactly AO6's cutoff \(\sigma=1/5\), \(z=\lceil Y^\sigma\rceil\). Write \(R(n)\) for the indicator that all prime factors of \(n\) are at least \(z\). Let \(k(n)\) count the distinct proper prime divisors up to \(\sqrt{2Y}\). For \(a>1/25\) put \(e=\min(10^{-4},(a-1/25)/10)\), \(t_0=(1-a+e)/3\), \(u_0=(1-a+e)/2\). Retain the two recoveries on ordered three-prime products with successive factors at least \(Y^\sigma,Y^{t_0},Y^{u_0}\). Denote the number retained by \(J(n)\), taking \(J=0\) throughout if \(a\le1/25\). AO6's real-integer minorant is
\[
 b(n)=1_I(n)R(n)(1-k(n)+J(n)),\qquad \nu_{\rm raw}=Lb.
\]
On composites the weight is nonpositive, and on primes in \(I\) it equals \(L\). Its normalized ordinary mean has a positive limit at least \(146560229/1250000000\). [AO6 §§4–6, especially (4) and Proposition F](../wave21_1plus1_sub120_almostall_short/THEOREMS.md)

**Theorem 2.** Fix \(0<a\le1/18\). For all large \(Y\), all \(q\le Y^a\), and every real \(c_Y\),
\[
 \sum_t\left|\sum_{t-\ell<n\le t} Lb(n)\chi_0(n)-c_Y w_t\right|^2
 \gg Y\ell^2/L^2.                                                        \tag{2}
\]
Multiplication of \(Lb\) by any scalar bounded above and bounded away from zero in absolute value gives the same conclusion. In particular, positive ordinary mass and exact global calibration do not suffice for (1).

**Local density.** Write \(s=\log x/L,\ h_*=\log(\sqrt{2Y})/L\). Define \(U(s)\) to be the sum over \(j\ge1\) of
\[
 U_j(s)=\frac1{j!}\int_{\substack{v_i\ge\sigma\\\sum_{i=1}^jv_i=s}}
                         \prod_{i=1}^j\frac1{v_i}\,dv_1\cdots dv_{j-1}.
\]
Use \(U_1(s)=1_{s\ge\sigma}/s\), and \(U(s)=0\) below \(\sigma\). Only finitely many dimensions occur on bounded \(s\). Let \(J_*(s)\) be zero when recoveries are absent, or the same three-variable integral **without** \(1/3!\), with lower endpoints \((\sigma,t_0,u_0)\). For \(s\) near 1 in the latter case, the three roles are ordered with strict margins, and all three factors are below \(\sqrt{2Y}\). For example the largest exponent is at most \(s-\sigma-t_0<1/2\) there. The main density of \(Lb\) at \(x\) is
\[
 K_Y(s)= U(s)-\int_\sigma^{h_*}U(s-v)\frac{dv}{v}+2J_*(s).              \tag{3}
\]
In particular the upper limit is the exponent of \(\sqrt{2Y}\), **including** its displacement from \(1/2\).

For \(Y\le l\le v\le 2Y\), uniformly in both endpoints and for every fixed \(D\),
\[
 \sum_{l<n\le v}Lb(n)=\int_l^v K_Y(\log x/L)\,dx+O_D(YL^{-D}).          \tag{4}
\]
Here are details relevant at this precision. A rough integer in \(I\) has at most five prime factors with multiplicity for large \(Y\). The repeated-prime sites are \(O(Y^{1-\sigma}+\sqrt Y)\) by summing \(2Y/p^2+1\). Fixed tuple multiplicities and logarithms are harmless. For squarefree integers enumerate unordered factors with \(1/j!\). In the negative term mark one prime in \([z,\sqrt{2Y}]\) before enumerating its remaining factors. This produces precisely the integral over \(v\) in (3), including products with **two** eligible divisors. For the two recovered leaves use the ordered triple. Replace each prime counting measure by \(dt/\log t\) successively. With the remaining coordinates fixed the allowed values form an interval with upper endpoint \(\le 2Y/\prod t_i\). All participating prime coordinates are at least a fixed power of \(Y\). The uniform prime number theorem with classical remainder makes the error \(O_D(YL^{-D-2}/\prod t_i)\). Summing or integrating the reciprocals of the remaining coordinates costs \(O_\sigma(1)\) per coordinate by prime harmonic summation. Endpoint atoms are absorbed by the same estimate. Substituting \(x=\prod p_i\) and \(v_i=\log p_i/L\) gives \(U_j(s)dx/L\) before multiplication by \(L\). This proof includes the fifth-factor boundary and the semiprimes with both factors below the cap. Discarding terms of order \(Y/L^2\) would change (4).

**Sign of the derivative.** Multiplying the defining integral for \(U_j\) by \(\sum v_i=s\) and using symmetry gives the cumulative integral of \(U_{j-1}\) up to \(s-\sigma\) for \(j\ge2\). Thus
\[
 U(s)=5\omega(5s),\quad \omega(v)=1/v\ (1\le v\le2),\qquad
 (v\omega(v))'=\omega(v-1)\quad (v>2).
\]
At \(s=1,\ h_*=1/2\), the derivative of the first two terms of (3) equals
\[
 D_0=5(\omega(4)-\omega(5))-
       25\int_{5/2}^4\frac{\omega(v-1)-\omega(v)}{v(5-v)}\,dv.           \tag{5}
\]
A rational enclosure is
\[
 114817644/10^{10}\ \le D_0\le\ 219580337/10^{10}.
\]
The following recipe proves the enclosure, including the signs of the weights. With \(N=1024,\ Q=10^{10}\), enclose \(QH(j/N)\) by \([l_j,u_j]\) for \(H(v)=v\omega(v)\). Initialize \(l_j=u_j=Q\) from \(N\) to \(2N\). \(H\) is nondecreasing. For \(2N\le j<5N\), use
\[
 l_{j+1}=l_j+\lfloor l_{j-N}/(j-N+1)\rfloor,\qquad
 u_{j+1}=u_j+\lceil u_{j-N+1}/(j-N)\rceil.
\]
This bounds the integral of \(\omega(v-1)\) on the cell. \(Q\omega\) on cell \(j\) lies between \(\lfloor Nl_j/(j+1)\rfloor\) and \(\lceil Nu_{j+1}/j\rceil\). At an endpoint use \(j\) in both denominators with its own \(l_j,u_j\). Subtract the two cell intervals in (5) by subtracting opposite endpoints. For the denominator use the smaller or larger of \(j(5N-j)\), \((j+1)(5N-j-1)\) according to the sign of each numerator and rounding direction. The multiplier is \(25N\). Rounding each signed cell contribution outward and summing gives integral ticks \([-204275272,-129746904]\), including the factor 25. Both this grid and an independent coarser \(N=512\) give a strictly positive lower bound. [Exact verifier](almostall_short_lab.py) · [Integer ledger](results.json) · [Kernel computation](../../lean/Sub21400AlmostAllShort1Plus1/Sub21400AlmostAllShort1Plus1/Density.lean)

The derivative is continuous jointly in \(s,h_*\) near \((1,1/2)\), since \(s-v>2\sigma\). If recoveries are present, set \(b_i=(\sigma,t_0,u_0)_i\), \(\Delta=s-\sum b_i\). The change \(v_i=b_i+\Delta w_i,\ \sum w_i=1\) gives integrand \(\Delta^2/\prod_i(b_i+\Delta w_i)\). For the small positive \(\Delta\) here its logarithmic derivative is at least \(2/\Delta-1/\sigma>0\). It is zero as a contribution when the simplex is empty. Consequently \(K_Y'(s)>1/200\) throughout \(1\le s\le1+\log 2/L\) for all sufficiently large \(Y\).

**From macroscopic mass to short-window energy.** Take equal-length sets of consecutive integer ends of length \(\lfloor Y/8\rfloor\), starting near \(9Y/8\) and \(14Y/8\). At corresponding positions \(\log(x_{\rm late}/x_{\rm early})\gg1\). Equations (3)–(5) give a difference \(\gg Y/L\) between the late and early masses of \(Lb\). Its support has all prime factors \(>q\), so every principal twist equals the original function. Sum the length-\(\ell\) moving counts over each set of ends. This multiplies the mass difference by \(\ell\) up to \(O(\ell^2 L)\), since \(|b|\ll1\). Uniformly \(\ell\ll Y^{2a}=o(Y/L^2)\). Both sets of windows are interior, so \(w_t=\ell\) and any constant center cancels in their difference. Cauchy–Schwarz on the two sets proves (2). At \(q=1\) the exception budget in (1) is less than one for large \(Y\). Taking \(B>1\) proves the asserted failure. [Finite mass-to-energy inequality](../../lean/Sub21400AlmostAllShort1Plus1/Sub21400AlmostAllShort1Plus1/Arithmetic.lean)

## 3. A common principal model and what it estimates

**Proposition 3.** With \(c=1/20\), the single weight
\[
 \widetilde\nu(n)=\frac{cL}{K_Y(\log n/L)}\,b(n)\quad(n\in I),\qquad
 \widetilde\nu=0\quad\text{off }I
\]
is a minorant of \(1_I\Lambda'\). It has a common principal prefix \(c(v-l)+O_D(YL^{-D})\) on every \((l,v]\subset I\), for every \(q\le Y^a\) and every \(D\). Indeed (4), continuity and AO6's positive mean give \(K_Y>1/10\) uniformly on this range for sufficiently large \(Y\). The multiplier is positive, is at most \(L\) on primes, and has magnitude and variation \(O(L)\). Partial summation in (4) proves the prefix estimate. For \(q\le L^K\), the analogous nonprincipal prefix bound \(O_{D,K}(YL^{-D})\) follows by applying Siegel–Walfisz in one original prime coordinate and the preceding reciprocal-sum estimate in the others. The coefficient of a repeated prime has power-small total mass. Partial summation also covers any fixed polylogarithmic height on these moduli. The principal assertion itself is independent of \(K\).

**Expand with the character attached.** For an original prime variable of size \(U\), use the order \(k=3\) or 4 identity with \(Z^k\) at least the top of the dyadic range,
\[
 \Lambda=\sum_{j=1}^k(-1)^{j-1}{k\choose j}
        \mu_{\le Z}^{*j}*\mathbf1^{*(j-1)}*\log .
\]
In the convolution algebra, \(\delta-\mathbf1*\mu_{\le Z}\) vanishes up to \(Z\). Its \(k\)-th power vanishes up to \(Z^k\). Multiplying \(\delta-(\delta-\mathbf1*\mu_{\le Z})^{*k}\) by \(\Lambda\) and using \(\mathbf1*\Lambda=\log\) gives the formula. Multiply by \(1/\log m\) on the **original** dyadic variable \(m\). Remove prime powers of exponent at least two to obtain its exact prime indicator. In the rows here a power with \(m\asymp U\ge Y^\sigma/O(1)\) has \(O(U^{1/2}L)\) choices. The other coordinates give \(O((Y/U)Y^{o(1)})\) tuples. Such an error has squared coefficient sum \(O(Y^{1-\sigma/2+o(1)})\) even after fixed divisor weights. For any error sequence \(e\), character orthogonality in each moving interval followed by Cauchy gives
\[
 \sum_{\chi,t}\left|\sum_{t-\ell<n\le t}e(n)\chi(n)\right|^2
 \le \varphi(q)(1+\ell/q)\ell\sum_n |e(n)|^2\ll\ell^2\sum_n|e(n)|^2 .
\]
Thus the prime-power correction is harmless also at short scales. [Heath–Brown's identity](https://doi.org/10.4153/CJM-1982-095-9)

On each factor tuple use the exact identity \(\prod_i1_{(m_i,q)=1}=1_{(\prod_i m_i,q)=1}\). The same holds for the value of any Dirichlet character. This is an algebra homomorphism for Dirichlet convolution. It applies to the truncated Möbius factors, the smooth factors and the log factor, with the original product and ordering restrictions in place. At intermediate stages a summand with a nonunit internal variable is killed. After signed recombination and prime-power subtraction the principal character is one on the original rough support. In particular, for a two-prime row with variables \(p,u\) satisfying dyadic or order cuts, its true local principal density is obtained from \(dp\,du/(\log p\log u)\) with those cuts. In product coordinate \(x=pu\) it is \(\int 1_{\rm cuts}(p,x/p)\,dp/[p\log p\log(x/p)]\). The same prefix proof yields arbitrary logarithmic precision. This reasoning retains every divisor of \(q\), including for \(q>L^K\). [Finite tuple identity](../../lean/Sub21400AlmostAllShort1Plus1/Sub21400AlmostAllShort1Plus1/Arithmetic.lean) · [AO6 §2, uncentered-divisor counterexample](../wave21_1plus1_sub120_almostall_short/THEOREMS.md)

One can make the compatibility of the principal models explicit, even for boxes with no long smooth variable. For every site \(s_0\in I\) take \(D_Y=\lfloor YL^{-J}\rfloor\) consecutive sites containing \(s_0\) inside \(I\), clamping the start to the permitted range. Use the same block for every signed row, with \(J\) fixed after the desired accuracy. Model a row at \(s_0\) by its **masked** average on that block. Linearity gives the block average of the original weight after summing the models. By the prefix estimate this is \(c+O_M(L^{-M})\) for any \(M\), since the available prefix accuracy can exceed \(M+J+2\). This statement holds for every \(q\le Y^a\). For the smooth semiprime density just displayed the model is its block average to the same precision. For the uncorrected full weight it is the block average of (3). The summed corrected model over any clipped moving interval differs from \(c w_t\) by \(O_M(\ell L^{-M})\). Its squared error has the scale on the right of (1).

This construction also allows comparison with a slowly varying natural row model. If a free coordinate of length \(N\ge Y^\eta\) has a smooth fixed or polylogarithmically smoothed cutoff, its unit-restricted count on an interval differs from its measure \((\varphi(q)/q)w(u/N)\,du\) by \(O(\tau(q)L^{O(1)})\), by inclusion–exclusion over **all** divisors and partial summation. After summing the complementary coordinates this costs \(Y^{1-\eta+o(1)}\) in any prefix. Iteration gives the two-smooth model with both density factors. If its density has derivative \(O(L^C/Y)\) on the block, replacing the block average by the density at the site costs \(O(L^{C-J})\), which can be made arbitrarily small in logarithmic powers by the choice of \(J\). For fixed independent smooth cutoffs this derivative bound follows by differentiating a long factor and summing complementary reciprocal divisor weights. A sharp product-edge cut can instead keep the common block average. The assertion about the sum of principal models does **not** bound the fluctuations of every row about that average at length \(\ell\). At \(q=1\) the latter still requires polynomial-height information for the corrected weight.

## 4. Published smooth-factor estimates at the required conductor

Write \(q=Y^r,\ T=(Y/\ell)L^C,\ x=\log_Y(qT)=1-a+o(1)\). In exponent tests below \(x=1-a\). The endpoint slack absorbs fixed log factors. For a smooth factor of length \(N=Y^u\) on line 1, with gap \(g\), use \(|F(1+it,\chi)|\asymp Y^{-g}\). For the principal character the assertion about \(F\) below applies to its remainder after removal of the pole. For a group of factors let \(m\) be the sum of their lengths in exponent units and \(G\) the sum of their gaps, with repetitions.

**Proposition 4.** For every modulus, the pole-subtracted smooth factor has separated-point count at most \(Y^{x-2u+4g+\epsilon}\) and supremum \(O_\epsilon(Y^{-u/2+x/6+\epsilon})\). The full fixed-modulus sixth and eighth moments of \(L(1/2+it,\chi)\) are \(O_\epsilon((qT)^{4/3+\epsilon})\) and \(O_\epsilon((qT)^{5/3+\epsilon})\), respectively, for \(T\ge1\).

**Proof.** In Petrow–Young's Duke Theorem 1.4 set the subgroup modulus equal to the primitive conductor \(d\). A translate of the whole character group is the whole group. This gives fourth moment \(O_\epsilon(dT(dT)^\epsilon)\) whenever there is a primitive character at \(d\). Sum the primitive subfamilies for \(d\mid q\), counting the unique lift of each primitive character to modulus \(q\). At \(1/2+it\) the restored Euler factors have absolute product \(\le\prod_{p\mid q}(1+p^{-1/2})\ll_\epsilon q^\epsilon\). Since \(\sum_{d\mid q}d\le q\tau(q)\), this proves the fourth moment on the required family, including principal and imprimitive twists. The Duke Theorem 1.1 gives the individual hybrid Weyl bound. Multiplying the fourth moment by the square or fourth power of the individual supremum gives the two higher moments. The Annals paper gave the earlier cube-free result. The all-conductor step uses the Duke paper. If a twelfth moment has conductor exponent \(\beta\), interpolation with the fourth gives sixth and eighth exponents \((3+\beta)/4\) and \((1+\beta)/2\). The Weyl interpolation is stronger only when \(\beta>7/3\). For example at \(q=1\) Heath–Brown's published \(\beta=2\) gives \(5/4,3/2\). This scalar comparison supplies no all-modulus twelfth moment. [Heath–Brown, QJM 1978](https://doi.org/10.1093/qmath/29.4.443) · [Petrow–Young, Annals 2020](https://annals.math.princeton.edu/2020/192-2/p03) · [Duke 2023](https://doi.org/10.1215/00127094-2022-0069) · [Theorems 1.1 and 1.4](https://arxiv.org/pdf/1908.10346)

For a smooth compactly supported \(w(n/N)\), shift the Mellin integral for \(F(1+it,\chi)\) to \(\Re z=-1/2\). The principal residue is \((\varphi(q)/q)N^{-it}\widehat w(-it)\). The remainder is \(N^{-1/2}\) times an integral of \(L(1/2+i(t+v),\chi)\) against a rapidly decaying kernel, times a phase of modulus one. At ordinates separated by 1 for each character, Jensen's inequality reduces the fourth power to an integral of \(|L|^4\). The sum of translated decaying kernels is bounded on \([-2T-2,2T+2]\) and decays off this interval. This permits the continuous fourth-moment bound with a constant dilation of \(T\) and rapidly decreasing tails. The Weyl estimate handles the supremum by integration. Fixed log powers from the smoothing are harmless. At low height the full principal polynomial contains its residue. At \(t=0\) and \(q=1\) a positive weight can have size \(\asymp1\).

At the suggested equal gaps \(g_1=g_2=7/60\), the strict count target is \(4g_1\). The fourth moment beats it exactly when \(u>(1-a)/2\). Thus \(u=1/2\) works for \(a>0\), whereas \(u=5/12\) leaves an excess \(1/6-a\). At \(a=1/20\) the required \(u\) is greater than \(19/40\). The original prime length does not persist as a single smooth length in every identity term.

**One or two smooth factors.** AO6 Theorem B yields a log-saving relative energy for complementary divisor length \(M\le Y^{(1+a)/2-\eta}\) and one free integer. A fixed smooth dyadic weight on that integer is permissible by freezing its argument inside a window. Replace \(w(n/(mN))\) by \(w(t/(mN))\), incurring \(O((\ell/Y)Y^{o(1)})\) coefficient error per site when \(mN\asymp Y\). The residue-class Cauchy bound of §3 pays for the family. Mellin inversion of the frozen weight gives \(m^{iv}\)-rephasings of the coefficients and common phases in \(t\). Minkowski and the integrable kernel transfer AO6 B with its exact principal model. Freezing and unfreezing that model has the same power margin. Logarithmic derivative losses are allowed for log-scale smooth cutoffs.

For two smooth factors and complementary exponent \(m_0\), Harman–Watt–Wong (HWW) Theorem 1 and Kim–Sarnak give, in the normalization of AO6 (3),
\[
 Y^{o(1)}
 \left(Y^{-a}+Y^{x/2+2m_0+(7/64)r-1}+Y^{-\eta}\right).                \tag{6}
\]
In detail, the \(|A|^2|L|^4\) bound on the critical line is \(\ll\varphi(q)T^{1+\epsilon}M\max |b_m|^2(1+q^{7/64}(qT)^{-1/2}M^2)\) for \(T\ge q^{3/5}\). Critical-line normalization gives \(M\max |b_m|^2=Y^{o(1)}\). Our range has \(1-a-r>3r/5\). Use Cauchy in the Mellin shifts of the two remainders and rephase \(A\). The product of the two residues is exactly the principal model. Mixed residue terms, clipped endpoints, and the dyadic Mellin tails have the estimates in AO6 §3, which are unchanged by the spectral exponent. The last term presupposes both smooth lengths \(\ge Y^\eta\). The leading order \(Y^{-a+o(1)}\) for the **two-remainder part** requires \(m_0\le x/4-7r/128\). A strict power saving for (6) permits \(m_0<(1+a)/4-7r/128\). Uniformly in \(r\le a\), these boundaries are \(1/4-39a/128\) and \(1/4+25a/128\). With no amplifier and three or four smooth remainders, dividing the sixth or eighth moment on the critical line by \(Y\) costs \(Y^{4x/3-1+\epsilon}\) or \(Y^{5x/3-1+\epsilon}\). Both exponents are positive at \(a=1/20\). More smoothing factors by themselves do not supply (1). [HWW, Quarterly Journal of Mathematics 55 (2004)](https://doi.org/10.1093/qmath/hah004) · [Watt's statement with the spectral normalization, pp. 2479–2480](https://publications.mfo.de/bitstream/handle/mfo/2865/OWR_2004_46.pdf#page=58) · [Kim with Kim–Sarnak appendix, JAMS](https://doi.org/10.1090/S0894-0347-02-00410-1) · [AO6, Theorems B and C](../wave21_1plus1_sub120_almostall_short/THEOREMS.md)

## 5. A residual set after Heath–Brown decomposition

**Full domain of the proposed row test.** At depth zero enumerate every rough tuple of \(1\le j\le5\) primes, with exponents \(\ge\sigma\) and sum \(s=\log_Y n\). At depth one mark every eligible proper prime up to \(h_*\), with its remaining rough tuple. In the ordered Buchstab version of a negative \(S(\mathcal B_p,p)\) the cofactor's prime exponents are \(\ge \log_Y p\). This includes the additional components when \(v<1/3\). At depth two the retained positive triangle has lower cutoffs \(\sigma,t_0,u_0\) as in §2. The weight discards all other positive leaves. Repetitions can be kept exactly or removed with the power-small energy error of §3. For each expanded prime role of exponent \(v\), each order \(k\in\{3,4\}\), and every \(1\le j\le k\), allow \(j\) Möbius slots in \([0,v/k]\) and \(j\) free slots in \([0,v]\), with sum \(v\) up to dyadic endpoint constants. One free slot has a log. A unit slot has exponent zero, and a log slot equal to 1 vanishes. The cutoff uses the top of the **original role's** dyadic range. Leaving a prime role unexpanded retains one prime polynomial. This product of simplices includes the balanced cells below. Holding only a few representative lengths for each prime would omit them.

The universal claim to test is that *every* box and *every* simultaneous amplitude has a saving. It suffices to disprove one quantified row for each \(a\). In fact two continuous families fail. Theorem 2 separately rules out **all** ways of proving (1) for the raw weight. The rest of this section concerns fixed-height termwise upper estimates, applicable also as an exponent test after macroscopic correction.

Define \(D=2\sum_i g_i\). A set with separated-point cardinality \(Y^{D-\eta}\) gives a power saving upon multiplying by the square of the product amplitudes on line 1. Write \(P\) for any monomial in the individually tested polynomials, of exponent \(m\) and gap \(G\). The table records count exponents. A sum of powers amounts to the maximum of its entries. Polylogarithmic and \(Y^\epsilon\) losses are absorbed only with strict margins.

| Estimate | Entries in the count bound |
|---|---|
| Fixed-modulus hybrid second moment | \(2G,\ x+2G-m\) |
| Halász–Montgomery–Huxley | \(2G,\ x+6G-2m\) |
| Per-character Guth–Maynard | \(r+2G,\ r+4G-2m/5,\ x+4G-8m/5\) |
| Jutila with integer \(b\ge1\) | \(2G,\ b(x+4G-2m),\ x+b(8G-2m)\) |
| Chen–Gupta–Li v2, Thm. 1.1, primitive modulus | \(2G,\ (x+r-d)/2-m+4G,\ x+d/3-2m+4G,\ x-8m/5+4G\), if \(3m\ge2x\), \(Y^d\mid q\) in exponent notation |

These are the direct full-height bounds for fixed \(q\). The scalar theorem has \(r\) in its height-independent terms. Raising a product to a fixed power costs divisor factors \(Y^{o(1)}\) and permits a bounded dyadic subdivision. The table uses \(V=Y^{m-G}\) in the unnormalized polynomials and \(|P|\asymp Y^{-G}\) on line 1. To test necessity include prime moduli \(q\asymp Y^a\), hence \(r=a\) in exponent units, and their full-conductor nonprincipal characters. We even allow every real \(0\le d\le r\) in the lower bounds for the entries. For sufficiency with CGL use \(d=r\) at primitive conductor, or pass to primitive conductors and restore the unit mask on coefficients. For CGL Theorem 1.2, the \(T\)-smooth \(30/13\) zero-density bound inserted in the absolute diagonal zero sum gives cost \(((30/13)x-2)(1-\sigma')>0\) in our range, \(1/2<\sigma'<1\). The four-term version retains the term \(15x(1-\sigma')/(3+5\sigma')\), already too large at \(\sigma'=7/10\). Neither direct substitution provides the missing estimate. [Published Guth–Maynard Theorem 1.1, Annals **2026** (submitted 2024)](https://annals.math.princeton.edu/2026/203-2/p06) · [The theorem's formula](https://arxiv.org/html/2405.20552v2) · [Evans, Lemma 7.11 for Jutila](https://doi.org/10.1017/S0305004122000251) · [Preprint CGL v2, Theorems 1.1–1.2 and (1.2)–(1.3)](https://arxiv.org/html/2507.08296v2)

The sparse Halász–Montgomery inequality has the normalized shape \(R Y^{-2G}\ll Y^{o(1)}(1+R Y^{x/2-m})\) for \(R\) selected points. Absorption gives exponent \(2G\) when \(m-2G>x/2\), already covered by the Huxley row. The short-polynomial estimate \(2G(1+x/m)\) is also no better here than taking the \(\lceil x/m\rceil\)-th power in the hybrid second moment. [Evans, Lemmas 7.8–7.11](https://doi.org/10.1017/S0305004122000251)

For each genuine smooth slot let \(\lambda_i=u_i/2-g_i\). The Weyl test excludes \(\lambda_i>x/6\). The smooth fourth-moment count is \(x-4\lambda_i\). A moment of order \(p\ge4\) bounded by Weyl times the fourth moment has exponent at least \(x-4\lambda_{\max}+(p-4)(x/6-\lambda_{\max})\), where \(\lambda_{\max}=\max(0,\max_{\rm smooth}\lambda_i)\). This also covers mixed powers by Hölder. For a separate arbitrary monomial amplifier of length \(m\) and gap \(G\), the HWW count using four smooth powers has exponent at least
\[
 x+2G-m+\max(0,2m-x/2+7r/64)-4\lambda_{\max}.                        \tag{7}
\]
Indeed the squared amplifier coefficients on the **line 1** now contribute \(Y^{-m+o(1)}\) in \(M\max |b_m|^2\). Mellin shifts of the \(L\)-functions rephase the amplifier. For a separated-point version, local Sobolev applied to the product costs at most logarithms, since differentiation either reweights the amplifier coefficients or permits integration by parts in the Mellin shifts. The continuous HWW estimate applies to each resulting kernel. Extra smooth powers estimated by Weyl add at least \((p-4)(x/6-\lambda_{\max})\). This tests arbitrary repetitions, independent smooth slots and both amplified and unamplified uses. Interpolating several displayed bounds for a **fixed amplitude tuple** cannot lower their count exponents below their minimum.

**Theorem 5 (two explicit counterexamples to universal strict-power coverage).** Fix \(0<a\le1/18\). Each row below occurs inside \(S(\mathcal B_p,p)\) for \(1/3<v<1/2\), where its exterior prime and cofactor are both genuine primes before expansion. Give each active slot the indicated gap. Require that the slot lengths sum to 1.

| Active slots | Closed interval for each length \(u_i\) | Gap per slot | Original partition | Count target \(D\) |
|---|---|---|---|---|
| 4 smooth | \([249/1000,251/1000]\) | \(1/15\) | \(2+2\), first sum \(<1/2\) | \(8/15\) |
| 6 smooth, 2 Möbius | \([1249/10000,1251/10000]\) | \(27/800\) | \(3+5\), two Möbius on the second side | \(27/50\) |

Each admits every monomial test above, in the sense that its reported upper exponent is **at least** \(D\). Both the Weyl and the amplified HWW tests leave the tuple admissible. Leaving either or both original prime roles unexpanded gives the same obstruction with its gap equal to the sum of the gaps of its constituent slots. The examples certify admissibility in inequalities, not existence of large values of the stated cardinality.

**Occurrence and signs.** In the first row the two active slots of each prime are the log and one unrestricted variable, all other slots being 1. One interior length vector is \((499,499,501,501)/2000\). In the second row use three unrestricted variables including the log on the \(p\)-side. On the cofactor use three unrestricted variables including the log and two truncated Möbius variables. The exact vector \(u_i=1/8\) has \(v=3/8\), \(1-v=5/8\). The active Möbius slots lie strictly below \((1-v)/4\), even on the entire stated slab. Taking \(j=3\) is legal in either order. The products range over genuine positive-volume boxes after the split. Impose the overall dyadic cut on the product. Inactive slots of length exactly one carry full unit coefficient and cannot be charged zero measure. The analytic variables in the expanded sum run over integers. The identity recovers the original prime coefficients only after signed addition.

In fact the boxes survive collecting equal terms with inactive slots fixed at 1. With \(b\) active Möbius slots and \(c\) active unrestricted slots including the log, the coefficient of the convolution with these roles is
\[
 \sum_{j=1}^k(-1)^{j-1}{k\choose j}{j\choose b}{j-1\choose c-1}.
\]
For \((b,c)=(0,2),(0,3),(2,3)\) these coefficients are \((-1,1,3)\) for \(k=3\), and \((-1,1,-6)\) for \(k=4\). This avoids relying on a cell that disappears in this collection. Further cancellations **between different convolutions** remain possible. In particular a squarefree semiprime with exactly one divisor below the cap has \(b(n)=0\) after adding depth zero and depth one. Removing its negative row by itself is not justified by that pointwise cancellation.

**If the full roughness restriction is imposed before expanding.** The preceding signed boxes use the exact character mask modulo \(q\) and subtract prime powers. An alternative is to multiply every internal arithmetic function by the roughness mask \(R\), which also commutes with convolution. In that algebra the eight slots on the eight-factor slab vanish because their sizes lie strictly between 1 and \(z\). On the four-slot slab the active integers are between \(z\) and \(z^2\), so an \(R\)-restricted active integer is itself prime. Both orders have \(Z<z\) on these near-square original roles, so the restricted truncated Möbius factor equals the convolution unit. The four-slot coefficient above still survives, now as four **prime-restricted** factors. Applying the identity again in this algebra at this size cannot give a term with two nonunit rough factors. Ordinary \(L\)-function Mellin inversion needs the unrestricted integer weights. The four-slot monomial obstruction continues to apply to these prime-restricted factors if only the generic tests are used. This explains the different outcomes of full rough sifting and of masking just the modulus primes.

**Certificate on the entire slabs.** Put \(x_0=17/18\le x,\ r=1-x\). Denote the number of elementary slots by \(s\), their common gap by \(\gamma\), and their upper length by \(U\). A monomial selecting \(k\) slots with repetition has \(m\le kU,\ G=k\gamma\). An opaque unexpanded prime counts as the corresponding number of units. For \(k\ge s\), its term \(2G\ge D\) rules out strict success for all five polynomial tests. For \(1\le k<s\) substitution of \(m=kU\) and \(x=x_0\) gives the following bounds.
\[
\begin{array}{ll}
 \text{hybrid}&x_0+2G-kU,\\
 \text{Huxley}&x_0+6G-2kU,\\
 \text{Guth–Maynard}&\max(4G-2kU/5,\ x_0+4G-8kU/5,\ (1+8G-2kU)/2),\\
 \text{Jutila}&x_0\quad\text{since }8G-2kU\ge0,\\
 \text{CGL}&\max(x_0/2-kU+4G,\ x_0-8kU/5+4G).
\end{array}
\]
The third Guth–Maynard quantity is the average of its second and third entries before replacing \(m\) by \(kU\), using \(r+x=1\). The two CGL terms bound its maximum below at every divisor. Each displayed lower bound is at least \(D\), by substitution at the three or seven integer values of \(k\). For example, in the eight-slot row at \(k=7\), the hybrid term is \(17/18+378/800-8757/10000>27/50\). The CGL first nondiagonal term is at least \(17/36-8757/10000+756/800>27/50\). Giving an estimate outside its theorem's range only strengthens this negative test.

In both rows \(4\gamma\ge U\), so \(m\le4G\) for every amplifier. The minimum over nonnegative \(m\) of \(-m/2+\max(0,2m-x/2)\) is \(-x/8\). Hence (7) is at least \(7x/8-4\lambda_{\max}>D\). Also \(x-4\lambda_{\max}>D\) and \(\lambda_{\max}<x/6\). Thus the sixth, eighth and every higher Weyl-interpolated moment fail the strict count, including after amplification. The one-free-variable cofactor is at least \(1-U\), and the two-free-variable cofactor is at least \(1-2U\). These exceed the respective cutoffs in §§1 and 4 with fixed margins. An unsplit original prime contributes its units to the amplifier or the generic monomial tests. At these polynomial gaps a log-small supremum is consistent with the witness. A cardinality \(Y^D\) can be distributed over \(Y^{r+o(1)}\) characters with \(Y^{D-r+o(1)}\) separated ordinates each, since \(r<D<x\). This distribution is consistent with retaining all but the allowed exceptional characters. [Every degree and spectral budget](results.json) · [Uniform rational inequalities and unbounded degrees](../../lean/Sub21400AlmostAllShort1Plus1/Sub21400AlmostAllShort1Plus1/Exponents.lean)

## 6. Sharp thresholds for one length profile

**Theorem 6.** Fix eight active lengths \(u_i=1/8\) in Theorem 5, full conductor \(r=a\), and \(0<a\le1/10\). For the direct strict-power tests of §5 the following two statements are equivalent.

1. Every gap vector \(g_i\ge0\) with \(\sum g_i>0\) is ruled out as an obstruction.
2. \(a>1/16\) using the published tests, or \(a>3/52\) including CGL v2 in the family test, respectively.

The claim is pointwise in the exponents. It does not give a uniform log saving in a neighborhood of the all-zero gap vector.

**Proof of sufficiency.** If the gaps differ, take the eighth power of a factor of minimum gap \(g\). Its hybrid second moment has count exponent \(\max(16g,x+16g-1)=16g<2\sum_i g_i\). Otherwise all gaps are \(g>0\). Take a seventh power, so \(m=7/8,\ G=7g,\ D=16g\). The common term \(14g\) is harmless. The published hybrid and Huxley terms give success if
\[
 2g>x-7/8\quad\text{or}\quad 26g<7/4-x.
\]
These conditions cover all \(g>0\) when \(x<15/16\). At \(x=15/16\) both boundaries meet at \(g=1/32\).

With CGL take the full conductor divisor, which is admissible since \(7/8>2x/3\). Its three nondiagonal terms are less than \(D\) if \(12g<7/8-x/2\), since the other two upper limits on \(12g\) are \(7/4-x-r/3\) and \(7/5-x\), both at least \(7/8-x/2\). Combining with \(2g>x-7/8\) covers every \(g>0\) when \(x<49/52\). At \(x=49/52\) both boundaries meet at \(g=7/208\).

**Necessity.** For the published tests take \(g=1/32,\ x_0=15/16\) and all \(x\ge x_0\). For the tests including CGL take \(g=7/208,\ x_0=49/52\) and all \(x\ge x_0\). Apply the preceding degree certificate with \(U=1/8,\ s=8\). The resulting bounds (including the HWW and Weyl bounds) are at least \(D=1/2,\ 7/13\), respectively. In each case the hybrid term for \(k=7\) achieves equality at the stated switch. The published \(k=6\) Guth–Maynard check uses \(r=1-x\) in the average term. The divisor test is only used in the preprint regime. This proves both directions, with strict saving failing at equality. The two sharp **profile** boundaries \(3/26\) and \(1/8\) in \(2a\) both exceed \(1/9\). The positive theorem in §1 already works with Grimmelt's different weight there. [Kernel switch proofs and endpoint witnesses](../../lean/Sub21400AlmostAllShort1Plus1/Sub21400AlmostAllShort1Plus1/Exponents.lean)

## 7. Verification boundary

The exact ledger checks the two signed quadratures, every discrete degree needed for the four continuous profiles, and the two threshold intersections. It also expands the masked Heath–Brown identity through 256, coordinate by coordinate in the independent formal values \(\log p\), for orders 3 and 4 and moduli \(1,2,3,6,12,30,35\). The analytic proof of the identity is in §3. A finite experiment on prime representations is unnecessary for either obstruction.

The verifier also exposes a pointwise decision function for any rational, already separated box of the displayed type through its \(\texttt{--box}\) option. Supply a JSON object with rational strings for \(a,r\), a list named "factors" with "length", "gap", and "kind" (smooth, mobius, prime, or opaque), and optionally the actual divisor exponents in "divisors" for CGL. Drop unit factors. The length sum is one. The positive answer names the estimate for that box. For \(D>0\), a nontrivial length with zero gap can be raised past \(qT\). For positive gaps the general search enumerates all monomials. It prunes once \(2G\ge D\) and \(x/2+m+2G-4\lambda_{\max}\ge D\), since both lower bounds increase on every extension. Each Jutila test solves the two strict affine inequalities in its positive integer parameter exactly. Once Weyl has been tested, no smooth power above four improves the corresponding fourth-moment count. If all gaps vanish, the polynomial count tests have a nonnegative diagonal, and (7) is at least \(3x/4-4\lambda_{\max}\ge x/12\). The program identifies this logarithmic boundary separately. Theorem 5 decides the failure of universal strict coverage analytically on the continuum.

The standalone Lean 4.36.0 package uses Init/Std. It proves the finite prime-pair transfer, product masks, mass-to-energy inequality, both integer quadratures and the rational exponent certificates. Its audit visits every declaration of every imported package module, including the ordinary primality definition in the Nat namespace. The prime number theorem, continuous transforms, asymptotic conclusions, and published/preprint analytic estimates are used in this manuscript. They are outside the kernel development. No almost-prime representations enter Theorem 1. [Finite transfer](../../lean/Sub21400AlmostAllShort1Plus1/Sub21400AlmostAllShort1Plus1/Transfer.lean) · [Audit](../../lean/Sub21400AlmostAllShort1Plus1/VerifyAxioms.lean) · [Reproducible ledger](results.json)

All four acceptance commands exited with status 0. Run the first command from the track directory and the last three from the Lean package directory.

```sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 almostall_short_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub21400AlmostAllShort1Plus1
```

The ledger reproduced 193,536 masked coefficient equalities. The independent pointwise classifier passed 40 cross-checks. The audit checked 180 declarations, including 112 theorems, and reported exactly `[propext, Classical.choice, Quot.sound]`.
