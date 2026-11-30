# A conductor-dependent estimate for the exceptional set of the binary Goldbach problem

Write \(E(Z)=\#\{4\le n\le Z:2\mid n,\ \nexists p,q\ {\rm prime},\ p+q=n\}\), and \(E(X,H)=E(X+H)-E(X)\). Repeated prime summands are allowed. All parameters written as terminating decimals below are rational numbers.

**Theorem 1 (effective global estimate).** There is an effectively computable absolute \(K\) such that \(E(Z)\le KZ^{902/1303}\) for \(Z\ge4\). The real-zero alternative includes every conductor and every admissible distance to one. In the close-real-zero branch we obtain a saving \(R=77/250\), and the complementary branch gives \(1/M_*=401/1303\). The difference between these savings is \(81/325750\), so the rectangle determines the global exponent \(902/1303<9/13<7/10\).

**Theorem 2 (short intervals).** For \(7/12<\theta\le1\), \(H=\lfloor X^\theta\rfloor\), one has \(E(X,H)\ll_{\theta,d}X^{\theta-d}\) effectively whenever
\[
             0<d<\min\{87/1000,\ (2/3)(\theta-7/12)\}.
\]
For instance \(\theta=3/4,\ d=43/500\) gives \(E(X,H)\ll X^{83/125}\).

**Corollary 3 (using Banks's preprint).** With the large-conductor assertion in Banks, Theorem 1.1, for \(1\le H\le X\) one obtains
\[
  E(X,H)\ll_\epsilon HX^{-401/1303}+X^{7/12+\epsilon}+1,\qquad E(Z)\ll Z^{902/1303}.
\]
The additional conclusion is the dependence on \(H\) for arbitrary windows. Theorems 1 and 2 use effective repulsion with the possible real zero present. Zhao obtained \(7/10\) with an ineffective constant. The rectangle calculation below changes his damping from \(10/3\) to \(13/4\), then uses the remaining margin to reach \(M_*=1303/401\). [Banks, Theorem 1.1](https://arxiv.org/abs/2610.15483v1) · [Zhao, Theorems 1.1–1.2](https://arxiv.org/html/2511.05631v2)

## 1. Analytic normalization

Use a dyadic block \(Y/2<n\le Y,\ L=\log Y\). Put \(e(t)=e^{2\pi i t}\). Fix a nonnegative smooth function \(\omega\le1\), supported in \([1/8,1]\) and one on \([3/16,3/4]\), with effective derivative bounds. Define
\[
 \mathfrak M(P)=\bigcup_{q\le P,(a,q)=1}\{a/q+\xi:|\xi|\le P/(qY)\},\qquad
 S(\alpha)=\sum_m\Lambda(m)\omega(m/Y)e(m\alpha).
\]
For even \(n\) write
\[
 \mathfrak S(n)=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
                   \prod_{\substack{p\mid n\\p>2}}\frac{p-1}{p-2}.
\]
The first product converges to a positive effective constant because \(\sum_{p>2}(p-1)^{-2}\) converges with an effective tail bound.

A genuine exception has coefficient of \(S^2\) of size \(O(\sqrt Y L^3)\), since at least one summand of every nonzero term is a proper prime power. The same bound holds on restricting either position. On Pintz's selected arcs we use his prime sum and its own weights. Each positive lower bound for a prime-pair coefficient excludes a genuine exception.

Set \(W=5/12,\ A=12/5,\ A_f=7/3\). The unconditional prime sum estimate in the preprint of Maynard, Pandey and Radziwiłł gives
\[
       \sup_{\alpha\notin\mathfrak M(Y^w)}|S(\alpha)|
          \ll_\epsilon Y^{1-w/2+\epsilon},\qquad 0<w\le W.                 \tag{1}
\]
Use Dirichlet approximation for each partial sum of length \(N\), with denominator \(\le\sqrt N\). Its approximation parameter \(\max(q,qN|\xi|)\) is \(\gg\min(1,N/Y)Y^w\). Indeed this lower bound for the denominator parameter gives \(N/\sqrt{\min(1,N/Y)Y^w}\ll Y^{1-w/2}\) for every \(1\le N\le 2Y\). The \(N^{19/24+o(1)}\) term fits also at \(W\). Partial summation handles the smooth weight. Subtracting two initial sums and removing proper prime powers gives the same estimate for Pintz's sharp prime sum at its selected level, with an additional \(O(\sqrt Y L^2)\) term. [Maynard, Pandey and Radziwiłł, Theorem 1.1](https://arxiv.org/html/2608.14777v1) · [Kumchev](https://tigerweb.towson.edu/akumchev/a21.pdf)

Test real primitive characters of conductor \(r\le Y^{.55}\) for \(\beta_1=1-\delta\) with \(\Delta=\delta L<h\), for sufficiently small effective \(h\). There is at most one such zero, which is simple. If it exists, write
\[
 c=\log_Y r,\quad g=\min(-\log_Y\Delta,c/2),\quad d_r=\prod_{p\mid r,\ p\ge5}p .
\]
Then \(r/d_r\le24\) and \(Y^{-g}/O(L)\le\Delta\le Y^{-g}\), by the effective bound \(\delta\gg r^{-1/2}\log^{-2}(2r)\). The test range also covers the linear twists in §7 since \(R+.233=.541<.55\). The single-character local mean vanishes on \(d_r\mid n\) for large \(r\). The product mean \(\kappa\) of \(\chi_1(y)\chi_1(n-y)\) on admissible units has, at an odd \(p\mid r\), factor \(\chi_{1,p}(-1)\) for \(p\mid n\) and \(-\chi_{1,p}(-1)/(p-2)\) otherwise. At the 2-part \(f=4,8\), even \(n\) leaves every odd \(y\) admissible. Gauss summation twice gives \(\kappa_2(n)=\chi_{1,2}(-1)c_f(n)/\varphi(f)\in\{0,1,-1\}\). For \(f=1\) the factor is one. At an odd ramified prime the mean of the single character is zero when \(p\mid n\), and otherwise equals \(-\chi_{1,p}(n)/(p-2)\), since the residue \(y=n\) is excluded. For \(p\ge5\) one has \(p-2\ge\sqrt p\). Thus away from this progression the product contributes at most one third of the pole and the single-character terms are \(O(r^{-1/2})\) relative to it. On the progression, \(\kappa=0,1\) gives ordinary height \(\gg Y\). Only \(\kappa=-1\) needs a smaller height. Finite conductors can be excluded by increasing \(Y\) effectively. [Thorner and Zaman, §2](https://arxiv.org/pdf/2208.11123v4) · [Local Gauss computations, §2](../wave18_1plus1_effective_sub34/THEOREMS.md)

On that last class use either \(S^2\) or \(FS\), where
\[
 F(\alpha)=\tfrac12\sum_{(m,r)=1}(1+\chi_1(m))\Lambda(m)\omega(m/Y)e(m\alpha).
\]
In the real main terms the archimedean factors, besides the smooth weights, are \(1+\kappa y^{-\delta}(n-y)^{-\delta}\) and \((1-y^{-\delta})(1-\kappa(n-y)^{-\delta})/2\), respectively. Both give \(\gg\mathfrak S(n)Y\Delta\), and the even singular series has a positive absolute lower bound. The zero and pole appearing in the split slot occur with difference of transforms, giving \(\Delta\) also after any fixed number of integrations by parts. These identities follow from CRT and completion of the real angular sums. The above proper-power error fits this height throughout \(c\le .308\).

On a smooth major arc write \(S=M_p+M_e+V\), separating the pole, the exceptional column and the remaining explicit formula. A primitive character of conductor \(d_\psi\) contributes a Gauss coefficient of magnitude \(\sqrt{d_\psi}/\varphi(q)\) when \(q/d_\psi\) is squarefree and coprime to \(d_\psi\), zero otherwise. For \(\rho=1-u+i\gamma\) its transform is
\[
 Y^\rho\int\omega(t)t^{\rho-1}e(Y\xi t)\,dt
       \ll Y^{1-u}(1+Y|\xi|)^{-1/2}.
\]
With fixed \(\iota>0\), the part \(|\gamma|>16\max(Y^\iota,1+Y|\xi|)\) is negligible to any fixed power. The second derivative test gives the displayed bound in the stationary range, and integration by parts gives it outside. Plancherel and two integrations in the difference of ordinates give a Gram row sum \(O(L)\) per character and integrated squared weight \(\ll Y^{1-2u}L^{O(1)}\). The imprimitive and contour errors cost \(O(\sqrt q L^{O(1)})\) pointwise and \(O(Y^{3b-1}L^{O(1)})\) in squared integral at level \(Y^b\). For the Gram bound extend the integral in the offset to the line. The inverse Fourier transforms in one character have inner product proportional to the Mellin transform of a smooth compactly supported weight at the ordinate difference. Its rapid decay and the (O(\log(qT))) local ordinate count give the row sum. Summing over the reduced numerators first diagonalizes the characters, and the Gauss coefficients give the integrated weights used below. [AM2, §§1, 3–5](../wave19_1plus1_effective_sub0723/THEOREMS.md) · [Full smoothed normalization, §§1–2](../wave18_1plus1_effective_sub34/THEOREMS.md)

For clarity, if \(a_h(q,a)\) denotes the angular multiplier for the pole or the character of conductor \(r\), the real part of the split slot is \((a_0+a_1)(B_1-B_{\beta_1})/2\). Completing the angular sums for two real slots adds squarefree auxiliary moduli \(m\) with factor \(c_m(n)/\varphi(m)^2\), where \(c_m\) is the Ramanujan sum. The main ramified angular factor in the real square has modulus at most \(r(r,n)/\varphi(r)^2\). Missing moduli and the omitted width cost \(O(Y\min(1,q/P))\) before the angular factor, by decay of the real transforms. Bound the minimum by \((q/P)^{1-\epsilon}\), and multiply the local Euler factors away from \(n\), using the divisor bound at primes dividing \(n\). This gives \(O_\epsilon(Y^{1+\epsilon}(r,n)/P)\) for ordinary completion, with no conductor loss in the pole square. For split completion the transform difference supplies an extra factor \(\Delta\). These estimates are uniform in the real zero.

## 2. Unrestricted rectangle at \(M=13/4\)

In a fixed rectangle of scaled defects \(\lambda=(1-\Re\rho)\log q\) at bounded physical height, form character cosets with bounded quotient conductor. Count zeros with multiplicity. If the smallest defect in the full modulus family in the enlarged rectangle is at least \(b_0>0\), then for effectively large common modulus \(q\),
\[
            \sum_i\left(\sum_{\rho\in i}e^{-M\lambda}\right)^2
                        \le 1-\min(b_0,1/200).                            \tag{2}
\]
Empty lists contribute zero. Enlarge the horizontal cut to include the thresholds in this proof and \(1.08\log(1/b_0)\) when needed. Jutila's log-free estimate bounds by a fixed \(K\) the size of this list through height \(\log q\). Among \(K+1\) disjoint dilates \([T,4T]\), starting above the desired ordinate cutoff and increasing fivefold, one is empty. The retained list therefore includes all relevant ordinate differences up to \(2T\) for the explicit-formula comparisons. Determine the first defect in the full family before removing cosets. [Jutila, (1.7)–(1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Pintz II](https://arxiv.org/html/1804.09084v2)

A *price* is a nonnegative function of a zero slot with sum at most one on the specified family. We use the following three consequences of the detector inequalities, always with the unrestricted \(\phi=1/3,\ \tau=10^{-6}\).

* For the clipped exponential, use \(X(\lambda)=e^{-k\max(\lambda,b)}/C\). With physical floor \(a\), let
\[
 \begin{split}
 B_a(v)&=\phi(1-e^{-2(b+a)v})/(2(b+a))+(1-e^{-bv})/(b(b+a))\\
       &\quad +(e^{-2(b+a)v}-e^{-bv})/((b+a)(b+2a)),\\
 C&=(1+\tau)(1/2+(\phi+x_1)/y)\sqrt{B_a(\phi+x_1+y)B_a(z)}/(x_1z).
 \end{split}
\]
Here \(k=2(2\phi+3x_1+y+z)\) for the whole family and \(2(\phi+3x_1+y+z)\) for one coset. This is Zhao (3.4). If a union of whole cosets has been removed, all zeros of the retained characters satisfy its new physical floor, as required by the same-character terms of the proof.
* Let \(G(v)=\int_0^2(2-t)^3(4+6t+t^2)e^{-vt}\,dt/30\), \(T(v)=G((v-a_0)/x)/G(-a_0/x)\), \(\xi=16x/(90G(-a_0/x))\), \(D=T(b)-\xi\). Use \(w=\xi\) globally and \(w=0\) within a coset. Zhao (3.24)–(3.25) gives a price, at \(\lambda<b\), of
\[
                [D^2-w-\tau+2D(T(\lambda)-T(b))]/(1-w).                 \tag{3}
\]
Set it to zero at and above \(b\). Use the absolute row floor \(a_0\) for global counts. In a coset bounded quotient conductors are zero-free sufficiently close to one at these bounded heights, so its physical floor suffices. The same bound gives the integer price \(1/\lfloor(1-w)/(D^2-w-\tau)\rfloor\) below \(b\). The verifier checks the positivity hypotheses, \(x\ge4a_0/5\) and, for the nonconstant price, \(Mx\ge7/9\). Any verified upper bound on the count can be used in the denominator.
* A known cap of \(j\) slots below \(b\) gives price \(1/j\) below \(b\). Count prices can all be shortened to \(4.4\). If one discarded slot has \(\lambda_1\le a_+\), a global count price \(p\) on the other slots has sum at most \(1-p(a_+)\), by monotonicity. Divide its remaining prices by that positive number. No first-slot deduction is made for an exponential detector evaluated on a smaller character family. [Zhao, §§2–3](https://arxiv.org/html/2511.05631v2) · [Pintz II, §§7–8](https://arxiv.org/html/1804.09084v2)

Take nonnegative rational linear combinations \(P,Q\) of the global and single-coset prices. Their respective total budgets are the sums \(p,q'\) of their coefficients. On each high coset require \(e^{-2M\lambda}\le P(\lambda)Q(\lambda)\). Weighted Cauchy on each coset and then the global budget bound give \(\sum_i S_i^2\le p q'\). A single-profile cover \(e^{-M\lambda}\le U_j(\lambda)\) gives a mass budget \(L_j\) for any coset with at most \(j\) early slots. With two early slots the charges are \(L_2^2\) when both belong to one coset and \(2L_1^2\) when they belong to separate cosets. These bounds also cover a single occupied slot. All cases used here have at most two early slots.

To extend the rational comparisons between knots, use the coordinate \(z=e^{-M\lambda}\). For \(y=(\lambda-a_0)/x\ge0\), let \(m_j(y)=\int_0^2t^jg(t)e^{-yt}\,dt\). Differentiating \(G(y(z))\) twice gives the sign of \(m_2(y)-Mx\,m_1(y)\). The ratio \(m_2/m_1\) decreases since its derivative is \((m_2^2-m_1m_3)/m_1^2\le0\) by Cauchy. Direct integration gives \(m_j(0)=2^{j+6}/((j+1)(j+3)(j+4)(j+6))\), so \(m_2(0)/m_1(0)=7/9\). This gives concavity throughout the row even for some scales \(x<2/M\). Every nonconstant count price actually used has \(M_*x\ge2\). For those scales the integral also gives a direct proof, since every power \(z^{t/(Mx)}\) in it is concave for \(0\le t\le2\). The flat integer prices need only the detector's positivity and its own scale condition. The clipped exponential is a positive multiple of \(\min(z,e^{-Mb})^{k/M}\), also concave. The geometric mean of two nonnegative prices which are concave on an interval is concave there, by ordinary two-term Cauchy. A chord whose two endpoints dominate \(z\) therefore dominates it throughout. At a jump, testing its smaller right-hand value is sufficient for both sides. Beyond \(4.4\) the remaining exponential prices divided by \(e^{-M\lambda}\) are nondecreasing. This proves the continuum bounds from the finite comparisons. In particular no discretization error in \(\lambda\) is being assumed.

The first four ranges use the usual one-slot cutoffs. In the middle ranges separate a first real zero of a real character from a first complex character or complex zero. In the real case the competing zero of the same character and the first zero of each other character are both bounded using Heath-Brown's Tables 4 and 7. For upper first defects \(0.45,0.50,0.55,0.60,0.65,0.70\), the floors used are \(1.18,1.08,1.00,.92,.85,.79\). In the complex case retain the conjugate with its multiplicity and use Xylouris's Tables 2, 3 and 7 for the other slots. For upper first defects \(.46,.48,.50,.52,.54,.56,.58,.60,.62,.64,.66,.68\) the two-slot cutoffs are respectively \(1.56,1.45,1.36,1.27,1.19,1.11,1.04,.97,.91,.85,.79,.74\). The final uniform two-slot cutoff is .702. The count is taken on the full fixed-height list before cosets containing an early slot are set aside. In a split row remove each such **entire** coset, deduct one known first slot from global count budgets and use the full single-coset profiles for the removed cosets. In an unsplit row use the cap as an extra price on the full family. [Heath-Brown, *Zero-free regions for Dirichlet L-functions*](https://doi.org/10.1112/plms/s3-64.2.265) · [Xylouris, Tables 2, 3 and 7](https://www.impan.pl/shop/en/publication/transaction/download/product/83078) · [Zhao, Lemma 2.4](https://arxiv.org/html/2511.05631v2)

| First scaled defect | Cutoff and maximum early slots | Ceiling in millionths |
|---|---|---:|
| [0.010, 0.030) | 3.080 (1) | 969,360 |
| [0.030, 0.100) | 3.080 (1) | 852,459 |
| [0.100, 0.160) | 1.580 (1) | 847,228 |
| [0.160, 0.300) | 1.580 (1) | 663,973 |
| [0.300, 0.350) | 1.290 (1) | 889,136 |
| [0.350, 0.400) | 1.290 (1) | 840,230 |
| [0.400, 0.440) | 1.180 (1) | 959,828 |
| [0.440, 0.450) | 1.550 (2) or 1.180 (1) | 931,804 |
| [0.450, 0.460) | 1.550 (2) or 1.080 (1) | 919,176 |
| [0.460, 0.480) | 1.440 (2) or 1.080 (1) | 912,571 |
| [0.480, 0.500) | 1.350 (2) or 1.080 (1) | 883,600 |
| [0.500, 0.520) | 1.260 (2) or 1.000 (1) | 939,352 |
| [0.520, 0.540) | 1.180 (2) or 1.000 (1) | 929,537 |
| [0.540, 0.550) | 1.100 (2) or 1.000 (1) | 934,337 |
| [0.550, 0.560) | 1.100 (2) or 0.920 (1) | 980,969 |
| [0.560, 0.580) | 1.030 (2) or 0.920 (1) | 980,292 |
| [0.580, 0.600) | 0.969 (2) or 0.920 (1) | 947,577 |
| [0.600, 0.610) | 0.910 (2) or 0.850 (1) | 981,574 |
| [0.610, 0.620) | 0.910 (2) or 0.850 (1) | 970,435 |
| [0.620, 0.640) | 0.850 (2) | 994,017 |
| [0.640, 0.660) | 0.790 (2) | 981,134 |
| [0.660, 0.680) | 0.740 (2) | 981,252 |
| [0.680, ∞) | 0.702 (2) | 982,078 |

The largest certified row ceiling is 994,017 millionths on \([.620,.640)\). The full calculation uses 23 rows and 35 profiles of admissible occupancies.

Each coefficient in the profiles is an integer times \(10001/10^{12}\). The complete lists specify every cutoff, scale, coefficient, endpoint comparison and early-coset partition. For \(b_0\le t=\lambda_1\le.01\), Theorem G of Pintz II places all remaining zeros beyond \(b_t=1.08\log(1/t)>3.9\), once its effective triple-log cutoff exceeds \(1.08\log(1/b_0)\). The bare detector at \(3.9\) with \((x_1,y,z)=(.035,.085,.050),a=0\) costs less than 110. On the remaining slots \(1.08(M-k)>1\) globally and \(>2\) locally, so their total and per-coset masses are at most \(110t\) and \(110t^2\). Isolate the simple first slot to obtain \(e^{-2Mt}+220t^2+12100t^3\). This convex function equals 1 at 0 and is strictly below \(1-.01\) at .01. Its chord gives \(1-t\). This completes (2). [Certificate](results.json) · [Exact rational verifier](effective_sub710_lab.py)

**Reducing the damping further.** Put \(M_*=1303/401=13/4-1/1604\) and \(L_*=361/360\). At \(0\le\lambda\le22/5\), the target \(e^{-M_*\lambda}\) is at most \(L_*e^{-M\lambda}\) because the alternating Taylor enclosure gives \(L_*e^{-11/4010}>1\). Multiply both high-coset price profiles and each early price profile by \(L_*\). Every endpoint and intermediate point up to \(22/5\) remains covered at the smaller damping. After the last knot only exponentials of the form \(a e^{-k\lambda}\) survive. Every listed \(k\le M_*\), so the ratio of each remaining price to \(e^{-M_*\lambda}\) is nondecreasing there. Every large-first-defect row therefore costs at most
\[
        (361/360)^2\,(994017/10^6)<999547/10^6<1-1/2500.
\]
For \(0<t\le.01\) the same detector still satisfies \(1.08(M_*-k)>1\) globally and \(>2\) in a coset. The enclosure gives \(e^{-2M_*/100}\le .94\). Convexity yields \(e^{-2M_*t}\le1-6t\), and \(220t^2+12100t^3\le(2.2+1.21)t<5t\). Thus (2) holds at \(M_*\) with margin \(\min(b_0,1/2500)\). No new zero-density input enters this change of damping.

## 3. Constant-height targets and the real-zero test

Apply Pintz's Theorem 1 at \(X'=2Y,\ P_0=Y^W\). Its selected level satisfies \(P\gg P_0(X')^{-\epsilon'}\) for freely small \(\epsilon'\), since \(W<4/9\). At fixed cutoffs \(H_0,T_0\) the relative error is \(O_{\epsilon'}(e^{-c_{\epsilon'}H_0})+O(\log T_0/\sqrt{T_0})+o(1)\). Set \(D_0=\operatorname{lcm}(1,\ldots,\lfloor T_0\rfloor)\). The retained conductors divide \(D_0n\), and their candidate list is bounded by effective log-free density. For \(0<\eta\le1/M_*\), take every subset lcm \(D>(X')^\eta\) of this list and discard multiples of \(D/(D,D_0)\). Each period is \(\gg_{T_0}Y^\eta\). The number of discarded targets is \(O(HY^{-\eta}+1)\) on any window of length \(H\).

The remaining lcm \(D\) divides \(q=D\lfloor(X')^\eta/D\rfloor\asymp (X')^\eta\). If the real-zero test is negative, the fixed-height effective zero-free region gives a positive floor \(b_0\) for scaled defects at this modulus. One can take the minimum of a sufficiently small absolute zero-free coefficient and \(h\eta/2\) before enlarging \(H_0,T_0\). Pole/regular pairings with bounded conductor disappear for large \(Y\). The bounded quotient conductor \(D_0\) pairs each coset with its conjugate. The normalized angular weights have absolute value at most one. The beta-integral factor has absolute value \(\le1+o(1)\) after extraction of the real powers. Since \(n\ge X'/4\) the replacement by the \(X'\)-power costs \(1+o(1)\) in the fixed rectangle. Now \(M_*\log q\le\log X'\), so Cauchy and (2) leave positive height \(\gg_{b_0}Y\), including at \(\eta=1/M_*\).

If the test is positive, choose close-case cutoffs first for a small absolute error. Effective repulsion excludes every residual zero in that rectangle by decreasing \(h\). The real main terms of §1 give constant height off the attenuated class. Discard \(d_r\mid n\) when \(r>Y^\eta\), with the same progression cost. If the real conductor exceeds the selected arc level its column is absent. In both branches (1) and \(\int|S|^2\ll YL^2\) give an absolute \(O_\epsilon(Y^{1-W+\epsilon})\) exceptional targets from the minor arcs by Bessel. [Pintz I, Theorem 1 and §7](https://arxiv.org/pdf/1804.05561) · [AM2, §3](../wave19_1plus1_effective_sub0723/THEOREMS.md)

Banks gives \(\delta\log r\ge3/1000\) at \(r\ge10^{10}\). The test \(c\le.55\) then implies \(\Delta\ge1/200\). At the finitely many smaller conductors effective evaluation at 1 with periodic-tail bounds and a local derivative bound suffices. Choose \(h<.001\) and increase \(Y\) effectively. This proves Corollary 3 with \(\eta=401/1303\), since \(W>\eta\) absorbs a positive loss globally. Dyadic summation is geometric. For Theorem 1 take \(\eta=401/1303\) on a negative test. On a positive test ordinary targets use the absolute-height estimate, and one may discard the progression at \(\eta=R=.308\), since this step needs no rectangle. For Theorem 2 use the window cutoff \(C\) of §8. It remains to control \(\kappa=-1,\ d_r\mid n,\ c\le\eta\). [Banks, Theorem 1.1](https://arxiv.org/abs/2610.15483v1)

## 4. Density and the range \(0\le g\le G=17/500\)

We record the analytic estimates used in the exponent computations. For \(qT\ll Y^{b+O(\iota)}\), the fixed-modulus counts through depth \(u\) have exponents \(2bu\) for \(u\le1/5\), \(A_fbu\) to \(1/2\), and \(b\) in total, with admissible small losses. The shallow bound is log-free. The middle bound follows from \(q^{7u/3}T^{2u}+(qT)^{30u/13}\), up to \((qT)^{o(1)}\). For primitive conductors \(\le Q\) divisible by \(m\), the integrated family bound is \((Q^2T/m)^{Au+\epsilon}\), also bounded by the total count. Huxley (1.1) sums primitive characters over all moduli divisible by the prescribed divisor, including moduli in which its primes occur to higher powers. For shallow scalar columns use Pintz's log-free bound with conductor bound \(D_1\), bound \(D_2\) for pairwise quotient conductors and height \(T\) in the form
\[
 \left(D_1^{1/(1-2u)}D_2^{1/((1-2u)(1-4u))}T^{2/(1-4u)}\right)^{(3/4+\epsilon)u}.
\]
Repeated ordinates can be spaced at a cost \(O(1+u\log(2QT))\). At a level \(Y^b\), summing conductor bins with \(T_d\ll\max(Y^\iota,Y^b/d)\) gives shallow slope \(bJ(u)\), \(J(u)=3(3-4u)/(4(1-2u)(1-4u))\). Jutila gives the alternative \(4b\) for the integrated norm. Near zero use a fixed number \(O(1/\iota)\) of conductor-exponent bins of width \(\iota\). The resulting conductor loss is \(Y^{O(\iota)u}\). The local multiplicity factor is absorbed into an arbitrarily small additional slope. The log-free use of these estimates close to \(u=0\) is by partial summation against the strictly decreasing exponential weight, retaining the positive slope margin. [Pintz, Theorem 1](https://arxiv.org/abs/1804.05552) · [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/html/2507.08296v2) · [Huxley, (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf) · [Jutila](https://journals.msp.org/mscand/article/download/1943/1942/1974)

Let \(K(c,b)=3(3c+2b)/8\). For \(u<1/7\), Pintz's effective repulsion gives \(\Delta^{-1}\ll_\epsilon Y^{(K(c,b)+O(\iota+\epsilon))u/(1-6u)}\) at \(d_\psi T\ll Y^{b+O(\iota)}\). In his Theorem 4 the parameter is \((r^2d_\psi\operatorname{cond}(\chi_1\bar\psi)(|\gamma|+2)^2)^{3/8}\), at most \((r^3d_\psi^2(T+2)^2)^{3/8}\). Multiplying (2.27) there by \(L\) gives the displayed gap bound. The effective zero-free region and the uniqueness of the tested real zero give \(\delta<u\) for every residual slot in these ranges after reducing \(h\). In a fixed ramified family of low height with coprime part \(Y^t\), replace the numerator by \(9c/8+3t/4\). If \([r,d_\psi]T\ll Y^{b'+O(\iota)}\) and \(g\) is bounded below by a fixed positive number, use also
\[
                       u\ge \frac{g}{3b'/2+2g}-O_g(\iota)-o_g(1).        \tag{4}
\]
To see this, apply the proof of Benli–Goel–Twiss–Zaman (5.3) at \(q_0=[r,d_\psi]\), with the **actual** \(\delta=1-\beta_1\) in (5.2). Heath-Brown's hybrid estimate supplies its subconvexity hypothesis with \(\vartheta=3/16+\iota<1/4\) and effective prefactor \(A_\iota\). Imprimitive Euler factors cost \(q_0^{o(1)}\) and can be absorbed by reducing the input loss. The auxiliary parameter has
\[
 \log N\le (8\vartheta\log q_0+4\vartheta\log T)+2\log(1/\delta)+o_\iota(L)
       \le (3b'/2+2g+O(\iota)+o_\iota(1))L.
\]
Its repulsion numerator is \(\log(\vartheta/(4\delta\log N))\ge gL-O_\iota(1)\). BGTZ Hypothesis 2.5 holds effectively with exponent 1/2 and constant 100 by their Theorem 2.7. Take \(T\ge4\). On this branch \(c\ge2G\), so \(q_0\ge r>400000\) eventually, and \(\delta\log q_0<1/10\) follows from \(g\ge G\). The selected zero is also a zero of the induced quadratic character modulo \(q_0\). These conditions allow the use of their intermediate parameter \(N\) in (5.3). The class-number estimate in §1 handles the truncation at \(c/2\). For \(\Re\rho\le1/2\) the same lower bound on \(u\) is automatic. The ranges \(g\ge G\) make the loss uniform. At the low-height window in §8, the weaker Pintz estimate suffices. [Heath-Brown, hybrid estimates](https://doi.org/10.1093/qmath/31.2.157) · [Pintz, (3.1) and Theorem 4](https://arxiv.org/pdf/1804.05552) · [Benli, Goel, Twiss and Zaman, (5.2)–(5.3)](https://arxiv.org/html/2410.06082v3)

For the ordinary close case use \(S^2\). Set \(w=.312,\ e_0=.344,\ U=1-\tau,\ \nu=1+2\tau,\ v_0=.001\). Retain the pole square through .377, exceptional real pairings through \(e_0\), and regular quadratic and pole/regular scalar terms through \(w\). Pair the exceptional column with the regular column through \(e_0\). The real completion costs \(O_\epsilon(Y^{1+\epsilon}(r,n)Y^{-e_0})\), with \(r\) absent for the pole square. The following inequalities and those in the next two paragraphs are checked on the full rational ranges in the certificate.

For the integrated regular square in the core the sufficient strict tests are \(wJ(.06)+\nu K(R,w)/(1-6(.06))<2U\) up to depth .06 and \(4w+\nu G/.06<2U\) for the rest of the shallow range. At middle and total depths use \(2Aw+5\nu G<2U,\ 2w+\nu G<1\). They follow by summing squared regular weights, charging the smaller of \(K/(1-6u)\) and \(G/u\) in the shallow range. Writing \(V=V_{\le v_0}+V_{>v_0}\), the second term has squared norm \(\ll Y^{1-\zeta}\Delta^\nu\) for some fixed \(\zeta>0\). The first has squared norm \(\ll_\epsilon Y^{1+\epsilon}\Delta^\nu\), so Cauchy bounds their mixed contribution. For two shallow zeros, completing the angular sum bounds its absolute coefficients by \(O(\mathfrak S(n))\). Plancherel followed by Cauchy bounds the product of their transforms in the offset integral by \(O(Y^{1-u-u'})\). The strict inequality \(wJ(u)+\nu K(R,w)/(2(1-6u))<U\) yields \(\sum_{u\le v_0}Y^{-u}\ll\Delta^{\nu/2}\) by log-free partial summation, including the upper endpoint. The pair therefore costs \(O(\mathfrak S(n)Y\Delta^\nu)\).

For the mixed scalar pairing put \(b'=d_\psi/(h_1,d_\psi)\), \(h_1=1\) or \(r\), and set \(t=\log_Y b'\). At each allowed ramified choice the angular weight is \(\ll\mathfrak S(n)\min(1,O_\epsilon(Y^\epsilon/b'))\). At \(u\le v_0,t\le.01\) use Pintz with exponents \(R+.01,.02\) for the two conductors, charging \(\nu(9R/8+.0075)/(1-6v_0)\). The sum of slopes is \(<U\). At \(t>.01\) the reciprocal weight pays \(4e_0 v_0+\nu K(R,e_0)v_0/(1-6v_0)\). For \(v_0\le u\le1/2\), let \(x=G/(9R/8+6G)\). The remaining tests, in order, are
\[
\begin{array}{c|l}
[v_0,x]&3R/(4(1-2u))+9\nu R/(8(1-6u))<U,\quad uJ(u)+3\nu u/(4(1-6u))<1\\
[x,.152]&3R/(4(1-2u))+\nu G/u<U,\quad uJ(u)<1\\
[.152,1/3]&Ae_0/(2-Au)+\nu G/u<U\\
[1/3,1/2]&Ae_0+\nu G/u<U .
\end{array}                                                          \tag{5}
\]
The weighted count in the first two lines has slope at most \(3R/[4(1-2u)]+t(J(u)-1/u)\). The trivial count and Huxley's estimate at fixed ramification give the weighted exponent \(\min(t,A(e_0+t)u-t)\). Maximizing it at the intersection gives \(Ae_0u/(2-Au)\) on the third line. On the fourth, sum the fixed-modulus estimate with weight \(1/b'\). Beyond \(1/2\) use \(e_0+\nu G<1/2\). The induction error fits \(3e_0/2+\nu G<1\). This supplies the same scalar bound as for the quadratic part. Since \(\nu>1\), choose \(h\) sufficiently small for absorption. [Derivation of the scalar estimates, §4](../wave19_1plus1_effective_sub0723/THEOREMS.md)

Partition \([.312,.377]\) into 65 successive intervals \([a,b]\) of length .001, taking \(\ell=(.3765-a)/(4G)\). The inequalities
\[
 2b+\ell(K(R,b)+6G)<U,\quad Ab+5\ell G<U,\quad b+\ell G<1/2
\]
give \(\sup |V|\ll_\epsilon Y^{1-a/2+\epsilon}\Delta^\ell\). Their doubled versions give squared integral \(\ll_\epsilon Y^{1+\epsilon}\Delta^{2\ell}\). On these annuli the savings of \(V^2,M_pV\) after division by squared height are \(a-(2-4\ell)G,\ 2a-(2-2\ell)G\), both strictly above \(R\). For this choice of \(\ell\) the first saving equals \(617/2000=.3085\) on every annulus at \(g=G\). Thus this particular ordinary schedule has only \(1/2000\) of headroom for its regular square even after strengthening the exterior fiber estimate. Beyond \(Y^{e_0}\) the fourth moment of \(M_e\) is \(\ll_\epsilon Y^{3+\epsilon}r/Y^{2e_0}\), by rapid transform decay on \(q=rm\). The integral and numerator sum for each \(q\) contribute \(\ll_\epsilon Y^{3+\epsilon}r^2q^{-3}\min(1,(q/Y^{e_0})^4)\), which can be summed over \(m\). Cross terms fit by Hölder. One has \(2e_0-R-2G>R,\ e_0>R+G\). Beyond .377 use (1), giving \(.377-2G>R\). This treats every Fourier coefficient except a set of size \(O(Y^{1-R})\) and proves the claim for the ordinary close case. [Exact annuli and polynomial coefficients](results.json)

## 5. The split slot and the exterior on a progression

Write \(a=1*\chi_1\). This function is nonnegative. At an unramified split prime \(a(p)=2\) and at an inert prime \(a(p)=0\). Consequently the contribution from primes to \(\int |F|^2\) is bounded by \(L^2\sum_{m\le Y}a(m)\), and proper powers contribute \(O(\sqrt Y L^3)\).

By the hyperbola method and Pólya–Vinogradov,
\[
                  \sum_{n\le M}a(n)=ML(1,\chi_1)+
                       O(\sqrt M\,r^{1/4}\log(2r))                    \tag{6}
\]
for \(M\ge\sqrt r\). Sum the character variable directly up to \(V\asymp\sqrt M r^{1/4}\), incurring \(O(V)\) for the integer parts. For the remaining hyperbola use \(\ll\sqrt r\log(2r)\) per complementary variable. The tail of the main Dirichlet series has the same order after partial summation. The derivative between \(\beta_1\) and 1 bounds \(L(1,\chi_1)\ll\delta\log^2(2r)\). Substitution in the preceding Parseval bound gives
\[
                           \int|F|^2\ll Y\Delta L^{O(1)}.              \tag{7}
\]
For (7) the coarser periodic remainder \(O(\sqrt{Yr})\) already fits \(c+2g\le2R<1\). This density gain is needed only on the split slot. On the other slot the projection onto multiples of \(d_r\) gives a further saving in an ordinary Vaughan decomposition.

**Lemma (exterior fiber estimate).** Put \(B=B(g)=\max(W,R+g+.0005)\). If \(B>W,\ g\le c/2,\ c\le R\), put \(d=d_r,\ \mathfrak m=\mathbb T\setminus\mathfrak M(Y^B)\). Uniformly for \(\beta\in\mathbb T\),
\[
    \frac1d\sum_{h\bmod d}\mathbf1_{\mathfrak m}(\alpha_h)|S(\alpha_h)|^2
             \ll_\epsilon Y^{2-B+\epsilon},\qquad \alpha_h=(\beta+h)/d . \tag{8}
\]
In particular \(\sum_{d\mid n}|\widehat{\mathbf1_{\mathfrak m}FS}(n)|^2\ll_\epsilon Y^{3-B-g+\epsilon}\).

*Proof.* If the fiber meets \(\mathfrak m\), take \(\beta=a'/q'+e\) in lowest terms using Dirichlet with \(Q=\lceil Y^{1-B}\rceil\). Thus \(q'\le Q,\ |e|\le1/(q'Q)\). Necessarily \(dq'>Y^B\), since otherwise reducing \((a'+hq')/(dq')\) puts every lift in \(\mathfrak M(Y^B)\). The nonunit terms of \(S\) at primes dividing \(d\) cost \(O(L^2)\). Apply the ordinary Vaughan identity to the remaining sum with both cutoffs \(Y^u\), where \(u=\frac12[B-c+(1-B/2-c)/2]\). All variables can be restricted to units. Smooth products can be separated on dyadic boxes by Mellin inversion, with integrable transform independent of the box. Logarithms and interval endpoints in a Type I long variable can alternatively be handled by partial summation.

For Type I the short index is \(\le Y^{2u}\). Detect coprimality of the long index with \(d\) by Möbius inversion over \(s\mid d\) and fold \(s\) into the short index. The resulting divisor weights cost \(Y^\epsilon\) and the short range is \(D\le Y^{2u}d\). At each exterior \(\alpha_h\) its own Dirichlet denominator satisfies \(Y^B<q\le Q\). The geometric sum bound
\[
   \sum_{j\le D}\min(Y/j,\|\alpha_h j\|^{-1})
                         \ll (Y/q+D+q)\log^{O(1)}(2Y)
\]
follows by dividing into intervals of length \(\lfloor q/2\rfloor\). The initial half block has distance \(\gg 1/q\) from zero and subsequent blocks have at most one closest point in each separated list. Since \(2u+c<1-B/2\), Type I and the short \(\Lambda\)-term meet (8) pointwise on the masked lifts.

For a Type II box denote the shorter length by \(M\) and the longer by \(N\), so \(M\gg Y^{u},\ N\gg Y^{1/2},\ MN\asymp Y\). Let its coefficients be \(u_m,v_n\), of size \(O_\epsilon(Y^\epsilon)\), with \(u_m=0\) on nonunits. Apply Cauchy over the unit indices \(m\), then average over **all** lifts. Orthogonality enforces \(n\equiv n'\pmod d\) for every retained \(m\). At this stage the summand for \(m\) is \(\sum_{a\bmod d}|\sum_{n\equiv a}v_n e(\beta mn/d)|^2\), hence nonnegative. Extend the sum over \(m\) to all integers of the box. Expanding the squares now gives a plain geometric progression in \(m\) at frequency \(\beta t,\ n-n'=dt\). Dividing by \((MN)^2\), the bound is
\[
 \ll_\epsilon Y^\epsilon\left(\frac1N+
       \frac1{MN}\sum_{1\le t\le2N/d}\min(M,\|\beta t\|^{-1})\right)
 \ll_\epsilon Y^\epsilon\left(\frac1N+\frac1{dq'}+\frac1{dM}+
                                    \frac{q'}{MN}\right).
\]
Indeed the progression sum is \(O((N/(dq')+1)(M+q')\log(2q'))\) by the same half-block spacing. All four terms save \(B\), since \(c+u>B,\ 1/2>B,\ dq'>Y^B,\ q'\le Q\). In fact \(c\ge2(W-R-.0005)\) and \(B\le37/80<2(1+2(W-R-.0005))/5\). Eliminating \(u\) from the two strict Vaughan conditions gives the exact feasibility frontier \(B<2(1+c)/5\). Reuniting boxes by Minkowski proves (8). Finally the Fourier coefficients on \(d\mid n\) are exactly the coefficients of the function of \(\beta\) obtained by averaging over its lifts. Apply Cauchy in that average to the masked plain factor and the split factor, integrate in \(\beta\), and use (7). This proves the lemma.

After division by \((Y\Delta)^2\), (8) costs \(O_\epsilon(Y^{1-B+g+\epsilon})\). When \(B=W\), (1) and (7) give exactly the same bill. Everywhere \(B-g-R\ge1/2000\).

The order-three and order-four Heath-Brown identities give another sufficient grouping criterion. Let \(k=3,4\), \(U=\lceil Y^{1/k}\rceil\). For \(n\le Y\) one has
\[
 \Lambda(n)=\sum_{i=1}^k(-1)^{i-1}{k\choose i}
       (\mu_{\le U}^{*i}*1^{*(i-1)}*\log)(n).
\]
Indeed \(1-\zeta(s)\sum_{m\le U}\mu(m)m^{-s}\) has coefficients supported on integers \(>U\). Its \(k\)-th power has zero coefficients through \(Y\). Expand the binomial and multiply by \(-\zeta'/\zeta\). On a dyadic convolution box normalize factor lengths by \(\log Y\), with total \(1+O(1/L)\). Restricted Möbius factors have length at most \(1/3+O(1/L)\). Choose \(h>B-c\) with \(3h<1\) and \(h+c<1-B/2\). This is possible on the fiber branch just verified, and for every fixed \(c\ge1/6,\ B<1/2\) with \(B>c\) by taking \(h\) close to \(B-c\). A factor in \([h,1-h]\) gives a Type II split with both lengths at least \(h-O(1/L)\). If every factor is smaller than \(h\), the first partial product reaching \(h\) has exponent less than \(2h\). If one factor exceeds \(1-h\), it is an unrestricted \(1\) or \(\log\) factor. The remaining product is short and the Type I exponent after imposing units is at most \(c+h+O(1/L)\). All cutoffs have fixed slack before dyadic endpoint losses. This proves the grouping for these parameters. For \(1/3<h<1/2\), three equal exponents \(1/3\) show why an unrestricted grouping assertion would fail. The Vaughan proof suffices for (8). [Heath-Brown, generalized Vaughan identity](https://doi.org/10.4153/CJM-1982-095-9)

## 6. Joining the core to the exterior

Assume \(G\le g\le c/2,\ 2G\le c\le R\). On the major arcs decompose \(FS=FV+FM_p+FM_e\). For \(k=(q,d_r)\) put \(j=\log_Y k,\ s=c-j\). The \(O(1/L)\) difference between the exponents of \(r,d_r\) is harmless in strict tests. The core for this divisor sector ends at
\[
                  b=B_0(c)-s,\qquad B_0(c)=.315+.22c .                    \tag{9}
\]
It includes the denominators divisible by \(k\) up to that level since \(B_0(c)>c\). For a regular conductor \(d_\psi\) put \(m=(k,d_\psi)\). Its integrated weight is
\[
 \sum_{\substack{[k,d_\psi]\mid q\\q\le Y^b}}d_\psi/\varphi(q)
                 \ll_\epsilon Y^\epsilon m/k .
\]
The relevant height is \(T_{d_\psi,k}\ll\max(Y^\iota,Y^b/[k,d_\psi])\), so \([r,d_\psi]T_{d_\psi,k}\ll Y^{b+s+O(\iota)}\). The family estimate of §4 for conductors divisible by \(m\), times \(m/k\), costs at most \(Y^{2Abu+\epsilon+O(\iota)}m^{1-Au}/k\) per bin. For \(Au\le1\) this is \(\ll_\epsilon Y^{Afu+\epsilon+O(\iota)},\ f=2b-j\). The sum over \(m\mid k\) fits. The total weighted count is \(\ll_\epsilon Y^{f+\epsilon+O(\iota)}\), using \(O(Y^b/m)\) candidate conductors and \(O_\epsilon(Y^{b+\epsilon+O(\iota)})\) slots per conductor, with the factor (m/k) included after counting. This gives the claimed slope also where \(Au>1\). Using (4) in the squared Gram sum, it suffices that
\[
               Af+3(b+s)/2+2g<2,\qquad f+g<1,\qquad 3b+g<2 .             \tag{10}
\]
The worst values have \(s=0,\ g=c/2\). At these values the tests are affine in \(c\) and strict at both ends. Thus the core has \(\int|V|^2\ll Y^{1-\zeta}\Delta\) with an effective \(\zeta>0\). Cauchy with (7) absorbs every core \(FV\) coefficient. The polynomial margin absorbs the \(Y^{o(1)}\) possible divisor sectors.

For each \(k\), divide the remainder into \([a,b]\) of length at most \(\mu=.001\), stopping at \(B(g)\). These are the smooth arcs of §1. Their disjointness uses \(2B\le.925<1\). The application of Pintz on selected levels in §3 uses only \(W<4/9\). Also divide into denominator bands \(D\le q<2D\). Multiplication by \(d_r\) sends the centers to reduced fractions of denominator \(q/k\). Distinct centers have spacing \(\ge k^2/(4D^2)\) on the circle. Equal image centers have equal \(q\) and at most \(k\) original numerators. Source arcs are shorter than \(1/d_r\) since \(c+b<1\). Hence each image point has at most \(k(1+8d_r Y^bD/(Yk^2))\) source lifts in this band. When this count is used in Cauchy on a fiber, the two resulting weights are
\[
                        \ll Y^{-s}+Y^{-(1-2b+j)}.                       \tag{11}
\]
Here and below constants in the first term account for \(r/d_r\).

For a narrow depth bin at \(u\), use \(q(1+Y|\xi|)\gg Y^a\) when multiplying the angular and transform bounds. In addition to \(Y^{1-a/2+\epsilon}\), one obtains the savings \((1-2b)u\) for \(u\le1/5\), \(u-\min(A_fbu,b)\) for \(1/5\le u\le1/2\), and \(1/2-b\) for the total list above the half line. These are absolute sums using the fixed-modulus estimates, distinct from the weighted family estimate in (10). The derivative and induction errors fit \(1-B/2-3R/4>0\). Work with bins of arbitrarily small fixed width and then choose the losses inside the strict margins.

Let \(x=a+s\). For the separated part of (11), after (7) and division by squared height we require \(x\) plus twice the saving to exceed \(R+g\). In the shallow range use (4). When \(x\le R+g\) it suffices that
\[
 P(x,g)=(x-R-g)(3(x+\mu)/2+2g)+2(1-2(x+\mu))g>0.                            \tag{12}
\]
Its derivative is \(3x+3\mu/2-3R/2-7g/2>0\), using \(x\ge B_0(c),\ g\le c/2\). At \(x=B_0(c)\) the polynomial is concave in \(g\). Both endpoint polynomials \(g=G,c/2\) have strictly positive Bernstein coefficients on \([2G,R]\). When \(x>R+g\), \(1-2B>0\) supplies the margin. For the total list, \(x+1-2b\ge1-B-\mu>3R/2\). For the crowded part of (11), the minimum of the middle expression \(u-\min(A_fbu,b)\) on \([1/5,1/2]\) occurs at \(1/5\) or \(3/7\). At the saturation endpoint the full saving is at least \(1+6/7-3B-\mu>3R/2\). At \(1/5\), the full saving is at least \(1-B-\mu+2(1-A_f B)/5>3R/2\). The shallow and total depths fit by \(1-B-\mu>3R/2\).

For separated middle depths use three cases.

1. If \(g\le .11\), then \(b\le B(.11)<3/7\). The saving is at least \(2/5+x/15-14\mu/15>R+.11\).
2. If \(g\ge .11,\ j<.12\), then \(s\ge .10-O(1/L)\). At \(u=1/5\) the preceding bound increases by \(14s/15\). At \(3/7\) it is at least \(6/7-B+s-\mu\). Both exceed \(3R/2\).
3. For \(g\ge .11,\ j\ge .12\), distinct image centers in the band are disjoint even after including arc widths, since \(c+2B-1-2j<0\). On a fixed fiber the contributing lifts have the same \(q\) and the same signed \(\xi\), and correspond to a subset of the reduced numerators. Extend the squared residual to all reduced numerators. Orthogonality gives the sum of squared character coefficients multiplied by \(\varphi(q)\). For each primitive inducing character \(\varphi(q)|c_\psi|^2=d_\psi/\varphi(q)\ll_\epsilon Y^\epsilon\). At most \(O(TL)\) ordinates belong to one character and \(T\ll Y^{O(\iota)}(1+Y|\xi|)\). Cauchy over its ordinates cancels at most the inverse square-transform factor \(1+Y|\xi|\). The total slot count is \(O_\epsilon(Y^{A_f bu+\epsilon+O(\iota)})\). The resulting **mean** over the lifts of squared middle columns is
\[
        \ll_\epsilon Y^{2-c-(2-A_f b)u+\epsilon+O(\iota)}.              \tag{13}
\]
Here both \(d_r^{-1}\) and the extension in numerators precede summing over depths. We have \(2-A_fB>0\) and \(c-g+(2-A_fb)u\ge g+(2-A_fB(g))/5>R\). The last function increases on both affine pieces and passes its test at \(g=.11\). Pairing (13) with (7) on each fiber completes this case. This use of the reduced numerator sum is needed at moduli beyond the endpoint of (1).

Ordinary triangle inequalities in the squared norm introduce the number of denominator, conductor and depth bins, within \(Y^\epsilon\). Equations (8)–(13) cover the whole residual \(FV\), including the part beyond \(W\) when \(B(g)>W\). [Full annulus, separation and numerator margins](results.json)

## 7. The linear terms on the attenuated progression

For \(FM_h,\ h=1,r\) retain levels \(a_p=.233,\ a_e=\min(.387,c+.233)\), respectively. The equally spaced real columns on \(q=hm\) and the rapidly decreasing real transforms give squared coefficient costs, divided by squared height, \(O_\epsilon(Y^{1-(2a_h-c_h-g)+\epsilon})\), \(c_h=0,c\). Indeed outside its retained arcs the real column has supremum \(\ll_\epsilon Y^{1-a_h+c_h/2+\epsilon}\). Now use (7). Both savings exceed \(R\). Completing the pole/real product from the split slot costs \(O_\epsilon(Y^{1+\epsilon}\Delta(Y^{-a_p}+rY^{-a_e}))\), by the Ramanujan sum over extra squarefree moduli and the missing transform width. The induction contribution \(O_\epsilon(Y^{3a_h/2+\epsilon})\) fits.

Here are details on the regular linear column. Freeze one of at most 24 residue classes mod \(r\) with \(d_r\mid n\). For the angular conductor write \(d_\psi=k'b'\), where the external part \(b'\) is squarefree and coprime to \(r\). Bounded factors at \(2,3\) can be included in the ramified choice. The inducing modulus is \([d_\psi,h]m\) with \(m\) squarefree and coprime to the lcm. For \(p\mid d_r\), the reduced numerator sum forces the ramified local character to be principal in the pole pairing or equal to \(\chi_{1,p}\) in the real pairing. This leaves boundedly many ramified choices. At \(p\mid b'\), Gauss summation twice gives \(p/(p-1)^2\) times a primitive character in \(n\). At \(m\) it gives \(c_m(n)/\varphi(m)^2\). Thus each external character is primitive mod \(b'\le Y^{.233}\), with reciprocal weight \(\ll_\epsilon Y^\epsilon/b'\). Its zero belongs to the angular character or to its twist by \(\chi_1\), with common modulus dividing \(O(rb')\). Low real-slot frequencies restrict \(|Y\xi|\) and \(|\gamma|\) to \(Y^{O(\iota)}\). The transform has bounded integral after normalization. Distinct characters stay distinct within each ramified/twisted choice. [Angular identity and dual sieve, §6](../wave18_1plus1_effective_sub34/THEOREMS.md)

Put
\[
 t=\log_Y b',\qquad v=g+(R-c)/2+10^{-6},\qquad
 D_t=3(c+t)/2+2g,\quad \alpha_0=1.09,\quad\beta_0=6.8 .
\]
Use \(t_0=.048\) up to \(c=.18\), and \(t_0=.030\) thereafter. At \(t\le t_0\) the positive margin is \(g-\min(g+t_0,v)D_{t_0}\). If the minimum is \(g+t_0\), (4) gives \(u>g+t_0\) with a fixed reserve. The absolute coefficient in a bin is \(\ll_\epsilon Y^{1-u+t+\epsilon}\) by at most \(Y^{2t+\epsilon}\) low slots and the reciprocal weight, hence is \(o(Y\Delta)\). If the minimum is \(v\), every regular slot has \(u>v\), where the square sum below applies. The switch for the latter occurs at \(c=R-.060+2\cdot10^{-6}\).

For \(t\ge t_0,\ u\le v\), Pintz's shallow count has exponent at most \((\alpha_0c+\beta_0t)u+O(\iota+\epsilon)\), by substituting \(Y^{c+t},Y^{2t}\) for the conductor and quotient bounds. The slope tests are evaluated at \(v_{\max}=R/2+10^{-6}<1/5\). The squared reciprocal weight and (4) give the sufficient inequality
\[
       B_{\rm lin}(t)=(2t-2v)D_t+(2-\alpha_0c-\beta_0t)g>0.              \tag{14}
\]
The second coefficient stays positive through .233. The small-margin expression and \(B_{\rm lin}(t_0)-1/2000\) are concave in \(g\) on each chosen scalar/dual segment. At \(g=G,c/2\) the certificate checks each polynomial in \(c\) on the successive knots \(2G,.095,.11,.14,.18,.21,.248002,R\). Moreover \(B'_{\rm lin}(t_0)=3c+(4-\beta_0)g-3v+6t_0>-.067\). The exact quadratic remainder \(3(t-t_0)^2\) limits the loss to \(.067^2/12<1/2000\). For \(u>v\) directly sum \(\sum_{b'}\varphi(b')/b'^2\ll L\), with \(O(Y^{O(\iota)}L)\) ordinates per character. This proves the squared cost in all remaining bins for fixed \(m,\xi\).

Write \(n=d_r j'\), extend the norm to an interval of \(O(Y/r+1)\) integers \(j'\). Multiplication by \(d_r\) is invertible modulo \(b'\). The Gauss expansion of each primitive character gives reduced frequencies with square sum \(\varphi(b')/b'\le1\) for a single column. Orthogonality in the numerator gives the same contraction for linear combinations. These frequencies have spacing \(\ge Y^{-2(.233)}\). The row sum for a geometric progression on the interval is \(O(Y/r+Y^{2(.233)}L)=O(Y/r)\). The arc masks are independent of \(n\). The ramified class can be restored by restriction. The factor \(c_m(n)\) can be removed for fixed \(m\) at cost at most \(\varphi(m)\). Minkowski over \(m,\xi\) costs at most \(\sum_m1/\varphi(m)\ll L\) times the real transform integral. Dividing by squared height gives
\[
                  O_\epsilon(Y^{1-c+2g-2v+\epsilon})
                       =O_\epsilon(Y^{1-R-2\cdot10^{-6}+\epsilon}).    \tag{15}
\]
The exponent inequalities used to absorb logarithms in the close branch have a positive reserve, including (15). Choose the analytic losses smaller than the minimum reserve and then absorb the logarithms. Close blocks cost \(O(Y^{1-R})\), and the complementary blocks in §3 cost \(O(Y^{902/1303})\). Geometric summation proves Theorem 1.

## 8. Short intervals

Fix \(d,\theta\) from Theorem 2 and choose
\[
                  d<C<.087,\qquad 7/12+C/2<\theta-d.                   \tag{16}
\]
Work at \(Y=2X\) on the given interval, using \(\eta=C\) in §3. Thus the surviving attenuated class has \(c\le C\). Use \(w_o=W-C/4,\ w_s=W-8C/25,\ U_C=1-\tau C,\ \nu_C=1+2\tau C\). The following details identify the changes to the localized argument and the budgets actually counted on the window. [AM2, §7](../wave19_1plus1_effective_sub0723/THEOREMS.md)

For \(g\le C/8\) use \(S^2\), retaining the real and regular scalar pairings through \(w_o\). The exterior costs \(O_\epsilon(Y^{7/12+C/2+\epsilon})\) by (1). Put \(C_*=.087,\ U_*=1-\tau C_*,\nu_*=1+2\tau C_*\). For the integrated shallow Gram sum use successively, at \(a=.06,\ b=.09795\),
\[
 \begin{array}{ll}
 WJ(u)+\nu_*K(C_*,W)/(1-6u)<2U_* & 0\le u\le a,\\
 w_sJ(u)+\nu_*C/(2u)<2U_* & a\le u\le b,\\
 4w_s+\nu_*C/(2u)<2U_* & b\le u\le1/5.
 \end{array}
\]
The middle expression increases with \(C\) since \(8uJ(u)/25<\nu_*/2\). The third is checked at \(b\) and the two ends \(C=0,C_*\). The ordinary bounds also follow on the last two strips since the slope is at most 4 when the Jutila alternative is used, and \(4(w_o-w_s)u\le3C/8\). On the middle strip take the minimum of the Pintz and Jutila slopes when making this comparison. The bulk test \(2Aw_o+5\nu_C C/8<2U_C\) has positive reserve for fixed \(C>0\). The total-count and induction tests are \(2w_o+\nu_* C/2<1,\ 3W/2+\nu_*C/2<1\).

For each shallow regular conductor \(d'>Y^{.15}\), discard the multiples of its divisors exceeding \(Y^{.09}\). The complete divisor list has size \(O(Y^{.002})\) from \(4Wv_0<.002\) and the divisor bound. Its intersection with the window costs \(O(Y^{.002}(HY^{-.09}+1))\). Off the list the angular factor for that slot saves \(Y^{-(.15-.09)/2+\epsilon}\), paying the two lists and the gap since \((.15-.09)/2>2(.002)+\nu_*C_*/8\). For the smaller conductors put \(a_0=.15,\ D(u)=(1-2u)(1-4u)\). The worst pair and linear slopes at \(u=v_0\) are
\[
 \tfrac34[3a_0/D(u)+2(W-a_0)/(1-4u)]+\nu_*K(C_*,W)/(2(1-6u)),\quad
 9a_0/(4D(u))+\nu_*K(C_*,W)/(1-6u).
\]
Both are \(<U_*\). For larger linear depths use (5) with \(C,C/8,w_o\) replacing \(R,G,e_0\). The crossover becomes \(1/15\). The first four tests are worst at \(C_*\). In the fifth one can put \(Aw_o\le1\) against the endpoint \(C_*\). In the sixth \(AC/4>3\nu_C C/8+\tau C\). Above the half line \(w_o+\nu_*C/8<1/2\). Real completion fits \(w_o>3C/2\). This controls the scalar terms at \(O(\mathfrak S(n)Y\Delta^{\nu_C})\). Take \(h\) small for this fixed window choice.

For \(C/8\le g\le c/2\) use \(FS\) with core \(b=w_s-s\). Distinct images separate throughout since \(C+2W<1\). The integrated shallow tests just proved pay \(\nu_C g\) also in the core, where one may drop \(m/k\le1\). Effective repulsion supplies a positive lower depth for fixed \(C\). In the bulk \(f=2w_s-c-s\le2W-C/2-c-s\) and \(2-Af-5g\ge AC/2-(5/2-A)c>0\). The total list has \(f+g<1\). Thus the core product fits by Cauchy. On annuli of mesh \(C/100\) out to \(W\), the shallow repulsion gives \(u\ge g/[K(C,W)+3C]-o(1)\), also if \(u\ge1/7\). Set \(D=K(C,W)+3C,\ x=a+s\ge w_s\). Clearing denominators, the shallow excess is at least \((x-W+C/2-g)D+2(1-2(x+C/100))g\). Its slope in \(x\) is \(D-4g>0\). At \(x=w_s\), the inequality \(2(1-2(w_s+C/100))>16D/25\) holds at both \(C=0,.087\) and hence between them. The remaining term \(w_s-W+C/2-g+16g/25\) is nonnegative since \(g\le C/2\). The middle bound \(2/5+x/15-14C/1500>W\) and the total bound \(w_s+1-2W>W\) give the saving \(W-C/2+g\). Beyond \(W\) use (1) and (7).

For the linear terms take \(a_p=W/2+.001,\ a_e=(W+c)/2+.001\). The tails cost \(O_\epsilon(Y^{1-W+g-.002+\epsilon})\). The external exponents satisfy \(t\le.21\). With \(z=c/C,\ y=g/C,\ v=C(y+(1-z)/2+.001)\), one has \(1/8\le y\le z/2,\ z\le1,\ v<1/7\). Pintz repulsion removes every low regular zero through \(v\) if
\[
                [C(9z/8+6y)+3t/4]\,[y+(1-z)/2+.001]<y.                \tag{17}
\]
Increase \(t\) to .21. The second bracket is \(\le.501\), and the product decreases in \(z\), since \(9C(.501)/8<3(.21)/8\). At \(z=2y\) use \((1-(33/4)C(.501))/8>(3/4)(.21)(.501)\). The squared coefficient bill is therefore \(\ll_\epsilon Y^{2-2v+\epsilon}\). The interval row sum is \(O(H/r+1+Y^{.42}L)\). The second scale is absorbed since \(C+.42<7/12<\theta\). Dividing by squared height gives \(O_\epsilon(HY^{-C-.002C+\epsilon})\). Combining the absolute Fourier costs \(O_\epsilon(Y^{7/12+C/2+\epsilon})\) and the actual progression counts with (16) proves Theorem 2. For the example at \(\theta=3/4\), take \(d=43/500,\ C=173/2000\).

## 9. Effective constants and verification

First fix the global parameters, or choose \(C\) strictly inside (16). Each strict exponent comparison has a computable reserve. Choose the conductor-bin, depth-bin, ordinate and analytic losses sufficiently small relative to these reserves. Choose the close-case fixed-height error cutoffs at an absolute tolerance and then \(h\) small enough for the resulting repulsion and the scalar estimates with \(\nu>1\). For the no-close rectangle choose \(b_0\) from this \(h\), then enlarge its cutoffs to fit the gap in (2). This order avoids a circular choice of \(h\). Take the larger of the two branch constants on each block, so computing the final constant does not require deciding which branch occurs. The finitely many small moduli can be handled by computing \(L(1,\chi)\) with periodic remainders until a positive lower bound is obtained, followed by a derivative bound near 1. Finite initial blocks are covered by \(E(Z)\le Z\). If \(Y_0\) is the resulting effective threshold and \(C_0Y^\alpha\) bounds each later block, one can take \(K=Y_0^{1-\alpha}+2^\alpha C_0/(1-2^{-\alpha})+2\) with \(\alpha=902/1303\). The factor \(2^\alpha\) covers the last dyadic block.

The Python verifier uses rational interval arithmetic. For \(0\le x\le16\), the degree-13 and degree-14 alternating polynomials at \(x/16\) enclose \(e^{-x/16}\). Square four times. For \(G(z)\), \(|z|\le2\), integrate the degree-24 Taylor polynomial with moments \(2^{j+6}/((j+1)(j+3)(j+4)(j+6))\) and bound the error by \(72(2|z|)^{25}/25!\). The verifier uses integer square roots for upper bounds. It tests the smaller right-hand values at all profile knots, exact profile budgets, and every allowed occupancy. For each cubic test the four values at parameters \(0,1/3,2/3,1\) determine its Bernstein coefficients. The verifier expands both polynomials in the power basis after an affine change of variable and checks equality of every coefficient. Positivity of each coefficient gives strict positivity on the whole closed interval. [Verifier](effective_sub710_lab.py) · [All witnesses, margins and coefficients](results.json)

The standalone Lean 4.36.0 package proves that the signed fixed-point operations enclose their rational inputs and that an accepted square-root witness bounds every root of an enclosed value. It checks the row profiles by kernel reduction, each supplied upper square root by squaring, the Bernstein interpolants, the ordinary and deep schedules, and the short-interval parameters. It also proves finite Bessel and progression inequalities, early-slot allocation, the positive major-arc height from the rectangle margin, and the dyadic transfer for the explicit predicate \(\exists p,q,\ {\tt Nat.Prime}\ p\land{\tt Nat.Prime}\ q\land p+q=n\). The rate statements use integer powers, and the general window parameters are rational. Its global and local counting statements require the analytic energy, main-term and discard bounds as hypotheses. The analytic estimates and their identification with the actual prime coefficients are mathematical arguments in §§1–8. Formalizing those analytic estimates for Dirichlet \(L\)-functions is the remaining step for a closed Lean theorem about \(E\). [Genuine prime-pair predicate](../../lean/SubSevenTenthsEffective1Plus1/SubSevenTenthsEffective1Plus1/PrimePairs.lean) · [Global theorem signatures](../../lean/SubSevenTenthsEffective1Plus1/SubSevenTenthsEffective1Plus1/Goldbach.lean) · [Local transfer](../../lean/SubSevenTenthsEffective1Plus1/SubSevenTenthsEffective1Plus1/Localization.lean)

Run these commands from the standalone Lean package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 ../../tracks/wave22_1plus1_effective_sub710/effective_sub710_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubSevenTenthsEffective1Plus1
~~~

All four commands exited successfully under the 10 GiB limit. The axiom audit covered 1,903 declarations in 16 nonempty library modules. Their only axiom dependencies were `propext`, `Classical.choice` and `Quot.sound`.
