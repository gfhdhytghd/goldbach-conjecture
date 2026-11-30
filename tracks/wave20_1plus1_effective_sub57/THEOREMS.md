# The exceptional set for two primes on the progression of an exceptional character

Let \(E(Z)\) count even integers \(4\le n\le Z\) for which there are no primes \(p,q\) with \(p+q=n\), allowing equality of the primes. Write \(E(X,H)=E(X+H)-E(X)\). All losses \(\epsilon\), thresholds and constants below are effective. All decimals used as parameters or in the certificate denote exact rationals.

**Theorem 1.** Allow a surviving Landau–Siegel zero at every conductor and gap permitted by the effective class-number bound. There is an effectively computable absolute \(K\) such that
\[
                         E(Z)\le K Z^{713/1000}\qquad(Z\ge4).
\]
Here \(713/1000<5/7<13/18\). The gain comes from averaging the prime exponential sum over the additive shifts dual to the actual progression of attenuated Goldbach targets. At intermediate heights an average over reduced numerators is also needed.

**Theorem 2.** For \(7/12<\theta\le1\), \(H=\lfloor X^\theta\rfloor\), one has \(E(X,H)\ll_{\theta,d}X^{\theta-d}\) if
\[
          0<d<\min\{81/1000,\ (2/3)(\theta-7/12)\}.
\]
For example \(\theta=3/4\) gives exponent \(1339/2000\). One may take the minimum with the global bound.

**Theorem 3.** Using the large-conductor assertion of Theorem 1.1 of Banks's October 2026 preprint, one obtains
\[
 E(Z)\ll Z^{7/10},\qquad
 E(X,H)\ll_\epsilon HX^{-3/10}+X^{7/12+\epsilon}+1 \quad(1\le H\le X).
\]
The extra input concerns primitive real characters of conductor at least \(10^{10}\). The first two theorems use effective repulsion in the presence of the exceptional zero. They do not invoke this preprint. Zhao's Theorems 1.1 and 1.2 already give the exponent \(7/10\) with an ineffective Goldbach constant and a rectangle at \(10/3\), respectively. Here we give a separate rational certificate at that damping, an effective constant-height reduction and an estimate for the case where the real-zero test succeeds. [Banks](https://arxiv.org/abs/2610.15483v1) · [Zhao](https://arxiv.org/html/2511.05631v2)

## 1. Analytic normalization

Use a dyadic block \(Y/2<n\le Y,\ L=\log Y\). Put \(e(t)=e^{2\pi i t}\). Fix a nonnegative smooth function \(\omega\le1\), supported in \([1/8,1]\) and one on \([3/16,3/4]\), with effective derivative bounds. Define
\[
 \mathfrak M(P)=\bigcup_{q\le P,(a,q)=1}\{a/q+\xi:|\xi|\le P/(qY)\},\qquad
 S(\alpha)=\sum_m\Lambda(m)\omega(m/Y)e(m\alpha).
\]
A genuine exception has coefficient of \(S^2\) of size \(O(\sqrt Y L^3)\), since at least one summand of every nonzero term is a proper prime power. The same bound holds on restricting either position. On Pintz's selected arcs we use his prime sum and its own weights. Each positive lower bound for a prime-pair coefficient excludes a genuine exception.

Set \(W=5/12,\ A=12/5,\ A_f=7/3\). The prime sum estimate of Maynard–Pandey–Radziwiłł gives
\[
       \sup_{\alpha\notin\mathfrak M(Y^w)}|S(\alpha)|
          \ll_\epsilon Y^{1-w/2+\epsilon},\qquad 0<w\le W.                 \tag{1}
\]
Use Dirichlet approximation for each partial sum of length \(N\), with denominator \(\le\sqrt N\). Its approximation parameter \(\max(q,qN|\xi|)\) is \(\gg\min(1,N/Y)Y^w\). Partial summation handles the weight. The \(N^{19/24+o(1)}\) term fits also at \(W\). [Maynard, Pandey and Radziwiłł, Theorem 1.1](https://arxiv.org/html/2608.14777v1) · [Kumchev](https://tigerweb.towson.edu/akumchev/a21.pdf)

Test real primitive characters of conductor \(r\le Y^{.51}\) for \(\beta_1=1-\delta\) with \(\Delta=\delta L<h\), for sufficiently small effective \(h\). There is at most one such zero, which is simple. If it exists, write
\[
 c=\log_Y r,\quad g=\min(-\log_Y\Delta,c/2),\quad d_r=\prod_{p\mid r,\ p\ge5}p .
\]
Then \(r/d_r\le24\) and \(Y^{-g}/O(L)\le\Delta\le Y^{-g}\), by the effective bound \(\delta\gg r^{-1/2}\log^{-2}(2r)\). The test range also covers the linear twists in §7 since \(R+.218=.505<.51\). The single-character local mean vanishes on \(d_r\mid n\) for large \(r\). The product mean \(\kappa\) of \(\chi_1(y)\chi_1(n-y)\) on admissible units has, at an odd \(p\mid r\), factor \(\chi_{1,p}(-1)\) for \(p\mid n\) and \(-\chi_{1,p}(-1)/(p-2)\) otherwise. The 2-adic factor is its signed normalized Ramanujan sum. Thus away from this progression the product contributes at most one third of the pole and the single-character terms are \(O(r^{-1/2})\) relative to it. On the progression, \(\kappa=0,1\) gives ordinary height \(\gg Y\). Only \(\kappa=-1\) needs a smaller height. Finite conductors can be excluded by increasing \(Y\) effectively. [Thorner and Zaman, §2](https://arxiv.org/pdf/2208.11123v4) · [Local Gauss computations, §2](../wave18_1plus1_effective_sub34/THEOREMS.md)

On that last class use either \(S^2\) or \(FS\), where
\[
 F(\alpha)=\tfrac12\sum_{(m,r)=1}(1+\chi_1(m))\Lambda(m)\omega(m/Y)e(m\alpha).
\]
In the real main terms the archimedean factors, besides the smooth weights, are \(1+\kappa y^{-\delta}(n-y)^{-\delta}\) and \((1-y^{-\delta})(1-\kappa(n-y)^{-\delta})/2\), respectively. Both give \(\gg\mathfrak S(n)Y\Delta\), and the even singular series has a positive absolute lower bound. The zero and pole appearing in the split slot occur with difference of transforms, giving \(\Delta\) also after any fixed number of integrations by parts. These identities follow from CRT and completion of the real angular sums. The above proper-power error fits this height throughout \(c\le .287\).

On a smooth major arc write \(S=M_p+M_e+V\), separating the pole, the exceptional column and the remaining explicit formula. A primitive character of conductor \(d_\psi\) contributes a Gauss coefficient of magnitude \(\sqrt{d_\psi}/\varphi(q)\) when \(q/d_\psi\) is squarefree and coprime to \(d_\psi\), zero otherwise. For \(\rho=1-u+i\gamma\) its transform is
\[
 Y^\rho\int\omega(t)t^{\rho-1}e(Y\xi t)\,dt
       \ll Y^{1-u}(1+Y|\xi|)^{-1/2}.
\]
With fixed \(\iota>0\), the part \(|\gamma|>16\max(Y^\iota,1+Y|\xi|)\) is negligible to any fixed power. The second derivative test gives the displayed bound in the stationary range, and integration by parts gives it outside. Plancherel and two integrations in the difference of ordinates give a Gram row sum \(O(L)\) per character and integrated squared weight \(\ll Y^{1-2u}L^{O(1)}\). The imprimitive and contour errors cost \(O(\sqrt q L^{O(1)})\) pointwise and \(O(Y^{3b-1}L^{O(1)})\) in squared integral at level \(Y^b\). These explicit-formula reductions, including the angular identities and scalar completion bounds used below, are those established in the preceding two tracks. [AM2, §§1, 3–5](../wave19_1plus1_effective_sub0723/THEOREMS.md) · [Full smoothed normalization, §§1–2](../wave18_1plus1_effective_sub34/THEOREMS.md)

## 2. Unrestricted rectangle at \(M=10/3\)

In a fixed rectangle of scaled defects \(\lambda=(1-\Re\rho)\log q\) at bounded physical height, form character cosets with bounded quotient conductor. Count zeros with multiplicity. If the smallest defect is at least \(b_0>0\), then for effectively large common modulus \(q\),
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
Set it to zero at and above \(b\). Use the absolute row floor \(a_0\) for global counts. In a coset bounded quotient conductors are zero-free sufficiently close to one at these bounded heights, so its physical floor suffices. The same bound gives the integer price \(1/\lfloor(1-w)/(D^2-w-\tau)\rfloor\) below \(b\). The verifier checks the positivity hypotheses, \(x\ge4a_0/5\) and \(2/x\le M\). Any verified upper bound on the count can be used in the denominator.
* A known cap of \(j\) slots below \(b\) gives price \(1/j\) below \(b\). Count prices can all be shortened to \(4.4\). If one discarded slot has \(\lambda_1\le a_+\), a global count price \(p\) on the other slots has sum at most \(1-p(a_+)\), by monotonicity. Divide its remaining prices by that positive number. No first-slot deduction is made for an exponential detector evaluated on a smaller character family. [Zhao, §§2–3](https://arxiv.org/html/2511.05631v2) · [Pintz II, §§7–8](https://arxiv.org/html/1804.09084v2)

Take nonnegative rational linear combinations \(P,Q\) of the global and single-coset prices. Their respective total budgets are the sums \(p,q'\) of their coefficients. On each high coset require \(e^{-2M\lambda}\le P(\lambda)Q(\lambda)\). Weighted Cauchy on each coset and then the global budget bound give \(\sum_i S_i^2\le p q'\). A single-profile cover \(e^{-M\lambda}\le U_j(\lambda)\) gives a mass budget \(L_j\) for any coset with at most \(j\) early slots. In the three-slot case the charges are \(L_3^2,L_2^2+L_1^2,3L_1^2\). The verifier also checks charges for fewer occupied slots without assuming the independently obtained \(L_j\) are ordered.

To extend the rational comparisons between knots, use the coordinate \(z=e^{-M\lambda}\). On each open interval between consecutive cuts, (3) is a constant plus a positive mixture of \(z^{t/(Mx)}\), \(0\le t\le2\). These functions are concave. The clipped exponential is a positive multiple of \(\min(z,e^{-Mb})^{k/M}\), also concave. The geometric mean of two nonnegative prices which are concave on an interval is concave there, by ordinary two-term Cauchy. A chord whose two endpoints dominate \(z\) therefore dominates it throughout. At a jump, testing its smaller right-hand value is sufficient for both sides. Beyond \(4.4\) the remaining exponential prices divided by \(e^{-M\lambda}\) are nondecreasing. This proves the continuum bounds from the finite comparisons. In particular no discretization error in \(\lambda\) is being assumed.

The one-slot cuts at \(3.08,1.58,1.29,1.18\) apply successively at first defects below \(.10,.30,.40,.44\). For \(.44\le\lambda_1<.50\), use either at most three below \(1.35\) or at most one below \(1.075\). Indeed the complex-first case has at most two below \(1.36\). The real-first case has all other zeros at least \(1.08\). At \(.50\le\lambda_1<.60\) the third zero is at least \(.97\). The remaining two-slot counts at \(.85,.74,.702\) are Zhao's. In the final three rows the cap is used as a price without removing any cosets. [Pintz II, Lemma 7, (9.16)–(9.17)](https://arxiv.org/html/1804.09084v2) · [Zhao, Lemma 2.4](https://arxiv.org/html/2511.05631v2)

|First defect (left endpoint included)|Ceiling in millionths|First defect (left endpoint included)|Ceiling in millionths|
|---|---:|---|---:|
|[.010,.030)|964367|[.460,.480)|926064|
|[.030,.100)|845612|[.480,.500)|792929|
|[.100,.160)|774388|[.500,.520)|911450|
|[.160,.300)|592026|[.520,.540)|894074|
|[.300,.350)|753865|[.540,.600)|880232|
|[.350,.400)|707153|[.600,.640)|949000|
|[.400,.440)|890993|[.640,.680)|944818|
|[.440,.450)|936870|[.680,\(\infty\))|926556|
|[.450,.460)|931309|||

Each coefficient in the profiles is an integer times \(10001/10^{12}\). The complete lists specify every cutoff, scale, coefficient, endpoint comparison and early-coset partition. For \(b_0\le t=\lambda_1\le.01\), Theorem G of Pintz II places all remaining zeros beyond \(b_t=1.08\log(1/t)>3.9\), once its effective triple-log cutoff exceeds \(1.08\log(1/b_0)\). The bare detector at \(3.9\) with \((x_1,y,z)=(.035,.085,.050),a=0\) costs less than 110. On the remaining slots \(1.08(M-k)>1\) globally and \(>2\) locally, so their total and per-coset masses are at most \(110t\) and \(110t^2\). Isolate the simple first slot to obtain \(e^{-2Mt}+220t^2+12100t^3\). This convex function equals 1 at 0 and is strictly below \(1-.01\) at .01. Its chord gives \(1-t\). This completes (2). [Certificate](results.json) · [Exact rational verifier](effective_sub57_lab.py)

## 3. Constant-height targets and the real-zero test

Apply Pintz's Theorem 1 at \(X'=2Y,\ P_0=Y^W\). Its selected level satisfies \(P\gg P_0(X')^{-\epsilon'}\) for freely small \(\epsilon'\), since \(W<4/9\). At fixed cutoffs \(H_0,T_0\) the relative error is \(O_{\epsilon'}(e^{-c_{\epsilon'}H_0})+O(\log T_0/\sqrt{T_0})+o(1)\). Set \(D_0=\operatorname{lcm}(1,\ldots,\lfloor T_0\rfloor)\). The retained conductors divide \(D_0n\), and their candidate list is bounded by effective log-free density. For \(0<\eta\le1/M\), take every subset lcm \(D>(X')^\eta\) of this list and discard multiples of \(D/(D,D_0)\). Each period is \(\gg_{T_0}Y^\eta\). The number of discarded targets is \(O(HY^{-\eta}+1)\) on any window of length \(H\).

The remaining lcm \(D\) divides \(q=D\lfloor(X')^\eta/D\rfloor\asymp (X')^\eta\). If the real-zero test is negative, the fixed-height effective zero-free region gives a positive floor \(b_0\) for scaled defects at this modulus. One can take the minimum of a sufficiently small absolute zero-free coefficient and \(h\eta/2\) before enlarging \(H_0,T_0\). Pole/regular pairings with bounded conductor disappear for large \(Y\). The bounded quotient conductor \(D_0\) pairs each coset with its conjugate. The normalized angular weights have absolute value at most one. The beta-integral factor has absolute value \(\le1+o(1)\) after extraction of the real powers. Since \(n\ge X'/4\) the replacement by the \(X'\)-power costs \(1+o(1)\) in the fixed rectangle. Now \(M\log q\le\log X'\), so Cauchy and (2) leave positive height \(\gg_{b_0}Y\), including at \(\eta=1/M\).

If the test is positive, choose close-case cutoffs first for a small absolute error. Effective repulsion excludes every residual zero in that rectangle by decreasing \(h\). The real main terms of §1 give constant height off the attenuated class. Discard \(d_r\mid n\) when \(r>Y^\eta\), with the same progression cost. If the real conductor exceeds the selected arc level its column is absent. In both branches (1) and \(\int|S|^2\ll YL^2\) give an absolute \(O_\epsilon(Y^{1-W+\epsilon})\) exceptional targets from the minor arcs by Bessel. [Pintz I, Theorem 1 and §7](https://arxiv.org/html/1804.05561v1) · [AM2, §3](../wave19_1plus1_effective_sub0723/THEOREMS.md)

Banks gives \(\delta\log r\ge3/1000\) at \(r\ge10^{10}\). The test \(c\le.51\) then implies \(\Delta\ge1/170\). At the finitely many smaller conductors effective evaluation at 1 with periodic-tail bounds and a local derivative bound suffices. Choose \(h<.001\) and increase \(Y\) effectively. This proves Theorem 3 with \(\eta=3/10\), since \(W>\eta\) absorbs a positive loss globally. Dyadic summation is geometric. For Theorems 1 and 2 take \(\eta=R=.287\) or the window cutoff \(C\) of §8. It remains to control \(\kappa=-1,\ d_r\mid n,\ c\le\eta\). [Banks, Theorem 1.1](https://arxiv.org/abs/2610.15483v1)

## 4. Density and the range \(0\le g\le G=1/20\)

We record the analytic estimates used in the exponent computations. For \(qT\ll Y^{b+O(\iota)}\), the fixed-modulus counts through depth \(u\) have exponents \(2bu\) for \(u\le1/5\), \(A_fbu\) to \(1/2\), and \(b\) in total, with admissible small losses. The shallow bound is log-free. The middle bound follows from \(q^{7u/3}T^{2u}+(qT)^{30u/13}\), up to \((qT)^{o(1)}\). For primitive conductors \(\le Q\) divisible by \(m\), the integrated family bound is \((Q^2T/m)^{Au+\epsilon}\), also bounded by the total count. For shallow scalar columns use Pintz's log-free bound with conductor bound \(D_1\), bound \(D_2\) for pairwise quotient conductors and height \(T\) in the form
\[
 \left(D_1^{1/(1-2u)}D_2^{1/((1-2u)(1-4u))}T^{2/(1-4u)}\right)^{(3/4+\epsilon)u}.
\]
Repeated ordinates can be spaced at a cost \(O(1+u\log(2QT))\). At a level \(Y^b\), summing conductor bins with \(T_d\ll\max(Y^\iota,Y^b/d)\) gives shallow slope \(bJ(u)\), \(J(u)=3(3-4u)/(4(1-2u)(1-4u))\). Jutila gives the alternative \(4b\) for the integrated norm. The log-free use of these estimates close to \(u=0\) is by partial summation against the strictly decreasing exponential weight, retaining the positive slope margin. [Pintz, Theorem 1](https://arxiv.org/abs/1804.05552) · [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/html/2507.08296v2) · [Huxley](https://doi.org/10.4064/aa-26-4-435-444) · [Jutila](https://journals.msp.org/mscand/article/download/1943/1942/1974)

Let \(K(c,b)=3(3c+2b)/8\). For \(u<1/7\), Pintz's effective repulsion gives inverse gap slope \(K(c,b)/(1-6u)\) at \(d_\psi T\ll Y^{b+O(\iota)}\). In a fixed ramified family of low height with coprime part \(Y^t\), replace the numerator by \(9c/8+3t/4\). If \([r,d_\psi]T\ll Y^{b'+O(\iota)}\) and \(g\) is bounded below by a fixed positive number, use also
\[
                       u\ge \frac{g}{2(b'+g)}-O_g(\iota)-o_g(1).        \tag{4}
\]
Indeed the auxiliary parameter in the proof of BGTZ has logarithm at most \((2b'+2g+O(\iota)+o(1))L\) from \(q_0^2T\delta^{-2}\), \(q_0=[r,d_\psi]\). The repulsion numerator is at least \(gL-O(1)\). The effective class-number floor controls \(\delta^{-1}\) at the truncated corner \(g=c/2\). Lift both characters to \(q_0\). The extra Euler factors have no zero of positive real part. Only \(\beta_1\) is removed. [Pintz, Theorem 4](https://arxiv.org/abs/1804.05552) · [Benli, Goel, Twiss and Zaman, (5.2)–(5.3)](https://arxiv.org/html/2410.06082v3)

For the ordinary close case use \(S^2\). Set \(w=.288,\ e_0=.34,\ U=1-\tau,\ \nu=1+2\tau,\ v_0=.001\). Retain the pole square through .388, exceptional real pairings through \(e_0\), and regular quadratic and pole/regular scalar terms through \(w\). Pair the exceptional column with the regular column through \(e_0\). The real completion costs \(O_\epsilon(Y^{1+\epsilon}(r,n)Y^{-e_0})\), with \(r\) absent for the pole square. The following inequalities and those in the next two paragraphs are checked on the full rational ranges in the certificate.

For the integrated regular square in the core the sufficient strict tests are \(4w+\nu(K(R,w)+6G)<2U,\ 2Aw+5\nu G<2U,\ 2w+\nu G<1\). They follow by summing squared regular weights, charging the smaller of \(K/(1-6u)\) and \(G/u\) in the shallow range. Portions with \(u>v_0\) gain a fixed power. For pairs with both depths below \(v_0\), complete the angular sum and use the singular series bound with \(wJ(u)+\nu K(R,w)/(2(1-6u))<U\). Partial summation supplies \(O(\mathfrak S(n)Y\Delta^\nu)\).

For the mixed scalar pairing put \(b'=d_\psi/(h_1,d_\psi)\), \(h_1=1\) or \(r\), and set \(t=\log_Y b'\). At each allowed ramified choice the angular weight is \(\ll\mathfrak S(n)\min(1,O_\epsilon(Y^\epsilon/b'))\). At \(u\le v_0,t\le.01\) use Pintz with exponents \(R+.01,.02\) for the two conductors, charging \(\nu(9R/8+.0075)/(1-6v_0)\). The sum of slopes is \(<U\). At \(t>.01\) the reciprocal weight pays \(4e_0 v_0+\nu K(R,e_0)v_0/(1-6v_0)\). For \(v_0\le u\le1/2\), let \(x=G/(9R/8+6G)\). The remaining tests, in order, are
\[
\begin{array}{c|l}
[v_0,x]&3R/(4(1-2u))+9\nu R/(8(1-6u))<U,\quad uJ(u)+3\nu u/(4(1-6u))<1\\
[x,.152]&3R/(4(1-2u))+\nu G/u<U,\quad uJ(u)<1\\
[.152,1/3]&Ae_0/(2-Au)+\nu G/u<U\\
[1/3,1/2]&Ae_0+\nu G/u<U .
\end{array}                                                          \tag{5}
\]
The third line uses \(\min(t,A(e_0+t)u-t)\), the fourth a sum with weights \(1/b'\). Beyond \(1/2\) use \(e_0+\nu G<1/2\). The induction error fits \(3e_0/2+\nu G<1\). This supplies the same scalar bound as for the quadratic part. Since \(\nu>1\), choose \(h\) sufficiently small for absorption. [Derivation of the scalar estimates, §4](../wave19_1plus1_effective_sub0723/THEOREMS.md)

Partition \([.288,.388]\) into 100 successive intervals \([a,b]\) of length .001, taking \(\ell=5(.3875-a)\). The inequalities
\[
 2b+\ell(K(R,b)+6G)<U,\quad Ab+5\ell G<U,\quad b+\ell G<1/2
\]
give \(\sup |V|\ll_\epsilon Y^{1-a/2+\epsilon}\Delta^\ell\). Their doubled versions give squared integral \(\ll_\epsilon Y^{1+\epsilon}\Delta^{2\ell}\). On these annuli the savings of \(V^2,M_pV\) after division by squared height are \(a-(2-4\ell)G,\ 2a-(2-2\ell)G\), both strictly above \(R\). Beyond \(Y^{e_0}\) the fourth moment of \(M_e\) is \(\ll_\epsilon Y^{3+\epsilon}r/Y^{2e_0}\), by its rapid transform decay on \(q=rm\). Cross terms fit by Hölder. One has \(2e_0-R-2G>R,\ e_0>R+G\). Beyond .388 use (1), giving \(.388-2G>R\). This treats every Fourier coefficient except a set of size \(O(Y^{1-R})\) and proves the claim for the ordinary close case. [Exact annuli and polynomial coefficients](results.json)

## 5. The split slot and the exterior on a progression

Write \(a=1*\chi_1,\ b=\mu*(\mu\chi_1)\). For \(D(s)=\zeta(s)L(s,\chi_1)\), the coefficients of \(-D'(s)/D(s)\) are \(\Lambda_D=(1+\chi_1)\Lambda=b*(a\log)\). On units these are twice the coefficients of the unsmoothed split slot. The inequality \(|b(n)|\le a(n)\) follows prime by prime. At an inert prime both vanish at odd valuations. At a split prime the inverse polynomial is \((1-z)^2\). At ramified primes it is \(1-z\). Two elementary facts delimit a direct bilinear argument.

First, by the hyperbola method and Pólya–Vinogradov,
\[
                  \sum_{n\le M}a(n)=ML(1,\chi_1)+
                       O(\sqrt M\,r^{1/4}\log(2r))                    \tag{6}
\]
for \(M\ge\sqrt r\). Sum the character variable directly up to \(V\asymp\sqrt M r^{1/4}\), incurring \(O(V)\) for the integer parts. For the remaining hyperbola use \(\ll\sqrt r\log(2r)\) per complementary variable. The tail of the main Dirichlet series has the same order after partial summation. The derivative between \(\beta_1\) and 1 bounds \(L(1,\chi_1)\ll\delta\log^2(2r)\). Squaring divisor-bounded coefficients costs \(Y^\epsilon\) on the support of \(a\). In particular Parseval and proper-power counting give
\[
                           \int|F|^2\ll Y\Delta L^{O(1)}.              \tag{7}
\]
For (7) the coarser periodic remainder \(O(\sqrt{Yr})\) already fits \(c+2g\le2R<1\). The series of \(a^2\) is \(\zeta^2 L^2/\zeta(2s)\) times \(\prod_{p\mid r}(1+p^{-s})^{-1}\). Its double-pole coefficient contains \(L(1)^2\). The simple-pole coefficient also contains \(L(1)L'(1)\). The first residue alone does not prove a two-gap second moment. Equation (6) pays one gap in the squared norm when the length exponent exceeds \(c/2+2g\). At \(g=c/2\) this test requires an exponent above \(3c/2\), which can exceed the conductor exponent by a fixed amount.

For clarity, Vaughan's exact convolution identity in this algebra reads
\[
 \Lambda_D=b_{\le U_1}*(a\log)+\Lambda_{D,\le V_1}
       -b_{\le U_1}*a*\Lambda_{D,\le V_1}+(b_{>U_1}*a)*\Lambda_{D,>V_1}.
\]
It follows by \(b*a=\mathbf1_{\{1\}}\). Each grouped truncated factor is divisor-bounded up to a logarithm and supported where inert valuations are even. On balanced blocks \(M,N\ge Y^{.44}, MN\asymp Y\), (6) gives squared norms \(\ll_\epsilon M Y^{-g+\epsilon}, N Y^{-g+\epsilon}\), since \(c/2+2g\le.4305\). The ordinary bilinear Cauchy estimate with \(\sum_n|\beta_n\beta_{n+t}|\le\|\beta\|_2^2\) gives \(Y^{1-W/2-g+\epsilon}\) off \(\mathfrak M(Y^W)\) for each such block. The unbalanced blocks can have a short factor below the range of (6). More generally a bound \(Y^{1-w'/2-\sigma g+\epsilon}\) for the whole split sum would give the exception exponent \(1-w'+(2-2\sigma)g\) when paired with \(\int |S|^2\). At \(w'=W\) an improvement over (7) paired with (1) requires \(\sigma>1/2\). We next estimate the product on its actual progression. The proof works also for the unbalanced blocks. [Heath-Brown, *Prime Twins and Siegel Zeros*](https://doi.org/10.1112/plms/s3-47.2.193) · [Matomäki and Merikoski, exceptional characters and the convolution \(1*\chi\)](https://arxiv.org/abs/2112.11412)

For a direct split Type I block with short index \(j\) and long length \(N\), put \(\gamma=j\alpha\) and open \(a(n)=\sum_{uv=n}\chi_1(v)\). Cut the character variable at \(\sqrt{2N}\). In the first part the long ordinary progression costs \(\min(N/v,\|\gamma v\|^{-1})\) per \(v\), up to absolute factors and endpoint terms. In the complementary part \(u\le\sqrt{2N}\), finite Fourier inversion of the primitive character gives the upper bound
\[
 O\left(\sqrt r\log(2r)+r^{-1/2}\min(N/u,r/\|r\gamma u\|)\right)
\]
per \(u\). Indeed the nearest of the \(r\) frequencies has distance \(\|r\gamma u\|/r\), and the other frequencies give a harmonic sum. Partial summation inserts the smooth and logarithmic weights. Unit restrictions may equivalently be imposed by summing over divisors of the ramified modulus. This estimate retains the potential near-resonances at \(rj\alpha u\). A uniform additional gap saving for the entire Type I expression does not follow from the first moment in (6).

**Lemma (exterior fiber estimate).** If \(1/8\le g\le c/2,\ c\le R\), put \(d=d_r,\ B=54/125=.432,\ \mathfrak m=\mathbb T\setminus\mathfrak M(Y^B)\). Uniformly for \(\beta\in\mathbb T\),
\[
    \frac1d\sum_{h\bmod d}\mathbf1_{\mathfrak m}(\alpha_h)|S(\alpha_h)|^2
             \ll_\epsilon Y^{2-B+\epsilon},\qquad \alpha_h=(\beta+h)/d . \tag{8}
\]
In particular \(\sum_{d\mid n}|\widehat{\mathbf1_{\mathfrak m}FS}(n)|^2\ll_\epsilon Y^{3-B-g+\epsilon}\).

*Proof.* If the fiber meets \(\mathfrak m\), take \(\beta=a'/q'+e\) in lowest terms using Dirichlet with \(Q=\lceil Y^{1-B}\rceil\). Thus \(q'\le Q,\ |e|\le1/(q'Q)\). Necessarily \(dq'>Y^B\), since otherwise reducing \((a'+hq')/(dq')\) puts every lift in \(\mathfrak M(Y^B)\). The nonunit terms of \(S\) at primes dividing \(d\) cost \(O(L^2)\). Apply the ordinary Vaughan identity to the remaining sum with both cutoffs \(Y^{1/5}\). All variables can be restricted to units. Smooth products can be separated on dyadic boxes by Mellin inversion, with integrable transform independent of the box. Logarithms and interval endpoints in a Type I long variable can alternatively be handled by partial summation.

For Type I the short index is \(\le Y^{2/5}\). Detect coprimality of the long index with \(d\) by Möbius inversion over \(s\mid d\) and fold \(s\) into the short index. The resulting divisor weights cost \(Y^\epsilon\) and the short range is \(D\le Y^{2/5}d\). At each exterior \(\alpha_h\) its own Dirichlet denominator satisfies \(Y^B<q\le Q\). The geometric sum bound
\[
   \sum_{j\le D}\min(Y/j,\|\alpha_h j\|^{-1})
                         \ll (Y/q+D+q)\log^{O(1)}(2Y)
\]
follows by dividing into intervals of length \(\lfloor q/2\rfloor\). The initial half block has distance \(\gg 1/q\) from zero and subsequent blocks have at most one closest point in each separated list. Since \(2/5+R<1-B/2\), Type I and the short \(\Lambda\)-term meet (8) pointwise on the masked lifts.

For a Type II box denote the shorter length by \(M\) and the longer by \(N\), so \(M\gg Y^{1/5},\ N\gg Y^{1/2},\ MN\asymp Y\). Let its coefficients be \(u_m,v_n\), of size \(O_\epsilon(Y^\epsilon)\), with \(u_m=0\) on nonunits. Apply Cauchy over the unit indices \(m\), then average over **all** lifts. Orthogonality enforces \(n\equiv n'\pmod d\) for every retained \(m\). At this stage the summand for \(m\) is \(\sum_{a\bmod d}|\sum_{n\equiv a}v_n e(\beta mn/d)|^2\), hence nonnegative. Extend the sum over \(m\) to all integers of the box. Expanding the squares now gives a plain geometric progression in \(m\) at frequency \(\beta t,\ n-n'=dt\). Dividing by \((MN)^2\), the bound is
\[
 \ll_\epsilon Y^\epsilon\left(\frac1N+
       \frac1{MN}\sum_{1\le t\le2N/d}\min(M,\|\beta t\|^{-1})\right)
 \ll_\epsilon Y^\epsilon\left(\frac1N+\frac1{dq'}+\frac1{dM}+
                                    \frac{q'}{MN}\right).
\]
Indeed the progression sum is \(O((N/(dq')+1)(M+q')\log(2q'))\) by the same half-block spacing. All four terms save \(B\), since \(c\ge1/4,\ 1/4+1/5>B,\ 1/2>B,\ dq'>Y^B,\ q'\le Q\). Reuniting boxes by Minkowski proves (8). Finally the Fourier coefficients on \(d\mid n\) are exactly the coefficients of the function of \(\beta\) obtained by averaging over its lifts. Apply Cauchy in that average to the masked plain factor and the split factor, integrate in \(\beta\), and use (7). This proves the lemma.

After division by \((Y\Delta)^2\), the exterior exception cost in (8) is \(O_\epsilon(Y^{1-B+g+\epsilon})\), with reserve \(B-3R/2=.0015\). For \(G\le g\le1/8\) instead use (1), (7) and Bessel off \(\mathfrak M(Y^W)\). The reserve is \(W-1/8-R>0\). These two different exterior endpoints determine the annuli in the next section.

## 6. Joining the core to the exterior

Assume \(G\le g\le c/2,\ 2G\le c\le R\). On the major arcs decompose \(FS=FV+FM_p+FM_e\). For \(k=(q,d_r)\) put \(j=\log_Y k,\ s=c-j\). The \(O(1/L)\) difference between the exponents of \(r,d_r\) is harmless in strict tests. The core for this divisor sector ends at
\[
                  b=B_0(c)-s,\qquad B_0(c)=.29+c/5 .                    \tag{9}
\]
It includes the denominators divisible by \(k\) up to that level since \(B_0(c)>c\). For a regular conductor \(d_\psi\) put \(m=(k,d_\psi)\). Its integrated weight is
\[
 \sum_{\substack{[k,d_\psi]\mid q\\q\le Y^b}}d_\psi/\varphi(q)
                 \ll_\epsilon Y^\epsilon m/k .
\]
The relevant height is \(T_{d_\psi,k}\ll\max(Y^\iota,Y^b/[k,d_\psi])\), so \([r,d_\psi]T_{d_\psi,k}\ll Y^{b+s+O(\iota)}\). The family estimate of §4 for conductors divisible by \(m\), times \(m/k\), costs at most \(Y^{2Abu+\epsilon+O(\iota)}m^{1-Au}/k\) per bin. For \(Au\le1\) this is \(\ll_\epsilon Y^{Afu+\epsilon+O(\iota)},\ f=2b-j\). The sum over \(m\mid k\) fits. The total weighted count is \(\ll_\epsilon Y^{f+\epsilon+O(\iota)}\), using \(O(Y^b/m)\) candidate conductors and \(O_\epsilon(Y^{b+\epsilon+O(\iota)})\) slots per conductor. This gives the claimed slope also where \(Au>1\). Using (4) in the squared Gram sum, it suffices that
\[
               Af+2(b+s)+2g<2,\qquad f+g<1,\qquad 3b+g<2 .             \tag{10}
\]
The worst values have \(s=0,\ g=c/2\). At these values the tests are affine in \(c\) and strict at both ends. Thus the core has \(\int|V|^2\ll Y^{1-\zeta}\Delta\) with an effective \(\zeta>0\). Cauchy with (7) absorbs every core \(FV\) coefficient. The polynomial margin absorbs the \(Y^{o(1)}\) possible divisor sectors.

For each \(k\), divide the remainder into \([a,b]\) of length at most \(\mu=.001\), stopping at \(W\) for \(g\le1/8\), at \(B\) otherwise. Also divide into denominator bands \(D\le q<2D\). Multiplication by \(d_r\) sends the centers to reduced fractions of denominator \(q/k\). Distinct centers have spacing \(\ge k^2/(4D^2)\) on the circle. Equal image centers have equal \(q\) and at most \(k\) original numerators. Source arcs are shorter than \(1/d_r\) since \(c+b<1\). Hence each image point has at most \(k(1+8d_r Y^bD/(Yk^2))\) source lifts in this band. When this count is used in Cauchy on a fiber, the two resulting weights are
\[
                        \ll Y^{-s}+Y^{-(1-2b+j)}.                       \tag{11}
\]
Here and below constants in the first term account for \(r/d_r\).

For a narrow depth bin at \(u\), use \(q(1+Y|\xi|)\gg Y^a\) when multiplying the angular and transform bounds. In addition to \(Y^{1-a/2+\epsilon}\), one obtains the savings \((1-2b)u\) for \(u\le1/5\), \((1-A_f b)u\) for \(1/5\le u\le1/2\), and \(1/2-b\) for the total list above the half line. These are absolute sums using the fixed-modulus estimates, distinct from the weighted family estimate in (10). The derivative and induction errors fit \(1-B/2-3R/4>0\). Work with bins of arbitrarily small fixed width and then choose the losses inside the strict margins.

Let \(x=a+s\). For the separated part of (11), after (7) and division by squared height we require \(x\) plus twice the saving to exceed \(R+g\). In the shallow range use (4). When \(x\le R+g\) it suffices that
\[
 P(x,g)=(x-R-g)2(x+\mu+g)+2(1-2(x+\mu))g>0.                            \tag{12}
\]
Its derivative is \(4x+2\mu-2R-4g>0\). At \(x=B_0(c)\) the polynomial is concave in \(g\). Both endpoint polynomials \(g=G,c/2\) have strictly positive Bernstein coefficients on \([2G,R]\). When \(x>R+g\), \(1-2B>0\) supplies the margin. For the total list, \(x+1-2b\ge1-B-\mu>3R/2\). For the crowded part of (11), even allowing the negative middle slope at \(b>3/7\), one has \(a+1-2b+j+\min(0,1-A_fB)\ge 1-B-\mu+\min(0,1-A_fB)>3R/2\).

There are three cases left for middle depths.

1. If \(g\le1/8\), then \(b\le W<3/7\). The separated saving is at least \(2/5+x/15-14\mu/15>R+1/8\).
2. For \(g\ge1/8,\ j<.1\), we have \(s\ge.15\) up to \(O(1/L)\). If \(b\le3/7\) the last bound increases by \(14s/15\), which gives \(>3R/2\). If \(b>3/7\), the worst endpoint is \(u=1/2\) and \(x+1-A_f b\ge3/7-\mu+.15+1-A_f B>3R/2\).
3. For \(g\ge1/8,\ j\ge.1\), distinct image centers in the band are disjoint even after including arc widths, since \(c+2B-1-2j<0\). On a fixed fiber the contributing lifts have the same \(q\) and the same signed \(\xi\), and correspond to a subset of the reduced numerators. Extend the squared residual to all reduced numerators. Orthogonality gives the sum of squared character coefficients multiplied by \(\varphi(q)\). For each primitive inducing character \(\varphi(q)|c_\psi|^2=d_\psi/\varphi(q)\ll_\epsilon Y^\epsilon\). At most \(O(TL)\) ordinates belong to one character and \(T\ll Y^{O(\iota)}(1+Y|\xi|)\). Cauchy over its ordinates cancels at most the inverse square-transform factor \(1+Y|\xi|\). The total slot count is \(O_\epsilon(Y^{A_f bu+\epsilon+O(\iota)})\). The resulting **mean** over the lifts of squared middle columns is
\[
        \ll_\epsilon Y^{2-c-(2-A_f b)u+\epsilon+O(\iota)}.              \tag{13}
\]
Here both \(d_r^{-1}\) and the extension in numerators precede summing over depths. Since \(2-A_fB>0,\ c+(2-A_fb)u\ge1/4+(2-A_fB)/5>3R/2\), pairing (13) with (7) on each fiber completes this case. This use of the reduced numerator sum is needed at moduli beyond the endpoint of (1).

Ordinary triangle inequalities in the squared norm introduce the number of denominator, conductor and depth bins, within \(Y^\epsilon\). Equations (8)–(13) cover the whole residual \(FV\), including the part beyond \(W\) when \(g\ge1/8\). [Full annulus, separation and numerator margins](results.json)

## 7. The linear terms on the attenuated progression

For \(FM_h,\ h=1,r\) retain levels \(a_p=.218,\ a_e=\min(.36,c+.218)\), respectively. The equally spaced real columns on \(q=hm\) and the rapidly decreasing real transforms give squared coefficient costs, divided by squared height, \(O_\epsilon(Y^{1-(2a_h-c_h-g)+\epsilon})\), \(c_h=0,c\). Indeed outside its retained arcs the real column has supremum \(\ll_\epsilon Y^{1-a_h+c_h/2+\epsilon}\). Now use (7). Both savings exceed \(R\). Completing the pole/real product from the split slot costs \(O_\epsilon(Y^{1+\epsilon}\Delta(Y^{-a_p}+rY^{-a_e}))\), by the Ramanujan sum over extra squarefree moduli and the missing transform width. The induction contribution \(O_\epsilon(Y^{3a_h/2+\epsilon})\) fits.

Here are details on the regular linear column. Freeze one of at most 24 residue classes mod \(r\) with \(d_r\mid n\). For the angular conductor write \(d_\psi=k'b'\), where the external part \(b'\) is squarefree and coprime to \(r\). Bounded factors at \(2,3\) can be included in the ramified choice. The inducing modulus is \([d_\psi,h]m\) with \(m\) squarefree and coprime to the lcm. For \(p\mid d_r\), the reduced numerator sum forces the ramified local character to be principal in the pole pairing or equal to \(\chi_{1,p}\) in the real pairing. This leaves boundedly many ramified choices. At \(p\mid b'\), Gauss summation twice gives \(p/(p-1)^2\) times a primitive character in \(n\). At \(m\) it gives \(c_m(n)/\varphi(m)^2\). Thus each external character is primitive mod \(b'\le Y^{.218}\), with reciprocal weight \(\ll_\epsilon Y^\epsilon/b'\). Its zero belongs to the angular character or to its twist by \(\chi_1\), with common modulus dividing \(O(rb')\). Low real-slot frequencies restrict \(|Y\xi|\) and \(|\gamma|\) to \(Y^{O(\iota)}\). The transform has bounded integral after normalization. Distinct characters stay distinct within each ramified/twisted choice. [Angular identity and dual sieve, §6](../wave18_1plus1_effective_sub34/THEOREMS.md)

Put
\[
 t=\log_Y b',\quad t_0=.028,\quad v=g+(R-c)/2+10^{-6},\quad
 D_t=2(c+t+g),\quad \alpha_0=1.065,\quad\beta_0=6.12 .
\]
For \(t\le t_0\), in the range \(c\le c_*=R-2t_0+2\cdot10^{-6}=.231002\), the margin \(g-(g+t_0)D_{t_0}\) is positive. Thus (4) places the regular zeros strictly above \(g+t_0\). The absolute coefficient sum in a bin is \(\ll_\epsilon Y^{1-u+2t-t+\epsilon}\), from at most \(Y^{2t+\epsilon}\) low slots and the reciprocal weight. It is \(o(Y\Delta)\), uniformly. At \(c\ge c_*\) the positive margin is \(g-vD_{t_0}\). Here keep the square sum at depths \(u>v\). The tests are concave in \(g\) and their endpoint polynomials are certified on the successive \(c\)-intervals with ends \(.10,.13,.14,.15,.17,.20,c_*,R\).

For \(t\ge t_0,\ u\le v\), Pintz's shallow count has exponent at most \((\alpha_0 c+\beta_0t)u+O(\iota+\epsilon)\) by substituting \(Y^{c+t},Y^{2t}\) for the conductor and quotient. The margins for the two slopes are tested at \(R/2+10^{-6}<1/5\). With the squared reciprocal weight and (4), the sufficient condition for total squared cost \(\ll_\epsilon Y^{2-2v+\epsilon}\) is
\[
           B(t)=(2t-2v)D_t+(2-\alpha_0 c-\beta_0t)g>0.                  \tag{14}
\]
The second coefficient is positive through \(t=.218\). At \(t_0\) the Bernstein table on the above knots gives \(B(t_0)>1/2000\), using concavity in \(g\). Also \(B'(t_0)=4c+(4-\beta_0)g-4v+8t_0>-1/16\). Its exact quadratic remainder is \(4(t-t_0)^2\), so it can lose at most \(1/4096\). For \(u>v\) directly sum \(\sum_{b'}\varphi(b')/b'^2\ll L\), with \(O(Y^{O(\iota)}L)\) ordinates per character. This proves the squared cost in all remaining bins for fixed \(m,\xi\).

Write \(n=d_r j'\), extend the norm to an interval of \(O(Y/r+1)\) integers \(j'\). Multiplication by \(d_r\) is invertible modulo \(b'\). The Gauss expansion of each primitive character gives reduced frequencies with square sum \(\varphi(b')/b'\le1\) for a single column. Orthogonality in the numerator gives the same contraction for linear combinations. These frequencies have spacing \(\ge Y^{-2(.218)}\). The row sum for a geometric progression on the interval is \(O(Y/r+Y^{2(.218)}L)=O(Y/r)\). The arc masks are independent of \(n\). The ramified class can be restored by restriction. The factor \(c_m(n)\) can be removed for fixed \(m\) at cost at most \(\varphi(m)\). Minkowski over \(m,\xi\) costs at most \(\sum_m1/\varphi(m)\ll L\) times the real transform integral. Dividing by squared height gives
\[
                  O_\epsilon(Y^{1-c+2g-2v+\epsilon})
                       =O_\epsilon(Y^{1-R-2\cdot10^{-6}+\epsilon}).    \tag{15}
\]
All fixed global tests admit a positive loss, including (15). Take it smaller than their minimum reserve and then absorb the logarithms. Summing the dyadic count \(O(Y^{1-R})\) proves Theorem 1.

## 8. Short intervals

Fix \(d,\theta\) from Theorem 2 and choose
\[
                  d<C<.081,\qquad 7/12+C/2<\theta-d.                   \tag{16}
\]
Work at \(Y=2X\) on the given interval, using \(\eta=C\) in §3. Thus the surviving attenuated class has \(c\le C\). Use \(w=W-C/4,\ U_C=1-\tau C,\ \nu_C=1+2\tau C\). The following details identify the changes to the localized argument and the budgets actually counted on the window. [AM2, §7](../wave19_1plus1_effective_sub0723/THEOREMS.md)

For \(g\le C/8\) use \(S^2\), retaining the real and regular scalar pairings through \(w\). The exterior costs \(O_\epsilon(Y^{7/12+C/2+\epsilon})\) by (1). Put \(C_*=.081,\ U_*=1-\tau C_*,\nu_*=1+2\tau C_*\). For the integrated shallow Gram sum use successively, at \(a=.06,\ b=.09795\),
\[
 \begin{array}{ll}
 WJ(u)+\nu_*K(C_*,W)/(1-6u)<2U_* & 0\le u\le a,\\
 wJ(u)+\nu_*C/(2u)<2U_* & a\le u\le b,\\
 4w+\nu_*C/(2u)<2U_* & b\le u\le1/5.
 \end{array}
\]
The middle expression increases with \(C\) since \(uJ(u)/4<\nu_*/2\). The third is checked at \(b\) and the two ends \(C=0,C_*\). The bulk test \(2Aw+5\nu_C C/8<2U_C\) has positive reserve for fixed \(C>0\). The total-count and induction tests are \(2w+\nu_* C/2<1,\ 3W/2+\nu_*C/2<1\).

For each shallow regular conductor \(d'>Y^{.15}\), discard the multiples of its divisors exceeding \(Y^{.09}\). The complete divisor list has size \(O(Y^{.002})\) from \(4Wv_0<.002\) and the divisor bound. Its intersection with the window costs \(O(Y^{.002}(HY^{-.09}+1))\). Off the list the angular factor for that slot saves \(Y^{-(.15-.09)/2+\epsilon}\), paying the two lists and the gap since \((.15-.09)/2>2(.002)+\nu_*C_*/8\). For the smaller conductors put \(a_0=.15,\ D(u)=(1-2u)(1-4u)\). The worst pair and linear slopes at \(u=v_0\) are
\[
 \tfrac34[3a_0/D(u)+2(W-a_0)/(1-4u)]+\nu_*K(C_*,W)/(2(1-6u)),\quad
 9a_0/(4D(u))+\nu_*K(C_*,W)/(1-6u).
\]
Both are \(<U_*\). For larger linear depths use (5) with \(C,C/8,w\) replacing \(R,G,e_0\). The crossover becomes \(1/15\). The first four tests are worst at \(C_*\). In the fifth one can put \(Aw=1\) against the endpoint \(C_*\). In the sixth \(AC/4>3\nu_C C/8+\tau C\). Above the half line \(w+\nu_*C/8<1/2\). Real completion fits \(w>3C/2\). This controls the scalar terms at \(O(\mathfrak S(n)Y\Delta^{\nu_C})\). Take \(h\) small for this fixed window choice.

For \(C/8\le g\le c/2\) use \(FS\) with core \(b=w-s\). Distinct images separate throughout since \(C+2W<1\). The integrated shallow tests just proved pay \(\nu_C g\) also in the core, where one may drop \(m/k\le1\). Effective repulsion supplies a positive lower depth for fixed \(C\). In the bulk \(f=2W-C/2-c-s\) and \(2-Af-5g\ge AC/2-(5/2-A)c>0\). The total list has \(f+g<1\). Thus the core product fits by Cauchy. On annuli of mesh \(C/100\) out to \(W\), the shallow repulsion gives \(u\ge g/[K(C,W)+3C]-o(1)\), also if \(u\ge1/7\). Use \(x=a+s\ge w\). The shallow gain \(2(1-2W)g/[K(C,W)+3C]>g/2\) suffices since \(g/2\le C/4\). The middle bound \(2/5+x/15-14C/1500>W\) and the total bound \(w+1-2W>W\) give the required saving \(W-C/2+g\). Beyond \(W\) use (1) and (7).

For the linear terms take \(a_p=W/2+.001,\ a_e=(W+c)/2+.001\). The tails cost \(O_\epsilon(Y^{1-W+g-.002+\epsilon})\). The external exponents satisfy \(t\le.21\). With \(z=c/C,\ y=g/C,\ v=C(y+(1-z)/2+.001)\), one has \(1/8\le y\le z/2,\ z\le1,\ v<1/7\). Pintz repulsion removes every low regular zero through \(v\) if
\[
                [C(9z/8+6y)+3t/4]\,[y+(1-z)/2+.001]<y.                \tag{17}
\]
Increase \(t\) to .21. The second bracket is \(\le.501\), and the product decreases in \(z\), since \(9C(.501)/8<3(.21)/8\). At \(z=2y\) use \((1-(33/4)C(.501))/8>(3/4)(.21)(.501)\). The squared coefficient bill is therefore \(\ll_\epsilon Y^{2-2v+\epsilon}\). The interval row sum is \(O(H/r+1+Y^{.42}L)\). The second scale is absorbed since \(C+.42<7/12<\theta\). Dividing by squared height gives \(O_\epsilon(HY^{-C-.002C+\epsilon})\). Combining the absolute Fourier costs \(O_\epsilon(Y^{7/12+C/2+\epsilon})\) and the actual progression counts with (16) proves Theorem 2. For the example at \(\theta=3/4\), take \(d=161/2000,\ C=323/4000\).

## 9. Effective constants and verification

First fix the global parameters, or choose \(C\) strictly inside (16). Each strict exponent comparison has a computable reserve. Choose the conductor-bin, depth-bin, ordinate and analytic losses sufficiently small relative to these reserves. Choose the close-case fixed-height error cutoffs at an absolute tolerance and then \(h\) small enough for the resulting repulsion and the scalar estimates with \(\nu>1\). For the no-close rectangle choose \(b_0\) from this \(h\), then enlarge its cutoffs to fit the gap in (2). This order avoids a circular choice of \(h\). The finitely many small moduli can be handled by computing \(L(1,\chi)\) with periodic remainders until a positive lower bound is obtained, followed by a derivative bound near 1. Finite initial blocks are covered by \(E(Z)\le Z\). The value of \(K\) can thus be computed from the analytic bounds.

The Python verifier uses rational interval arithmetic. For \(0\le x\le16\), the degree-13 and degree-14 alternating polynomials at \(x/16\) enclose \(e^{-x/16}\). Square four times. For \(G(z)\), \(|z|\le2\), integrate the degree-24 Taylor polynomial with moments \(2^{j+6}/((j+1)(j+3)(j+4)(j+6))\) and bound the error by \(72(2|z|)^{25}/25!\). The verifier uses integer square roots for upper bounds. It tests the smaller right-hand values at all profile knots, exact profile budgets, and every allowed occupancy. For each cubic test the four values at parameters \(0,1/3,2/3,1\) determine its Bernstein coefficients. Positivity of each coefficient gives strict positivity on the whole closed interval. [Verifier](effective_sub57_lab.py) · [All witnesses, margins and coefficients](results.json)

The standalone Lean 4.36.0 package checks the 21 admissible rectangle cases covering 17 first-defect intervals, the endpoint profile comparisons, the budget Cauchy and interpolation inequalities, the early-slot allocation, all global schedule strips, the interval parameters, and the rational exponents. Its fixed-point evaluator independently checks every supplied upper square-root witness by squaring. The library also proves finite Bessel, interval/progression counts and the dyadic transfer for the explicit predicate that an even \(n\ge4\) lacks two prime summands. The global Lean statements have explicit hypotheses for the block decomposition, energy and discard bounds. Analytic explicit formulas, real/complex zero estimates, continuum density inputs and their identification with those block hypotheses are supplied by the mathematical argument and its cited sources. Kernel verification of the finite certificates and transfers has this precise scope. [Prime-pair predicate](../../lean/SubFiveSeventhsEffective1Plus1/SubFiveSeventhsEffective1Plus1/PrimePairs.lean) · [Orbit estimates](../../lean/SubFiveSeventhsEffective1Plus1/SubFiveSeventhsEffective1Plus1/Orbit.lean) · [Global theorem signatures](../../lean/SubFiveSeventhsEffective1Plus1/SubFiveSeventhsEffective1Plus1/Goldbach.lean) · [Axiom audit](../../lean/SubFiveSeventhsEffective1Plus1/VerifyAxioms.lean)

Run these commands from the standalone Lean package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 ../../tracks/wave20_1plus1_effective_sub57/effective_sub57_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubFiveSeventhsEffective1Plus1
~~~

All four commands exited successfully under the 10 GiB limit. The independent Python run returned a maximum of 964367 millionths over 17 rows. The Lean audit checked 1,669 declarations in 15 library modules against the allowlist of propositional extensionality, classical choice and quotient soundness. The fresh kernel check accepted the package.
