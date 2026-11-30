# Factored dual dispersion for short-interval binary Goldbach: a coherent-pair obstruction

Let \(E(X,H)\) count the even \(n\ge4\) in \((X,X+H]\) for which there are no primes \(p,q\) with \(p+q=n\). Equal primes are allowed. The proposed AN4 proof of \(E(X,\lfloor X^\theta\rfloor)\ll_a X^{\theta-d_a}\) has a counterexample **to its long-factor estimates**. It occurs at modulus one. The exceptional set itself does not enter the counterexample.

**Theorem 1 (coherent ratios).** Write \(Y=X^y\), \(G\asymp X^k\). Apply Poisson summation to one smooth factor of a long Heath–Brown box, of size \(X/M\), and factor its complement as \(M=UV\). In the box of five smooth factors of size \(X^{1/5}\), take \(U=V=X^{2/5}\), \(M=X^{4/5}\). After Cauchy–Schwarz in the outer \(v\)-tuples, the sum of the absolute values of the leading stationary Gram entries, including the outer Cauchy factor, is
\[
                  \gg \frac{YM^2}{X}=Y^2 X^{3/5-y}.                         \tag{1}
\]
This holds for a choice of nonnegative smooth dyadic weights on the AM4 supports, at \(q=1,\ z=X\), for fixed \(17/30\le y\le3/5,\ 0<k\le1/2\). In particular \(k=1/8\) is an admissible peripheral offset. The bound already holds on pairs with **unequal** ratios \(h'_1/u_1,h'_2/u_2\). The implicit lower constant can be chosen effectively for the fixed cutoffs.

**Corollary 2 (threshold of the proposed tests).** The near-diagonal volume bound and a positive power of oscillation at the off-diagonal cutoff require, respectively,
\[
       2\log_X M+k-2y<\Delta,\qquad \Delta<1-y+k.                          \tag{2}
\]
Their strict intersection is nonempty exactly when \(y>2\log_X M-1\). Thus it is empty on the five-equal box for every \(y\le3/5\). The one-smooth, physical bilinear and two-smooth strip tests also miss this box. Coupling (2) to the short-slot requirement \(b>y/5\) gives the strict necessary condition **\(b>3/25\)**. This is the sharp projection of these scalar constraints. A bound for the signed sum would require additional cancellation.

**Theorem 3 (factor sizes only).** For the order-seven identity, the direct-coordinate, bilinear, and two-labelled-smooth **size** alternatives cover the normalized simplex for \(y>4/7\), with an outer smooth factor of exponent at least \(1/6\) in the last alternative. A seven-equal box in either order six or order seven misses even the four proposed size alternatives when \(17/30<y<4/7\). The last size alternative specifies two distinct smooth coordinates as in the requested factorization. Its analytic estimate has the obstruction in Theorem 1.

**Theorem 4 (density exponents).** On the AN4 schedule \(y=17/30+a\), \(0<a\le1/100\), the Chen–Gupta–Li middle-strip inequalities have a margin of at least \(a/3\) in both the central and low peripheral calculations, including the overheads specified in §4. The latter uses \(0\le k\le a/2\). Theorems 1–4 leave the desired Goldbach bound unproved at \(23/200,\ 7/60,\ 2/17,\ 3/25\). No values of \(C_a,X_a,d_a\) for an improved unconditional theorem follow.

## 1. The dual sum and its normalization

Write \(e(t)=\exp(2\pi i t)\). In the long physical sum the short zero contributes a weight \((z-\ell)^{-\nu+i\gamma}\), supported where \(z-\ell\asymp Y\). The uniform estimate of AM4 Lemma 3 permits \(\nu=0\) and any ordinate in its indicated band. Testing that estimate requires no assertion that such a zero exists. Let \(n\) denote the Poisson variable, \(m=uv\) the product of the other factors, \(n\asymp X/M,\ m\asymp M,\ u\asymp U,\ v\asymp V\). Capital letters denote length scales. The variable \(u\) here is an integer factor. In §4 we use \(u\) for the horizontal deficit in a zero count.

Using \(x=(z-mn)/Y\), summation of the additive residues gives
\[
 \frac{Y}{m}\sum_{h'\equiv-a_0m\; (q)}e\!\left(-\frac{zh'}{mq}\right)
       \int A_m(x)\exp(i\gamma\log x)\,e\!\left(\frac{h'Yx}{mq}\right)dx.  \tag{3}
\]
A constant phase independent of the indices is suppressed. In the stationary band, \(h'\) has sign opposite to \(\gamma\) and
\[
 |h'|\asymp H^*=\frac{qGM}{Y},\qquad
 x_0=-\frac{\gamma mq}{2\pi Y h'},\qquad G=|\gamma|.
\]
The leading coefficient has size \(A=Y/(M\sqrt G)\) times a bounded amplitude, apart from a possible logarithmic weight. Its phase, up to a constant, is
\[
         (uv)^{i\gamma}|h'|^{-i\gamma}\,e(-zh'/(quv)).
\]
The scaled amplitude is nonnegative for the leading term after extracting the common Gaussian phase, provided the cutoffs are nonnegative. These formulas also follow by changing variables to \(x=x_0w\) in (3). The precise AM4 weights are the two intersecting plateaux in its §1. [AM4, §§1 and 3](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md)

In Cauchy's inequality put the \(v\)-tuples outside and \((u,h')\) inside. The factors \(v^{i\gamma}\) cancel. At fixed \(n_4\) the remaining phase in \(n_3\), where \(v=n_3n_4\), is a reciprocal monomial. Its magnitude scale in cycles and its \(j\)-th derivative scale in the progression parameter are
\[
 F\asymp \frac{X}{qV}\left|\frac{h'_1}{u_1}-\frac{h'_2}{u_2}\right|,
 \qquad |\Phi^{(j)}|\asymp_j F/(B_3/q)^j .
\]
Here the divisor \(q\) in the phase cancels the \(q\) in \(H^*\) at full separation. Constant sign of the derivative gives no positive lower bound on \(F\).

Take \(q=1\) for the remainder of §§1–2. Put \(H^*=GM/Y\). There are \(\asymp V\) outer tuples and \(\asymp UH^*\) inner indices on a fixed proportion of the box. Cauchy costs one factor \(V\) before summing the outer variable in each Gram entry. The diagonal scale and the raw scale of all ordered pairs satisfy the identities
\[
       A^2V^2 UH^*=YV,\qquad
       A^2V^2 (UH^*)^2=M^2G.                                               \tag{4}
\]
In particular, insertion of the suggested near-pair count \(UH^*X^\varepsilon+(UH^*)^2X^{-\Delta}\) gives terms \(YV X^\varepsilon\) and **\(M^2G X^{-\Delta}\)**. Replacing the second prefactor by \(Y^2\) would require \(M\sqrt G\ll Y\), precisely the scale at which the Poisson triangle already helps. Similarly, a per-pair gain \(X^{-\sigma}\) on the other pairs is multiplied by \(M^2G\). It must pay for \(M^2G/Y^2\) before it saves a power over \(Y^2\). Any further modulus costs have no bearing on this modulus-one calculation.

To see (2), write \(m_0=\log_X M\). The volume term in (4), divided by \(Y^2\), has exponent \(2m_0+k-2y-\Delta\). At relative separation \(X^{-\Delta}\), the full phase size \(XG/Y\) is reduced to \(X^{1-y+k-\Delta}\). Subtraction of the two cutoff exponents gives \(2m_0-1-y\), independently of \(U,V,k\). If \(y>2m_0-1\), the midpoint of the two cutoffs gives an admissible \(\Delta\) for the two scalar tests. When \(y\le2m_0-1\) there is none. The following count shows why trying a sharper near-pair upper bound cannot remove this difficulty in the stated absolute-value argument.

## 2. Proof of the coherent lower bound

Use the \(i=5\) summand in the order-six or order-seven Heath–Brown identity. Set its Möbius factors to 1. The five remaining factors are smooth. Put the logarithmic weight on the Poisson variable. Write \(u=n_1n_2,\ v=n_3n_4\). Keep the labels, so repeated products have their natural multiplicities.

Choose \(z=X,\ \gamma<0\). Restrict the four variables to fixed small relative intervals about \(X^{1/5}\) and \(h'>0\) to a fixed small relative interval about \(GM/(\pi Y)\). At the central values \(x_0=1/2\), and at the stationary point the Poisson variable has size \((X-Yx_0)/(uv)\asymp X^{1/5}\). By taking those relative intervals sufficiently small, both physical weights and the smooth Poisson cutoff are bounded below throughout. For example, the functions may have unit plateaux around these central values. All relative widths are positive constants independent of \(X\). Consequently the set \(\mathcal I\) of inner indices has cardinality \(N_I\asymp UH^*\); there are \(\asymp V\) outer tuples on which these bounds hold simultaneously. The full outer support is contained in \(v\asymp V\). The leading amplitudes have a common phase and are nonnegative after its removal. Constants here can be obtained by choosing rational relative widths inside the specified plateaux.

For \(i\in\mathcal I\), write \(r_i=h'_i/u_i\). Their range has length \(O(H^*/U)\). Partition it into bins of width \(cV/X\) with a sufficiently small fixed \(c>0\). The number of bins is
\[
            D\ll 1+\frac{XH^*}{UV}\asymp\frac{XG}{Y}.
\]
If \(N_d\) is the occupancy of bin \(d\), Cauchy's inequality gives
\[
             \sum_d N_d^2\ \ge\ N_I^2/D\ \gg\ (UH^*)^2\,Y/(XG).           \tag{5}
\]
This counts ordered pairs, including both orders. The count of pairs with exactly equal ratios is \(O_\varepsilon(UH^*X^\varepsilon)\): given \(h'_1,u_2\), the remaining positive integers \(h'_2,u_1\) factor \(h'_1u_2\). Each product \(u_i\) has at most a divisor-function multiplicity. The ratio between the lower bound in (5) and \(UH^*\) is \(\asymp UM/X=X^{1/5}\). Thus distinct ratios still supply the asserted lower bound.

For indices in one bin,
\[
     |2\pi z(r_i-r_j)/v|\le 1/10
\]
throughout the outer support after fixing \(c\). Each outer Gram entry has magnitude \(\gg V\) in the normalization with the coefficient \(A\) extracted: on the common positive subbox its real part is bounded below by a constant per tuple, and the real part is nonnegative on the remaining support. The factor \((r_j/r_i)^{i\gamma}\) is constant in the outer sum. Even its phase angle has magnitude \(O(G(cV/X)/(H^*/U))=O(Y/X)\) on these bins. Multiplying (5) by \(A^2V^2\) proves (1). The Cauchy factor outside the Gram sum and its inner sum over \(v\) each account for one \(V\).

Regrouping the four remaining factors leaves the floor (1) in place. If \(V\ge Y\), even the diagonal in (4) prevents a power saving. If \(V\le YX^{-\eta}\) for a fixed \(\eta>0\), then \(N_I/D\asymp UM/X=M^2/(VX)\gg X^{3/5-y+\eta}\). This again removes the equal-ratio pairs from (5) at negligible cost. A diagonal saving by any fixed power requires such an \(\eta\). At the boundary \(V\asymp Y\) the diagonal is already of order \(Y^2\). Likewise, combining finitely many stationary terms within each pair changes its normalized leading Gram entry by at most \(O_J(VG^{-1}\log^{O_J(1)}X)\), using the uniform amplitude bounds in §5. At either fixed witness ordinate this is \(o(V)\).

The bound applies to the procedure that takes the magnitude of each pair's Gram entry. Pairs in different bins can contribute with different signs **before** this step. Equation (1) supplies no lower bound on the original prime sum. If a smaller cutoff assigns some coherent pairs to the off-diagonal, their reciprocal phase still has bounded size. If a larger cutoff assigns them all to the near-diagonal, their positive charge is already too large. These statements also follow directly by comparing the two ends of (2).

At \(y=17/30,\ k=1/8\) the two cutoffs required by (2) are \(71/120\) and \(67/120\), in that order. At \(y=3/5\) they coincide at \(21/40\). For a strict interior example, take \(a=1/300,\ y=57/100,\ b=7/60,\ k=1/8\). The cutoffs are \(117/200\) and \(111/200\). In the exact normalization \(X=2^{600}\) this gives \(M^2G/(Y^2(XG/Y))=2^{18}\). The certificate also enumerates actual integer ratios in a smaller stationary box with \(X=2^{35}\). It counts 16 ordered, unequal-ratio pairs in common bins and gives their first example. The finite counts illustrate (5); the asymptotic proof above gives the obstruction.

## 3. Coverage of the long-factor simplex

For each requested benchmark, the table uses \(a=\min(1/100,\theta-17/150)\) and reports the exponent in (1) after division by \(Y^2\).

| Target \(\theta\) | Long exponent \(y\) | Coherent excess \(3/5-y\) | Seven-factor size test also fails |
|---|---|---|---|
| \(23/200\) | \(341/600\) | \(19/600\) | Yes |
| \(7/60\) | \(57/100\) | \(3/100\) | Yes |
| \(2/17\) | \(728/1275\) | \(37/1275\) | Yes |
| \(3/25\) | \(43/75\) | \(2/75\) | No |

Normalize dyadic exponents to sum to 1. For the five equal exponents the largest direct smooth exponent is \(1/5\), its coordinate has physical length \(Y/X^{4/5}\), and the Poisson triangle needs \(4/5+k/2<y\). The sums of all subsets are \(i/5,\ 0\le i\le5\). Every complementary split has a side of exponent at least \(3/5\). Freezing all but two factors leaves \(r_0=3/5\), whereas the positive-length hyperbola strip needs \(r_0<(3y-1)/2\le2/5\). Together with Theorem 1 these facts exclude all four choices, even allowing every subset rather than only a prefix. The ordinate \(k=1/8\) is in the high range on the entire proposed schedule. The wide arc about \(0/1\) contains such offsets outside its central interval.

There is an independent obstruction to the size-only claim at the proposed lower endpoint. Use the \(i=6\) term, with **six Möbius factors and one smooth logarithmic factor** all of scale \(X^{1/7}\), and the other five smooth variables at 1. This is admissible with either order-six or order-seven cutoffs. Fixed relative constants put the six Möbius factors within their cutoff and the total product near \(X\). The identity sums ranges of integers carrying the Möbius weight, so these six coordinates cannot be declared smooth. With \(y<4/7\), neither \(3/7\) nor \(4/7\) belongs to the bilinear interval \([1-y,y]\), and no other subset does. The one-smooth complement is \(6/7\), the smallest possible complement to two smooth positions is still \(6/7\), and there is only one positive smooth exponent. Even the proposed size conditions for factored dispersion fail. Strict separation makes the example insensitive to the fixed dyadic constants. This argument concerns an individual box of the specified identity.

For completeness here is a constructive upper bound for **size eligibility**. Choose \(4/7<\beta<y\), with \(\beta\le3/5\), let \(l=1-\beta,\ w=2\beta-1\), and sort the exponents decreasingly. In the order-seven identity, every exponent exceeding \(w>1/7\) is smooth for sufficiently large \(X\). The threshold for \(X\) is computable from \(w-1/7\) and the fixed dyadic constants.

1. A first exponent \(x\ge\beta\) gives a smooth coordinate of physical length exponent \(y-1+x>1/7\). If \(l\le x\le\beta\), its single-factor split is bilinear.
2. Suppose \(x<l\). If the second exponent \(z\le w\), append factors to \(x\) until the sum first reaches \(l\). Its value is at most \(l+w=\beta\).
3. If \(z>w\) and \(x\ge1/6\), the two separate positions \(x,z\) are smooth. Use \(z\) for Poisson summation and \(x\) as the outer smooth factor. The latter alone has exponent \(x<1-\beta<y\). Other factors may be grouped into \(u\). This is the length and smoothness clause involving a second smooth coordinate. The pair count still has normalization (4).
4. If \(x<1/6\), the first three sum to at most \(1/2\). There must be at least three since the total is one. If their sum reaches \(l\), it gives a bilinear split. Otherwise the third is at most \(l/3\le1/7\le w\); all subsequent steps are small enough for the first crossing.

This proves Theorem 3, including the sharp infimum \(4/7\) for this size test. The last alternative permits the outer group to consist of a single smooth factor. If an additional positive smooth position is imposed, this positive size-cover statement addresses the weaker definition. The five-equal counterexample already has five positive smooth positions. The verified upper cover operates on lists with labelled Möbius and smooth inputs and returns a permutation and actual factors.

In symbols, for the two necessary scalars of (2),
\[
 \exists y,\Delta:\quad y>17/30,\ b>y/5,\quad 2(4/5)+k-2y<\Delta<1-y+k
 \quad\Longleftrightarrow\quad b>3/25.                                   \tag{6}
\]
For the reverse implication take \(y=3/5+(b-3/25)\) and the midpoint in (2). Equation (6) asserts feasibility only of the displayed scalar system. At \(y>3/5\) the original AM4 construction uses its physical factor estimates. In particular this audit does not rely on proving a new positive result from (2). [AM4, §§4 and 9](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md)

## 4. The central and low peripheral density calculations

Use the rational schedule
\[
 y=17/30+a,\quad b=17/150+a,\quad h=b/y,\quad
 \omega=a/10^{12},\quad j=4(\operatorname{den}(a)+1),\quad
 s_*=\frac{\omega}{(j+1)2^j},\quad v_0=s_*/10^5,\quad
 \lambda=v_0/10^5,\quad g=\lambda/8.                                      \tag{7}
\]
Here \(0<a\le1/100\), \(Y=X^y\), \(P_c=\lfloor X^\omega\rfloor\), \(P=\lfloor X^\lambda\rfloor\). These are test parameters. In particular \(j a\ge4,\ b-y/5=4a/5,\ 1/5<h<1/4\) and \(10^6\lambda/y<h-1/5\). The offset is \(Y|\xi|\asymp X^k\), with \(\omega-2\lambda\le k\le34/75+8\lambda\). The exponent of a candidate final saving in a conditional transfer can be set to \(\lambda/16\).

Put \(u=1-\sigma,\ c=\log_X q,\ t=\log_X T\). For \(1/2<\sigma<1\), Theorem 1.2 of Chen–Gupta–Li **version 2** bounds the number of zeros with \(\operatorname{Re}\rho\ge\sigma,\ |\operatorname{Im}\rho|\le T\), summed over characters modulo \(q\), by \((qT)^{o(1)}[(q^{7/3}T^2)^u+(qT)^{30u/13}]\). Use the ordinary total zero count at the critical line itself. The difference between the two base exponents before multiplication by \(u\) is
\[
       7c/3+2t-(30/13)(c+t)=(c-12t)/39.                                  \tag{8}
\]
Thus the second dominates for \(q\le T^{12}\). An estimate summed over different moduli still incurs the number of moduli. The theorem already sums characters at each fixed modulus. [Chen–Gupta–Li, Theorem 1.2](https://arxiv.org/html/2507.08296v2#S1.Thmtheorem2)

**Central middle strip.** Take \(T=32(X/Y)P_c\). For sufficiently large \(X\) one has \(0\le c\le\omega,\ 13/30-a\le t\le13/30-a+2\omega\). In particular \(c\le12t\). The weighted count has exponents \((7c/3+2t-1)u\) and \(((30/13)(c+t)-1)u\). Each is bounded by
\[
       -\frac{30}{13}(a-3\omega)u\le-\frac6{13}(a-3\omega).
\]
Add \(3\omega\) for the sum over \(q\le P_c\), the density \(X^\omega\) allowance and a logarithmic allowance. The result is \(\le-a/3\). Choose the density epsilon at most \(\omega\), using \(qT<X\). Partial summation of \(X^{-u}\) uses at most a logarithmic loss. At \(u=1/2\) the ordinary count summed over conductors is \(O(X^{t+2\omega}\log X)\) before weighting. It saves a fixed power.

**Regular central zeros near 1.** The AM4 constants that use \(1-y<.401\) need a second change. At the new height the logarithm of the joint conductor times height, divided by \(\log X\), is \(<217/500=.434\). Keep \(h_c=10^{-6},\ v_c=10^{-9}\). The Hurwitz growth budget still fits since \(4.45(.434)\sqrt{h_c}+2\omega<.002\). In the long repulsion budget \(2.01(.434)/(1-6v_c)<7/8\), and the prefactor \((1-6v_c)/(8\cdot .434)>1/4\). Thus the AM4 comparison with its real-zero parameter \(D\) uses \(D\ge\frac14\exp[-(7/8)u\log X]\) in the long slot. With the AM4 log-free detector count \(\exp(.10u\log X)\), use \(D^{101/100}\) in the normalization. The long decay is now
\[
       1-\frac{101}{100}\frac78-\frac1{10}=\frac{13}{800}>0 .
\]
The former power \(21/20\) fails this numerical test with the new repulsion envelope. The short decay is at least \(17/30-(101/100)(.01)-.10>0\). Both powers of \(D\) with exponent greater than 1 are sufficient for comparison with \(D\) on \(0<D\le1\). These are the new numerical budgets for the AM4 detector; its separate regularity and exceptional-character hypotheses remain part of the analytic argument. [AM4, §2](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md)

**Low peripheral offsets.** Set \(k_0=a/2\). Take the top of the long zero band as the counting height. Write \(s=1-y+k\). Here \(t\le s+\lambda,\ c\le\lambda\) for large \(X\), and \(q\le T^{12}\) throughout. The spatial two-mode bound supplies \(X^{-k/2}\) in addition to the long weight \(X^{-u}\). Before the small conductor losses the larger exponent is
\[
       \frac{30}{13}(k-a)u-\frac k2 .
\]
Its slope in \(u\) is negative. Its exact maximum over \(1/5\le u\le1/2\) is attained at \(u=1/5\) and equals \(-6a/13-k/26\). Over the enlarged \(0\le k\le a/2\) interval the maximum is \(-6a/13\). With the height and conductor losses, replace \(a-k\) by \(a-k-2\lambda>0\). Even after \(3\lambda\) additional overhead the result is at most \(-a/3\). Equation (8) treats the first density base with the same saving. The remaining factor \(X^{2v_0+4\lambda+g}\) allowed for sparse short zeros, centers and the desired saving fits inside this margin.

For \(0\le u\le1/5\), the classical near-one slope \(2.01(s+2\lambda)\) is \(<1\), giving exponent at most \(-k/2\). At the inner edge \((\omega-2\lambda)/2>2v_0+4\lambda+g\). For \(u\ge1/2\), the total-count exponent satisfies \(s+2\lambda-u-k/2\le-1/15\). The outer short-zero bulk on either offset range also has the three slacks in AM4. In particular \(2y-(5/2)(k+2\lambda)\ge2a-25\lambda\) because \(y-b=34/75\). [AM4, §5](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md)

For comparison, at \(u=1/2\) the \(30/13\) exponent equals \((17k-30a)/26\). The Ingham and \(30/13\) slopes cross at \(u=3/10\), where the two exponents coincide at \((5k-18a)/26\). A fixed positive cutoff leaves a positive residual there as \(a\downarrow0\). Taking \(k_0=a/2\) addresses the issue. Enlarging the low range to cover the whole annulus would introduce another obstruction: \(k=2/5<34/75\) gives \(1-y+k-1/2-k/2=7/10-y\ge1/10\) on the critical line for \(y\le3/5\). The five-equal obstruction in §§1–2 applies at this ordinate as well.

**Effectivity of the density input.** The source proves its fixed-modulus bound by zero detection, a fourth moment on the critical line for class II, and large values of finite character polynomials for class I. The pole of the principal character is treated separately. Imprimitive characters are accounted for by summing conductors dividing the modulus. No inverse lower bound for \(L(1,\chi)\) is required at these steps. The finite-power reduction has \(k\ll_\epsilon1\) since its polynomial lengths exceed \((qT)^\epsilon\). The proof uses the hybrid mean value inequality and Heath-Brown's double-sum estimate in its polynomial argument. The critical-line endpoint above uses only zero counting. These are the relevant inputs for effectivity, independently of the paper's prime-distribution corollaries. [Chen–Gupta–Li, §§6, 10 and 12](https://arxiv.org/html/2507.08296v2#S12)

For fixed rational \(\epsilon>0\), divisor losses can be made effective by bounding prime powers for each small prime separately. Powers of \(\log X\) fit a specified \(X^\epsilon\) beyond a computable cutoff, and the Mellin tails in the detector are bounded by Stirling decay. The large-values and moment estimates are used as analytic inputs with their implied constants. The source states its result with a subpower factor and does not supply numerical starting heights in the theorem statement. The certificate checks the exponent margins, without extracting a stand-alone computable constant from every cited moment estimate. The obstruction and its strict-threshold consequence are effective without any zero-density input or theorem of Siegel.

## 5. Stationary expansion at \(k\ge a/2\)

Fix \(J=j\) from (7). After \(x=x_0w\), the coordinate \(\zeta=\operatorname{sgn}(w-1)\sqrt{2(w-1-\log w)}\) gives a nondegenerate quadratic phase at 1. Cut off smoothly around 1. Its transformed amplitude and any fixed number of derivatives are \(O_J(1+\log X)\) uniformly in the stationary band, with the same control after logarithmic differentiation in \(m,|h'|\) following demodulation. This follows by differentiating the original dyadic weights on compact rescaled supports, where \(x_0\) is bounded above and away from zero.

For the Gaussian integral use Fourier inversion and expand the Fourier multiplier \(\exp(i t^2/(2\gamma))\) through power \(J-1\) in \(1/\gamma\). The Taylor remainder has magnitude at most \(|t|^{2J}/(J!(2G)^J)\). The \(2J\)-moment of the absolute Fourier transform is bounded by finitely many amplitude seminorms (for instance \(2J+2\) derivatives suffice). After the Gaussian prefactor this gives \(J\) smooth amplitudes of orders \(G^{-1/2-r},\ 0\le r<J\), and an effective \(O_J((1+\log X)G^{-1/2-J})\) remainder. Away from 1 integrate by parts arbitrarily often.

There are \(O(1+GM/Y)\) stationary frequencies per \(m\) in the congruence class. Summing the remainder costs
\[
   \ll_{J,\epsilon} X^\epsilon(1+\log X)
             [Y G^{-1/2-J}+M G^{1/2-J}].
\]
The first term keeps the possible isolated frequency. Off-band integrals, including zero frequency, admit the corresponding bound with arbitrarily large inverse powers by integration by parts in (3). With \(M,Y\ll X,\ G\ge X^{a/2}/10,\ Ja\ge4\), the larger upper exponent before losses is at most \(-1+a/4\). This leaves room for \(O_a(X^{-1/4})\). A fixed \(J=20\) suffices on the five-equal box when \(k\ge1/16\), but a fixed \(J\) does not give this conclusion uniformly as \(a\downarrow0\) at \(k=a/2\).

For a cell which supplies length \(B\ge X^{a/2}\), \(X^{a/8}\le F\le X\), and derivative variation \(X^\eta\) with \(\eta\le a/100\), let \(L_B=\log_X B\), \(f=\log_X F\). The three numerator exponents in the normalized explicit derivative test are bounded by
\[
 \eta-L_B\le-a/3,\qquad f+\eta-jL_B\le-9/10,\qquad -f+\eta\le-a/10 .
\]
Here \(jL_B\ge2\). Multiplying by the powers \(2/2^j,\ 1/(2^j-2),\ 2/2^j\), respectively, gives strict computable savings for these cells. The test also holds on shorter subintervals after multiplying by their length, since the relevant length powers are nonnegative for \(j\ge3\). In particular, the change \(k_0=a/2\) does permit \(G\)-dependent derivative bounds with a positive exponent. Increasing \(J\) controls the expansion error. Increasing \(j\) does not supply oscillation for the leading coherent pairs in (5). [Arias de Reyna, inequality (2)](https://arxiv.org/html/2407.02094v1#S1.E2)

## 6. Short-window and finite transfer certificates

Let \(p=\lambda/y\). In base \(Y\) exponents one has \(h>1/5+10^6p\). AM4's short-window proof uses these relative exponents, so the change of the proposed long scale leaves its finite inequalities applicable. The certificate includes the Type II, one- or two-smooth, and signed covariance cells, the quadruple grouping and both triple branches. In the occupied triple let \(F=f_1+f_2+f_3\). If the mass fails to save a power, the variance, reflection and residual-height inequalities imply
\[
 2F\ge3h-465p,\qquad
 6F\le3\tau-1+85p,\qquad \tau\le4/3-2h+45p .
\]
They give \(15h\le3+1615p\), impossible under the stated strict margin. In the full unperturbed closed system with \(h\ge1/5\), the unique common failure point is
\[
 p=0,\quad h=1/5,\quad \tau=14/15,\quad m_i=1/3,\quad f_i=1/10,\quad R=2/5 .
\]
The full perturbed failure cell with \(h\ge1/5+10^6p\) has the same sole point. In each case a strictly positive dependence among the affine residuals forces all inequalities to be equalities, and a full-rank subsystem fixes the point. These are common-level exponent tests. They do not imply that actual prime sums attain the point. [AM4, §§6–7 and 9](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md)

The standalone Lean package defines `Nat.Prime` by divisibility, proves its equivalence with the finite divisor test, and counts exceptions to the predicate
\[
           \exists p,q:\mathbb N,\quad
           \operatorname{Nat.Prime}(p)\land\operatorname{Nat.Prime}(q)\land p+q=n .
\]
The finite transfer is conditional. An `ArcBlock` specifies the central lower bound, the signed annular lower bound, the cost of higher prime powers, arithmetic discards and far-arc energy. On a retained exception the genuine prime-pair mass vanishes. The block assumptions imply that the far coefficient has magnitude at least the block gap. Squaring and summing charges the exception to the energy. Explicitly \(E(z,l)S\le(D_0+A_0)l\) for one such block, where \(D_0,A_0\) bound the scaled discard and energy costs. If all local lengths are at most \(U_0\), tiling gives \(E(X,H)S\le(D_0+A_0)(H+U_0)\), including the final overshoot. The rational-floor version clears denominators, and the ordered-field version permits general real target and saving scales with specified floor bounds. The signed annular bound at the requested scales is the missing analytic input. [Finite transfer](../../lean/Sub325FactoredDualShort1Plus1/Sub325FactoredDualShort1Plus1/Transfer.lean)

## 7. Reproduction and interpretation

The [Fraction verifier](sub325_factored_dual_lab.py) intersects every full-rank choice of active facets and filters by all inequalities. Its [certificate](results.json) records every accepted vertex, its active row indices and the maximizing point for each budget. The size eligibility cells project the exhaustive list proof of §3. The low-density tests use both endpoints of the independent \(u\) interval, since the exponent is affine in \(u\) at fixed parameters and affine in the other parameters at fixed \(u\). The nonempty quintuple break-even intersection over \(17/30\le y\le3/5,\ 0\le k\le1/2\) consists of the segment \(y=3/5,\ \Delta=k+2/5\). Both inequalities in (2) are equalities there. Its interior in the two strict inequalities is empty.

The certificate records 19 closed cells, 259 vertex occurrences and 1,684 active-facet incidences. It enumerates all 32 subsets of the five-factor witness and all 128 subsets of the seven-factor witness, counting labelled subsets. The sample at \(\theta=1\) tests the specific schedule (7) capped at \(a=1/100\); changing the block scale is possible for larger targets. The JSON field `unconditional_goldbach_threshold` is `null`.

The [Lean library](../../lean/Sub325FactoredDualShort1Plus1/Sub325FactoredDualShort1Plus1.lean) checks the factor-list construction, the refutation of the four estimates, the finite bin inequality, the exponent projections, the density schedules, the short-window elimination and the finite transfer. The analytic stationary integrals are handled in §§1–2 and 5. The density theorem is an external source in §4. Neither enters Lean as a new axiom. The [axiom audit](../../lean/Sub325FactoredDualShort1Plus1/VerifyAxioms.lean) references every public named library theorem.

Run the first command in this manuscript's directory and the other three in the standalone package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub325_factored_dual_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub325FactoredDualShort1Plus1
~~~


All four commands exited successfully with the stated limit. The transitive audit of all 78 public named theorems returned exactly `propext`, `Classical.choice` and `Quot.sound`. The manifest contains an empty external-package list.
