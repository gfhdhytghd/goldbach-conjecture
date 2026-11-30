# AE4. A common Buchstab minorant below 9/16

Put
\[
 s_0=337/600,\qquad \delta=77/625,\qquad
 c_*=474729883/100000000000.
\]
Here \(9/16-s_0=1/1200\), \(s_0-5/9=11/1800\), and \(2s_0-1-\delta=1/7500\).
Take \(H=\lfloor X^\theta\rfloor\), \(I=[X/2-H,X/2+H]\cap\mathbb Z\), \(x=\max I\), \(W=|I|\), \(L=\log x\), and \(V_I(\beta)=\sum_{k\in I}e(k\beta)\), where \(e(t)=\exp(2\pi i t)\).

**Common-arc theorem.** For each fixed \(s_0\le\theta<1\) there is a single explicit signed weight \(\rho\le(\log k)1_{\mathbb P}(k)1_I(k)\). For every fixed \(B,B',K>0\), on \(q\le L^B\), \((a,q)=1\), \(|\beta|\le L^{B'}/W\), it satisfies
\[
 S_\rho(a/q+\beta)=c_*\,\frac{\mu(q)}{\varphi(q)}V_I(\beta)+O(WL^{-K}).
\]
For every fixed \(J>0\) one can choose \(B,B'\) so that the complementary supremum is \(O(WL^{-J})\). The constants may depend on the displayed fixed parameters. The arithmetic weight is independent of the frequency and requested precision.

**Conditional binary theorem.** Suppose the raw von Mangoldt sum on the same interval has the displayed major-arc approximation with coefficient one for all fixed logarithmic parameters. For each fixed \(s_0\le\theta\le17/30\) and \(A>0\), all but \(O_{A,\theta}(H(\log X)^{-A})\) even integers \(X<N\le X+H\) have \(\gg_\theta H/(\log X)^2\) ordered representations by two genuine primes with \(|p_i-N/2|\le H\). This includes \(\theta=9/16\). Section 5 gives sufficient character-density hypotheses.

**Historical scope.** Baker and Harman mention \(9/16\) immediately after Theorem 1.1 on printed p. 763. Their theorem concerns *every sufficiently large odd integer and three primes*. MMS subsequently proved that conclusion for \(\theta>11/20\). The common-arc weight and the conditional binary statement above address different analytic assertions. [Baker–Harman, Theorem 1.1](https://doi.org/10.1098/rsta.1998.0184) · [MMS, Theorem 1.1](https://arxiv.org/pdf/1610.02017#page=1)

## 1. The signed weight

Let \(z=\lceil x^\delta\rceil\), \(y=\lfloor\sqrt x\rfloor+1\), and let \(\psi(h,t)\) indicate that \(h\) has no prime divisor strictly smaller than \(t\), with \(\psi(1,t)=1\). All letters used as sieve divisors are primes. For \(y\le k\le x\), least-prime counting twice gives
\[
 1_{\mathbb P}(k)=\psi(k,z)-\sum_{z\le p<y,\ p\mid k}\psi(k/p,z)
       +\sum_{z\le q<p<y,\ pq\mid k}\psi(h,q),\qquad h=k/(pq).
\]
Apply this formula when \(z\le y\), and use zero outside its domain. On the last positive term select an outer leaf by \(a=\log_x p,b=\log_x q\). All exponent rectangles have integer endpoints divided by 60000. Use half-open intervals for the weight and closed boxes for tests. The quadtree starts at \([7392,7392+32768)^2\) in integer units.

| Leaf | Contribution in place of \(\psi(h,q)\) |
|---|---|
| Outside or plain | Zero. |
| Direct | The full sift \(\psi(h,q)\). |
| Expanded | \(\psi(h,z)-\sum_{z\le r<q,\ r\mid h}\psi(h/r,z)\), plus the terms \(\psi(h/(rv),v)\) for \(z\le v<r<q,rv\mid h\) when the positive tail slab for \(r\) carries a five-factor witness. |
| Recovered | For composite \(h\) with \(\psi(h,q)=1\), put \(r=P^-(h)\). Keep one on an ordinary or sift-certified slab. On a five-factor slab require \(h/r\) composite as well. Keep zero elsewhere. |

The two extra Buchstab applications in an expanded leaf recover the exact sift if all positive \((r,v)\) terms are included. Each implemented replacement is therefore a lower bound, including on prime powers. Write \(w_x\) for the resulting integer weight. It equals one on primes in its defining range and is nonpositive on composites. Every nonzero term is \(z\)-rough, so \(|w_x|\ll_\delta 1\). The five-factor pieces on recovered leaves use the actual least divisor \(v=P^-(h/r)\). [Arithmetic identity and pointwise proof](../../lean/DeepBuchstabMinorant1Plus1/DeepBuchstabMinorant1Plus1/Goldbach.lean)

## 2. Two arc estimates for the same sift

Work in normalized length exponents. Use a fixed internal \(s<\theta\), arbitrarily close to \(s_0\), and put \(\tau=1-s, T=x^\tau\). All certificate tests are *strict* at \(s_0\). Finitely many closed-box inequalities, the strict base inequalities, and continuity permit this choice also at \(\theta=s_0\). Dyadic subpartition and polylogarithmic moduli change exponents by \(o(1)\).

On the far arcs take Dirichlet denominators \(L^{5A_0}<q\le Q=W^2x^{-1}L^{-5A_0}\). A free last variable gives a Type I estimate if the other variables together have exponent \(<s\). A divisor-bounded convolution gives a Type II estimate if a subproduct has exponent in \((\tau,s)\). These are the length tests in MMS Lemmas 5.4–5.5. Their proofs by partial summation also allow sharp product intervals. [MMS, §5.2](https://arxiv.org/pdf/1610.02017#page=17)

For the narrow arcs use the following trilinear tests on \((m,n,l)\) with \(m+n+l=1\). The \(l\)-polynomial contains an untwisted prime polynomial. Define \(\gamma(s)=\min(4s-2,(20s-9)/11,(72s-37)/11)\). Use either
\[
 |m-n|<2s-1,\quad l<\gamma(s),
\]
or all of
\[
\begin{split}
 &m>\tau\ \lor\ n>\tau\ \lor\ (20\tau<9\ \land\ 7l<7-12\tau),\\
 &U(m,n,l),\quad U(n,m,l),\\
 U(m,n,l):\quad &n>\tau\ \lor\ [3n>2\tau\ \land\
 (4m+n<4s\ \lor\ 5m<6s-1\ \lor\ 12m+n+4l<12s)].
\end{split}
\]
The first test is Baker–Harman–Pintz Theorem 4. For the second, in both-short Case 2 of their Lemma 4 the bound before specialization is \((qT)^{3/4}x^{1/16}R^{7/16}+qTx^{1/20}\), where \(R=x^l\). In mixed Case 3 the bounds are \((qT)^{1/4}M^{1/2}N^{1/8}R^{1/2}\) and \((qT)^{1/2}M^{1/2}\min(N^{1/8},N^{1/24}R^{1/6})\). Taking the smaller factor or a geometric mean yields the displayed tests. A length exceeding \(qT\) forces its large-values class long. In both-long Case 1 the small supremum of the third polynomial supplies the log saving. Translation twists the first two coefficient sequences by phases. For the distinguished prime the required supremum is tested at the original heights. [Baker–Harman–Pintz, Theorem 4 and proof of Lemma 4, printed pp. 11–19](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf#page=25)

**Free integer.** For a genuine convolution \(A*B*1\) with exponents \(m,n\) on the two weighted groups, a sufficient narrow test is
\[
 6\max(m,\tau)+3\max(2n,\tau)+4\tau<6. \tag{1}
\]
Take a smooth dyadic cutoff on the free integer, identically one on all product ranges. Its Mellin representation has the principal pole subtracted as in MMS Lemma 5.8. The reflected remainder is a convolution in height of the Dirichlet \(L\)-function with a rapidly decaying Mellin kernel. On the translated interval of length \(O(T)\) at height \(O(T^2)\), Hölder with powers \(2,4,4\) bounds the integral by
\[
 x^{o(1)}(M+T)^{1/2}(N^2+T)^{1/4}T^{1/3+o(1)}.
\]
The second mean value is applied to the polynomial \(B^2\). The last factor is Jutila's shifted fourth moment as used in the proof of Harman's Lemma 7. Fixed log and divisor losses are absorbed by the strict slack. For the Mellin convolution, truncate shifts at \(T\) using any sufficiently high fixed number of derivatives and a polynomial bound on \(L\) for the tail. Shifts inside that range still have starting height \(O(T^2)\). The pole multiplier is independent of the test interval. The one-weight Type I estimate follows from MMS Lemmas 5.8–5.9. [Harman, proof of Lemma 7](https://pure.royalholloway.ac.uk/ws/files/26615648/BeattyprimesinshortsMathematikav2.pdf#page=14) · [MMS, Lemmas 5.7–5.9](https://arxiv.org/pdf/1610.02017#page=19)

**Microscopic sift with a long prefix.** Put \(w_0=\exp(L^{9/10})\). MMS Lemma 5.2 as stated assumes a weighted prefix \(\le x^{\theta-2\epsilon}\). Here is the additional estimate needed for longer prefixes. Replace \(\psi(v,w_0)\) by the sum of \(\mu(j)\) over squarefree \(j\mid v\), with primes \(<w_0\) and \(j<x^\epsilon\). A discrepancy implies that the full product integer has a squarefree smooth divisor in \([x^\epsilon,x^\epsilon w_0]\), by multiplying primes of an omitted divisor until crossing. On any interval of length \(Y\gg x^\theta\) at height comparable to \(x\), the number of such integers is at most
\[
 Y e^{-\epsilon L/\log w_0}\prod_{p<w_0}(1+p^{-1+1/\log w_0})+O(x^\epsilon w_0)
 \ll_D Y L^{-D}.
\]
The product costs a fixed power of \(L\) by Mertens' bound. Choose \(\epsilon<\theta/2\). Each integer's total discrepancy, including the divisor-bounded prefix and the choices of its factors, is \(O(\tau_0(k)^C)\), where \(\tau_0\) is the divisor function and \(C\) is fixed. Cauchy–Schwarz and Shiu's theorem at modulus one bound its sum by \(O_D(YL^{-D})\) for every \(D\). This also applies to smoothed sums by absolute values. It places no upper bound on the length of the weighted prefix. The truncated divisor polynomial can now be attached to either weighted group with an exponent cost \(\epsilon\). [MMS, Lemma 5.2](https://arxiv.org/pdf/1610.02017#page=13) · [Shiu, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

**Witnesses.** An ordinary witness records a far mask and two disjoint narrow masks. Complements use the exact sum of exponents. For an ordinary sifted residual with macroscopic threshold, resolve it into its bounded number of prime factors. This legitimates the narrow small-prime-polynomial condition even when the small group consists of the entire residual.

* In a microscopic-sift witness apply the exact identity \(\psi(v,t)=\psi(v,w_0)-\sum_{w_0\le u<t,\ u\mid v}\psi(v/u,u)\). Fix a balanced subset \(F\) of the original explicit factors. The far estimate on the original macroscopic sift follows by keeping \(F\) intact. For the narrow free term use Type I or (1) after the preceding replacement. On **all** signed corrections take the prime \(u\) as the distinguished factor and the other groups of exponents \(f,1-f-\log_x u\). The certificate covers \([0,\log_x t]\) by four closed slabs and checks the trilinear narrow test on each. Only the first term uses (1).
* In a steered sift the far proof either keeps a balanced explicit subset or uses a total initial prefix of exponent \(<s\) and a cutoff \(t\) of exponent \(t_0<2s-1\). In the latter case expand down to \(w_0\) and stop upon the first prefix crossing \(\tau+\eta\), where \(\eta>0\) is small. A prefix already above that threshold is balanced. A newly crossed prefix lies below \(\tau+\eta+t_0<s\). The remaining unstopped free terms are Type I. For the narrow proof keep one original prime of exponent \(r<\gamma(s)\) fixed. Start with the other explicit factors of exponent \(g\), with \(g+r/2<s\). Stop when their exponent plus selected small prime exponents first reaches \(\tau+\eta-r/2\), including an immediate stop. At a stop the enlarged exponent \(g'\) has \(\tau<g'+r/2<s\), hence the parallel trilinear test applies. Before a stop \(g'<\tau+\eta\). The free term with the fixed prime satisfies (1), checked at \((\tau,r)\) with room for \(\eta,\epsilon\). These are two proofs of estimates for the *identical* original signed sift.
* Ordinary base tags use a total prefix of exponent at most \(1/2+o(1)\) and threshold \(x^\delta\). In the ordered squarefree divisor expansion stop on selecting the next prime of dyadic size \(P\) when the previous prefix length times \(\sqrt P\) crosses \(x^{(1-\delta)/2}\). The failed preceding test bounds unstopped total prefixes by \(x^{1/2+o(1)}\). At a stop the two other group lengths satisfy \(|m-n|\le\delta+o(1)\), and their maximum is in the far interval. Indeed the crossed quantity is at most \(x^{(1+\delta)/2+o(1)}\), including on the first selection. Both \(\delta<2s-1\) and \(\delta<\gamma(s)\) are strict. This is the base construction used for the first two signed terms and for short initial or negative prefixes.

For each stopping rule summing all alternating continuations after a stop leaves a residual sifted at the crossed prime. An unstopped prefix contributes a microscopic sift. Decisions use the dyadic bin representatives, so they depend only on the selected products and bin sizes. There are at most \(O(L^{1/10})\) selected primes, giving a total exponent perturbation \(o(1)\). Earlier selected primes can be aggregated into a divisor coefficient because their product determines their descending order. Only the crossing bin, original explicit bins and the bin of the upper cutoff require boundary order comparisons. Subdivide once at the finite tree endpoints. Comparisons across distinct bins are fixed. Within each shared marked bin record the number of primes in each group and symmetrize their labels. On squarefree integers the fraction of admissible orders is a constant in \([0,1]\) depending only on these counts and the assigned roles. In particular one can distinguish any of the bin primes and average to represent the least one. This leaves the distinguished prime polynomial untwisted. There are a fixed number of marked bins, hence only logarithmically many parameters to fixed powers. Divisor choices with a fixed number of aggregate groups have divisor-power multiplicity. Repeated primes \(p\ge w_0\) occur on \(O(Y/w_0+\sqrt x)\) integers by summing \(Y/p^2+1\). Cauchy–Schwarz with Shiu then absorbs their divisor weights. Thus removing or reinstating the mutual squarefree restrictions costs arbitrary logarithmic savings. These arguments give the required separated products on both intervals without replacing a macroscopic rough integer by a free integer. [MMS, proof of Lemma 5.3](https://arxiv.org/pdf/1610.02017#page=14)

For a concrete negative slab the explicit box is \([17568,17632],[10848,10912],[10878,10912]\) in grid units, with threshold \(z\). Its total prefix is at least \(6549/10000>s_0\). Mask 3 keeps \(pq\) balanced and uses it as the first fourth-moment group. The second group contains \(r\). Their upper grid lengths are 28544 and 10912, respectively. Code 4147 also certifies the four signed correction slabs. Enumerating all 4096 ordinary codes on this same closed box gives no admissible partition. [Kernel witness](../../lean/DeepBuchstabMinorant1Plus1/DeepBuchstabMinorant1Plus1/Polytope.lean)

## 3. Density certificate

Write \(c=1-a-b\). Only \(\delta\le b\le a\le1/2,\ c\ge b\) can contribute a pair with a nonunit rough residual. A unit residual in the original pair forces both primes within \(O(1+Y/\sqrt x)\) of \(\sqrt x\), giving \(O((1+Y/\sqrt x)^2)\) possibilities. In an expanded leaf either \(2(a_1+b_1)<1\) or \(a_1+3b_1<1\), excluding a unit residual in the four-prime tail near \(x\). Subscripts 0 and 1 denote lower and upper endpoints. In composite-recovery slabs the last factor after the least divisor is at least that divisor.

Use the trailing reference interval \([x-Y,x]\), where \(Y=x\exp(-3\sqrt L)\). Use the translate and rescale of a fixed smooth nonnegative bump supported in the interior of this interval. Ordered prime tuples of exponents bounded below by \(\delta\) give the normalized measure \(\prod_i da_i/a_i\) on the independent factors and \(1/(1-\sum a_i)\) on the last one. For fixed earlier primes, the last prime has relative interval length \(\asymp Y/x\) at a scale \(u\gg x^\delta\). Tile by intervals of length \(u^{3/4}\), use the prime number theorem with its short-interval error, and bound partial boundary blocks by their length. The boundary error relative to the full last interval is \(O(u^{-1/4}x/Y)\). Partial summation accounts for the smooth reference weight. Summing reciprocal divisor weights costs powers of \(L\). Inner and outer rectangle approximations handle the finitely many order and tree faces of measure zero. [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552#page=3)

The full rough residual of exponent \(c\) at threshold \(b\) contributes \(\omega(c/b)/b\), where \(\omega\) is Buchstab's function. This follows by separating its least prime, or from \((u\omega(u))'=\omega(u-1)\). On \([1,2]\) use \(\omega(u)=1/u\). To see that \(1/2\le\omega(u)\le4/7\) for \(u\ge2\), use \(\omega(u)=(1+\log(u-1))/u\) on \([2,3]\) and integrate the delay equation on successive unit intervals. For the upper inequality on \([2,3]\) the minimum of \(4v-3-7\log v\) is positive at \(v=7/4\), as seen by truncating the exponential series for \(e^{4/7}\) after its cubic term. Also \(\omega(u)\le1-1/u\) for \(u\ge2\), using \(\log(u-1)\le u-2\) up to 3 and \(4/7\) thereafter. For every \(u\ge1\), the prime residual alone gives \(\omega(u)\ge 1/u\).

The following are outward bounds computed separately on each closed outer cell. The common factor is cell area divided by \(a_0 b_0\).

* A plain leaf charges the largest applicable bound for \(\omega(c/b)/b\), using \(1/c_0\) in the prime range and \(\min(4/7,1-b_0/c_1)/b_0\) in the rough range. A direct leaf costs zero.
* In an expanded leaf the omitted integrand, after the common factors, is \(\omega((c-r-v)/v)/(rv^2)\) for \(\delta\le v<r<b\) and \(c-r-v\ge v\). Thus \(r\le u=\max(\delta,\min(b_1,c_1-2\delta))\). Each retained slab checks the five-factor mask over the entire \((r,v)\) rectangle. On an omitted \(l\le r\le t\) charge \(\Phi(t)-\Phi(l)\), where \(\Phi(r)=(r-\delta)^2/(2r\delta^2)\). The integral in \(v\) is bounded by \((r-\delta)/(r^2\delta)\le\Phi'(r)\). If \(c_0\ge4t\), multiply this difference by \(4/7\).
* A recovered leaf initially charges \(1/c_0\) for the prime residual. For a rejected least-prime slab \([l,t]\) its remaining integrand is \(\omega((c-r)/r)/r^2\). Bound its numerator by the maximum of \(t/(c_0-t)\) if \(c_0\le3t\), and \(4/7\) if \(c_1\ge3l\). Multiply by \(1/l-1/t\). A five-factor slab that recovers every composite subresidual charges only the prime bound \(t/(c_0-t)\). The additional factor ranges from \(l\) to \((c_1-l)/2\), rounded outward. Fully recovered slabs cost zero.
* There is a second upper bound for the same recovered leaf. Subtract a lower bound for fully recovered slabs from the plain charge. Intersect each such slab with \([b_1,c_0/2]\), rounding *inwards* to grid units. For a nonempty intersection \([l,t]\), a lower credit per unit area is \((1/l-1/t)\max(1/2,l/(c_1-l))/(a_1 b_1)\). Take the smaller of the two independently valid upper bounds.
* The final outer area is clipped to the simplex. In integer grid coordinates, put \(d=D-a-2b\), \(D=60000\), \(w\) the cell side and \(v=\min(w,D/2-a)\) truncated below at zero. Four times the area inside \(a'\le D/2,\ a'+2b'\le D\) is \(d_+^2-(d-v)_+^2-(d-2w)_+^2+(d-v-2w)_+^2\), by integrating a linear cross section. On diagonal cells also take the minimum with \(2w^2\) for the ordering constraint. Every loss bound above is uniform per unit area at actual outer points. Charges are rounded up, credits down, before the area correction. The last rounding is upwards.

The machine-readable tree has 9,522 internal splits and 28,567 leaves. Its 66,590 witnesses include 620 microscopic free terms using (1), 777 steered sifts, and 41,854 five-factor witnesses. The accepted full charge is
\[
 \frac{990505402340}{10^{12}},\qquad
 1-\text{charge}=\frac{474729883}{50000000000}=2c_*>0.
\]
The endpoint is a sufficient certificate. Two lower searches use the same outward leaf calculation. At \(s=14/25\), minimum side 32, inner step 60 and cutoff 7184 give upper loss \(1.081339271569\). At \(s=11111/20000=5/9-1/180000\), minimum side 64, inner step 96 and cutoff 6656 give \(1.329405019135\). Both values are before compaction, with penalty 650000. The two meshes leave no certified positive margin. They set no lower bound on the possible exponents of other meshes or decompositions. [Complete integer certificate](results.json) · [Independent replay and search](centered_minorant_frontier_lab.py) · [Kernel-checked root](../../lean/DeepBuchstabMinorant1Plus1/DeepBuchstabMinorant1Plus1/Certificate.lean)

## 4. The common coefficient and the minor-arc supremum

Let \(g_1\) be a fixed nonnegative bump rescaled to the reference interval, with integral \(\asymp Y\), and take \(C_x=\sum w_x(k)g_1(k)/\int g_1\). The preceding integral bounds give \(\liminf L C_x\ge2c_*\). All arc estimates compare with this *actual* mean. They do not require a rate of convergence of the Buchstab integrals.

For completeness, on \(q\le L^B\), \(|\beta|\le xW^{-2}L^{B_1}\) smooth the short interval indicator at its ends on length \(WL^{-K_1}\). Boundedness of \(w_x\) pays for the edges. The Mellin transform of \(g(u)e(\beta u)\) on the half-line has size \(O(W/\sqrt x)\). After centering at \(-2\pi\beta x\), integration by parts truncates the ordinate interval at length \(T=x^{1-s}\) to arbitrary power accuracy because \(T\) exceeds \((x/W)L^{O(K_1+B_1)}\) by a fixed power. Its center has size \(O(T^2)\). Use the same decomposition for \(g_1,\beta=0\). [MMS, Lemmas 5.7–5.11](https://arxiv.org/pdf/1610.02017#page=19)

For the trilinear terms, the distinguished prime at length \(P\ge w_0/2\) has supremum \(\ll_K P^{1/2}L^{-K}\) for nonprincipal characters at the relevant heights and for the principal character above \(T_0=\exp(\sqrt L)\). This is the prime-polynomial estimate in MMS (5.6) and its principal-character counterpart. Differencing endpoint sums covers partial intervals. The principal pole there contributes \(O(P^{1/2}/(1+|t|))\) away from zero. The other factors of its group have trivial bounds with logarithmic losses. To pass from well-spaced values to integrals at constant cost, take one supremum per unit interval and split those intervals into three residue classes. The resulting contribution is \(O_K(WL^{-K})\). On the principal low strip replace \(u^{-1/2+it}\) inside the Mellin transform by \(x^{-1/2+it}\). After the polynomial and height bounds the error is \(O(W(W/x)T_0^2 L^{O(1)})\). The reference interval has \((Y/x)T_0^2=\exp(-\sqrt L)\). Thus each remaining multiplier of \(\int g(u)e(\beta u)du\) is interval-independent. The corresponding free terms have their interval-independent pole from §2. [MMS, proof of Lemma 5.11](https://arxiv.org/pdf/1610.02017#page=23)

Comparison with \(g_1\) identifies the total principal coefficient up to arbitrary log precision. The original weight vanishes off the units modulo \(q\), because \(z>L^B\) for large \(x\). Character orthogonality on the units gives \(\mu(q)/\varphi(q)\) times \(C_xV_I(\beta)\) for the short sum with weight \(w_x\). Replacing the sharp integral by the integer sum costs \(O(1+W|\beta|)\), negligible on this range. For \(L^{B'}/W<|\beta|\le1/(qQ)\) use \(|V_I(\beta)|\ll1/|\beta|\). Every remaining frequency has a Dirichlet approximation in either that small-denominator band, a logarithmic major arc, or the far range of §2.

For all sufficiently large \(x\), set \(\rho=(c_*/C_x)w_x1_I\). Set it to zero whenever the scale is nonpositive or exceeds \(\log(\min I)\). The density bound makes this convention inactive eventually. It gives the claimed pointwise prime bound everywhere. Scaling costs at most one extra log power and fixes the major coefficient at exactly \(c_*\).

## 5. Conditional centered Goldbach

Take the raw factor \(F=\sum_{k\in I}\Lambda(k)e(k\alpha)\). The Fourier coefficients of \(1_{\mathfrak m}FS_\rho\) have total square norm \(\ll W^3 L^{2-2J}\) by Bessel and Parseval. On the major arcs multiply the two given models. Extending each \(V_I^2\) integral to the full circle costs \(O(WL^{-B'})\) before summing its arithmetic coefficients. The absolute sum of these coefficients up to \(q\le L^B\) is polylogarithmic in \(L^B\), or bounded trivially by a fixed power of \(L^B\). Choosing \(B'\) after \(B\) absorbs this factor. The main term is \(c_*(1_I*1_I)(N)\mathfrak S(N)\), where
\[
 \mathfrak S(N)=\sum_{q\ge1}\mu(q)^2c_q(N)/\varphi(q)^2
 =2\prod_{p>2}(1-(p-1)^{-2})
      \prod_{p\mid N,\ p>2}\frac{p-1}{p-2}
 \quad(N\text{ even}).
\]
Here \(c_q\) is a Ramanujan sum. The overlap is \(\gg H\) throughout the output window. The product is bounded below by a positive constant.

For the truncation at \(P=L^B\), use \(|c_q(N)|\le (q,N)\) for squarefree \(q\) and \(\varphi(q)^{-2}\ll_\eta q^{-2+\eta}\). Summing first over multiples of \(d\mid N\) bounds the tail by
\[
 O_\eta\!\left(\sum_{d\mid N}d^{-1+\eta}
                      \min\{1,(P/d)^{-1+\eta}\}\right),\qquad 0<\eta<1/2.
\]
Divisors \(d>H^{1/4}\) give \(O(H^{-(1-\eta)/4}X^{o(1)})\) pointwise. Each smaller one costs at most \(P^{-1+\eta}\). Their squared count over the *actual short output interval* is \(O(H\log^3 X)\) by summing \(H/[d,e]+1\) over \(d,e\le H^{1/4}\) and grouping by gcd. This proves an arbitrary log saving in mean square for the tail after increasing \(B\). The major model errors also allow arbitrary precision. Squaring and applying Chebyshev yields the exceptional count in the theorem.

The minorant is signed, so the lower comparison uses the nonnegative raw factor. Proper powers on the raw side cost at most \(O(\sqrt X L^3)=o(H)\) at a single output, by counting bases and exponents and using \(|\rho|\ll L\). A remaining positive contribution uses two primes and costs \(O(L^2)\) per ordered pair. Both summands in \(I\) are at most \(N/2+H\), so reflection gives both lower bounds. To obtain the integer coefficient used in Lean, strip the proper powers and replace the surviving raw logarithm by \(\log x\) at an additional absolute error of \(O(W^2 L/x)\). Division by the common positive normalization \((c_*/C_x)\log x\) and rounding of the main term preserve the log-saving exceptional bound.

One sufficient raw input is a **Dirichlet-character** zero-density bound, uniform over primitive conductors \(q\le L^B\), with exponent \(A<1/(1-\theta)\) and the usual near-one control. In more detail choose \(1-\theta<\eta<\min(1/A,1/2)\) and truncate the explicit formula at \(T=X^\eta\). Its remainder \(O(XL^{O(1)}/T)\) saves a power. A zero of real part \(\sigma\) costs \(O(WX^{\sigma-1})\) after differencing endpoints. For \(1/2\le\sigma\le\sigma_1<1\) a bound \((qT)^{A(1-\sigma)+o(1)}\) suffices. Near one use the classical log-factor estimate with exponent \(2/\sigma\), choosing \(\sigma_1>2\eta\), and the Vinogradov–Korobov region, with Siegel's bound for a possible exceptional real zero. This saves arbitrary log powers for these moduli and permits ineffective constants. The resulting prefix estimate gives the raw major model by Abel summation. The character-family Density Hypothesis gives the interior input with \(A=2\). At \(9/16\) the threshold is \(16/7\). A zeta-only density bound supplies no corresponding uniformity for nonprincipal characters. [Classical character-density estimate, Jutila (1.1)](https://www.acadsci.fi/mathematica/1972/no520pp01-13.pdf) · [Chen–Gupta–Li, character zero-density estimates and zero-free region](https://arxiv.org/pdf/2507.08296)

## 6. Unequal windows and the scope of the obstruction

Let \(h=H_1\le k=H_2\). With integer center \(X/2\) and displacement \(0\le d=N-X\le h\), the exact overlap count is
\[
 2h+1-(d-(k-h))_+.
\]
Indeed the first centered offset lies in \([-h,h]\cap[d-k,d+k]\). For an odd \(X\), endpoint rounding changes the count by at most one. Both summands satisfy \(|p_i-N/2|\le3h/2\), regardless of \(k\). The main amplitude has order \(h\), giving an exceptional-set energy scale \(h^3\). If the short minorant has minor-arc supremum \(\ll h L^{-J}\), the direct global Bessel calculation gives
\[
 \sum_{X<N\le X+h}|r_{\mathfrak m}(N)|^2
 \le \int_{\mathfrak m}|S_\rho F_2|^2
 \ll h^2 k L^{2-2J}.
\]
Its *upper bound divided by the budget* is \((k/h)L^{2-2J}\). A polynomial width gap overwhelms every fixed log saving in this bound. Even granting the needed major approximation, this particular estimate cannot close the proof. A major-arc estimate stated only out to \(L^{B'}/k\) also has a narrower frequency range than one out to \(L^{B'}/h\). [Exact overlap and norm calculation](../../lean/DeepBuchstabMinorant1Plus1/DeepBuchstabMinorant1Plus1/Packet.lean) · [Finite localized Bessel inequality](../../lean/DeepBuchstabMinorant1Plus1/DeepBuchstabMinorant1Plus1/Bessel.lean)

**Sharpness with a free Fourier mask, even for bounded physical inputs.** Fix integers \(h\ge1,d\ge0\), \(D_0=2^d\), \(M=D_0^2\), \(K=2M\), \(b=2h\). Work on the cyclic group of order \(Kb\), with unnormalized forward transform and normalized inverse. Construct Rudin–Shapiro sign words by \((P_0,Q_0)=(1,1)\), \((P_{j+1},Q_{j+1})=(P_j+z^{2^j}Q_j,P_j-z^{2^j}Q_j)\). Write \(P=P_{2d}\). The parallelogram identity gives \(|P_j(z)|^2+|Q_j(z)|^2=2\cdot2^j\) on the unit circle. At \(z=1\) two steps double \(P_j(1)\), so \(P(1)=D_0\) and its positive coefficient count is \((M+D_0)/2\).

Use \(a(u)=\varepsilon 1_{0\le u<h}\), \(\varepsilon>0\), and
\[
 f(jb+t)=2+D_0^{-1}\Re P(e(j/K)),\qquad 0\le j<K,\quad 0\le t<b.
\]
Then \(2-\sqrt2\le f\le2+\sqrt2\). Keep precisely the frequency classes modulo \(K\) corresponding to positive coefficients of \(P\) and their negatives. They include zero. To check the lifting, the DFT at frequency \(v\) of any block-constant input \(b_j\) equals \(\sum_{t<b}e(-vt/(Kb))\) times \(\widehat b(v\bmod K)\). Thus projection is constant on the same blocks and applies the smaller cyclic projection to their values. Since \(\deg P<M=K/2\), reflection introduces no overlapping nonzero modes. On the first block the projected wide input is exactly \(2+(M+D_0)/(2D_0)=(D_0+5)/2\). The multiplier commutes with convolution. On all \(h\) outputs \(h\le n<2h\), the shifted short support stays in this block. Its masked Fourier supremum is exactly \(\varepsilon h\). Consequently
\[
 E_{\rm loc}=\frac{(D_0+5)^2}{4}\,\varepsilon^2 h^3
 \ \ge\ \frac{R}{16}\,\varepsilon^2h^3,\qquad R=Kb/h=4D_0^2 .
\]
Scaling the wide input by \(L\) adds the raw \(L^2\) factor. The kernel checks the sign-polynomial identity at every unit phase over an ordered field, positive coefficient count, masked synthesis at the output block and the exact energy. The kernel derives character orthogonality by geometric summation, proves that the stated residue mask filters the ordinary forward transform of the explicit paired modes, and checks the block lift and the resulting local energy. The independent lab also evaluates the full ordinary cyclic DFT from the physical inputs. [Packet construction](../../lean/DeepBuchstabMinorant1Plus1/DeepBuchstabMinorant1Plus1/Packet.lean) · [Cyclic projection and energy](../../lean/DeepBuchstabMinorant1Plus1/DeepBuchstabMinorant1Plus1/Cyclic.lean)

**The proposed sharp witness on logarithmic Goldbach arcs is impossible for these weights when the width gap is a positive power.** Suppose the complement of the mask is a union of \(J_0\) intervals. Integration of each interval gives
\[
 |\widehat{1_{\mathfrak m}}(j)|\ll\min(1,J_0/|j|)\quad(j\ne0).
\]
The full physical convolution has supremum \(O(hL^2)\) and support of length \(O(k+h)\). Convolution with this projection kernel on the target window gives pointwise \(O(h L^2(1+J_0\log(2k+2h)))\). Its localized energy is at most
\[
 O\!\left(h^3 L^4(1+J_0\log(2k+2h))^2\right).
\]
For logarithmic circle-method arcs \(J_0\ll L^{O(1)}\). This contradicts any claimed lower bound of order \((k/h)L^{-2J}h^3\) for polynomial \(k/h\) and fixed \(J\). The cyclic example has a freely chosen mask whose complexity grows with the group. The localized upper bound just proved does not give the negative log power needed for Goldbach. The equal-exponent restriction therefore applies to the global norm argument. Whether more arithmetic information can control unequal windows remains a separate question.

## Verification boundary

The Lean root contains the explicit arithmetic weight, the entire rational partition, outward charges and credits, exponent tests, finite Fourier statements, and true-prime extraction from the major and minor error budgets on the actual coefficient. Prime distribution, the Mellin estimates and the identification of the reference mean with the Buchstab integrals are manuscript arguments. The Lean declaration at \(9/16\) explicitly takes both arc-error budgets. The binary theorem retains its raw-major-arc hypothesis.

The standalone Lean 4.36.0 build passed all 114 jobs. The transitive audit examined 2,498 declarations in 55 modules and reported only `propext`, `Classical.choice` and `Quot.sound`. The independent `leanchecker --fresh` run exited with status zero. [Audit program](../../lean/DeepBuchstabMinorant1Plus1/VerifyAxioms.lean)

The exact pointwise census checks 99,999 integers from 2 through 100,000 in 350 disjoint endpoint windows of exponent \(9/16\). All 9,592 primes have weight one. The sample includes 54 deeper composite recoveries and six retained nested positive terms. It finds zero pointwise violations. The census concerns finite arithmetic. [Standalone package and verification commands](../../lean/DeepBuchstabMinorant1Plus1/README.md)
