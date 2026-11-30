# A comparison sieve at \(1/22\) and binary Goldbach windows below \(26/1075\)

Wave 21, AO8. Research manuscript and reproducible finite certificate.

**Theorem 1 (short primes).** Fix \(1/22<\beta<1\) and \(A>0\). Apart from \(O_{A,\beta}(V(\log V)^{-A})\) integer starts \(u\in[V,2V]\),
\[
 \pi(u+u^\beta)-\pi(u)\gg_\beta u^\beta/\log u .
\]
Both the short interval and the exceptional set concern ordinary primes. The normalized reference loss in the proof is at most \(2455829/2500000=0.9823316\).

**Theorem 2 (many representations in every window).** For fixed \(21/880<\theta\le1\), choose \(21/40<y<\min(1,22\theta)\). Write \(H=\lfloor X^\theta\rfloor,\ Y=\lfloor X^y\rfloor\) and
\[
 r_Y(n)=\#\{p:Y<p\le2Y,\ p\text{ prime},\ n-p\text{ prime}\}.
\]
There are constants \(c,\eta>0\) such that, for every sufficiently large real \(X\), at least \(\eta X^\theta\) even integers in \((X,X+H]\) have \(r_Y(n)\ge cY/\log^2X\). Consecutive even Goldbach numbers satisfy \(g'-g\ll_\theta g^\theta\). In particular one can take
\[
 \theta=3/125,\qquad y=263/500,\qquad
 21/880<3/125<26/1075<1/40 .
\]
The large summand exceeds \(2Y\), so distinct small summands give distinct unordered prime pairs. Section 7 also treats \(\theta>1\) and the separate qualitative improvement of the long input.

The new step is the treatment of the positive two-prime branch of Buchstab's identity. We test **mixed monomials** in three factors against simultaneous value levels. We use a second option on the remaining boxes. There we expand the residual sieve twice and redistribute two copies of each distinguished prime polynomial between an ordinary mean square and Watt's mixed moment. This controls every resulting negative term. The comparison requires a smaller initial sifting exponent than \(1/5\). The discarded mass consists of two explicit nonnegative integrals.

The external analytic inputs are published. The new deduction and its numerical certificate constitute this manuscript. The kernel checks the finite sieve identities, fraction inequalities, loss budget and integer Goldbach transfer. The estimates for Dirichlet polynomials, Mellin comparison and asymptotic prime counts are mathematical arguments below, outside the Lean kernel. No theorem or numerical loss from a Li preprint enters the proof.

## 1. Exact identities and the choice of sieve

Write \(L=\log V,\ s=1/22,\ \tau=1-s,\ v=391/4096,\ z=\lceil V^v\rceil,\ Z=\lfloor\sqrt{3V}\rfloor+1\). All intervals of the comparison lie in \([V,3V]\) for large \(V\). Let \(R_h(m)\) be the indicator that no prime strictly smaller than \(h\) divides \(m\), with \(R_h(1)=1\). A composite has a prime factor at most its square root. Thus \(R_Z(n)=1_{\mathbb P}(n)\) here, including at squares. All divisor sums below use prime indices. The least prime divisor gives the exact identities
\[
\begin{aligned}
 R_z(n)&=R_Z(n)+\sum_{z\le p<Z,\ p\mid n}R_p(n/p),\\
 1_{\mathbb P}(n)&=R_z(n)-\sum_{z\le p<Z,\ p\mid n}R_z(n/p)
     +\sum_{\substack{z\le q<p<Z\\pq\mid n}}R_q(n/(pq)).
 \tag{1}
\end{aligned}
\]
Indeed \(R_p(n)=R_p(n/p)\) when \(p\mid n\). No squarefreeness hypothesis enters (1).

For a term in the last sum put \(m=n/(pq)\). Assign one of three operations.

* **Direct comparison.** Keep \(R_q(m)\). Section 4 compares its distribution after reversing Buchstab on \(m\), or equivalently factoring its rough cofactor completely.
* **Drop.** Keep zero and charge \(R_q(m)\).
* **Two more steps.** For \(m\ge q\), keep
\[
 R_z(m)-\sum_{\substack{z\le r<q,\ r\mid m\\r^2\le m}}R_z(m/r).
 \tag{2}
\]
The charge is exactly
\[
 \sum_{\substack{z\le r<q,\ r\mid m,\ r^2\le m\\
                   z\le t<r,\ t\mid m/r,\ t^2\le m/r}} R_t(m/(rt)).
 \tag{3}
\]
For \(m<q\) use the drop rule.

To prove (2)–(3), expand \(R_q(m)\) once at \(z\). A subtracted term \(R_r(m/r)\) with \(r^2>m\) vanishes since \(1<m/r<r\). Expand every surviving \(R_r(m/r)\) at \(z\) once more. Now \(m/r\ge r\), so the identical argument gives \(t^2\le m/r\). This second prune is necessary for the four-dimensional integration region. On a direct branch one can reverse Buchstab at any integer \(Q\le m\) with \(Q^2>m,\ Q\ge q\):
\[
 R_q(m)=1_{\mathbb P}(m)+\sum_{q\le r<Q,\ r\mid m}R_r(m/r).
\]
Iterating on the cofactor gives ordered prime factorizations, including multiplicities.

Denote the resulting signed weight by \(\nu\). Equations (1)–(3) give the pointwise equality
\[
 \nu(n)+\mathcal L_2(n)+\mathcal L_4(n)=1_{\mathbb P}(n).                 \tag{4}
\]
Here the two losses collect precisely the drop charges and (3), respectively. The two initial terms in (1) and both signs in (2) still have to be compared. Section 5 does this. The formal identity allows any branch selection, including selections depending on \(p,q,m\). [Finite prime predicate and Buchstab proof](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Buchstab.lean) · [Pruning and signed identity](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Reverse.lean)

## 2. The comparison norm

Use a fixed relative width \(\lambda=\tfrac14 V^{\beta-1}\) and reference width \(\lambda_0=L^{-C_0}\). For a smooth compactly supported window \(W\) in the additive variable \((n/u-1)/\lambda\), divide the count by \(\lambda u\). In the variable \(\log u\) the Mellin kernel on the line \(\Re w=1\), up to the sign of \(t\), is
\[
 K_\lambda(t)=\int W(a)(1+\lambda a)^{it}\,da .
\]
This follows by setting \(u=n/(1+\lambda a)\) in the transform of the normalized count, which leaves \(n^{-1-it}\) as the coefficient multiplier. The difference of kernels is \(O_W(\lambda_0 |t|)\) on \(|t|\le L^{C_1}\). Each decays as \(O_{j,W}((1+\lambda|t|)^{-j})\), with its own width. Fix \(0<\xi<\beta-s\). Truncate at \(T=V^{\tau-\xi}\). Absolute coefficient mass on the line 1 is \(L^{O(1)}\). Choose \(j\) large and \(C_0\) after \(C_1\) and the desired precision. The tail and low frequencies then contribute arbitrarily small inverse powers of \(L\) in squared norm. It suffices to establish, for each retained dyadic product,
\[
 \int_{L^{C_1}\le |t|\le T}|D(1+it)|^2dt\ll_A L^{-A}.                \tag{5}
\]
The coefficients have a fixed divisor-power bound, allowing fixed log weights. There are only \(L^{O(1)}\) dyadic choices in each application. Plancherel and Chebyshev give the comparison for almost all starts with any prescribed inverse-log exceptional fraction. To pass to integer starts, shifting a smooth normalized sum by at most one changes it by \(O_W(V^{o(1)}/(\lambda V))\), by differentiating the window and counting the \(O(\lambda V)\) sites in its support. Enlarge the start range by one at its ends before applying Chebyshev. This proves the corresponding exceptional count for integers.

Here and below dyadic products mean products with independent factor ranges. A fixed polytope of exponent restrictions on positive summands can be exhausted by products of exponent intervals, then split dyadically. Majorize its boundary by the boxes that meet its faces. The reference masses of these collars tend to zero with their widths, as shown in §6. For upper comparisons use the covering boxes, and for lower comparisons use interior boxes. Where bounds hold with strict power margins they still hold in a sufficiently small collar. This justifies cutting products by order, minimum prime factor, and square-root inequalities without imposing a frequency shift on a prime supremum estimate. For signed differences we use the two approximations on the separately nonnegative counts. The divisibility weights of the fundamental lemma are applied only after restricting the distinguished factors, as detailed in §5. Smooth majorants and minorants of the sharp window have integrals arbitrarily close to one. Each nonnegative reference count below has a finite local limiting density. Squeezing these counts permits sharp windows at any fixed accuracy. We take the accuracy and all auxiliary box widths fixed before sending \(V\) to infinity.

## 3. The basic prime band and the free factor

**Small distinguished prime.** For any fixed \(\delta>0\), (5) holds for \(D=MP\), where \(P\) is a dyadic prime polynomial of exponent \(\delta\le h\le v\) and \(M\) is an arbitrary divisor-bounded complementary polynomial. Here and in the sequel dyadic exponent errors \(O(1/L)\) are harmless. The high-frequency supremum of \(P(1+it)\) is \(\ll L^{-B}\) for every fixed \(B\) on increasing \(C_1\). This is the classical zero-free-region estimate in Jia (1)–(2), by partial summation and removal of prime powers. It is uniform in the dyadic endpoints for fixed \(\delta\). [Jia, pp. 22–24](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=2)

For completeness write \(M_0\asymp V^{1-h},P_0\asymp V^h\). Use one point of near-maximum in each unit interval, separating alternate intervals. Separate dyadic levels \(u\asymp\sqrt{M_0}|M(1+it)|,\ w\asymp\sqrt{P_0}|P(1+it)|\), ignoring amplitudes \(<V^{-C}\) with \(C\) large. For \(k=\lfloor1/h\rfloor\), mean values and the Montgomery–Halász large-value estimate on \(M,P^k\) bound the number of ordinates by \(L^{O_k(1)}\) times
\[
 F=\min\{(M_0+T)u^{-2},\,M_0u^{-2}+M_0Tu^{-6},
 (P_0^k+T)w^{-2k},\,P_0^kw^{-2k}+P_0^kT w^{-6k}\}.
\]
Use coefficients twisted by the dyadic length divided by the index for the line-1 normalization. Their squared norms cost fixed log powers. If \(F\) is at most twice a diagonal \(M_0u^{-2}\) or \(P_0^kw^{-2k}\), use that diagonal. Otherwise each time term in the associated pair bounds \(F\) up to a constant. The four resulting bounds for \(u^2w^2F\) are
\[
\begin{array}{c|l}
\text{diagonals used}&\text{bound}\\ \hline
 M_0,P_0^k&u^{1/k}w\,M_0^{1-1/(2k)}P_0^{1/2}\\
 \varnothing & M_0^{1/(2k)}T\\
 M_0 & M_0 P_0^{1/3}T^{1/(3k)}\\
 P_0^k & M_0^{1/(2k)}P_0T^{1-1/k}.
\end{array}
\]
The first uses geometric weights \(1-1/(2k),1/(2k)\) and the prime supremum. The second uses weights \(1-3/(2k),1/(2k),1/k\) on \(Tu^{-2}, M_0Tu^{-6},Tw^{-2k}\). Replace the last term by the \(P_0^k\) diagonal for the last row. For the third, use weights \(1-1/(3k),1/(3k)\) on the \(M_0\) diagonal and \(P_0^kTw^{-6k}\), then the trivial supremum for \(u\).

The three time inequalities are \(1-h\le2ks,\ 1-s\le2kh,\ (2k-1)h\le1+2(k-1)s\). If \(k=10\), use \(h\ge1/11\) and \(h\le391/4096<20/209=(1+18s)/19\). For \(k\ge11\), use \(kh\le1,\ h\le1/11=2s\). In both cases \(kh\ge k/(k+1)\). The \(T\)-slack gives a power saving in all three rows. Division by \(M_0P_0\asymp V\) proves (5).

**A free factor.** Let fixed coefficient factors have length exponents \(a_i\), and let \(K\) be a free integer segment of complementary positive exponent. Choose \(j_i\in\{0,1,2\}\), \(f=\sum j_i a_i,\ e=\sum(2-j_i)a_i\). Form the products \(F_0,E_0\) with these multiplicities. Cauchy on the critical line gives
\[
 \int |K\prod P_i|^2
 \le \bigl(\int |E_0|^2\bigr)^{1/2}
      \bigl(\int |K|^4|F_0|^2\bigr)^{1/2}.
\]
On \(U/2\le |t|\le U\), the ordinary mean value bounds the first integral by \(V^{o(1)}(U+V^e)\). For \(K\) of length at most \(4U\), BHP Lemma 2 bounds the second by \(V^{o(1)}(U+U^{1/2}V^{2f})\). Its amplifier is the actual polynomial \(F_0\). The cutoff in the segment lemma may be taken of fixed-power size larger than the amplifier and \(U\), as in the proof of that lemma. For a longer free segment the first-derivative bound on the line 1 is \(O(1/U)\), since the derivative of \(t\log n/(2\pi)\) on that segment is comparable to \(U/K\) and stays away from nonzero integers. The other line-1 suprema cost fixed log powers. Dyadic endpoint constants can be handled by splitting segments at \(4U\). Changing from the critical line to the line 1 divides the squared normalization by order \(V\). For \(K\) the extra smooth coefficient is removed by partial summation with the segment bound uniform in subintervals. Thus (5) follows from
\[
 \max(\tau,e)+\max(\tau,2f+\tau/2)<2.                             \tag{6}
\]
Taking \(f=0\) also suffices for the ordinary free-cofactor range \(m<(1+s)/2\). Alternatively, for a sharp interval of length \(h_0\asymp V^\beta\) and divisor coefficients supported on moduli \(d\le M\), the additive large sieve gives the variance \(O_\epsilon((V+M^2)h_0 V^\epsilon)\) about \(h_0\sum a_d/d\). To see this, group the nonconstant additive frequencies at reduced denominator \(l\). Their coefficients are bounded by \(V^{\epsilon/4}|\sum_{j\le h_0}e(aj/l)|/l\). The sum of the geometric squares over nonzero residues is \(\le l\min(l,h_0)\). Apply the dual large sieve at spacing \(M^{-2}\) and sum in \(l\). [Watt's amplifier theorem](https://doi.org/10.1006/jnth.1995.1086) · [Baker–Harman–Pintz, Lemma 2, p. 536](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=5) · [Montgomery–Vaughan](https://doi.org/10.1112/S0025579300004708)

## 4. A joint-height certificate for three length groups

For each positive \(R_q(m)\) with \(m>1\), resolve \(m\) into its nondecreasing prime factors, all at least \(q\). On independent dyadic boxes make three polynomials from the distinguished \(p\), the distinguished \(q\), and the product of all remaining prime polynomials. Any permutation of these three groups is allowed. Order and support restrictions are handled by §2. A prime power repeated among the factors contributes \(o(V/L^{C})\) globally for each fixed \(C\), as in §6. After division by the short length the corresponding average over starts is \(O(V^{-c})\) for some \(c>0\), so Markov also removes it from almost all starts if required. No supremum estimate on an arbitrarily weighted rough polynomial is needed. On each independent box at least one genuine prime polynomial supplies arbitrary inverse-log savings at high frequencies. The other factors have absolute line-1 mass \(L^{O(1)}\).

Denote the three length exponents by \(\ell_i\). Up to \(O(1/L)\) they sum to 1 on contributing dyadic boxes. Separate unit-interval maxima by parity and split their line-1 amplitudes dyadically. For the resulting finite set write \(R\) for its cardinality, \(r=\log_V R\), and \(V^{-d_i}\) for the three amplitude levels. We need \(R V^{-2\sum d_i}\ll L^{-B}\) with arbitrary \(B\). Very small amplitudes can be cut at \(V^{-C}\), and all dyadic-level losses are logarithmic.

For any nonnegative integer vector \(k\ne0\), the scalar polynomial obtained by taking the monomial with multiplicities \(k_i\) has length exponent \(l=k\cdot\ell\) and normalized deficit \(d=k\cdot(d_i)\). At raw height \(V^{l-d}\), with squared coefficient norm \(V^{l+o(1)}\), a scalar estimate gives \(2d\ge H(l,r)-o(1)\). The available functions are as follows. Write \(t=r-\tau\).

| Method | \(H(l,r)\) |
|---|---|
| 0, trivial amplitude | \(0\) |
| 1, ordinary mean square | \(\min(r,t+l)\) |
| 2, Montgomery–Halász–Huxley | \(\min(r,(t+2l)/3)\) |
| 3, Guth–Maynard | \(\min(r,r/2+l/5,t/2+4l/5)\) |
| \(h+2,\ h=2,3,4\), Jutila | \(\min(r,(t+2l)/(3-1/h),t/(4h)+l/2)\) |

For instance, Guth–Maynard's cardinality exponents are \(2d,\ 4d-2l/5,\ \tau+4d-8l/5\). Inverting their maximum gives row 3. Jutila's scalar formula (1.4) gives \(2d,\ \tau-2l+(6-2/h)d,\ \tau-2hl+8hd\). It gives the last row with exactly the displayed denominators. For monomials supported on a fixed multiple of a dyadic interval, split into a bounded number of dyadic pieces and use a piece attaining a fixed fraction of the height for each point. After multiplication by the monomial length to remove the line-1 normalization, each coefficient is bounded in absolute value by a fixed divisor power times a fixed log power. Rescale this supremum to one for Guth–Maynard; this costs \(V^{o(1)}\). For methods 0–2 the losses in \(2d\) are \(O(\log L/L)\), using the divisor-power squared norm and the log-loss forms in Jia's proof. No estimate for a moment of \(\zeta\) is applied to a prime polynomial. [Guth–Maynard, Theorem 1.1, *Annals* 203 (2026)](https://annals.math.princeton.edu/2026/203-2/p06) · [Jutila, (1.4), pp. 55–56](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3216.pdf) · [Jia, pp. 22–23](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=2)

For length coordinates \(x,y,1-x-y\), the certificate gives 137 convex polygons with integer vertices in units of \(1/4096\). On each polygon it partitions \(0\le r\le\tau\) into intervals with endpoints in units of \(\tau/512\). On each interval it provides three monomials \(k_j\) and three method choices \(m_j\). Solve
\[
 w_j\ge0,\qquad \sum_j w_j k_j=(1,1,1).
\]
The determinant is nonzero for every listed basis. Check at each polygon vertex and each endpoint that
\[
 \sum_j w_j H_{m_j}(k_j\cdot\ell,r)> r                                  \tag{7}
\]
for \(r>0\), and that the same inequality is weak at 0. Every \(H_m\) is a minimum of affine functions in \((l,r)\), hence concave. Consequently (7) extends over the product of the polygon and the time interval. The minimum verified relative surplus at positive endpoints is \(1/967680\). For the interval adjoining zero the same relative surplus holds by linear interpolation from zero. Small perturbations of length \(O(1/L)\) change each function by \(O(1/L)\), uniformly over the finite data. The true \(r\) is at most \(\tau\) since \(T=V^{\tau-\xi}\).

For intervals with positive lower endpoint (7) gives a fixed power margin over the \(o(1)\) losses. In the interval adjoining zero every method with positive weight is 0, 1 or 2. There (7) gives \(R V^{-2\sum d_i}\ll R^{-1/967680}L^{O(1)}\). For \(R\ge L^{B'}\) choose \(B'\) after \(B\). For \(R<L^{B'}\) use the prime supremum and choose \(C_1\) last. This proves (5) on every direct polygon, also on its edges under the stated log-loss convention. Method 5 uses Jutila with \(h=3\) on a positive-weight row. All degrees and all coefficient constants in this argument are fixed. [Polygon vertices and witnesses](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Polygons.lean) · [Exact endpoint tests](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Check.lean)

## 5. Comparing the rough base and all debits

We give the lifting argument because a positive reference mean for a signed prime weight alone does not bound the number of primes in a short interval. Let \(P\) be a product of a fixed number of distinguished primes, with positive compact exponent ranges. The empty product is allowed. Consider counts of \(n=Pm\), weighted by \(R_z(m)\). Suppose (6) holds with a strict margin for the distinguished factors and a free complementary segment; the ordinary Type I range suffices as well. Then these counts on the short and reference windows agree, after length scaling, to any fixed accuracy in units of the respective lengths divided by \(L\), except at \(O_A(VL^{-A})\) starts.

Here is the proof. For the recorded runs one can take \(\rho=1/90112\). Direct rational evaluation of (6) on the 890 expanded run sheets gives a minimum strict slack of \(1/22528\). Attaching a divisor polynomial of length \(V^\rho\) preserves (6) and the single-prime Type I margin. For example, assigning both copies to \(E_0\) increases \(e\) by at most \(2\rho\). In (6), \(e+\!f=2\log_V P\) and (6) keeps the free complementary exponent bounded away from zero. Choose \(\delta\ll\rho\), \(w=\lceil V^\delta\rceil\). Buchstab gives exactly
\[
 R_z(m)=R_w(m)-\sum_{w\le l<z,\ l\mid m} R_l(m/l).                   \tag{8}
\]
For the first term use upper and lower dimension-one fundamental-lemma weights supported on \(d\le V^\rho,\ d\mid\prod_{p<w}p\). They sandwich \(R_w(m)\) by sums over \(d\mid m\), have absolute value at most one, and their harmonic masses differ by
\[
 \ll \prod_{p<w}(1-1/p)\big\{\exp[-c\rho/\delta]+o(1)\big\}
\]
in the usual fundamental-lemma form (any error \(o_{\delta\to0}(\delta)\) in braces is sufficient here). One may also use Iwaniec's Lemma 4 with its small parameter and \(w=D^{\varepsilon^2}\), level \(D^\varepsilon\); set \(D^\varepsilon=V^\rho,\ \varepsilon=\delta/\rho\). Finite rounding of these parameters has no effect on the error. [Iwaniec, *Acta Arith.* 37 (1980), Lemma 4, (20)–(22)](https://matwbn.icm.edu.pl/ksiazki/aa/aa37/aa37127.pdf)

For a fixed dyadic piece of the divisor polynomial, the remaining integer factor is free. For the sharp count, place smooth nonnegative majorants and minorants on the window of the nonnegative sifted sequence first. Apply the upper and lower sieve weights under those smooth windows. Apply (6) to each resulting divisor polynomial. This order permits its coefficients to have either sign. On the log-short reference window, summing over the free integer gives the length divided by \(Pd\), up to \(O(1)\) for sharp endpoints. Partial summation gives the same main term with a smooth window. The total endpoint error is \(o(V L^{-C_0-1})\): the free exponent remains positive with fixed slack, the number of choices for \(P,d\) is \(V^{1-c'+o(1)}\) for some \(c'>0\). No restriction on that last free integer is needed except the count window when the distinguished primes are in interior boxes. Collars of exponent constraints can be bounded with covering boxes as in §2. The sum of \(1/P\) over distinguished primes in the fixed power ranges is bounded by a constant, by prime harmonic sums. The reference gap between the two sandwich weights, in normalized units, is therefore \(O((\exp[-c\rho/\delta]+o(1))/\delta)\). Choose \(\delta\) after the required accuracy. This treatment permits signed divisor coefficients but does not discard a negative branch.

In the sum in (8) the distinguished prime \(l\) has exponent in \([\delta,v+O(1/L)]\). Resolve the \(l\)-rough quotient into ordered prime factors, each at least \(l\); include a unit quotient as a separate term if it is possible. Apply the small-prime estimate of §3 with this \(l\) and group every other factor into the complementary polynomial. The estimate is uniform in the independent dyadic boxes. Positive upper and lower rectangular approximations impose the order condition, including near equal lengths. Fixed \(\delta\) bounds the number of factors by \(O(1/\delta)\). Thus (8) compares \(R_z\) with both terms of (8) accounted for.

Apply this assertion to all the required terms:

1. **Base \(R_z(n)\).** The distinguished product is empty. The fundamental-lemma level lies in Type I.
2. **Debit \(\sum R_z(n/p)\).** The single distinguished prime has exponent at most \(1/2+O(1/L)<(1+s)/2\); the positive difference allows the divisor level.
3. **First term of (2).** The distinguished factors are \(p,q\). On the selected box, set the third exponent to zero in its test for (6).
4. **Subtraction in (2).** The distinguished factors are \(p,q,r\) with \(v\le\log_Vr\le\min(\log_V q,\tfrac12\log_V m)\). For every selected rectangle and each sheet, the data give one allocation \(j_p,j_q,j_r\) satisfying (6) at the three simultaneous upper bounds. Both \(e\) and \(f\) are coordinatewise nondecreasing. This single check covers the whole rectangle and all smaller \(r\), even if the three maxima are attained at different points.

The only reference quantities lost in making a lower bound are now (3) and the complete dropped cells in (4). Region edges in the factor exponents have zero limiting measure. More explicitly, to avoid assigning a finite-\(V\) branch from a decision on the limiting plane \(\sum\ell_i=1\), use \(a=\log_V p,\ x=\log_V q,\ c=1-a-x\) to select a cell. The true cofactor exponent is \(c+O(1/L)\). Restrict the keep rules to interiors of the feasible inequalities if desired, and drop the resulting positive outer collar. Its reference cost can be arbitrarily small. For (2) the retained negative term on an \(r\)-boundary is covered from the outside within the strict Watt margin. For (8) the bound on either side of an \(l\)-ordering boundary is the same small-prime estimate. On a direct leaf finite exponent boxes used to approximate the roughness conditions can stay inside a small neighborhood of the tested length polygon: for \(r\) bounded away from zero (7) is strict, and at small \(r\) the length-only boundary in a diagonal estimate can be handled by first restricting the length polygon to its interior. An affine low-end length test identically at equality on the length plane has only \(O(1/L)\) dyadic error there. Equivalently, use boxes in the individual prime exponents lying inside the preimage of the polygon and drop its boundary boxes from this positive leaf. Estimates outside a direct polygon are not needed for that lower comparison.

## 6. The reference integrals and their rational bounds

Normalize reference counts by \(h_0/L\), where \(h_0=uL^{-C_0}\) and \(V\le u\le2V\). A distinguished prime with exponent \(a\) has harmonic measure \(da/a\). A residual of exponent \(c\) sifted at exponent \(b\), with \(c\ge b\ge\delta>0\), has normalized density
\[
 D_b(c)=\frac{\omega(c/b)}{b}.
\]
Here \(\omega(t)=1/t\) on \([1,2]\) and \((t\omega(t))'=\omega(t-1)\) for \(t>2\). To obtain the density, first restrict all exponent coordinates a fixed distance from the integration boundaries. The PNT with its classical zero-free-region error counts a final prime of size \(V^{c'}\), \(c'\ge\delta\), in a relative interval of length \(L^{-C_0}\), uniformly for these sizes and all reference starts. Sum the other prime factors by partial summation. Ordering the residual primes by their smallest exponent gives
\[
 D_b(c)=\frac1c+\int_b^{c/2}\frac{\omega((c-r)/r)}{r^2}\,dr,
\]
with empty integral when \(2b>c\). The change of variable \(t=c/r-1\) gives exactly Buchstab's equation. The calculation stops after finitely many prime factors for fixed \(\delta\). It applies with distinguished primes held in any polytopal set with piecewise affine faces. Compare the reference integral in BHP, pp. 533–534. [Baker–Harman–Pintz](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=3)

Here are the boundary details for this argument. With \(a_i\ge\delta\), the harmonic densities and the remaining prime density are bounded on each finite-dimensional simplex. The boxes meeting a proper affine face have volume \(O_\delta(\epsilon)\) at exponent mesh \(\epsilon\). Taking the large-\(V\) limit before the mesh limit gives the same bound for their normalized reference count. An ordering identity that holds on an entire length plane is imposed on that plane. For a repeated prime \(\ell\ge V^\delta\), the global number of integers up to \(3V\) divisible by \(\ell^2\) for some such \(\ell\) is \(O(V^{1-\delta}+\sqrt V)\). Labelling the factors costs at most \(V^{o(1)}\). This bound also gives \(o(h_0/L)\) in any reference interval. Its short-window average divided by the length tends to zero by a power. At the two-step stage the exception \(m=1\) forces both \(p,q\) into fixed constant multiples of \(\sqrt V\), since \(pq\asymp V\) and \(q<p<Z\). For each \(p\), the short-relative-length PNT for the reference variable \(q\) gives \(O(h_0/(pL))\). The harmonic mass of this constant-ratio band of \(p\)'s is \(O(1/L)\). The resulting \(O(h_0/L^2)\) is absorbed in the reference error. With \(1<m<q\) the lost value \(R_q(m)\) is zero. In (3) the final residual is at least \(t\), since \(t^2\le m/r\); it cannot be a unit.

Let \(x=\log_V q,\ a=\log_V p,\ c=1-a-x\). The nonzero two-step continuum satisfies \(v\le x\le\min(a,c)\), \(a\le1/2\). Use \(y=\min(a,c)\), \(z'=1-x-y\), so \(x\le y\le z'\). On sheet 0 set \((a,c)=(y,z')\); on sheet 1 set \((a,c)=(z',y)\). The latter sheet exists only when its distinguished prime has \(a\le1/2\), and the same condition is imposed on the former. Both affine transformations have absolute Jacobian 1. The coincidence \(a=c\) has measure zero. A whole dropped sheet contributes the integral of
\[
 \frac{\omega(c/x)}{a x^2}\,dx\,dy .                                      \tag{9}
\]
On an expanded sheet the lost density is
\[
 \frac{dx\,dy}{a x}
 \int_v^{\min(x,c/2)}\frac{dr}{r}
 \int_v^{\min(r,(c-r)/2)}
       \omega\!\left(\frac{c-r-t}{t}\right)\frac{dt}{t^2}.                \tag{10}
\]
All empty intervals contribute zero. Formula (10) includes the full fourth positive branch. Equation (4) expresses the reference minorant as the reference prime count minus (9) and (10). An inward estimate below records a part of the positive branch that is already retained in this equality.

The envelope is \(\omega(u)\le1\) for \(u\ge1\), and \(\omega(u)\le71/125\) for \(u\ge2\). Jia proves a stronger bound on the latter range in the proof of Lemma 20. For \(1\le u\le2\) we use \(\omega(u)=1/u\). If \(c\ge c_l,\ q_l\le q\le q_u\) and \(c/q\ge1\), a single upper bound is thus
\[
 B(c_l,q_l,q_u)=\min\left(1,\max\left(\frac{71}{125},
                        \frac{q_u}{\max(q_l,c_l)}\right)\right).
\]
The proof uses this formula only on contributions where the ratio is at least one. [Jia, Lemma 20 and its proof](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf)

Write \(N=4096,\ Q=10^9\) and use integer lengths in units \(1/N\). The outer mesh has side 2, the inner mesh has side 8. A cell \([i,i+2]\times[j,j+2]\) is covered even if it only partly meets the feasible region. The outer columns start at \(i=390\), increase by 2 and end at 1364. In each column \(j\) starts at \(i\), increases by 2, and continues while \(i+2j<N\). These 488 columns cover the entire feasible triangle. A contiguous run can be marked direct only when its four corners lie in a polygon certified in §4. Otherwise the witness chooses a separate action per sheet. It may omit a sheet with \(a_l\ge N/2\). For an expanded sheet the verifier tests (6) on the upper endpoints for the entire run. For its integer test it doubles the largest possible exponent of \(r\), obtaining \(\min(2(i+2),c_u)\), so even a half-integer endpoint is covered exactly.

For integer \(V\) the selection itself can also use exact comparisons. Locate \(i\) by \(V^i\le q^N<V^{i+2}\). On sheet 0, selected when \(p^2q\le V\), locate \(j\) by \(V^j\le p^N<V^{j+2}\). On sheet 1 locate it by \(V^j(pq)^N\le V^N<V^{j+2}(pq)^N\). Use the run containing \(j\) and the action on that sheet. The drop action applies when \(m<q\), on an absent sheet and outside the covered triangle. Nonzero finite-scale contributions from these conventions are the unit case and boundary collars estimated above. A real scale can equivalently be rounded to an integer at the start. The pointwise Lean identity applies to this selection because it quantifies over every selection.

The integer rounding rules below return units of \(1/Q\).

* On a dropped sheet, with \(a_l,c_l\) the lower endpoints of \(a,c\), charge \(\lceil Q\,4N B(c_l,i,i+2)/(a_l i^2)\rceil\) for the whole square.
* On an expanded sheet take \(C=32\lfloor c_l/32\rfloor\). The true \(c\) lies in \([C,C+36]\) on the square. Start \(r_0,t_0\) at 391 and advance by 8. For each \(r_0\), include every \(t_0\le r_0\) with \(r_0+2t_0<C+36\). Each such cell contributes at most \(\lceil Q\,64N B(C-r_0-t_0-16,t_0,t_0+8)/(r_0t_0^2)\rceil\) to the inner integral. Use the prefix of the first \(\max(0,\lceil(\min(2(i+2),c_u)-782)/16\rceil)\) rows. If \(S\) is its sum, charge \(\lceil4S/(a_l i)\rceil\). Every feasible inner point lies in one of these cells, apart from zero-area edges. Extending the integration domain and using the lower denominator endpoints both increase the bound.
* On a direct square a positive contribution comes from a prime residual, with density \(1/(x y z')\). Count only a whole square satisfying \(391\le i,\ i+2\le j,\ i+2+2(j+2)\le N\), on a sheet with \(a_u\le N/2\). Credit \(\lfloor Q\,4N/((i+2)(j+2)(N-i-j))\rfloor\). Every other direct square has the valid inward credit zero. This estimates a subintegral independently of the outward debit calculation.

| Reference contribution | Exact bound in units of \(h_0/L\) |
|---|---:|
| (9), 77,447 dropped sheet squares | \(\le159483121/200000000\) |
| (10), 56,843 expanded sheet squares | \(\le36983199/200000000\) |
| Total debit | \(\le2455829/2500000\) |
| Retained reference density | \(\ge44171/2500000\) |
| Prime-residual part of the direct branches, 122,005 interior sheet squares | \(\ge1148616541/10^9\), already retained |

The 4,125 outer runs include 2,104 direct rectangles covering 72,482 mesh squares. The inner table computes 224,178 outward cell bounds before prefix summation. The direct positive mass can exceed one because it belongs to the positive side of a signed identity. It is never added to the retained reference density. [Rational verifier](sub140_published_lab.py) · [Exact results](results.json) · [Lean debit replay](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Replay.lean) · [Lean credit replay](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Recovery.lean)

For sufficiently large \(V\) the normalized sharp reference prime count is at least \(999/1000\). Choose all comparison, smoothing, collar and fundamental-lemma errors so that the total reference debit is bounded by the displayed upper bound plus \(1/1000\), and the transfer of the signed minorant costs at most \(1/1000\) in short-window units. There are finitely many branches and fixed cutoffs at each choice of accuracy. First choose the tolerances on their summed masses, then choose the fundamental-lemma parameters and the fine meshes, then the log powers in (5), and finally \(V\). Equations (4)–(8) give at least \((\lambda u)/(100L)\) primes outside \(O_{A,\beta}(VL^{-A})\) integer starts. Our choice of \(\lambda\) makes \(\lambda u\asymp u^\beta\) and \(\lambda u\le u^\beta\) for \(V\le u\le2V\). Integer rounding changes a window by at most one site. This proves Theorem 1.

## 7. From prime counts to many genuine prime pairs in each window

Let \(21/880<\theta\le1\). With \(y\) as in Theorem 2, choose \(\beta>1/22\) close enough to \(1/22\) that \(y\beta<\theta\). Use \(Y=\lfloor X^y\rfloor\), \(H=\lfloor X^\theta\rfloor\), \(P=Y/\log^2 X\), and \(D=\lceil(2Y)^\beta\rceil+2\). Tile \((X,X+H]\cap\mathbb Z\), starting at \(\lfloor X\rfloor\), by blocks of \(D\) consecutive integers and an end segment of fewer than \(D\) integers. The full blocks cover \(H-o(H)\) targets, since \(D=o(H)\). All constants below can depend on the fixed exponent choices.

In a block \((U,U+D]\) take all primes \(q\) with \(5Y/4<U-q<3Y/2\). The uniform BHP count gives \(\gg Y/\log X\) such primes. Indeed \(U\asymp X\), the \(q\)-interval has length \(Y/4+O(1)\), and it contains \(\gg Y/X^{21/40}\) disjoint forward intervals starting at \(t\asymp X\) of length \(t^{21/40}\). Take left endpoints spaced by \(3(3X)^{21/40}\) away from the two ends. Each contains \(\gg X^{21/40}/\log X\) primes by the final inequality on p. 562 of BHP. The use of the strict exponent \(y>21/40\) permits any sufficiently small fixed exponent slack in the BHP count. [Baker–Harman–Pintz, p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31) · [Pintz, §14](https://www.numdam.org/item/JTNB_2009__21_2_357_0.pdf#page=34)

The starts \(u=U-q\) are distinct integers in \([Y,2Y]\). The total number of exceptional starts of Theorem 1 on that scale is \(O_A(Y/\log^A Y)\). Take \(A>2\). Each of the remaining \(\gg Y/\log X\) primes \(q\) has \(\gg D/\log X\) primes \(p\in(u,u+u^\beta]\). They satisfy \(Y<p\le2Y\), \(U<p+q\le U+D\), and \(p+q\) is even. Each pair with a given sum and a given small prime has one possible \(q\). Thus each block contributes \(\gg D P\) to the first moment. Summing full blocks gives, uniformly in \(X\),
\[
 \sum_{\substack{X<n\le X+H\\2\mid n}} r_Y(n)\ \ge c_1 H P             \tag{11}
\]
for some \(c_1>0\).

We supply the upper moment since an average lower bound alone need not give a positive proportion. For an even \(n\) in the window define
\[
 {\mathfrak S}(n)=\prod_{\ell\mid n,\ \ell>2}
                    \frac{\ell-1}{\ell-2}\qquad(\ell\ \mathrm{prime}).
\]
For each prime \(\ell\le z_0=Y^{1/4}\), both 0 and \(n\) are forbidden residues for \(p\) modulo \(\ell\). Let \(\nu_\ell\) be their number (one when \(\ell\mid n\), two otherwise). For large \(X\), both \(p\) and \(n-p\) exceed \(z_0\). The upper-bound form of the additive large sieve, on the translated interval of length \(Y\), gives
\[
 r_Y(n)\le (Y+z_0^2+O(1))\left/
 \sum_{d\le z_0}\mu^2(d)\prod_{\ell\mid d}
              \frac{\nu_\ell}{\ell-\nu_\ell}\right. .
\]
To see the upper-bound form, let \(A\) be the surviving small primes and \(S(t)=\sum_{p\in A}e(pt)\). For each \(\ell\) use the periodic function equal to one on allowed residues and to \(-(\ell-\nu_\ell)/\nu_\ell\) on forbidden residues. It has zero mean and normalized mean square \((\ell-\nu_\ell)/\nu_\ell\). For squarefree \(d\), multiply these functions over \(\ell\mid d\). Its discrete Fourier transform is supported on primitive frequencies \(b/d\), by the Chinese remainder theorem. It equals one at every member of \(A\) before Fourier transformation. Cauchy and discrete Parseval give \(\sum_{(b,d)=1}|S(b/d)|^2\ge |A|^2\prod_{\ell\mid d}\nu_\ell/(\ell-\nu_\ell)\). Sum over \(d\le z_0\); the frequencies have spacing at least \(z_0^{-2}\). The additive large sieve gives the displayed inequality, with empty \(A\) immediate.

For clarity, restrict the denominator to divisors of the product of the primes \(\ell\le z_0^\gamma\). Normalize their positive Euler-product weights to a probability distribution. Inclusion at \(\ell\) has probability \(\nu_\ell/\ell\), so the expected \(\log d\) is \(\le2\sum_{\ell\le z_0^\gamma}(\log\ell)/\ell\le 2\gamma\log z_0+O(1)\). Choose a fixed sufficiently small \(\gamma>0\); at least half the weight has \(d\le z_0\) by Markov's inequality. The full restricted product is \(\prod_{\ell\le z_0^\gamma}(1-\nu_\ell/\ell)^{-1}\gg(\log Y)^2/{\mathfrak S}(n)\), by Mertens' estimate, treating \(\ell=2\) separately. Consequently \(r_Y(n)\ll P{\mathfrak S}(n)\) uniformly in the window. [Montgomery–Vaughan, *The large sieve* (1973)](https://doi.org/10.1112/S0025579300004708)

Use the same product for \(\mathfrak S(n)\) at odd \(n\). Write \({\mathfrak S}(n)^2=\sum_{d\mid n}b(d)\), with \(b\) nonnegative, supported on odd squarefree integers, multiplicative there, and \(b(\ell)=(1+1/(\ell-2))^2-1=O(1/\ell)\). The number of multiples of \(d\) in the window is at most \(H/d+1\). Summing and bounding the Euler products yields
\[
 \sum_{X<n\le X+H}\mathfrak S(n)^2
 \le H\prod_{\ell>2}(1+b(\ell)/\ell)
     +\prod_{2<\ell\le X+H}(1+b(\ell))
 \ll H+(\log X)^{O(1)}\ll_\theta H .
\]
Hence the second moment on even targets is at most \(c_2 HP^2\). Targets with \(r_Y(n)<c_1 P/2\) contribute at most \(c_1 HP/2\) to (11). Cauchy–Schwarz on the others gives at least \(c_1^2 H/(4c_2)\) distinct even targets. Substituting \(X=g\) guarantees a Goldbach number in \((g,g+\lfloor g^\theta\rfloor]\); thus the next even Goldbach number has the asserted gap. These conclusions use the predicate \(p,q\in\mathbb P,\ p+q=n\) throughout.

For the explicit example one can take \((\theta,y,\beta)=(3/125,263/500,91/2000)\); all three inequalities \(21/40<y,\ 1/22<\beta,\ y\beta<\theta\) are strict. Pintz's §14 also states the uniform long lower bound at some unspecified \(b_0<21/40\). With that published statement, the same proof works whenever \(b_0/22<\theta\le1\) on choosing \(b_0<y<\min(1,22\theta)\). This includes the exact endpoint \(21/880\). The \(Y\) in this endpoint argument is chosen using \(b_0\). No numerical value of \(b_0\) is required for the explicit exponent \(3/125\). [Pintz, p. 389](https://www.numdam.org/item/JTNB_2009__21_2_357_0.pdf#page=34)

For completeness, if \(\theta>1\), choose a fixed \(0<y<1\) and the same \(Y\). Take any prime \(q\in(X+H/3,X+H/2]\) and \(Y<p\le2Y\) prime. All sums lie in the required window. The PNT gives \(\gg H/\log X\) choices of \(q\) and \(\gg Y/\log X\) of \(p\). Apply the same second moment only to even targets in \((X+H/3,X+3H/4]\), on which both summands exceed \(z_0\). Their logarithms have the same order as \(\log X\) for fixed \(\theta,y\). This gives both conclusions also in this range.

## 8. Audit of the long exponent

The published BHP article occupies pp. 532–562. Its working parameter in (1.1) lies in \((0.524,0.535)\); the final loss calculation in §6 sets it to \(0.525\). The former interval alone does not give a prime count at each parameter in it. On substituting \(b=1049/2000\), the two strict comparisons used in the auxiliary arguments for Lemmas 16 and 17 have respective slacks
\[
 \frac{3b-1}{2}-\left(\frac13-(2b-1)\right)=\frac{29}{12000},
 \qquad
 \frac{3b-1}{2}-\left(\frac{2-2b}{3}-(2b-1)\right)=\frac3{160}.
\]
The first comparison allows all \(b>11/21\). These two local tests survive at the proposed value. Lemma 13 also uses the piecewise sifting ranges and the parameter-dependent bounds on its two moduli. Lemmas 14 and 15 impose the two-dimensional sieve conditions with their exponent margins. Lemmas 16 and 17 use these results on selected ranges of distinguished factors. Lemma 18 adds the factor-grouping tests used in the loss calculation. The paper then proceeds to §6; its last numbered lemma is 18. The four bounds in the final integration total \(0.30+0.06+0.21+0.34=0.91\) at the published parameter. The omitted portions of the subdivision and the effect of moving all its region boundaries prevent us from inferring the same upper bound at \(1049/2000\). We retain \(21/40\) as the explicit long input, with the separate qualitative statement from Pintz used only where specified. [Baker–Harman–Pintz, §§4–6](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=17) · [Exact local comparisons](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Bounds.lean)

## 9. Reproduction and formal statements

The standalone package uses Lean 4.36.0 with no external packages. The short certificate has two inputs in source form. The polygon file contains the proposed vertices, value-level partitions, monomials and method numbers. The Python verifier solves each fractional-cover system over \(\mathbb Q\), computes every affine endpoint test and constructs the entire outer mesh and the upper prefix table deterministically. Its verification mode checks the recorded JSON and Lean ledger byte for byte. The Lean checker reads the stored witnesses as data, tests the polygon geometry and the admissibility of each run, and computes the cell bounds using integer division. An invalid table lookup has cost larger than the whole available mass. [Witness polygons](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Polygons.lean) · [Independent Lean arithmetic](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Check.lean)

| Statement | Scope of the kernel check |
|---|---|
| **prime_iff**, **prime_ledger**, **sound_minorant** | Ordinary primality by divisors, exact signed identity, and a pointwise lower bound for every integer and legal cutoff, with all three choices on each positive branch. [Primes](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Primes.lean) · [Reverse Buchstab](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Reverse.lean) |
| **complete_replay**, **inward_replay**, **omega_upper_sound** | The polygon vertex inequalities, full inner prefix tables, outer coverage, Watt witness inequalities, aggregated outward and inward bounds, and the rational envelope given the scalar Buchstab bounds. Python also reports the minimum relative endpoint surplus. [Debit replay](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Replay.lean) · [Credit replay](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Recovery.lean) · [Bounds](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Bounds.lean) |
| **verifiedDebit_sum**, **prime_count_from_branches** | Identifies the costs returned by all 61 groups of eight strips with the exact budget. Adds oriented branch comparisons and reference bounds at a good start, deriving the prime lower bound \(h/(100L)\) in the chosen normalization. [Analytic input types and derivation](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/AnalyticBridge.lean) |
| **tile_mass**, **rational_prime_pairs_and_gaps**, **prime_pairs_and_gaps** | Charges distinct reflected bad starts, counts actual prime pairs in disjoint tiles, extracts distinct rich even targets by integer moments, and bounds the next gap. The last statement specializes to \(3/125,\ 263/500\). Its witnesses satisfy both ordinary primality predicates and the sum equality. [Transfer](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/Transfer.lean) |

The formal hypotheses at the analytic boundary are explicit. For a good start, **AnalyticRow** takes the PNT reference count, the per-strip rational majorants for the reference debit with its collar allowance, and the separate signed comparisons with their total error tolerance. Rational upper approximations with arbitrarily small slack suffice; the limiting real integrals for each group are bounded by its rational allocation in §6, so the aggregate finite-interval discrepancy can be placed in the collar allowance. At the Goldbach scale **ScaleInputs** takes quantified lists of long primes and exceptional starts, integer floors, the sum of the tile capacities and the quadratic sieve bound. Its constructor **ScaleInputs.of_sieve** derives both moment conditions from individual full-block capacities, coverage of at least half the window, the pointwise sieve majorant and the mean square of its singular factor. Sections 2–7 prove the estimates used to supply these data in ordinary mathematics. In particular the displayed Lean implication has analytic hypotheses; the Mellin transform, prime number theorem, fundamental lemma, large-value estimates, reference limiting integrals and large sieve have no formal analytic library here. Standard kernel axioms used by the proof terms are checked by the audit file. [Short-count theorem](../../lean/Sub140PublishedShort1Plus1/Sub140PublishedShort1Plus1/ShortCount.lean) · [Axiom audit](../../lean/Sub140PublishedShort1Plus1/VerifyAxioms.lean)

From the workspace root, use these commands. The verifier requires only the Python standard library.

~~~sh
guard10() {
  systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
(cd tracks/wave21_1plus1_sub140_published_short && guard10 python3 sub140_published_lab.py --verify)
(cd lean/Sub140PublishedShort1Plus1 && guard10 lake build)
(cd lean/Sub140PublishedShort1Plus1 && guard10 lake env lean VerifyAxioms.lean)
(cd lean/Sub140PublishedShort1Plus1 && guard10 lake env leanchecker --fresh Sub140PublishedShort1Plus1)
~~~

All four commands exited successfully on 2026-11-30. The fresh kernel replay took 13 minutes 59.7 seconds of wall time and peaked at 5.6 GiB in its 10 GiB scope. The guarded axiom audit reported exactly the three standard axioms **propext**, **Classical.choice** and **Quot.sound**. The package sources contain no proof placeholders, extra axioms or native computation proofs.
