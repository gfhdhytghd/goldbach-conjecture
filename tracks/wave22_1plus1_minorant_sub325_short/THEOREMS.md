# A signed long prime minorant for power savings in short Goldbach intervals

Let \(E(X,H)\) count the even integers \(n\ge4\) in \((X,X+H]\) having no representation \(p+q=n\) with both \(p,q\) prime. The two primes may coincide.

**Theorem 1.** Suppose \(17/150<\theta\le1\). Fix a rational \(0<a\le\min(1/100,\theta-17/150)\). There are effectively computable \(d_a,C_a,X_a>0\) such that, for every real \(X\ge X_a\),
\[
 E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta-d_a}.
\]
There are two choices of external density input.

* **A, published inputs.** Huxley's hybrid estimate alone gives the same assertion with boundary \(7/60\) and \(a\le\theta-7/60\). Applying the Guth–Maynard **large-values** theorem separately to the zero-detecting polynomial of each character improves the boundary to \(17/150\). Summing this individual estimate loses a power of the conductor cutoff. Section 4 pays for that loss only on a strip bounded away from 1. The published zeta zero-count theorem by itself would cover only conductor one.
* **B, fixed-modulus density.** Chen–Gupta–Li v2, Theorem 1.2, gives the second boundary directly on the middle strip. The proof near 1 is the same effective classical argument in both cases.

All deductions specific to this track, including the character application of the published large-values theorem and the signed minorant's central estimate, are arguments of this manuscript. Thus \(\theta=23/200,7/60,2/17,59/500,3/25\) all qualify. The strict infimum is sharp for the two scale tests used here. The theorem makes no endpoint assertion. The local Lean package verifies the finite sieve, rational certificates and exceptional-set transfer. Its final counting theorem takes the analytic block bounds as hypotheses. [Guth–Maynard, *Ann. of Math.* 203 (2026), Theorem 1.1 and §13.1](https://doi.org/10.4007/annals.2026.203.2.6) · [Huxley, *Acta Arith.* 26, (1.1)](https://doi.org/10.4064/aa-26-4-435-444) · [Chen–Gupta–Li, pinned v2](https://arxiv.org/html/2507.08296v2#S1.Thmtheorem2).

## 1. Scales and weights

Write \(L=\log X\), \(e(t)=\exp(2\pi it)\). For the strongest result take \(y_0=17/30\); for the Huxley-only calculation take \(y_0=7/12\). Put
\[
 y=y_0+a,\quad b=y_0/5+a,\quad Y=X^y,\quad H=\lfloor X^b\rfloor,\quad h=b/y.
\]
Use smooth weights \(0\le W_F(x)=w_F(x/Y),\ W_G(x)=w_G((X-x)/Y)\le1\). The respective supports are \([1/4,3/4]\), \([1/8,7/8]\) in scaled coordinates. Take unit plateaux on \([3/8,5/8]\), \([1/4,3/4]\). Smooth switches made from \(\exp(-1/t)1_{t>0}\) have computable seminorms. Then \(J(n)=\int W_F(x)W_G(n-x)\,dx\ge Y/4\) for \(X<n\le X+H\), since \(H/Y\to0\).

We choose a small fixed deficit \(u_0>0\) in §4. Choose a positive rational \(\omega\) with \(10^8\omega\le a u_0\), further decreased once by the absolute effective constant in §5. Set
\[
 j=8(1+\lceil1/a\rceil),\quad s=\omega/(10^5j^2 2^j),\quad
 v=s/1000,\quad \lambda=v/10^6,\quad g=\lambda/8,\quad d_a=\lambda/32.
\]
Let \(P_c=\lfloor X^\omega\rfloor,\ P=\lfloor X^\lambda\rfloor,\ Q_0=\lfloor X^{b-4\lambda}\rfloor\).
At a reduced fraction \(a_0/q\), write \(\xi=\alpha-a_0/q\bmod1\). Define \(C\) by \(q\le P_c,\ |\xi|\le P_c/(qY)\), and \(M\) by \(q\le P,\ |\xi|\le1/(qQ_0)\). Use \(A=M\setminus C\) and \(\mathfrak m=\mathbb T\setminus(C\cup M)\). Fraction spacing separates distinct centers within each family and across families, since \(2P_c^2<Y,\ 2P<Q_0,\ P_c/Q_0+P P_c/Y<1\). Central and wide arcs at a common center may overlap.

The short coefficient is \(W_F\Lambda\). The long coefficient is \(W_G\nu\), with \(\nu\le L1_{\mathbb P}\) on its support. Use \(S_F,S_\nu\) for their exponential sums and \(R_U(n)=\int_U S_FS_\nu e(-n\alpha)\,d\alpha\). The three coefficients \(R_C,R_A,R_{\mathfrak m}\) are real by conjugation symmetry. We keep \(u=1-\Re\rho\) for zero deficits and \(\delta\) for the deficit of the possible exceptional real zero.

## 2. Depth-two Buchstab sieve and exact separation

Use the fixed exponents
\[
 \alpha_0=13/30,\qquad \beta_0=17/30,\qquad w=2/15=\beta_0-\alpha_0 .
\]
Use multiplicative dyadic marks to allow smooth central models without paying a Perron height in the zero estimates. Choose a fixed smooth, nonnegative partition \(\psi_j(p)=\psi(\log_2p-j)\) summing to 1, with \(\psi\) supported on \([-1,1]\). The difference of two translates of a smooth rising unit switch gives one. Mark each distinct prime \(p\le2X\) independently with the value \(2^j\) of probability \(\psi_j(p)\). This is a finite average defining a deterministic coefficient. The same prime always has the same mark within a realization. Each mark is between \(p/2\) and \(2p\).

Call a prime small if its mark is \(<X^w\), medium if the mark is in \([X^w,X^{\alpha_0})\), and large otherwise. For a factorization of \(m\) write \(R(m)\) for the indicator that no prime divisor is small, \(t=t(m)\) for the number of **distinct** medium prime divisors, and \(B(m)\) for the indicator that some subset of the prime **occurrences** has mark product in \([X^{\alpha_0},X^{\beta_0}]\). All definitions below are on the long support, where \(X/2<m<X\).

**Lemma 2 (pointwise identity).** For each marking use the weight
\[
 U(m)=R(m)-\sum_{p\ {\rm medium},\,p\mid m}R(m/p)
       -1_{\{m=pq,\ p,q\ {\rm large\ primes},\,p\le q\}}
       +R(m) B(m)(t-1)_+.                                            \tag{2}
\]
The third term counts an unordered pair once. Then
\[
 U(m)=1_{\mathbb P}(m)-D(m),\qquad
 D(m)=R(m)(1-B(m))(t-1)_+ .
\]
Indeed a prime on the support is large. A rough composite with no medium prime has exactly two large factors since \(3\alpha_0>1\). A rough composite with at least one medium prime has base weight \(1-t\). On a nonrough integer all four terms vanish. In the ordinary two-step Buchstab ordering put small primes first, then medium primes in numerical order, then large primes. For each medium divisor except the first there is exactly one positive correction, indexed by the least remaining medium divisor. This gives \((t-1)_+\), also for repeated primes. Thus (2) retains all positive leaves on balanced factorizations and drops the others. It recovers leaves using *any* balanced subset of the full factorization. Testing just the first two selected primes would give a different density. On rough factorizations there are at most seven occurrences, since \(8w>1\). In particular \(|U|\le7\).

Let \(U_0=\mathbb E U\). Normally set \(\nu=L U_0\). If §4 selects a quadratic character \(\chi_1\) of conductor \(r\le P_c\), set instead
\[
                 \nu(m)=L U_0(m)(1-\chi_1(m))/2.                       \tag{3}
\]
This factor lies in \([0,1]\). Averaging and multiplication preserve \(\nu\le L1_{\mathbb P}\), even on integers with negative weight. Every nonzero coefficient occurs at a prime or at a rough integer, hence on the units of all \(q\le P_c\) for sufficiently large \(X\). We use \(\|S_\nu\|_{L^2(\mathbb T)}\ll\sqrt Y L\).

**Lemma 3 (exact Type I and Type II representation).** The first two rows of (2) are of the form \(\sum_d a_d\sum_k R(k) f(dk)\) with \(d=1\) or a medium prime \(d\le2X^{\alpha_0}\). Expand \(R(k)=\sum_{e\mid k,\ e\mid\prod_{p\ {\rm small}}p}\mu(e)\). Terms with \(de<4X^{\alpha_0}\) are Type I with a free last integer. In each other term read the distinct prime divisors of \(e\) in increasing order. There is a unique prefix \(vp\) with
\[
 d v<4X^{\alpha_0}\le d v p\le 8X^{\beta_0},\qquad P^+(v)<p .
\]
The remaining divisors of \(e\) are small marked primes greater than \(p\). Summing their signed divisibility indicators exactly gives \(1_{P^+_{\rm small}(k')\le p}\), with \(d v p\, k'=m\) and maximum 1 for an empty set. Thus \(dvp\), the order test on \(v\), and the pre-crossing threshold are entirely on the left of a bilinear sum. The coefficients at a fixed left product are divisor bounded.

For the single cross comparison use the discrete Fourier series of \(1_{[0,N/2)}\) on \(\mathbb Z/N\mathbb Z\) with \(N=2\lceil4X\rceil+2\), evaluated at \(p-P^+_{\rm small}(k')\). Both arguments are positive integers at most \(2X\). The series is **exact**, including equality, and its normalized coefficients have modulus \(\le\min(1,1/(2\min(j,N-j)))\) for nonzero \(j\), by the geometric series and \(\sin(\pi j/N)\ge 2\min(j,N-j)/N\). The total absolute cost is \(O(1+\log X)\); the two phases become separate bounded coefficients. Reversing the difference or subtracting the equality indicator treats strict order. Equality itself has normalized Fourier \(\ell^1\) cost 1. There is no truncation error.

For the negative large pair in (2) both sizes are between \(X^{\alpha_0}/2\) and \(2X^{\beta_0}\). Use the same exact order comparison. For the positive row enumerate the at most seven ordered prime occurrences and their dyadic marks. The number of label tuples is \(O((1+L)^7)\). Each tuple with \(B=1\) specifies a fixed balanced index set (use the first in lexicographic order). Its actual product and its complement are both in \([cX^{\alpha_0},C X^{\beta_0}]\) on the support, for absolute \(c,C>0\). Keep the primes in increasing order, partitioning ties and strict comparisons if necessary to count distinct medium prime divisors. Fixing such a pattern fixes \(t\). Every order/equality constraint across the split has the exact separated representation above. Constraints on only one side stay there. This proves the assertion with polylogarithmic total separation cost and \(O_\epsilon(X^\epsilon)\) grouped coefficients. The exact decomposition holds before averaging the marks. No count of mark assignments enters its norm bound. The mask (3) is a sum of two multiplicative twists in Type II.

## 3. Retained main-term density

For \(k\ge2\) integrate in \(t_1,\ldots,t_{k-1}\), putting \(t_k=1-\sum_{i<k}t_i\). On the ordered simplex \(w\le t_1\le\cdots\le t_k\), define
\[
 d_k=\int \frac{(\#\{i:t_i<\alpha_0\}-1)_+}{t_1\cdots t_k}
 \,1_{\{\text{no subset sum in }[\alpha_0,\beta_0]\}}\,dt_1\cdots dt_{k-1}.
                                                                    \tag{4}
\]
These are Buchstab integrals after resolving the rough cofactor into its prime factors. Ordering cancels the \(1/k!\) in the symmetric formula. There is no contribution from \(k=2\) as \(2\alpha_0<1\).

**Lemma 4 (rational upper sums).** The lost mass satisfies
\[
 \sum_{k=3}^7 d_k\ \le\ 1910487965299/2016000000000 < 19/20 .
\]
For \(k=3,4,5\) use grids with denominators \(N=600,180,90\), respectively. Suppose the first \(j<k-1\) lower integer coordinates sum to \(u\), with latest coordinate \(l\) (initially \(Nw\)). Enumerate \(l\le i\le\lfloor(N-u)/(k-j)\rfloor\). This covers the projection since each remaining coordinate is at least \(i/N\) at its lower endpoint. At a complete cell take \(g=\max(l,N-u-k+1)\) as a lower endpoint of the last coordinate in grid units. An upper bound for the multiplicity is \(D=(\#\{i<N\alpha_0\}-1)_+\), counting \(g\) also. For a subset of the first \(k-1\) indices with lower sum \(v\) and cardinality \(h'\), skip the cell if \([v,v+h']\subseteq[N\alpha_0,N\beta_0]\). Testing subsets excluding the last coordinate suffices by complementation. Charge each remaining cell at most
\[
 10^{-9}\left\lceil\frac{10^9 N D}{g\prod i}\right\rceil .
\]
This is the full box volume times an integrand upper bound, rounded upwards. Closed faces have zero measure. The following integers are the sums in units \(10^{-9}\).

| Factors | Cells visited | Positive cells | Upper sum |
|---:|---:|---:|---:|
| 3 | 10981 | 5430 | 814955419 |
| 4 | 4894 | 607 | 113379391 |
| 5 | 674 | 67 | 16031779 |

For \(k=6,7\) charge the whole simplex by \((k-1)(1-kw)^{k-1}/(k!\,(k-1)!\,w^k)\), giving \(27/8192\) and \(1/5160960\). This proves the lemma. Both implementations recompute the cells, including their dependent-coordinate bounds. [Integer verifier](minorant_short_lab.py) · [Lean certificate](../../lean/MinorantPowerSavingSub325Short1Plus1/MinorantPowerSavingSub325Short1Plus1/Density.lean).

We will also use the continuous **finite-\(X\)** loss densities \(d_k(m)\). In the symmetric version of (4), with \(t_i=\log x_i/\log m\) and \(\prod x_i=m\), insert the independent smooth label partition at each \(x_i\), defining the loss by the labels as in (2), counting occurrences. Do this for all \(t_i>0\), imposing roughness with the marks. Then \(d_k(m)=d_k+O(1/L)\) uniformly on the long support, effectively. Indeed a contributing coordinate is at least \(w-O(1/L)>1/8\). The label exponents differ from \(t_i\) by \(O(1/L)\). The integrands agree off \(O(1/L)\)-neighborhoods of the finitely many coordinate and proper subset-sum faces. Each has this order of measure by integrating in a coordinate with coefficient \(1\) or \(-1\) after eliminating \(t_k\). The integrands are uniformly bounded there. In particular \(\sum d_k(m)\le24/25\) eventually. Keeping the \(m\)-dependent densities in the central model avoids treating an \(O(1/L)\) approximation as an \(o(\delta L)\) error.

## 4. The density estimates and effective repulsion

Use the primitive family up to \(Q=X^{2\omega}\), including zeta. This accommodates twisting a central character by (3). All zero counts below include multiplicity. Write \(T_*=X^{1-y+2\omega}\). Factors of 2 in heights are absorbed by an extra \(\omega\) in the exponent. The central proof uses the following two estimates in disjoint ranges.

**Lemma 5 (bulk).** Up to \(2T_*\), one has \(\sum_{\chi}^{*}\sum_{u\ge u_0}X^{-u}\ll_a X^{-a u_0/2}\) for all sufficiently large \(X\). For the Huxley route use \(y_0=7/12\); for the other two routes use \(17/30\).

For the first assertion apply Huxley's (1.1) with \(q_0=1\). Its exponent before weighting is \((12/5)(1-y+7\omega)u+O(\omega)\). For B, put \(c=\log_X q,\ t=\log_X(2T_*)\). The two CGL bases at fixed modulus are \(7c/3+2t\) and \(30(c+t)/13\); their difference is \((c-12t)/39\le0\). Sum over moduli, choosing the arbitrary small loss below \(\omega\). For A it suffices to have, for **one** primitive character,
\[
 N(1-u,T,\chi)\ll_\epsilon (q(T+3))^{(30/13)u+\epsilon},
                     \qquad 0<u\le1/2 .                                  \tag{5}
\]
We give the deduction from published inputs below. Summing (5) over the family costs at most \(Q^2\); we use the same allowance for B. On \(u_0\le u\le1/2\) the normalized exponent is at most
\[
 [ (30/13)(13/30-a+5\omega)-1]u+8\omega\le -a u_0.
\]
The Huxley calculation gives the same conclusion with \(12/5\) and \(5/12\). Partial summation costs at most a logarithm. On \(u\ge1/2\) the ordinary count gives \(Q^2(T_*+3)L^{O(1)}X^{-1/2}\). This proves the lemma. [Huxley, Theorem 3 and (1.1)](https://doi.org/10.4064/aa-26-4-435-444) · [CGL v2, Theorem 1.2](https://arxiv.org/html/2507.08296v2#S1.Thmtheorem2).

**Proof of (5).** Write \(\sigma=1-u,\ U=q(T+3)\). For \(\sigma\le7/10\), Montgomery's exponent \(3/(2-\sigma)\le30/13\) suffices. For \(\sigma\ge4/5\) use Jutila's fixed-modulus \(2+\epsilon\) estimate. At the shared endpoint \(4/5\) the middle-range proof also applies. For \(7/10\le\sigma\le4/5\) fix a small \(\eta>0\), \(V=U^\eta,\ Z=U^{1/2}\). Multiply \(L(s,\chi)\) by \(\sum_{d\le V}\mu(d)\chi(d)d^{-s}\), and smooth by \(e^{-n/Z}\). The Dirichlet coefficients are \(\chi(n)\sum_{d\mid n,d\le V}\mu(d)\), zero on \(1<n\le V\). At a zero \(\rho\), shifting the Mellin contour to line \(1/2\) cancels the Gamma residue at zero. The principal pole, if present, is negligible for \(|\gamma|>\log^2 U\) by Gamma decay; low ordinates for this character cost \(O(\log^{O(1)}U)\). Truncate the sum at \(Z\log^2 U\) and the Gamma integral at displacement \(O(\log^2 U)\), with negligible tails by the divisor bound and polynomial growth. Comparing with the constant coefficient gives either a dyadic polynomial of length \(V/2\le N\le Z\log^2 U\) and value \(\gg1/\log U\) at \(\rho\), or a value of \(|L(1/2+i\tau,\chi)|\gg U^{-O(\eta)}Z^{\sigma-1/2}\) within that displacement. The latter uses the trivial bound for the mollifier. Select ordinates separated by \(10\log^2 U\) at a cost \(O(\log^{O(1)}U)\), by the unit-interval zero count. The separated fourth moment for one character is \(\ll_\eta U^{1+\eta}\), giving \(O_\eta(U^{2(1-\sigma)+O(\eta)})\) of the latter type. One may use Montgomery's hybrid fourth moment, Theorem 10.3, or apply the approximate functional equation for \(L^2\) with length \(O(U^{1+o(1)})\) and the separated mean square, also for the differentiated dyadic smooth weights. The condition \(T\ge 1\) suffices. [Montgomery, *Topics in Multiplicative Number Theory*, Chapters 10 and 12](https://doi.org/10.1007/BFb0060851) · [Jutila, Theorem 1](https://journals.msp.org/mscand/article/download/1943/1942/1974).

For the polynomial alternative, absorb the **fixed** \(\chi(n)\) in its coefficients. The reduction of the real parts to \(\sigma\) in Guth–Maynard §13.1 is coefficient-independent: multiply the \(\sigma\)-weighted coefficients by a compact log-coordinate cutoff times \(\exp(-(\Re\rho-\sigma)\log n)\) equal to the latter on the dyadic support, and Fourier invert. Its Fourier \(L^1\) norm is \(O(\log^{O(1)}U)\) uniformly, by cutting off on \([\log N-O(1),\log(2N)+O(1)]\); derivatives of the demodulated cutoff are uniformly bounded. Truncation at \(U^{\eta^2}\) is harmless. Selecting zeros initially separated by \(4U^{\eta^2}\) keeps the shifted ordinates 1-separated, losing \(U^{O(\eta^2)}\). For one dyadic choice this produces a single arbitrary-coefficient polynomial large at all remaining ordinates, with threshold \(N^\sigma U^{-O(\eta^2)}\) after divisor normalization (use the divisor bound with exponent \(\eta^2\)). Its ordinate interval has length \(O(U)\). The polynomial implication of Guth–Maynard (13.1)–(13.2) now applies with height scale \(O(U)\), regardless of the conductor. For clarity, choose \(k\ll1/\eta\) putting \(N^k\) between \(U^{10/(6+10\sigma)}\) and \(U^{15/(6+10\sigma)}\) up to logarithms. For \(N\) above the square root of the lower endpoint take \(k=2\); below it the ratio of endpoints allows a first crossing. If \(N^k\le U^t,\ t=15(1-\sigma)/((3+5\sigma)(18/5-4\sigma))\), their Theorem 1.1 applied to the \(k\)-th power gives the terms \(N^{2k(1-\sigma)},N^{k(18/5-4\sigma)},U N^{k(12/5-4\sigma)}\). Otherwise the mean square gives the first term and \(U N^{k(1-2\sigma)}\). For a direct check set \(A=15(1-\sigma)/(3+5\sigma)\) and \(a'=5/(3+5\sigma)\). The common first exponent is bounded by \(2(1-\sigma)(3a'/2)=A\). On the large-values side the increasing exponent is at most \((18/5-4\sigma)t=A\), and the decreasing exponent is at most \(1+(12/5-4\sigma)a'=A\). On the mean-square side it suffices to check \(1+(1-2\sigma)t\le A\). After multiplication by \((3+5\sigma)(18/5-4\sigma)>0\), the difference is \(50(\sigma-3/4)^2+3/40\). Thus each term has exponent at most \(A+O(\eta)\). Dyadic subdivision of the fixed power costs \(O_\eta(1)\), and its divisor coefficients can be bounded with a separately chosen exponent. The initial value loss raised to power \(k\) costs \(U^{O(\eta)}\). Since \(15/(3+5\sigma)\le30/13\), taking \(\eta\) sufficiently small in terms of the prescribed \(\epsilon\) proves (5). This elementary loss in the number of characters is consequential at large moduli; here the family is deliberately small. [Guth–Maynard, detailed polynomial implication](https://arxiv.org/html/2405.20552v2#S13.SS1).

**Lemma 6 (near the line).** Choose an absolute effective rational \(\epsilon_0>0\) sufficiently small in Pintz's Theorem 2, with \(\epsilon_0<10^{-5}\), and choose \(0<u_0<\min(10^{-9},\epsilon_0^3/2)\). For \(0<z\le u_0,\ T\le2T_*\),
\[
 \#\{(\chi,\rho):\operatorname{cond}\chi\le Q,\ u\le z,\ |\gamma|\le T\}
           \le C_0\exp(.001 z L).                                       \tag{6}
\]
Indeed use \(M=Q,\ K=Q^2\) for the individual and product conductors in (2.13), or apply its family corollary (2.17) directly. The base is \((M^2K^2T^{2\epsilon_0})^{(1+\epsilon_0)z}\). Its exponent coefficient in \(X\)-units is below .0001. To count multiplicities if using distinct zeros, the disk estimate gives \(O(1+zL)\) at one point: on the line \(1+z+1/L\) the usual positive zero sum is \(O(L+1/(z+1/L))\), while each such repeated zero at its own ordinate contributes \(\gg1/(z+1/L)\). This factor fits the spare slope with an absolute constant. \(C_0\) is effective and independent of \(\omega,a\). This use of a log-free estimate with arbitrarily small height slope is important for a product of up to seven prime measures. [Pintz, *Banach Center Publications* 118 (2019), Theorem 2 and Corollary 2](https://doi.org/10.4064/bc118-14) · [full text](https://arxiv.org/pdf/1804.05552) · [publisher's refereeing policy](https://www.impan.pl/en/banach-center-publications?layout=default).

Set \(M_0=1/(1000\omega)\). Up to height \(2T_*\) all these zeros have \(uL\ge M_0\), except possibly one simple real zero \(1-\delta\) of a primitive quadratic character \(\chi_1\) of conductor \(r\le Q\). At low heights use the joint Landau–Page region; at heights \(\ge10\) the conductor part in Khale's denominator is \(O(\log Q)\) with coefficient \(10.5\) for its leading term, and the height part is \(o(\omega L)\) effectively. These bounds allow the displayed \(1000\). Call the other zeros regular. Put \(D=\min(1,\delta L)\) in the selected case and \(D=1\) otherwise. The individual effective real-zero gap gives \(D\gg r^{-1/2}/L\) when selected, and \(r>400000\) eventually. We use only this elementary strength. [Khale, Theorem 1.1](https://doi.org/10.1093/qmath/haae010) · [Thorner–Zaman, *Forum Math.* 36 (2024), §2](https://doi.org/10.1515/forum-2023-0091) · [full text, Lemmas 2.1–2.3](https://arxiv.org/pdf/2208.11123v4).

For a regular zero with \(u\le u_0\), induce both characters to a common modulus \(\le Q^2\). For \(D<1\) the regular zero has real part smaller than \(1-\delta\), by the preceding separation. Jutila's Theorem 2 with \(B'=[r,\operatorname{cond}\chi](1+|\gamma|)\) gives
\[
 D\ge \frac{(1-6u)L}{8\log B'}(B')^{-2.01u/(1-6u)}
 \ge \tfrac14 e^{-(7/8)uL}.
\]
Here \(\log B'/L<.434\), and \(2.01(.434)/(1-6u_0)<7/8\). At \(|\gamma|\le X^{2\omega}\) replace \(7/8\) by \(.01\). Bounded \(B'\) below Jutila's effective starting point is harmless: the finitely many possible real conductors have an effective individual gap, excluding \(D<1\) eventually. Both weaker inequalities with the factor \(1/4\) hold also for \(D=1\). These uses of repulsion and of (6) permit \(\delta L\) to be much smaller than every fixed inverse power of \(\log X\). [Jutila, *On Linnik's constant*, Theorem 2](https://journals.msp.org/mscand/article/download/1943/1942/1974).

## 5. Central arcs for products of prime factors

We describe how to obtain the long character estimates on the **translated interval of length \(Y\)**. An untwisted Buchstab integral on a full dyadic interval would not suffice here. For a primitive antecedent \(\chi\) let \(G_\chi(\xi)\) be the long character sum for \(L U_0\) with \(W_G\), before masking. Write \(\mathcal F_G[f](\xi)=\int W_G(m) f(m)e(\xi m)\,dm\), and \(o(m),e_0(m)\) for the odd- and even-index sums of the densities \(d_k(m)\). Its model has the following nonzero entries:
\[
 \begin{split}
 H_0(m)&=\frac{L}{\log m}(1-o(m)-e_0(m)),\\
 H_1(m)&=-\frac{L}{\log m}\,m^{-\delta}(1-o(m)+e_0(m)).
 \end{split}                                                           \tag{7}
\]
The first belongs to the trivial character; the second belongs to \(\chi_1\), if selected. The short models for \(W_F\Lambda\) are \(1\) and \(-x^{-\delta}\).

**Lemma 7 (central error norm).** In each slot, subtract these model transforms. On \(|\xi|\le P_c/Y\) the sum over all relevant primitive characters of the remaining \(L^2(d\xi)\) norms is \(\le \epsilon_1\sqrt Y D\), with any fixed effective tolerance, say \(\epsilon_1=10^{-8}\), on decreasing the absolute cap on \(\omega\). The claim permits a separate \(o(\sqrt Y D)\) from power errors. We prove it for the entire primitive family of §4 in the long slot.

For distinct prime factors the expectation of the lost coefficient of length \(k\) is exactly the symmetric prime sum with ordered dyadic labels, coefficient \(D_{\bf j}/k!\), and weights \(\prod_i\psi_{j_i}(p_i)\); \(D_{\bf j}\le6\) is the loss decided purely by the labels of the tuple. Remove the restriction of distinctness and replace each prime indicator by \(\Lambda(n_i)/\log n_i\). An error then requires either a repeated prime of size \(\gg X^w\) or a proper prime power \(v=p^e\gg X^w\) dividing a long integer. The absolute total error on the support, including \(L\), is
\[
 \ll_\epsilon X^\epsilon(YX^{-w/2}+\sqrt X).
\]
Indeed the number of proper powers \(\le z\) is \(O(\sqrt z\log z)\); partial summation bounds the reciprocal tail, and each divisor contributes at most \(Y/v+1\) hits. The same bound applies to squared repeated primes. Use a fixed divisor bound for multiplicities; sums over compatible marks cost at most a fixed log power. The original prime row also admits this replacement. All such per-character supremum errors fit the lemma after multiplying by \((2P_c/Y)^{1/2}\) and \(O(Q^2)\). Missing Euler factors on imprimitive induction disappear on the actual rough support. Changes after the prime-power replacement have the same error budget.

For each remaining dyadic box put \(N_i=2^{j_i}\). We have \(N_i\gg X^w,\ \prod N_i\asymp_k X\). There are \(O_k(L^{k-1})\) possible boxes since the last index is fixed to \(O_k(1)\) choices. Use the Fourier transform in the natural log coordinate, with kernel \(\exp(-itu)\). The \(i\)-th measure has atoms
\(\psi_{j_i}(n)\Lambda(n)\chi(n)/(n\log n)\) at \(\log n\). Its transform \(B_i(t)\), for \(|t|\le T_*\), consists of its pole and zero transforms, with signs \(+\) and \(-\). For a nontrivial zero each transform satisfies
\[
 \left|\int \frac{\psi(\log_2 x-j_i)}{\log x}\,
             x^{-u+i(\gamma-t)}\,\frac{dx}{x}\right|
 \le C_h L^{-1}N_i^{-u}(1+|t-\gamma|)^{-h}.                            \tag{8}
\]
This follows by integration by parts on a fixed-width log interval. Shift the smooth explicit formula for \(-L'/L\) to a fixed left half-integer, chosen far enough to save \(X^{-10}\) uniformly. After translating height by \(t\), the functional equation gives a logarithmic bound there and the smooth kernel is integrable. Trivial zero residues have (8) with \(\gamma=0,\ u\ge1\) and are \(O_h(L^{-1} N_i^{-1}(1+|t|)^{-h})\) in total on a fixed contour. They can be integrated against at most polylogarithmic factors and give a power saving even after the character sum. For the nontrivial zeros truncate at \(2T_*\); tails for \(|t|\le T_*\) are negligible by (8), the unit-interval zero count and, if necessary, more integrations by parts.

Fourier inversion of the product measure pairs \(\prod_i B_i(t)\,dt/(2\pi)\) with
\(K_t(\xi)=\int W_G(m)m^{it}e(\xi m)\,dm\). Its full-line \(\xi\)-norm is \(\ll\sqrt Y\) by Plancherel. The omitted \(|t|>T_*\) contribute \(O(X^{-10})\) on the central interval: there \(|t|Y/X\gg X^{2\omega}\) dominates \(Y|\xi|\le X^\omega\), so repeated integration by parts in \((X-m)/Y\) gives \(O_h(Y(|t|Y/X)^{-h})\). The original finite \(B_i(t)\) have uniform polylogarithmic bounds. This truncation can use an order depending on \(\omega\). For the error at retained heights it suffices to bound the integral of the absolute spectral products using (8) with **fixed** \(h=8\). We detail this step because a logarithmic loss on a very near regular zero is unacceptable.

Suppress the common factor \(L^{-k}\). The unrestricted row sum of \((1+|t-\gamma|)^{-8}\) over one character is \(O(L)\) at the retained heights. Expand by whether a factor is a model transform or a regular zero. A product of model factors from one character has either only poles or only copies of the real zero. Inverting all their frequencies gives the smooth multiplicative convolution. The pole factor has log density \(\psi_{j_i}(x)/\log x\); a real factor adds \(-x^{-\delta}\). Consequently the real product gains **exactly** \((-1)^k m^{-\delta}\). Changing \(u_i=\log x_i\) to \(t_i=u_i/\log m\) at \(\sum u_i=\log m\) gives the Jacobian \((\log m)^{k-1}\). This proves (7), including the factor \(L/\log m\). The high-frequency tails of the model-only inversion satisfy the same truncation bound.

The other products obey the following estimates, summed over primitive characters.

1. **Every factor regular and \(u_i\ge u_0\).** Anchor at a smallest deficit \(u\). Then \(\prod N_i^{-u_i}\ll X^{-u}\). Integrate the anchor kernel in \(t\); all other ordinate row sums cost \(O(L)\) each. Lemma 5 absorbs these logs and gives \(o(D)\), since \(D\gg X^{-\omega}/L\) and \(a u_0\gg\omega\).
2. **Every factor regular, with both deficit ranges represented.** Anchor at any near zero. Their total number is \(\ll C_0 X^{.001u_0}\) by (6). At least one other factor supplies \(X^{-u_0/8}\). Integrate the anchor and bound the remaining kernel row sums by \(O(L)\) per factor. This also gives \(o(D)\).
3. **Every factor regular and \(u_i<u_0\).** Put \(a_i=\log N_i/\log(\prod N_j)\), so \(\sum a_i=1\) and \(a_i\ge1/8\) eventually. Divide the \(i\)-th weight by \(D^{1.01a_i}\). Repulsion leaves a decay \(\ll \exp(-.01u_iL)\), since \(\log(\prod N_j)/L=1+O(1/L)\) and \((1-1.01\cdot7/8)/8>.01\). Integrating any one kernel and bounding the others by one, the tuple sum is at most a fixed constant times the product of \(k\) global near-zero sums of these decaying weights. The sum over tuples of a common character is bounded by that product even with multiplicity. Partial summation of (6), starting at \(uL=M_0\), bounds each sum by \(O(C_0\exp(-.008M_0))\). This gives a small computable multiple of \(D^{1.01}\).
4. **Both model and regular factors.** Only the principal or exceptional character occurs. For \(|t|>X^\omega\) one model kernel gives an integrated \(O(X^{-7\omega})\); other row sums cost polylogs. At lower heights ordinates \(|\gamma|>X^{2\omega}\) have negligible tails even after the length \(2X^\omega\) and polylogs. With an ordinate of deficit \(\ge u_0\), its \(X^{-u_0/8}\) absorbs the ordinary low-height counts (or use the local row bound and sum it by anchoring the model). Otherwise divide the weight of **one** regular factor by \(D^{1.01}\). The low-height repulsion with coefficient .01 and its length exponent \(\ge1/8\) leave decay exceeding .1. The other near factors have their unaltered decay. Integrating the model kernel and using (6) gives a small multiple of \(D^{1.01}\) as in case 3.

Restoring \(L^{-k}\), multiplying by the normalizing \(L\), and summing \(O_k(L^{k-1})\) boxes costs only an absolute constant. The constants multiplying \(\exp(-.008M_0)\) use fixed derivatives in (8), \(k\le7\), \(C_0\), and fixed supports; all are independent of \(\omega\). They are computable. Choose the absolute cap on \(\omega\) by successively halving until those finitely many bounds, including Plancherel and the arithmetic constant in §6, are below the chosen tolerance. All remaining power errors may have \(\omega\)-dependent constants and are subsequently \(o(D)\). This order of choices avoids dependence of a tolerance on its own differentiation order.

For the short raw slot use its smooth explicit formula directly at height \(X^{2\omega}\); above it the scaled phase derivative dominates the central frequency and gives arbitrary power decay. Each retained transform has full-line norm \(\ll\sqrt Y\,Y^{-u}\). Regular zeros with \(u\ge u_0\) cost \(O(X^{6\omega} L^C Y^{-u_0})\) after normalization; the near zeros use the stronger low-height repulsion and (6). This proves Lemma 7. The proof bounds individual norms before summing over primitive characters. It also applies to (3): the map \(\chi\mapsto(\chi\chi_1)^*\) on primitive antecedents is injective (twisting twice returns the same primitive character), and its image has conductor \(\le P_c r\le Q\). On the actual long support every integer is coprime to the moduli in this operation.

## 6. Completing the central coefficient in the real-zero case

On units modulo \(q\), expand the additive twist into characters. The coefficient of an induced character \(\chi\) is \(\chi(a_0)\tau_q(\bar\chi)/\varphi(q)\). Short nonunit prime powers and changes on induction have cost \(O(qL^2)\) per polynomial. After integration on \(C\) this is \(O(P_c^3 L^{O(1)})=o(YD)\). For (3) the principal model equals \(H_G=(H_0-H_1)/2\); the \(\chi_1\) model equals \(-H_G\). Each primitive twist in the masked polynomial has already been included in Lemma 7. These two entries represent the long spatial factor \(H_G(m)(1-\chi_1(m))\). With \(z=m^{-\delta}\),
\[
 H_G(m)=\frac{L}{2\log m}\left[1-o(m)-e_0(m)+z(1-o(m)+e_0(m))\right]
 \ \ge\ \frac{1+z}{50}.                                                 \tag{9}
\]
This follows from \(o,e_0\ge0,\ o+e_0\le24/25,\ m<X\). At the same time \(H_G\ll1\). With no selected character of conductor \(\le P_c\), use just \(H_0\ge1/25\).

There is a genuine sign issue before this restriction. For an even number of prime factors the real model of the dropped term has the positive sign. For example the open part of the simplex around \((96,97,99,208)/500\) has four medium factors and no balanced subset. With loss \(1/5\) entirely even and \(z=9/10\), pole mass plus twisted mass would be \(4/5-(9/10)(6/5)=-7/25\). This disproves the proposed algebraic implication from domination of the twisted loss by its ordinary mass. It is a model counterexample, independent of the existence of an exceptional character. Formula (9) handles both parities and every size of \(\delta L\).

Here are details justifying the passage from character models to a lower bound for each block. Summing reduced numerators **first** gives, for two primitive antecedents of conductors \(d_1,d_2\) induced to \(q\),
\[
 c_q(\chi,\psi;n)=\frac{\tau_q(\bar\chi)\tau_q(\bar\psi)}{\varphi(q)^2}
               \sum_{a_0\bmod q}^*(\chi\psi)(a_0)e(-na_0/q).
\]
Put \(S_p=p/(p-1)\) at primes dividing \(n\), and \(S_p=p(p-2)/(p-1)^2\) otherwise. For even \(n\), \(\mathfrak S=\prod S_p\ge1\) by the telescoping product \(\prod_{j\ge2}(1-j^{-2})=1/2\). We use
\[
             \sum_{[d_1,d_2]\mid q}|c_q|\le4\sqrt3\,\mathfrak S .         \tag{10}
\]
Indeed an induced Gauss sum vanishes unless the added factor of the modulus is squarefree and coprime to the conductor; its surviving modulus is \(\sqrt d\). At free primes the absolute sum relative to \(S_p\) is 1 if \(p\mid n\) and \(1+2/(p(p-2))\) otherwise. Their product is at most 4 by comparison with \(\prod_{j\ge3}((j-1)^2/(j(j-2)))^2\). At unequal conductor levels the levels must be 0 and 1; the relative modulus is 0 if \(p\mid n\), \(1/(p-2)\) otherwise. At equal positive levels \(j\), the first two moduli have product \(p^j\). The last sum has modulus at most \(\varphi(p^j)\) if \(p\mid n\), at most \(p^{j/2}\) for \(p\nmid n\) by induction from its primitive antecedent. The relative modulus is at most 1 in the first case, and at most \(p^{1-j/2}/(p-2)\) in the second. Only \(p=3\) can give the additional \(\sqrt3\) here. This proves (10), including \(p=2\) since \(n\) is even. Each model transform has norm \(O(\sqrt Y)\). By Cauchy–Schwarz on the common offset interval at each denominator, (10) and Lemma 7 give an error \(O(\epsilon_1\mathfrak S YD)+o(YD)\); equivalently the tolerance may be divided by the effective absolute constant in this bound. [Montgomery–Vaughan, *The exceptional set in Goldbach's problem*](https://doi.org/10.4064/aa-27-1-353-370) · [AM4, (2.7)–(2.10)](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md).

For the model transforms one can extend the offsets to the real line and complete the moduli to infinity. All fixed logarithmic derivatives of the finite density in (7) are bounded on the long support: in the \(k\)-fold convolution differentiate one smooth log-coordinate factor, bounded in every fixed order by \(O_j(1/L)\), keep the remaining fixed-width integrals, and sum \(O(L^{k-1})\) boxes with the external \(L\). On the physical interval of length \(Y\) the cutoff derivatives consequently give transform decay \(O_j(Y(1+Y|\xi|)^{-j})\) after translation. The short models obey the same bound. The omitted integral per modulus, including \(q>P_c\), costs \(O(Y\min(1,q/P_c))\). For a pole, mixed, or double real pair the total completion error is
\[
                         O_\epsilon(Y X^\epsilon(n,r)/P_c),              \tag{11}
\]
with \(r=1\) for a pole-only model. To verify this, bound the minimum by \((q/P_c)^{1-t}\). The conductor contribution to \(|c_q|\) in a double real pair is at most \(r(n,r)/\varphi(r)^2\) by the Ramanujan sum, and in a nonzero mixed pair it is \(r/\varphi(r)^2\). At free primes the added absolute factors after weighting by \(q^{1-t}\) are \(O(p^{-1-t})\) away from \(n\), \(O(1)\) at divisors of \(n\). Use \(r/\varphi(r)\ll_\eta r^\eta,\ C^{\#\{p:p\mid n\}}\ll_{\eta,C}n^\eta\), and then take \(t,\eta>0\) sufficiently small. All constants here are effective.

At a physical pair \(x,m=n-x\) the completed arithmetic coefficient is \(\mathfrak S(n)\) times the uniform expectation on
\(\mathcal U_{r,n}=\{v\bmod r:(v(n-v),r)=1\}\) of the model character factors, with \(v\) indexing the long variable. One derivation takes a modulus \(K\) divisible by \(r\) and by the small primes, and convolves the two finite Fourier series of \((K/\varphi(K))1_{(v,K)=1}\chi(v)\). Grouping frequencies by reduced denominator gives the above \(c_q\) for \(q\mid K\); their sum is the normalized count of pairs of units with the two character factors. Dividing by the count for two principal factors gives the asserted conditional average by the Chinese remainder theorem. Let the prime and prime-power cutoffs in \(K\) tend to infinity and use (10). This argument fixes the signs in the real pair without replacing a signed coefficient by an absolute Euler product.

Write \(\mu_F,\mu_G\) for the conditional means of \(\chi_1(n-v),\chi_1(v)\), and \(c_{FG}\) for the mean of their product. Either a single-character average vanishes, or \(r\) is odd squarefree and coprime to \(n\), with modulus \(\prod_{p\mid r}1/(p-2)\). Indeed at \(p\nmid n\) the allowed classes exclude \(0,n\bmod p\), and a primitive character at a higher level sums to zero over any fixed unit class modulo \(p\); at \(p\mid n\) the full unit sum vanishes. The surviving quantity is at most \(\sqrt{3/r}<1/365\). For \(r^*=\prod_{p\ge5,\ p\mid r}p\) we have \(|c_{FG}|\le1/3\) whenever \(r^*\nmid n\). At a missing odd prime \(p\ge5\) the local character is Legendre, and its product average over \(v\ne0,n\bmod p\) has modulus \(1/(p-2)\). The map \(v\mapsto v/(n-v)\) ranges over units other than \(-1\). All other local expectations have modulus at most one. Also \(r\le24r^*\) for a primitive quadratic conductor.

The completed integrand in the masked case is \(W_FW_G\mathfrak S H_G\) times
\[
 \mathbb E_{\mathcal U_{r,n}}\!\left[(1-\chi_1(v))(1-z_F\chi_1(n-v))\right],
 \qquad z_F=x^{-\delta}.
\]
For any \(n\) this is \(\ge(1-\mu_G)(1-z_F)\) for the expectation. On the short support \(\log x\ge L/2\) eventually, so \(1-z_F\ge D/4\). If \(r^*\nmid n\), the expectation is \(1-\mu_G-z_F\mu_F+z_F c_{FG}\ge724/1095\). Equations (9) and (11), and \(J(n)\ge Y/4\), now imply
\[
 R_C(n)\gg \mathfrak S(n)Y
 \begin{cases}
  D,&\text{a selected }r\le X^g,\\
  1,&\text{otherwise},
 \end{cases}                                                            \tag{12}
\]
on retained even targets. For \(r\le P_c\) discard \((n,r)>P_c^{1/2}\); if \(r>X^g\) also discard \(r^*\mid n\). For \(r>P_c\) the selected character does not enter the actual unmasked sums on \(C\); use the pole-only model without discards. In (11) the gcd discard gives \(O_\epsilon(YX^{-\omega/2+\epsilon})\), which is \(o(YD)\) for \(r\le X^g\). In that branch \(D\gg X^{-g/2}/L\). In a short block the number discarded is
\[
 O_\epsilon\!\left(X^\epsilon(HP_c^{-1/2}+1)+H X^{-g}+1\right).
\]
The first bound sums \(H/d+1\) over divisors \(d\mid r,\ d>P_c^{1/2}\). The other uses \(r^*\ge r/24\). Thus (12) includes small exceptional conductors for which discarding a whole progression would have been too expensive.

## 7. Annular estimates for all offsets

For a dyadic possibly clipped one-sided interval \(I\) at \(a_0/q\) in \(A\) write \(X^k=Y\Xi\), with \(\Xi\le|\xi|\le2\Xi\) on \(I\). Endpoints and floors give
\(\omega-2\lambda\le k\le y-b+8\lambda\). Use the smooth explicit formula only on the short side. Keep ordinates of sign opposite to \(\xi\) and \(|\gamma|\asymp X^k\), e.g. between \(X^k/10\) and \(32X^k\). All other oscillatory transforms, and the pole and real zero, have arbitrarily small power tails by integration by parts on the scaled short support; the unit-interval zero count sums the tails. The trivial-residue and nonunit errors integrated against \(S_\nu\) are \(O(Y P^2Q_0^{-1}L^{O(1)})\). These assertions follow also from the explicit cutoff argument of AM4 §5. There are \(O(P^4 L)\) center/character/interval terms, including harmless overcounts.

For deficits \(u>v\), Plancherel bounds the squared norm on \(I\) of the sum of short transforms for one character by \(Y L^{O(1)}\sum Y^{-2u}\): two log-coordinate integrations by parts give the normalized Gram kernel \(O((1+|\gamma-\gamma'|)^{-2})\) and polylogarithmic row sums. By Huxley (1.1) the cumulative count for \(u\le1/2\) at the top of the band has exponent \((12/5)(k+2\lambda)u+o(1)\) (constant height factors may be absorbed in the arbitrary small power). The deficit in its slope relative to \(2y\) exceeds \(1/25\), since \(2y-(12/5)(y-b+10\lambda)>1/25\). Beyond \(1/2\) ordinary counting gives deficit \(y-k-2\lambda>1/10\). Choose the epsilon and log allowance \(<v/1000\). Weighted partial summation, taking a square root and using periodic Parseval on the long slot, saves at least \(X^{-v/100}\) per pairing. The zeros with \(u\le v\) number \(O_a(X^{2v})\) per character. Their treatment below is uniform in the ordinate; none is presumed absent.

**Lemma 8 (derivative bound).** For \(X^{\omega/3}\le F\le X,\ B_0\ge X^{a/2}\), let the \(j\)-th derivative of a real phase on an interval of length \(O(B_0)\) have fixed sign and magnitude \(\asymp_j F/B_0^j\). Its exponential sum on any subinterval is \(O_a(B_0 X^{-10s})\).

Here is a proof using the elementary second derivative test and finite differencing. Set \(D_0=\lfloor B_0 F^{-1/(j-1)}\rfloor\gg B_0^{1/2}\), by \(j\ge8/a\). Difference \(j-2\) times with shifts \(1\le d\le D_0\). In the normalized van der Corput square inequality the diagonal costs \(O(1/D_0)\), and shifts \(d<D_0 X^{-e_0}\) cost \(O(X^{-e_0}+1/D_0)\), where \(e_0=\omega/(100j^2)\). This follows from Cauchy applied to the average of \(D_0\) translates of the zero-extended sum; the cost is normalized by \(B_0^2\). Every differenced support is an interval, and all intermediate points in the iterated difference lie in the original interval whenever the summand is present. For the remaining shifts the new second derivative has size \(\asymp_j F'/B_0^2\), \(F'=F\prod d_i/B_0^{j-2}\), by iterated integration of the original derivative. Eventually \(X^{\omega/(4j)}\le F'\le B_0^{1/2}\), absorbing fixed floor constants. The normalized second derivative bound is \(O_j(\sqrt{F'}/B_0+1/\sqrt{F'})\). Taking at most \(j-2\) square roots of these estimates leaves a saving greater than \(10s\). This proof applies even when a partial summation endpoint leaves a very short interval; all normalizations use the original \(B_0\).

For a sparse short zero, sharp-interval Fourier inversion gives an integral with kernel \(K_I(z-n)=\int_I e((z-n)\xi)d\xi\), whose \(L^1\) norm on any interval of length \(O(Y)\) is \(O(1+L)\). Its other factor is the physical sum
\[
 \sum_m \nu(m)W_G(m)e(a_0m/q)W_F(z-m)(z-m)^{-u+i\gamma},
                 \qquad z=X+O(Y),\quad G=|\gamma|.                       \tag{13}
\]
In particular \(z-m\asymp Y\). It is enough to save \(X^{-s}\) relative to \(Y^{1-u}\) here. Use (2) and Lemma 3 before averaging over marks.

* **Type I.** For a bounded divisor coefficient at \(d\), including dyadic subdivisions, \(d\ll X^{\beta_0}\) (the exact Type I row even has \(d<4X^{\alpha_0}\)). Split the free integer into classes modulo \(q r\) if masked, or \(q\) otherwise. This freezes the character and additive twist. The natural class length is \(B_0=Y/(d q r)\gg X^{a/2}\) with \(r\le P_c\) here. The \(j\)-th derivative of \(\gamma\log(z-d(c+qr\ell))/(2\pi)\) has size \(\asymp_j G/B_0^j\). Lemma 8 applies since \(G\ge X^{\omega/2}\) eventually. Smooth scaled cutoffs and the real power have total variation \(O(Y^{-u})\). Sum the class bounds, then \(\sum_{d\ll X^{\beta_0}}Y/d\ll YL\) with the divisor loss. More generally this argument works for \(d\le X^{y-\Delta}\) whenever \(q r\le X^{\Delta-\eta}\) for a fixed \(\eta>0\). Each class then has natural length at least \(X^\eta\), and the differencing proof works with the order chosen for \(\eta\). In the absence of a mask take \(r=1\).
* **Type II.** With \(M_1N_1\asymp X\), both exponents lie between \(\alpha_0\) and \(\beta_0\) up to \(O(1/L)\). Write \(K=Y/M_1,\ B_0=Y/N_1\), both \(\gg X^{a/2}\). The more general condition is \(X^{1-y+\Delta}\ll M_1\ll X^{y-\Delta}\). Separate exact comparison weights as in Lemma 3. Multiplicativity absorbs the masked twist into the two coefficients. Partial summation in the product leaves an interval in \(m n'\) of length \(O(Y)\), at cost \(O(Y^{-u})\). Cauchy in \(m\asymp M_1\) and expansion in \(n',n'+d'\asymp N_1\) leave a common \(m\)-interval of length \(O(B_0)\), with \(|d'|\ll K\). The diagonals and shifts \(|d'|\le K X^{-\omega/8}\) cost \(O(X^{-\omega/8}M_1N_1KB_0)\) before divisor losses, since \(K X^{-\omega/8}\gg1\). For other shifts the \(j\)-th derivative of the difference of log phases has constant sign and size \(\asymp_j G |d'|/(K B_0^j)\). Indeed \(\partial_{n'}(n'/(z-mn'))=z/(z-mn')^2\asymp X/Y^2\); apply this identity to its \(j\)-th power at points between the two endpoints. The remaining additive phase is linear in \(m\). Here \(F=G|d'|/K\ge X^{\omega/3}\) and \(F\le X\) eventually. Lemma 8 saves \(10s\) in the squared estimate. Since \(M_1N_1KB_0=Y^2\), the square root, fixed divisor bounds and order-comparison log factors still leave \(s\).

This argument handles the **inner** offsets by the same derivative test: the phase scale there is a small fixed *power* \(X^{\omega-O(\lambda)}\). Neither a second raw-prime zero expansion nor a two-mode approximation to the sieve is required. Finitely many divisor losses may each be assigned an exponent smaller than \(s/1000\), or smaller still according to their fixed number. Summing the sparse and bulk contributions gives, with strict power to spare,
\[
                      |R_A(n)|\ll_a YX^{-g},                              \tag{14}
\]
since \(2v+4\lambda+g<s\) and \(4\lambda+g<v/100\). This explains the change from the raw long Heath–Brown identity: five factors of size \(X^{1/5}\) lack a balanced subset below \(y=3/5\). They may now cost density on a **positive** recovery row. The negative rows still have full Type I/II estimates. [AM4, §§3–5](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md) · [AN4, §§2–4](../wave20_1plus1_sub325_factored_dual_short/THEOREMS.md) · [AO4, §4, five-factor obstruction](../wave21_1plus1_sub325_signed_mellin_short/THEOREMS.md).

## 8. Far arcs and passage to genuine primes

We use the short-slot window estimate of AM4, Lemma 5. In the notation here its statement is
\[
 \sup_{\alpha\notin M}\int_{\|\xi-\alpha\|\le1/(2H)}
        |S_F(\xi)|^2\,d\xi
       \ll_a YX^{-\lambda/2}L^{O(1)}.                                   \tag{15}
\]
Only the short polynomial occurs here. To specify the input range, write \(V=X^\lambda=Y^p,\ p=\lambda/y\). In the proof of that lemma the size assumptions are \(1/5+10^6p<h<1/4\), the denominator limits \(V,\ H/V^4\) up to floors, and sufficiently large \(Y\). All hold since \(b-y/5=4a/5\). The proof below recalls the size elimination and gives a published-input justification for the smooth-polynomial estimate used there. [Full short-slot argument, AM4 §§6–7](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md) · [Matomäki–Radziwiłł–Tao, Props. 3.1 and 5.1](https://doi.org/10.1112/plms.12181).

Choose a reduced approximation of denominator \(q\le V\) by Dirichlet, with \(1/(qQ_0)<w' = |\alpha-a_0/q|\ll1/(qV)\); put \(B'=w'H\), so \(qB'\gg V^4\). MRT's harmonic localization on the units before expanding characters reduces (15), after normalization, to bounding
\[
 \frac1{q(B')^2Y}\int_{I_T}
 \left(\sum_{\chi\bmod q}\int_{t-B'}^{t+B'}|A(s,\chi)|\,ds\right)^2dt
       \ll V^{-1/2} L^{O(1)} .                                          \tag{16}
\]
The localization error divided by \(Y\) is \(O((V^{-1/3}+1/B')^2 L^2)\). Here \(A\) is an order-five Heath–Brown box at scale \(Y\), normalized on the real line \(1/2\); the harmless Mellin shift from removing the total cutoff is \(\le V\), with a rapidly decaying tail. The height is dyadic with \(w'Y V^{-1/2}\ll T\ll w'Y V^{1/3}\), on a bounded enlargement as in AM4; \(1-h\le\tau=\log_Y T\le1\) eventually. Smooth long dyadic factors are used; each nonsmooth Möbius factor has length \(\ll Y^{1/5}\).

If a group of size \(N\) lies in \([V^2,H/V^2]\), Cauchy and the hybrid mean square \(\ll(q Z+M)L^{O(1)}\) for length \(M\) on a time interval of length \(Z\) bound (16) by logarithms times
\[
 qT/Y+1/N+NT/(B'Y)+1/(qB')\ll V^{-2/3}.
\]
Small factors can be joined until they cross \(V^2\), then their product is \(<V^4\). In the absence of either splitting there is just a tiny group \(N<V^2\) and at most four smooth factors of length \(>Y^{h-2p}\), because \(5(h-2p)>1\). For one or two smooth factors use the local mean for \(N\) and the full-height fourth moment for the smooth factors; it gives \(qT Y^{p/12}L^{O(1)}\) in place of the full-height mean for their product. This also treats a missing factor 1. Indeed Jutila's selected-interval estimate in MRT Prop. 2.13 with interval length \(V^2\sqrt T\) sums to this bound as in AM4 §8, or use MRT Cor. 2.12. Mellin-invert each smooth weight, truncate its shift at \(V\), use the moments on the enlarged dyadic range, and absorb the rapid principal residue. The cost in (16) saves at least \(V^{-7/12}\). [Jutila, Theorem 3](https://doi.org/10.4064/aa-57-2-93-114) · [MRT, §§2 and 5](https://arxiv.org/pdf/1707.01315).

For a fixed-character group \(A_M\), smooth the moving second moment with a nonnegative Schwartz majorant of \(1_{[-3,3]}\) of compact Fourier support, at width \(B'\). Its off-diagonal part has variance \(\ll U^4(T+M^2)B'\log^2(2M)\) when raw coefficients have modulus \(\le U\). In fact a reduced ratio \(u'/v'\ne1\) contributing to the Fourier expansion has \(u'\asymp v'\), \(O(v'/B')\) choices for \(u'\) and coefficient \(\ll U^2 B'/v'\) after summing common multiples. Distinct logs are spaced \(\gg M^{-2}\). The mean-square row sum yields the bound. The diagonal is \(O(B'L^{O(1)})\) for the present coefficients, by the divisor square mean. Applying this estimate to both sides of a factor split, Cauchy for the centered parts and the ordinary mean for the diagonal terms bounds (16) by
\[
 Y^{p/30}\left\{q(T+M_1+M_2)/Y+
   q\sqrt{(T+M_1^2)(T+M_2^2)}/(B'Y)\right\}.
\]
Divisor bounds and log powers fit the allowance. This saves \(V^{-1/2}\) if \(\log_Y\max(M_1,M_2)\le h+\tau/2-20p\): expand the radical upper bound as \(T+(M_1+M_2)\sqrt T+M_1M_2\), using \(T\ll w'Y V^{1/3}\) and \(q/B'\ll V^{-2}\). Four smooth factors split in two pairs (attach the tiny group on either side), using \(1-2(h-2p)+p/100<h+\tau/2-20p\).

For three smooth factors write \(m_1\le m_2\le m_3\) for their exponents, with \(1-4p\le\sum m_i\le1+p/100\). If the last split fails at the largest factor and its complement then
\(\tau\le4/3-2h+45p,\ 2m_i\le\tau+42p\): the single largest factor fits, so \(m_3\le1+21p-h-\tau/2\), and \(m_3\ge(1-4p)/3\). In particular \(\tau<.94\), and every pair has length \(<Y^{.81}\). Each normalized smooth factor satisfies \(|F_i(t)|\le Y^{m_i/2-c}\) for an absolute effective \(c>0\) on the enlarged height range. For a proof, split into residue classes of length \(B_0\gg Y^{.19}\) and differentiate the logarithmic phase 32 times. Its derivative has size \(\asymp T/B_0^{32}\), \(Y^{.6}\le T\le Y\) up to fixed factors. The proof of Lemma 8 with 32 in place of \(j\), shift cutoff \(B_0T^{-1/31}\), and small-shift fraction \(Y^{-1/(1000\cdot32^2)}\) gives, for example, \(c=10^{-18}\) after partial summation and logarithmic losses. This replaces the preprint derivative formula cited by AM4 with ordinary differencing. Decrease the fixed cap on \(\omega\) so that \(100p<c\).

Drop the tiny group at squared cost \(O(V^2 L^{O(1)})\). Where some \(|F_i|\le Y^{.001}\), Cauchy, Fubini and the full mean square for the complementary pair cost \(O(Y^{.95})\) in the moving first moment squared, prior to division by \(Y\). Else dyadically localize the three values at \(Y^{f_i}\), put \(F=\sum f_i\), and use the same level set \(S\) for all factors. Divide the enlarged interval into bins of length \(B'\), writing \(s_J=|S\cap J|\). The squared moving integral divided by \((B')^2\) is \(O(Y^{2F}\sum_J s_J^2/B')\) by Cauchy over neighboring bins. The ordinary product mean gives \(Y^{2F}\sum s_J\ll Y^{1+p/100}\). Drop sparse bins \(s_J<B'Y^{-40p}\), saving \(39p\). Write \(Y^R\) for the total level-set measure in the other bins. A putative failure satisfies \(R+2F\ge1-25p\). In each occupied bin the moving second moment of factor \(i\) exceeds \(B'Y^{2f_i-40p}\); its diagonal is negligible since \(f_i\ge .001-o(1)\). The variance bound then gives
\[
 R+\log_Y B'+4f_i\le\max(\tau,2m_i)+81p.
\]
Using \(\log_Y B'\ge h+\tau-1-p\), this implies \(h-155p\le2F-4f_i\).

For the complementary pair use the separated large-values bound
\(\ll\log(2T)(M^2/Z^2+TM^4/Z^6)\) for raw length \(M\), threshold \(Z\gg\sqrt M\) and coefficients bounded by 1. It follows from the absolute Gram row bound \(O(M\log(2T)+r\sqrt{T'})\) for \(r\) separated ordinates on length \(T'\), by the first derivative test for differences \(\ll M\) and the second derivative test for larger differences. Subdivide at \(T'\asymp Z^4/M^2\), capped by the available height, and absorb the second term. A maximal separated subset bounds level-set measure. In units \(\mu=m_j+m_k\) the resulting inequality is \(R\le\max(\mu-2(F-f_i),\tau+\mu-6(F-f_i))+p\), absorbing divisor and log losses. The first alternative would force \(m_i-2f_i\le27p\), whereas the smooth bound gives \(\ge 2c\). Thus \(4F-6f_i\le\tau-m_i+27p\). Summing the two triples gives \(2F\ge3h-465p\) and \(6F\le3\tau-1+85p\). Hence \(15h\le3+1615p\), contrary to \(h>1/5+10^6p\). This supplies the spare power for the tiny group, characters and dyadic value bins in (16). This argument proves (15) for the parameters here using the proof of the internal auxiliary lemma and published external inputs.

Majorize the indicator of the block by a constant times a translate and dilate of \(\operatorname{sinc}^2\) with Fourier support \(\|\alpha-\beta\|\le1/(2H)\) and kernel bound \(O(H)\). In the resulting squared integral on \(\mathfrak m^2\), majorize twice the product of the four absolute values by
\(|S_F(\alpha)S_\nu(\beta)|^2+|S_F(\beta)S_\nu(\alpha)|^2\). Each local center lies outside \(M\). Equation (15) and Parseval for the signed minorant give
\[
        \sum_{X<n\le X+H}|R_{\mathfrak m}(n)|^2
                           \ll_a HY^2X^{-\lambda/2}L^{O(1)} .             \tag{17}
\]

If \(n\) is an even two-prime exception, nonnegativity of \(W_F\Lambda,W_G\) and the **upper** bound on \(\nu\) give
\[
 R_C(n)+R_A(n)+R_{\mathfrak m}(n)
 \le L\sum_{p^j,\ j\ge2}W_F(p^j)\log p\, W_G(n-p^j)1_{\mathbb P}(n-p^j)
 \ll \sqrt Y\,L^3 .
\]
Indeed only powers in the short support contribute, and each determines its partner. The right-hand side and (14) are \(o(YD)\) for the small-conductor branch and \(o(Y)\) otherwise. Equations (12) and (17) charge retained exceptions at most \(O_a(H X^{-\lambda/2+g}L^{O(1)})\). Adding the progression discards proves \(E(X,H)\ll_a H X^{-d_a}\) on each block. This use of the sieve produces only representations by two genuine primes.

Finally tile \((X,X+\lfloor X^\theta\rfloor]\) by full blocks of lengths \(\lfloor z^b\rfloor\) at successive starts \(z\in[X,2X]\). The final block may overshoot once. The number of blocks is \(O(1+X^{\theta-b})\) and \(b\le\theta\). This proves the estimate for integer starts. For real \(X\) put \(z=\lfloor X\rfloor\). Since \(0<\theta\le1\), \(X^\theta-z^\theta\le1\) for \(z\ge1\). At most two additional integers can enter at the right endpoint, which proves Theorem 1. All constants can be chosen uniformly in \(\theta\) once \(a\) is given. Density and zero-detection constants away from the real line enter only with strict power slack. Near the line the constant is fixed before the conductor cutoff. Pintz's proof of (2.13) uses effective smooth zero detectors, the Hurwitz bound and divisor estimates; Jutila's repulsion explicitly has an effective starting point. Individual real gaps and the log-power absorptions are effective. All orders of differentiation and floor cutoffs are computable from these choices. No appeal to Siegel's ineffective estimate is involved.

## 9. Sharpness and verification scope

The worst middle-strip exponent at negligible conductor requires \(y>1-1/A_0\) for the stated uniform slope \(A_0\). The Huxley/Ingham envelopes meet at deficit \(1/4\) with \(A_0=12/5\); the published polynomial detector and Ingham meet at deficit \(3/10\) with \(A_0=30/13\). The CGL uniform middle slope used in B gives the same requirement. The short-window test requires \(5b>y\). The projection gives exactly \(b>7/60\) or \(b>17/150\) respectively, with equality closing both gaps. Taking \(y=y_0+a,\ b=y_0/5+a\) proves sufficiency whenever the target exceeds the relevant boundary. This is sharpness of the stated inequalities; it gives no lower bound on the true exceptional set.

The verifier recomputes the integration boxes, the two tail fractions, the parity model bounds, an interior four-factor loss cell, 78,125 marked finite factorizations, 5,225 cases meeting the literal semiprime-row size hypotheses, 17,280 stopped inclusion–exclusion identities, the published detector's switching polynomial, and the strict annular and short-window schedule inequalities at each listed target. Its example values of \(\omega,u_0\) test the rational inequalities; the analytic choice also depends on the absolute constants in §§4–5. The Lean projection and margin lemmas quantify over rational slacks, exhibit admissible parameters under arbitrary positive analytic ceilings, and prove endpoint contact. The stopped sieve identity holds for every finite divisor list in Lean. The three grid sums reduce in the kernel without axioms. Ordinary primality is defined by divisors and the exceptional predicate tests \(\exists p\,q,\ {\rm Nat.Prime}(p)\land{\rm Nat.Prime}(q)\land p+q=n\). The finite transfer uses signed convolution domination and proves the block bound and the overshooting window bound over an ordered field. The rational-power specialization identifies its integer root as the unique floor and raises the count bound to an integer power. The new prime-product explicit formula, Fourier integrals, analytic estimates and construction of the block hypotheses are proved on paper. The Lean library has no complex-analytic formalization of those steps. [Rational output](results.json) · [Axiom audit](../../lean/MinorantPowerSavingSub325Short1Plus1/VerifyAxioms.lean) · [Pointwise construction](../../lean/MinorantPowerSavingSub325Short1Plus1/MinorantPowerSavingSub325Short1Plus1/Minorant.lean) · [Schedule](../../lean/MinorantPowerSavingSub325Short1Plus1/MinorantPowerSavingSub325Short1Plus1/Schedule.lean) · [Two-prime transfer](../../lean/MinorantPowerSavingSub325Short1Plus1/MinorantPowerSavingSub325Short1Plus1/Transfer.lean).

All four commands below returned exit status zero with Lean 4.36.0 and a 10 GiB memory limit per scope. The manifest has an empty package list. The 51 printed declarations use only `propext`, `Classical.choice`, and `Quot.sound`, with the three grid reductions using none. Run the first command from the track directory and the last three from the Lean package root.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 minorant_short_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh MinorantPowerSavingSub325Short1Plus1
~~~

