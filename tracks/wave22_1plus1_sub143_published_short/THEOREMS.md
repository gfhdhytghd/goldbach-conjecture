# A two-prime comparison sieve at \(1/23\)

Wave 22, AP8. All exponents are unconditional in the mathematical argument. The six cited articles are published. The new sieve deduction and its finite witnesses are supplied here.

**Theorem 1.** Fix \(1/23<\beta<1\) and \(A>0\). For all sufficiently large \(V\), all but \(O_{A,\beta}(V\log^{-A}V)\) integers \(u\in[V,2V]\) satisfy
\[
 \pi(u+u^\beta)-\pi(u)\gg_\beta u^\beta/\log u .
\]
The normalized reference loss is at most \(944191237/10^9\), leaving at least \(55808763/10^9\) before the comparison errors.

**Theorem 2.** Let \(21/920<\theta\le1\) and \(21/40<y<\min(1,23\theta)\). Put \(H=\lfloor X^\theta\rfloor,\ Y=\lfloor X^y\rfloor\). For every sufficiently large real \(X\), at least \(\eta H\) different even \(n\in(X,X+H]\) have at least \(cY/\log^2 X\) different representations
\[
 Y<p\le2Y,\qquad p,q\in\mathbb P,\qquad p+q=n .
\]
Here \(c,\eta>0\) can depend on the fixed exponents. The large prime exceeds \(2Y\). Consequently the same count applies to unordered pairs, and consecutive even Goldbach numbers satisfy \(g'-g\ll_\theta g^\theta\). An explicit choice is
\[
 (\theta,y,\beta)=(229/10000,263/500,87/2000),\qquad
 21/920<0.0229<0.0230<1/43 .
\]
Section 8 includes \(\theta>1\).

**Theorem 3 (obstruction for a specified family).** On the mesh and the 85 whole polygons defined in §§3–7, with the uniform Watt test for an expanded outer square, the normalized loss at \(s=1/24\) is at least \(1014980743/10^9>1\). This lower bound counts only prime residuals. It grants all composite recoveries for free on the tested squares and permits fresh monomials, methods and fractional weights on each whole polygon. The restriction to this fixed menu matters. Subdividing the polygons or enlarging the menu defines a different optimization problem.

The proof uses an extra prime coordinate in both orientations of Buchstab's identity. On the expanded branch both inner primes use the same coverage test. This confines an ordered double integral to the square of a single omitted set. An upper bound then needs just its length. At the next reciprocal, simultaneous value levels give dual witnesses against any strict cover on 72 whole polygons.

## 1. A finite signed identity

Write \(L=\log V,\ s=1/23,\ \tau=1-s,\ v=17/192,\ z=\lceil V^v\rceil,\ Z=\lfloor\sqrt{3V}\rfloor+1\). Write \(R_h(m)\) for the indicator that no prime \(<h\) divides \(m\), including \(R_h(1)=1\). On \([V,3V]\), \(R_Z(n)=1_{\mathbb P}(n)\) for large \(V\). All lettered divisor indices in this section are primes. Subtracting successively the terms with new least prime factor gives
\[
 1_{\mathbb P}(n)=R_z(n)-\sum_{z\le p<Z,\ p\mid n}R_z(n/p)
       +\sum_{z\le q<p<Z,\ pq\mid n}R_q(n/(pq)).                         \tag{1}
\]
Indeed \(R_h(n)-R_{h+1}(n)=1_{h\in\mathbb P,\ h\mid n}R_h(n/h)\). The identity counts repeated factors.

Write \(m=n/(pq)\), \(a=\log_Vp,\ x=\log_Vq,\ c=1-a-x\). In reference limits \(c=\log_Vm+O(1/L)\). The nonzero positive branch, apart from a negligible unit case, has \(v\le x\le a\le1/2,\ x\le c\). We choose one action per mesh square in \((x,a)\).

1. **Direct.** Keep \(R_q(m)\).
2. **Drop.** Keep zero.
3. **Reverse.** For \(2\le m,\ q\le m\), put \(Q'=\max(q,\lfloor\sqrt m\rfloor+1)\). Then
   \[
   R_q(m)=1_{\mathbb P}(m)+\sum_{q\le r<Q',\ r\mid m}R_r(m/r).             \tag{2}
   \]
   Keep the summands whose \(r\)-cells pass §4. Charge the prime residual and the other summands.
4. **Expand.** For \(m\ge q\), two applications of the same identity give
   \[
   R_q(m)=R_z(m)-\sum_{z\le r<q,\ r\mid m,\ r^2\le m}R_z(m/r)
     +\sum_{\substack{z\le t<r<q,\,rt\mid m\\r^2\le m,\,t^2\le m/r}}R_t(m/(rt)).       \tag{3}
   \]
   Keep both of the first two terms. In the positive double sum keep a summand when either the \(r\)-cell or the \(t\)-cell passes §4. Charge the remaining double sum.

On the subtracted branch \(r<q\le m\) ensures that a term with \(r^2>m\) has \(1<m/r<r\) and vanishes before the second expansion. Similarly \(t<r\le m/r\) gives the second square-root prune. For \(m<q\) the last two actions may use the drop rule. These definitions yield an exact identity \(1_{\mathbb P}=\nu+\mathcal L\) with nonnegative loss. The retained weight \(\nu\) can have either sign. Formula (2) uses the least prime divisor of a composite and therefore counts each composite exactly once.

## 2. A mean-square comparison and its inputs

Use a fixed relative short width \(\lambda=V^{\beta-1}/4\), a reference width \(\lambda_0=L^{-C_0}\), and a fixed smooth test function \(W\) supported near \([0,1]\). For a coefficient sequence \(a_n\) supported on a fixed multiple of \([V,2V]\), divide its smoothed sum by \(\lambda u\). In the variable \(\log u\) its Fourier transform is, up to signs,
\[
 D(1+it)K_\lambda(t),\quad D(w)=\sum_n a_n n^{-w},\qquad
 K_\lambda(t)=\int W(b)(1+\lambda b)^{it}\,db .
\]
This follows from \(u=n/(1+\lambda b)\). For \(|t|\le L^{C_1}\) the kernel difference is \(O_W(\lambda_0|t|)\). At larger heights each kernel is \(O_{W,j}((1+\lambda |t|)^{-j})\) with its own width. Choose \(0<\xi<\beta-s\) and truncate at \(T=V^{\tau-\xi}\). The sum of absolute coefficients on the line 1 is \(L^{O(1)}\). Choosing \(j\) large and \(C_0\) after \(C_1\) makes the tail and low frequencies negligible to any fixed log power. For each retained product it suffices to prove
\[
 \int_{L^{C_1}\le |t|\le T}|D(1+it)|^2dt\ll_B L^{-B}.                  \tag{4}
\]
Plancherel and Chebyshev, with \(B\) increased for all dyadic products and the target normalization \(1/L\), give the prescribed exceptional measure. An integer start differs from any real start within one by \(O_W(V^{o(1)}/(\lambda V))\) in the normalized smooth sum: differentiate the window on its \(O(\lambda V)\) sites. Enlarge the range of real starts by one at either end. This transfers the measure estimate to integers.

On independent factor boxes a genuine prime polynomial of exponent at least a fixed \(\delta>0\) has line-1 supremum \(\ll L^{-B}\) on these frequencies upon increasing \(C_1\). This follows from the zero-free-region estimate used by Jia in (1)–(2), by partial summation and removal of prime powers. The same estimate supplies the PNT with arbitrary inverse-log accuracy on reference intervals of fixed inverse-log relative length. To place any length \([V^\delta,O(V)]\) in the length range of Jia's displayed estimate, use the ambient parameter \(V^{10}\) and a smaller fixed lower exponent. Partial summation moves the line \(1+1/\log(V^{10})\) to 1. Factors with support in subintervals of dyadic segments are permitted. Coefficients of products of a fixed number of factors are bounded by a fixed divisor power, with fixed logarithmic factors allowed. [Jia, *Acta Arith.* 76 (1996), pp. 22–24](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=2)

**A small distinguished prime.** For \(\delta\le h\le1/12\), take \(k=\lfloor1/h\rfloor\ge12\). For a complementary polynomial of length \(M\asymp V^{1-h}\) and prime polynomial of length \(P\asymp V^h\), separate joint dyadic amplitudes \(u/\sqrt M,w/\sqrt P\) at 1-separated times. Unit-interval maxima split into two separated sets. Ignore amplitudes \(<V^{-C}\) at negligible cost. Jia's mean-value and Halász bounds give the cardinality, up to fixed log powers, as at most
\[
 F=\min\{(M+T)u^{-2},Mu^{-2}+MTu^{-6},(P^k+T)w^{-2k},
                            P^kw^{-2k}+P^kTw^{-6k}\}.
\]
For each of the two pairs use its diagonal if \(F\) is at most twice that diagonal. Otherwise use the two time terms. When both diagonals apply, interpolation with weights \(1-1/(2k),1/(2k)\) gives \(u^2w^2F\ll u^{1/k}w M^{1-1/(2k)}P^{1/2}\), and the prime supremum supplies the logs. With neither diagonal, interpolate \(Tu^{-2},MTu^{-6},Tw^{-2k}\) with weights \(1-3/(2k),1/(2k),1/k\); the result after multiplication by \(u^2w^2\) is \(M^{1/(2k)}T\). With only the \(P^k\) diagonal, replace the third factor by that diagonal, obtaining \(M^{1/(2k)}P T^{1-1/k}\). With only the \(M\) diagonal, interpolate it and \(P^kTw^{-6k}\) with weights \(1-1/(3k),1/(3k)\), and use the trivial bound for \(u\), obtaining \(MP^{1/3}T^{1/(3k)}\). The three time bounds are \(o(VL^{-B})\) because
\[
 1-h\le2ks,\qquad 1-s\le2kh,\qquad (2k-1)h\le1+2(k-1)s ,
\]
and \(T\) has a fixed exponent saving. Here \(kh\le1\le(k+1)h,\ k\ge12,\ h\le2s\). Dividing by \(MP\) proves (4). The two certified intervals of §3 extend this argument from \(1/12\) up to \(v\). The old choice \(k=10\) alone would fail the first time inequality just above \(h=1/11\) at \(s=1/23\).

**A free integer factor.** Suppose a product of distinguished polynomials has exponents \(h_i\) and is completed by a free segment \(K\) to total exponent one. Choose \(j_i\in\{0,1,2\}\), put \(f=\sum j_i h_i,\ e=\sum(2-j_i)h_i\), and let \(F,E\) be the corresponding products with these multiplicities. On \([U/2,U]\), Cauchy on the critical line bounds the squared product integral by
\[
 \left(\int |E|^2\right)^{1/2}\left(\int |F|^2|K|^4\right)^{1/2}.
\]
The first factor before its square root is \(\ll V^{o(1)}(U+V^e)\). For \(K\le4U\), BHP Lemma 2 gives \(\ll V^{o(1)}(U+U^{1/2}V^{2f})\) for the second integral. Its amplifier really is \(F\). Use a fixed-power ambient upper time larger than \(U\) and the amplifier as in the lemma. Transfer to the line 1 multiplies each critical-line coefficient by the bounded smooth weight \((N_i/n)^{1/2}\) on its dyad. Remove this weight on the free variable by partial summation. A partial dyadic segment is a difference of two prefixes; decompose each prefix into \(O(\log V)\) full dyads of length at most \(4U\) and use the triangle inequality in \(L^4(|F|^2dt)\). This proves the required uniformity in endpoints. Squared normalization divides by order \(V\). For a longer free segment the first derivative of \(t\log n/(2\pi)\) has size comparable to \(U/K\) and is separated from nonzero integers. The first-derivative estimate and partial summation give \(O(1/U)\) on the line 1. The other factors cost log powers there. Thus (4) holds when
\[
 \max(\tau,e)+\max(\tau,2f+\tau/2)<2.                                 \tag{5}
\]
In particular, \(f=0\) permits distinguished total exponent \(<(1+s)/2\). [Watt, *J. Number Theory* 53 (1995)](https://doi.org/10.1006/jnth.1995.1086) · [Baker–Harman–Pintz, Lemma 2, p. 536](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=5)

## 3. Fractional covers of simultaneous heights

For independent groups of length exponents \(\ell=(\ell_1,\dots,\ell_d)\), \(d=2,3,4\), take a common dyadic amplitude class of 1-separated ordinates. Denote its size by \(R=V^b\) and its line-1 levels by \(V^{-d_i}\). Small constant factors in lengths and heights cost \(O(1/L)\) in the exponents. For a nonzero integer monomial \(k\ge0\) put \(l=k\cdot\ell,\ D_k=k\cdot(d_i)\). At raw height \(V^{l-D_k}\) its squared coefficient norm is \(V^{l+o(1)}\). On a fixed multiple of a dyadic interval, split a polynomial into finitely many dyadic pieces and choose one attaining a fixed fraction of the height. With \(t=b-\tau\), the following lower bounds hold for \(2D_k\), up to the losses described below.

| Method | \(H(l,b)\) |
|---|---|
| 0 | \(0\) |
| 1, mean square | \(\min(b,t+l)\) |
| 2, Montgomery–Halász–Huxley | \(\min(b,(t+2l)/3)\) |
| 3, Guth–Maynard | \(\min(b,b/2+l/5,t/2+4l/5)\) |
| \(h+2\), Jutila, \(2\le h\le6\) | \(\min(b,(t+2l)/(3-1/h),t/(4h)+l/2)\) |

For row 3 divide the coefficient supremum by \(V^{o(1)}\) before applying Theorem 1.1. Its cardinality bound has exponents \(2D_k,4D_k-2l/5,\tau+4D_k-8l/5\). Jutila (1.4), with trivial character, gives \(2D_k,\tau-2l+(6-2/h)D_k,\tau-2hl+8hD_k\). To apply (1.4) at a positive real part, take \(\sigma=1/L\) and multiply the raw coefficients by \(n^{1/L}\). This preserves their values at the selected times and changes their squared norm by a bounded factor. The implied constant in (1.4) depends on \(\varepsilon,h\). The first three methods lose only \(O(\log L/L)\) by the divisor-power squared norm and the log-loss estimates used in Jia (3)–(4). The last two published estimates allow \(o(1)\) exponent losses. [Guth–Maynard, Theorem 1.1, *Ann. of Math.* 203 (2026)](https://annals.math.princeton.edu/2026/203-2/p06) · [Jutila, *Acta Arith.* 32 (1977), (1.4)](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3216.pdf#page=2) · [Jia, p. 23](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=3)

A chart is a convex length region with a partition of \(0\le b\le\tau\). On each height band find \(w_j\ge0,\ \sum w_jk_j=(1,\ldots,1)\). At every vertex and both endpoints check
\[
 \sum_j w_j H_j(k_j\cdot\ell,b)\ge(1+\epsilon)b,
 \qquad \epsilon=1/861696 .                                            \tag{6}
\]
The verifier obtains the displayed minimum by rational arithmetic; the kernel tests strict positivity at each positive endpoint and weak positivity at zero. Each summand is a minimum of affine functions of length and height. Concavity extends the bounds to the entire product. For bands away from zero the finite minimum absorbs all \(o(1)\) losses. On the first band only methods 0–2 have positive weights. There \(R V^{-2\sum d_i}\ll R^{-\epsilon}L^{O(1)}\). For \(R\ge L^{B'}\) take \(B'\) sufficiently large; for smaller \(R\) use the prime supremum. This proves (4). A group that contains several independently ranged prime polynomials can supply that supremum through any one of its factors. Polygon boundary collars on a positive leaf can be discarded for the lower comparison (§5).

The two-factor intervals are \([332,348]/4096\) and \([348,364]/4096\) on the small coordinate. Their union overlaps \(h\le1/12\) and extends beyond \(17/192\). The finite dictionary also has 85 three-factor polygons and 24 four-factor rectangular prisms on the first three coordinates of the length simplex. There are 14,838 vertex-endpoint tests. There are 126 four-dimensional bands with four positive independent monomials. Positive weights use both \(h=5\) and \(h=6\). The witness text gives vertices in units of \(1/4096\), band endpoints in units of \(\tau/1024\), and one code per monomial: its four low hexadecimal digits, least significant first, are the four powers, and the remaining integer is the method number. For discovery, simplex searches at sample lengths supplied candidate bases. Intersecting their affine endpoint inequalities produced candidate polygons, and additional coverage of the mesh guided selection. Rectangular four-factor charts used endpoint tests on all eight length vertices. The verifier solves each basis system exactly. [Witnesses](witnesses.json) · [Rational verifier](sub143_published_lab.py)

## 4. Four-factor decisions and signed comparison

In a direct cell resolve the rough residual into its ordered prime factors. The three groups are the two distinguished primes and their complementary product. A prime residual gives precisely the three individual primes. In (2) the four groups instead have lengths \((x,a,b,c-b)\), where \(b=\log_V r\). The last group is \(r\)-rough and is resolved into its ordered prime factors. In the double sum (3) we can use \(b=\log_V r\) or \(b=\log_V t\). In either case the complementary group now absorbs the other distinguished prime and all remaining prime factors. All factors entering (4) are independent after subdivision. The coordinate labels for \(p,q\) in the prisms are fixed in the order \(q,p\).

Here is the complete coverage rule. Set \(N=384\). Let \(M_i\) be the set of integers \(j\) for which \([i,i+1]\times[j,j+1]\), in units \(1/N\), fits inside a single three-factor polygon under some permutation of the three length coordinates. Only indices \(\ge34\) enter the stored rows. Use half-open mesh cells for decisions; containment includes their entire closures. For a four-factor cell \((i,j,k)\) the fourth coordinate ranges over \([N-i-j-k-3,N-i-j-k]/N\). The following tests suffice.

* Either \((i,k)\) or \((j,k)\) is in the raster. Merge the other two groups.
* Both \((i+j,k)\) and \((i+j+1,k)\) are in the raster. Split the range of \(a+x\) at the intervening mesh line. This tests the triple \((a+x,b,c-b)\).
* For each of the three consecutive mesh cells of the fourth coordinate, at least one of rows \(i,j\) covers the cell. Split at its two intervening mesh lines, choosing the grouping separately on each piece. The fourth coordinate may serve as a complementary product of primes.
* The whole \((i,j,k)\) cell fits in one of the independent four-factor prisms.

In the first three tests a three-group monomial lifts by giving the two merged factors its common power. The last test also admits distinct powers for every coordinate. Each test compares the entire positive product selected on its interior. Let \(G_{ij}\) be the union of these accepted \(k\). In actual use of (2), the prime residual can be charged separately when the initial three-group test fails. The additional prisms cover 1,022 composite cells used by reverse actions and 1,078 cells on expanded actions beyond the grouped tests.

**Comparison of the terms with \(R_z\).** We detail the lifting step for a distinguished product \(P\), including the empty product. Assume (5) for its exponents, with fixed margin. Insert an extra divisor factor of exponent at most \(\rho>0\), with multiplicity zero in \(F\). This increases \(e\) by at most \(2\rho\). For example take \(\rho=1/5000\). Twice this exponent is smaller than the common Watt margin below. Condition (5) gives \(e<2-\tau,\ f<1-3\tau/4\), so the distinguished exponents sum to \((e+f)/2<(3-7\tau/4)/2\) and the free exponent stays positive. The initial negative term with one prime \(p\) uses \(a\le1/2<(1+s)/2\); the empty product uses the same free-segment test. For an expanded square test (5) at the upper exponents of \(p,q,r\), with \(r\le\min(q,\sqrt m)\). This is monotone in each of the three exponents for a fixed allocation, since both \(f\) and \(e\) have nonnegative coefficients. Setting the \(r\)-exponent to zero covers the positive free term in (3). The smallest verified margin of (5) on a selected expanded square is \(1/1104\).

Let \(w=V^\delta\), with \(\delta\) fixed sufficiently small after \(\rho\) and the accuracy. The exact decomposition
\[
 R_z(m)=R_w(m)-\sum_{w\le l<z,\ l\mid m}R_l(m/l)                       \tag{7}
\]
uses integer cutoffs rounded upwards. Each term of the sum has a small distinguished prime \(l\). Resolve the remaining rough quotient, including a unit if present, into ordered prime factors, group all but \(l\) together and apply the small-prime comparison. For \(h=\log_V l\ge1/12\) use the two-factor charts, with the prime \(l\) supplying the small-cardinality supremum. Fixed \(\delta\) bounds the number of factors.

For completeness a pair of elementary sieve weights handles \(R_w\). Split the primes below \(w\) into blocks with endpoints \(w^{2^{-i}}\), stopping at 2. Each block has \(\sum 1/p\le C\) and \(\prod(1-1/p)\ge c>0\), by prime harmonic sums (enlarge constants for the last block). In block \(i\), take the even and odd Bonferroni truncations \(U_i,L_i\) for absence of a divisor at degrees \(2(m_0+i)\) and \(2(m_0+i)+1\). If \(S_i\) is the true indicator then \(0\le S_i\le U_i\), \(L_i\le S_i\). Pointwise upper and lower weights for \(\prod S_i\) are
\[
 \prod U_i,\qquad \prod U_i-\sum_i (U_i-L_i)\prod_{j\ne i}U_j .
\]
This follows by telescoping against nonnegative factors. The squarefree divisor coefficients have modulus at most one: in the second sum exactly one block exceeds its even truncation. Their support is at most \(w^{4m_0+6}\), by summing the degrees times \(2^{-i}\). Under harmonic mass \(1/d\), the blocks are independent. The relative gap for block \(i\) is at most \(c^{-1}C^{2(m_0+i)+1}/(2(m_0+i)+1)!\). Multiplication of the upper masses and summation of these gaps bound the full relative gap by \(O(e^{-m_0})\) for large \(m_0\). Choose \(m_0=\lfloor\rho/(5\delta)\rfloor\) with \(\delta\) sufficiently small. The two divisor polynomials are supported on \(d\le V^\rho\).

Apply these inequalities under nonnegative smooth windows, then (5) to each divisor dyad and its free complementary segment. On the reference interval the free segment contributes its expected length divided by \(Pd\) with \(O(1)\) endpoint error per choice; smooth windows follow by partial summation. The combined endpoint error is \(O(V^{1-\epsilon})\) for some fixed \(\epsilon>0\), since the free exponent has a fixed positive minimum. The sum of \(1/P\) for boundedly many distinguished prime variables in fixed power bands is bounded. By partial summation of the same PNT, \(\prod_{p<w}(1-1/p)\ll1/(\delta L)\); hence the normalized gap is \(O(e^{-m_0}/\delta)\). This proves the required upper and lower comparisons for every \(R_z\) occurrence with arbitrary fixed accuracy, including subtractions. All non-elementary short-interval input in this step is in §§2–3.

**Boundaries and reference measure.** On a reference interval of length \(h_0=uL^{-C_0}\), each distinguished prime of exponent \(a\) contributes harmonic measure \(da/a\). A final prime of exponent \(d\ge\delta\) contributes \(1/d\) in units \(h_0/L\), after holding the preceding factors fixed. Uniformity follows from the inverse-log PNT on the last prime, then partial summation on the other primes. Sorting the residual primes by their least factor gives their normalized density
\[
 D_b(c)=1/c+\int_b^{c/2}\frac{D_r(c-r)}r\,dr
       =\frac{\omega(c/b)}b,\qquad c\ge b .
\]
The integral is empty for \(c<2b\). Substituting \(t=c/r-1\) gives the differential-delay equation of §5. At fixed \(\delta\) the factorization stops at bounded depth. Thus the calculation is uniform for exponent boxes with proper affine boundary faces; the individual prime densities are bounded on the compact simplices. A collar of width \(\varepsilon\) around any such face costs \(O_\delta(\varepsilon)\) in these units, taking \(V\to\infty\) before the mesh tends to zero. [Baker–Harman–Pintz, pp. 533–534](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=3)

More precisely, choose actions using \(c=1-a-x\); the true residual exponent differs by \(O(1/L)\). Approximate polytopal restrictions on individual prime exponents by fixed inner boxes for positive lower comparisons, outer boxes for upper comparisons, and then partition dyadically. On direct branches one can omit boundary boxes with arbitrarily small reference cost. This also deals with the small-cardinality band when a length-only equality lies on a face. An equality holding identically on the length plane changes a dyadic test by only \(O(1/L)\). On a negative term we use outer boxes; the full Watt margin and the small distinguished-prime estimate persist on the requisite ranges. In (7) both signs can be compared by the small-prime estimate or the sieve sandwich before taking box limits. This order does not require prime polynomial suprema after arbitrary coefficient cutoffs. Approximate the time window by fixed smooth upper and lower functions with integrals tending to one. All relevant *nonnegative* reference measures have finite densities; apply the squeezing separately to each sign.

Repeated primes \(\ell\ge V^\delta\) occur in \(O(V^{1-\delta}+\sqrt V)\) integers up to \(3V\), by summation over multiples of \(\ell^2\). Bounded divisor powers cost \(V^{o(1)}\). This gives \(o(h_0/L)\) uniformly at reference length and a power-small average after normalizing the short counts. Proper faces in the exponent simplex have zero limiting measure. A necessary ordering imposed identically on a face of full relative dimension is imposed there directly. At (1), \(1<m<q\) contributes zero; \(m=1\) forces \(p,q\asymp\sqrt V\) in a constant-ratio band. The harmonic \(p\)-mass there is \(O(1/L)\) and the reference count in \(q\) is \(O(h_0/(pL))\), giving \(O(h_0/L^2)\) in total. On (2) the returned residual is at least \(r\), and on (3) it is at least \(t\). These facts justify removing rounding collars at any fixed accuracy from the pointwise lower bound.

## 5. Rational bounds for the Buchstab function

The initial condition is \(\omega(u)=1/u\) on \([1,2]\). For \(u>2\), \((u\omega(u))'=\omega(u-1)\). Integration steps of length one first give \(1/2\le\omega\le1\) by convex averaging. On each open unit interval \(|\omega'|\le1\), since \(\omega'=(\omega(u-1)-\omega(u))/u\) after 2. Differentiating again gives \(u\omega''=\omega'(u-1)-2\omega'(u)\), so \(|\omega''|\le2\); the initial interval also has that bound. One-sided limits suffice at integer endpoints. In particular \(\omega(u)=(1+\log(u-1))/u\) on \([2,3]\). Its derivative changes sign there, at \((u-1)\log(u-1)=1\). [Jia, §7, equations (12)–(14)](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=36)

Put \(M=384,\ W_i=\omega(i/M)\). On every step beyond 2 the elementary trapezoid bound gives
\[
 \left|iW_i-(i-1)W_{i-1}
    -\tfrac12(W_{i-M-1}+W_{i-M})\right|\le 1/(6M^2).
\]
Indeed the deviation of a twice differentiable function from its endpoint chord at distance \(t\) from the left endpoint is at most \(\|\omega''\|_\infty t(h-t)/2\), by two integrations or Rolle's theorem. Integrate over \(h=1/M\), then multiply by \(M\). The same chord bound gives pointwise overshoot at most \(1/(4M^2)\). These bounds apply on each mesh subinterval with a smooth interior.

Start with the downward and upward integer roundings of \(10^9 M/i\), \(M\le i\le2M\). Iterate the displayed inequality with outward integer rounding up to \(5M\). All coefficients in the recurrence are nonnegative, so substitution of lower endpoints below and upper endpoints above proves enclosure by induction. Taking the larger of each pair of upper neighbors and adding the chord allowance gives these certified upper bounds on the entire indicated intervals.

| Interval | Upper numerators with denominator \(10^5\) |
|---|---|
| Eight consecutive closed intervals of width \(1/8\) from 2 to 3 | 52602, 54363, 55515, 56219, 56591, 56714, 56715, 56648 |
| \([3,4]\) | 56439 |
| \([4,\infty)\) | 56153 |

For the last row the computation covers \([4,5]\). If the bound is \(C\) on \([k-1,k]\), then for \(k\le u\le k+1\), \(u\omega(u)=k\omega(k)+\int_k^u\omega(t-1)\,dt\le uC\). This proves the infinite tail directly. At \(u=3\) the two knot values give
\[
 346573/500000\le\log 2=3\omega(3)-1\le138629839/200000000 .
\]
For use on a cell take the largest cap among the bins it can meet. On the intersected part \(1\le c/q\le2\) also include \(\min(1,q_{\rm hi}/\max(1,c_{\rm lo}))\) when the endpoints are positive integer grid units. This treats intervals crossing a bin boundary. The exact reciprocal on the initial interval supplies that candidate.

## 6. Upper loss by one-dimensional rearrangement

Use grid indices \(i,j\) for \(Nx,Na\) and \(c_u=N-i-j,\ c_l=c_u-2\). Traverse \(34\le i<128,\ i\le j<\min(192,N-2i)\). These squares cover the feasible region, with some harmless excess area. Direct squares cost zero. A dropped square costs at most
\[
 \frac{N}{i^2j}\sup\omega(c/x),                                        \tag{8}
\]
where \(c,x\) in the ratio denote actual normalized exponents. This integrates the density \(\omega(c/x)/(a x^2)\) from (1).

On a reversed square the prime residual costs at most \(N/[ij\max(i,c_l)]\). Its composite loss has density
\[
 \frac{da\,dx}{ax}\int_{x}^{c/2}1_{b\text{ omitted}}
                     \frac{\omega((c-b)/b)}{b^2}\,db .
\]
Let \(k\) be the number of uncovered cells in \([i,\lceil c_u/2\rceil)\) of the inner grid. The omitted set has length at most \(k/N\). Moving it to the left can only increase the integral of \(1/b^2\). Thus an additional charge is at most
\[
  \frac{Nk}{i^2j(i+k)}\,C_{\rm rev},                                    \tag{9}
\]
with \(C_{\rm rev}\) bounding \(\omega\) on the feasible ratios using residual numerator range \([c_l-\lceil c_u/2\rceil,c_u-i]\) and denominator range \([i,\lceil c_u/2\rceil]\).

On an expanded square put \(R=\lceil\min(2(i+1),c_u)/2\rceil\). Both \(b=\log_Vr\) and \(d=\log_Vt\) of a lost term belong to the same omitted set \(E\) in \([v,R/N]\); \(d\le b\) and \(b+2d\le c\). If \(n\) cells in \([34,R)\) are uncovered, \(|E|\le n/N\). The integrand after the outer factor \(da\,dx/(ax)\) is \(\omega((c-b-d)/d)\,db\,dd/(bd^2)\). Use the cap \(C_{\rm exp}\) with integer numerator range \([c_l-2R,c_u-68]\) and denominator range \([34,\max(34,R)]\). Restrict to feasible ratios when applying the cap, then enlarge the domain. For \(h=|E|\),
\[
 \int_{b\in E}\frac{db}{b}\int_{\substack{d\in E\\d\le b}}\frac{dd}{d^2}
 \le\int_v^{v+h}\frac{db}{b}\left(\frac1v-\frac1b\right)
 =\frac1v\left(\log(1+h/v)-\frac{h}{v+h}\right)
 \le\frac{h^2}{2v^2(v+h)} .
\]
For the first inequality parameterize \(E\) by increasing cumulative length. Its quantile at \(t\) is at least \(v+t\); the parameterization preserves the order of both variables. The last inequality is the trapezoid upper bound for the convex function \(1/b\) on \([v,v+h]\). Equivalently its slack is monotone from zero by differentiation. The rational cell charge is therefore
\[
 \frac{Nn^2 C_{\rm exp}}{2\,(34)^2(34+n)ij}.                            \tag{10}
\]
This is the reason a two-dimensional inner quadrature is unnecessary.

The verifier rounds the entire chosen charge upward to a multiple of \(10^{-9}\). It tries all 27 two-copy amplifier allocations in (5), using the exact half-grid upper bound for \(r\). When several are legal the first suffices. It compares the costs of the legal actions. The totals below include the unit-cell outward rounding.

| Action | Outer squares | Upper charge in billionths |
|---|---:|---:|
| Direct | 3,616 | 0 |
| Drop | 342 | 101,861,393 |
| Reverse with selective recovery | 3,113 | 795,154,251 |
| Expand with selective recovery | 2,418 | 47,175,593 |
| **Total** | **9,489** | **944,191,237** |

The 94 columns use 888 contiguous decision runs and 2,577 raster runs. Each row and its reflection are stored as binary integers. For a queried interval, intersect its bit mask with the missing set. Adjacent bit counts add in groups of two, then four, then eight. Multiplication by \(1+256+\cdots+256^{47}\) puts their sum in byte 47 modulo 256, which is exact because fewer than 256 bits are queried. Python independently uses its integer population count and checks the four-coordinate mask against 370,650 individual cells. Lean verifies the packed eight-row lookup blocks against the certified geometric rows. Holding the dictionary fixed and changing the initial cutoff to \(32/384\) or \(33/384\) gives outward totals \(1003590500/10^9\) and \(972223395/10^9\), respectively. The first is a failed upper budget, and carries no impossibility conclusion.

Two controlled Python replays quantify the separate changes. With the same cutoff, charts and admissibility tests, restoring the flat \(71/125\) envelope as in AO8 gives total upper charge \(945168615/10^9\). Keeping the refined envelope and removing the 24 independent prisms, while retaining all three-group projections, gives \(958420261/10^9\). The per-cell action is reoptimized in both trials. Thus the piecewise envelope saves \(977378/10^9\) in this budget; the independent prisms save \(14229024/10^9\). These diagnostics are separate from the kernel-checked primary total.

Take the reference PNT lower bound \(999/1000\). Make the aggregate collar, sieve and limiting-integral error at most \(1/1000\), and the short comparison error at most another \(1/1000\), in units of short length divided by \(L\). All collections are finite for fixed auxiliary parameters. Choose the tolerances first, then the sieve cutoff and the inner boxes, then the log powers and \(V\). From the signed identity the short count exceeds \(1/100\) in these units outside the stated exceptional set. Since \(\lambda u\asymp u^\beta\) and \(\lambda u\le u^\beta\) on this scale, this proves Theorem 1. [Exact ledger](results.json)

## 7. An inward obstruction at \(1/24\)

Specify the family before computing the lower bound. The outer squares are those of §6. A direct action requires a whole square in one permuted whole polygon from the stated dictionary, certified by strict mixed-monomial comparison on that polygon. An expanded action requires (5) with a single two-copy allocation at the three simultaneous mesh upper endpoints. A reverse action charges the prime residual. Choices among admissible actions are arbitrary, including different choices on every square. Keep the initial cutoff fixed or choose any of the three cutoffs tested in §6. We even grant the required small-prime estimates to the family for purposes of this obstruction. The family includes all choices between (8), (9) and (10); the proof below is independent of their outward rounding.

At a polygon vertex \(p\), with \(\ell=p/4096\), find a positive \(b\) and \(D_i\ge0\) such that
\[
 \sum D_i=b,\qquad k\cdot D\ge H_m(k\cdot\ell,b;\tau')\quad
 \text{for every }k\in\mathbb N^3\setminus\{0\},\quad 0\le m\le8,
 \qquad \tau'=287497/300000=23/24-1/100000 .                           \tag{11}
\]
The stored data select the vertex, \(b=\tau' t/1024\) and three tight monomials. Solve the three equalities for \(D\); check all the inequalities independently. It suffices to enumerate \(0\le k_i\le\lceil\tau'/\ell_i\rceil\). At or beyond the pure power \(\lceil\tau'/\ell_i\rceil e_i\) the mean-square row attains \(b\); nonnegativity dominates any longer vector in that coordinate and every \(H_m\le b\). Since \(\sum w_j k_j=\mathbf1\), (11) gives \(\sum w_j H_j\le\sum D_i=b\) for **every** nonnegative cover. Increasing \(\tau'\) to \(23/24\) can only decrease the right side of the scalar lower-level tests. The obstruction therefore survives a sufficiently small shortening of the time exponent. These are obstructions to the strict certificate condition, not claims about actual occurrences of large values of polynomials. Seventy-two different whole polygons have such witnesses. Grant all 13 remaining polygons as direct charts without further tests.

On an interior run \(j_0\le j<j_1\) at fixed \(i\), require that none of its square indices belongs to the complete raster of the 13 surviving polygons under all six permutations. Next rule out each of the 27 allocations at the *minimum* of its three required upper coordinates over the run:
\[
 ((j_0+1)/N,\ (i+1)/N,\ \min(2(i+1),N-i-j_1+1)/(2N)).
\]
Failure for an allocation here implies failure on every square of the run by coordinatewise monotonicity. The eligible inner rectangles lie strictly within \(x\le a,\ x\le c,\ a\le1/2\), up to their zero-measure edges. Neither a full direct comparison nor an expanded action is admissible. Even perfect recovery of all composites leaves the positive contribution from \(m\) prime, with density \(1/(a x c)\). This function is log-convex on the positive triangle, since each of \(-\log a,-\log x,-\log(1-a-x)\) is convex. Jensen at the rectangle center gives the lower charge
\[
 \frac{8N(j_1-j_0)}
 {(2i+1)(j_0+j_1)(2N-2i-1-j_0-j_1)} .                                \tag{12}
\]
Round (12) down on each of 395 disjoint rectangles. The sum is \(1014980743/10^9\). This proves Theorem 3 even if the whole-polygon tests can choose all nonnegative integer powers, arbitrary height partitions and all nine scalar choices in §3. A different dictionary, a varying Watt allocation inside an outer square, or a separate recovery of its prime triple lies outside this lower-bound statement.

## 8. Genuine prime pairs in every window

Fix \(21/920<\theta\le1\) and \(y\) as in Theorem 2. Choose \(1/23<\beta<1\) with \(y\beta<\theta\). Put \(D_0=\lceil(2Y)^\beta\rceil+2\). Tile the integer window, starting at \(\lfloor X\rfloor\), with consecutive blocks of length \(D_0=o(H)\), leaving a final segment of length \(<D_0\). Write \(P=Y/\log^2 X\) and
\[
 r_Y(n)=\#\{Y<p\le2Y:p\in\mathbb P,\ n-p\in\mathbb P\}.
\]
For any block \((U,U+D_0]\) use primes \(q\) with \(5Y/4<U-q<3Y/2\). Their number is \(\gg Y/\log X\) uniformly for \(U\asymp X\). Indeed BHP's *final count* on p. 562 gives \(\gg t^{21/40}/\log t\) primes in \((t,t+t^{21/40}]\). Pack disjoint intervals of this kind inside the \(q\)-range, with starting points spaced by \(3(3X)^{21/40}\) away from its ends. The strict \(y>21/40\) gives the stated count. [Baker–Harman–Pintz, *Proc. Lond. Math. Soc.* 83 (2001), p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31)

The integer starts \(u=U-q\) are distinct in \([Y,2Y]\). Theorem 1 excludes at most \(O(Y\log^{-A}Y)\) of them even when all exceptional starts lie over primes. Choose \(A>2\). Each remaining \(q\) gives \(\gg D_0/\log X\) primes \(p\) in \((u,u+u^\beta]\) with \(Y<p\le2Y,\ U<p+q\le U+D_0\). Both primes are odd for large \(X\). Summing the full blocks gives
\[
 \sum_{\substack{X<n\le X+H\\2\mid n}} r_Y(n)\ \ge c_1HP .             \tag{13}
\]

We include the uniform second moment. Write
\[
 S(n)=\prod_{\ell\mid n,\ \ell>2}\frac{\ell-1}{\ell-2}
 \qquad(\ell\text{ prime}).
\]
For even \(n\) in the window, both summands exceed \(z_0=Y^{1/4}\). For each prime \(\ell\le z_0\), sieve the residues \(0,n\bmod\ell\) out of the interval of possible \(p\), of length \(Y\). Denote their number by \(\nu_\ell\). For a set \(A\) surviving these congruences put \(F(t)=\sum_{p\in A}e(pt)\). Use the function on residues modulo \(\ell\) equal to one on allowed classes and to \(-(\ell-\nu_\ell)/\nu_\ell\) on forbidden classes. It has zero mean and mean square \((\ell-\nu_\ell)/\nu_\ell\). Products of these functions over squarefree \(d\le z_0\) have Fourier transforms supported on primitive frequencies \(b/d\), by the Chinese remainder theorem. The product equals one on \(A\), so Cauchy and finite Parseval give
\[
 \sum_{(b,d)=1}|F(b/d)|^2\ge |A|^2\prod_{\ell\mid d}\frac{\nu_\ell}{\ell-\nu_\ell}.
\]
Apply the additive large sieve at spacing at least \(z_0^{-2}\). Thus \(r_Y(n)\le (Y+z_0^2+O(1))/G\), where \(G\) is the sum of those Euler weights over squarefree \(d\le z_0\). Restrict to primes \(\ell\le z_0^\gamma\). In their normalized full Euler product a prime is included with probability \(\nu_\ell/\ell\), and the expected \(\log d\) is at most \(2\gamma\log z_0+O(1)\). With a fixed small \(\gamma>0\), Markov retains at least half the product at \(d\le z_0\). By Mertens' estimate the full product \(\prod(1-\nu_\ell/\ell)^{-1}\gg(\log Y)^2/S(n)\), treating 2 separately. Hence \(r_Y(n)\ll P S(n)\). [Montgomery–Vaughan, *Mathematika* 20 (1973), pp. 119–134](https://doi.org/10.1112/S0025579300004708)

Now \(S(n)^2=\sum_{d\mid n}b(d)\) with \(b\ge0\) multiplicative, supported on odd squarefree \(d\), and \(b(\ell)=(1+1/(\ell-2))^2-1=O(1/\ell)\). Counting multiples by \(H/d+1\) gives
\[
 \sum_{X<n\le X+H}S(n)^2
 \le H\prod_{\ell>2}(1+b(\ell)/\ell)+\prod_{2<\ell\le X+H}(1+b(\ell))
 \ll H+(\log X)^{O(1)}\ll_\theta H .
\]
The second moment of \(r_Y\) on even targets is therefore at most \(c_2HP^2\). Those with \(r_Y(n)<c_1P/2\) contribute at most \(c_1HP/2\) to (13). Cauchy gives at least \(c_1^2H/(4c_2)\) other distinct even targets. Their distinct small primes give distinct unordered pairs, since \(n-p>2Y\). Taking \(X=g\) gives the bound on \(g'-g\). At the explicit point \(y\beta=22881/10^6<229/10000\); all inequalities in the choice of scales are strict.

For \(\theta>1\) take any fixed \(0<y<1\), use the same \(Y,H,P\), and restrict \(q\) to \((X+H/3,X+H/2]\). The PNT for \(q\) and for \(p\in(Y,2Y]\) gives \(\gg HP\) distinct ordered pairs with sum in \((X+H/3,X+3H/4]\). Apply the same second moment on that subwindow, using \(\log(X+H)\asymp_\theta\log X\). This gives both conclusions for these exponents as well.

## 9. Reproduction and scope of the kernel check

The numerical verifier uses only the Python standard library. The witness file is an input, with no trusted pass/fail flags. Verification solves the primal and dual systems, computes outward and inward sums independently, and compares the generated Lean data and the results file byte for byte. Integer rounding is upward in §6 and downward in §7. No floating-point decisions enter verification.

| Lean declarations | What the kernel checks |
|---|---|
| **prime_iff**, **prime_ledger**, **sound_minorant** | The proper-divisor definition of ordinary primality, the signed identity for arbitrary selectors, and the exact nonnegative loss after both selective recoveries. |
| **band0_checked**, **band1_checked**, **Polygon**, **Prism**, **weak_duality** | The two small-factor bands, the polygon and prism endpoint tests, all 72 dual certificates, and nonnegative weighted summation. |
| **enclose_step**, **knot_enclosure**, **log_two_knots**, **triangle_debit** | Rational propagation, 1,537 knots, initial reciprocals, the discrete integral remainder allowances, each continuous-bin chord allowance and the bounds for \(\log2\). The analytic trapezoid and delay-equation argument is §5. |
| **CertifiedRow**, **Entry**, **complete_replay** | Convex-chart membership of raster runs, their mirrors, all 94 outward columns, the possible direct raster at \(1/24\), and the disjoint inward rectangles giving both exact sums. |
| **prime_count_from_branches** | An analytic row specifies the reference PNT count, per-column reference majorants, signed branch comparisons and their combined tolerance. The finite identity and verified column sum imply the short prime count. |
| **ScaleInputs.of_sieve**, **rational_prime_pairs_and_gaps**, **prime_pairs_and_gaps** | Distinct reflected bad starts, integer tile capacities, the pointwise upper sieve and its quadratic bound give many *distinct* even targets with lists of *distinct* small primes. Each listed witness satisfies ordinary primality for both summands and their sum equals its target. The explicit floor powers are \(229/10000\) and \(263/500\). |

The formal implication has explicit analytic inputs. The Mellin comparison, the published large-value and mean-value theorems, the real-variable error estimates, convergence to reference integrals, the rearrangement, Jensen's inequality and the asymptotic sieve estimates are proved or invoked in the manuscript. They are outside the standalone kernel package. In particular the kernel does not decide a statement quantifying over arbitrarily large prime intervals by testing finitely many integers. [Finite statements and axiom audit](../../lean/Sub143PublishedShortGoldbach1Plus1/VerifyAxioms.lean) · [Exact numerical output](results.json)

From the workspace root run the following commands.

~~~sh
guard10() {
  systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
(cd tracks/wave22_1plus1_sub143_published_short && guard10 python3 sub143_published_lab.py --verify)
(cd lean/Sub143PublishedShortGoldbach1Plus1 && guard10 lake build)
(cd lean/Sub143PublishedShortGoldbach1Plus1 && guard10 lake env lean VerifyAxioms.lean)
(cd lean/Sub143PublishedShortGoldbach1Plus1 && guard10 lake env leanchecker --fresh Sub143PublishedShortGoldbach1Plus1)
~~~

On 2026-11-30 all four guarded commands exited successfully. The final fresh kernel replay took 136.78 seconds of wall time and used 697,708 KiB of peak resident memory. The axiom audit reported only the standard Lean axioms `propext`, `Classical.choice` and `Quot.sound`.
