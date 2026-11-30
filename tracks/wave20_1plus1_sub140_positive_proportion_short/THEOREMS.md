# Two-prime Goldbach windows, positive sieve weights, and the limit of the prime-shift argument

**Wave 20, AN8.** Put \(H=\lfloor X^\theta\rfloor\), \(Y=\lfloor X^y\rfloor\), and
\[
r_Y(n)=\#\{Y<p\le 2Y:p\text{ and } n-p\text{ are prime}\}.
\]
We count distinct small summands. In the ranges below the other summand exceeds \(2Y\) for large \(X\), so there is no double counting of unordered pairs.

**Unconditional result from published inputs.** There exists an absolute \(\delta>0\) such that for every fixed \(\theta>21/800-\delta\) one can choose \(0<y<1\) and constants \(c,\eta>0\) so that every sufficiently large real \(X\) satisfies
\[
 \#\{X<n\le X+H:\ 2\mid n,\ r_Y(n)\ge cY/\log^2 X\}\ \ge\eta X^\theta.
 \tag{1}
\]
Consecutive even Goldbach numbers \(g<g'\) therefore satisfy \(g'-g\ll_\theta g^\theta\). The explicit exponent \(\theta=21/800\) works for both conclusions. Section 1 obtains the strict, unquantified improvement from Pintz's published account of the long prime-count estimate and Jia's quantitative almost-all theorem. The proof supplies no numerical value of \(\delta\). Sections 2–5 give partial distribution estimates at \(s=1/22\) and \(b=519/1000\), including a three-prime sieve branch on the short side and a six-factor branch on both sides. These are internal terms in identities for the prime indicator. Section 4 gives signed pointwise prime minorants with a certified **positive comparison mean**. The short-window distribution of their remaining signed terms is open in this work. Neither \(1/40\) nor \(26/1075\) is broken here by an unconditional theorem. [Pintz, §14, p. 389](https://www.numdam.org/item/JTNB_2009__21_2_357_0.pdf#page=34)

**A sharp implication.** For the two prime-count lower bounds used in §1, the strict product boundary is sharp as a deduction using only those bounds and prime support. Section 6 constructs a single subset of actual primes retaining both types of lower bound. Along infinitely many windows below the product, its unrestricted two-prime sumset is empty. This separates the missing distribution estimate from the arithmetic of optimizing \(y\). [AI4, §1](../wave15_1plus1_sub7120_short_multiplicity/THEOREMS.md)

## 1. Every-window multiplicity and consecutive gaps

Use two inputs. The long input at \(b\) is a uniform lower bound of order \(V^b/\log V\) on prime counts in forward or backward intervals of length \(V^b\) near \(V\). It suffices to have these estimates at exponents arbitrarily close to \(b\) from above. The short input at \(s\) says that for sufficiently small fixed \(\beta-s>0\), the number of primes in \((u,u+u^\beta]\) is \(\gg_\beta u^\beta/\log u\) except for \(O_{A,\beta}(Y(\log Y)^{-A})\) integer starts in \((Y,2Y)\), for each fixed sufficiently large \(A\).

The published long input follows at \(b=21/40\) from the quantitative final inequality of Baker–Harman–Pintz, p. 562 (constant \(9/100\), forward intervals). The published short input at \(s=1/20\) is Jia's theorem on p. 21 (constant \(0.005\)). It is the theorem in volume 76. [Baker–Harman–Pintz, pp. 532, 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf) · [Jia, pp. 21–22](https://doi.org/10.4064/aa-76-1-21-84)

**A qualitative improvement of the long input.** Pintz's published §14, p. 389, states condition (a) as a lower bound \(c_1 D/\log V\) for every \([V-D,V]\) with \(V^{b_0}<D<V/2\). In applying this proposition, he records that BHP supplies an exponent \(b_0<21/40\). This is the counting premise of the proposition. Its separate conclusion (14.3) concerns the existence of a Goldbach number at the explicit endpoint \(21/800\). We use the counting premise directly, since existence in each window alone would not give multiplicity. Choose a fixed rational \(0<d<\min(21/40-b_0,1/1000)\) and take \(b=21/40-d\). All the needed long windows now lie in (a). With Jia, the strict product condition below becomes \(\theta>21/800-d/20\), proving (1) with \(\delta=d/20\). For example \(\theta=21/800-d/40\) is admissible and strictly below \(21/800\). Pintz gives no numerical lower bound for \(d\); in particular the assertion does not establish the improvement of \(1/200\) needed to reach \(b=13/25\). This step invokes Pintz's published observation and does not purport to recompute the BHP sieve loss below \(21/40\). [Pintz, *Landau's problems on primes*, §14, p. 389](https://www.numdam.org/item/JTNB_2009__21_2_357_0.pdf#page=34)

Suppose \(b<y<1,\ ys<\theta\le1\). Choose \(s<\beta<\min(\theta/y,1/2)\) sufficiently close to \(s\). Pack full blocks \((U,U+h]\), \(h=\lceil(2Y)^\beta\rceil\), starting at \(\lfloor X\rfloor\). They account for \(H-O(h)\) sites, with \(h=o(H)\). The integer starts and the use of \(\lfloor X\rfloor\) give exactly the intended sites even when \(X\) is nonintegral. In each block take primes \(q\) for which \(5Y/4<U-q<3Y/2\). There are \(\gg Y/\log X\) of them. Indeed, pack consecutive full intervals at the input exponent, in the orientation supplied by the input, starting at the appropriate end. Their lengths are comparable to \(X^{b'}=o(Y)\) for an admissible \(b'<y\), and they cover all but \(O(X^{b'})\) sites. Losing one endpoint per tile does not affect the bound. The map \(q\mapsto U-q\) is injective. Fewer than half the selected primes give exceptional short starts for large \(X\), since \(A>2\) and \(\log Y\asymp_y\log X\). Each surviving start supplies \(\gg h/\log X\) genuine primes \(p\) with \(Y<p\le 2Y\) and \(U<p+q\le U+h\). Both primes are odd. With \(P=Y/\log^2 X\), summing gives
\[
 \sum_{X<n\le X+H,\ 2\mid n}r_Y(n)\gg HP. \tag{2}
\]

For the second moment put \(S(n)=\prod_{\ell\mid n,\ \ell>2}(\ell-1)/(\ell-2)\) over primes. On each even target, use the additive large sieve on the candidate small summands with sieve cutoff \(z=Y^{1/4}\). For each prime \(\ell\le z\), there are \(\omega_\ell=2\) forbidden classes \(0,n\bmod\ell\) unless \(\ell\mid n\), when there is one. The arithmetic large sieve gives
\[
 r_Y(n)\ll (Y+z^2)\Big/\sum_{d\le z}\mu^2(d)
             \prod_{\ell\mid d}\frac{\omega_\ell}{\ell-\omega_\ell}.
\]
For example, the zero-mean function \(1-\ell\,1_{\rm allowed}/(\ell-\omega_\ell)\) has mean square \(\omega_\ell/(\ell-\omega_\ell)\). Products over the primes of \(d\) have only primitive additive frequencies modulo \(d\). Cauchy–Schwarz on these frequencies gives a lower bound \(r_Y(n)^2\prod_{\ell\mid d}\omega_\ell/(\ell-\omega_\ell)\) for their summed Fourier energy. The large sieve bounds the total by \(O((Y+z^2)r_Y(n))\). To bound the denominator below, expand the Euler product over \(\ell\le z^\gamma\) and normalize to mass one. Its expectation of \(\log d\) is \(\sum_{\ell\le z^\gamma}\omega_\ell\log\ell/\ell\ll\gamma\log z+O(1)\); at least half its mass has \(d\le z\) for small fixed \(\gamma>0\). The prime product estimate gives \(r_Y(n)\ll_y P S(n)\). Indeed \(1-2/\ell\le(1-1/\ell)^2\), and each odd prime dividing \(n\) changes the factor by \((\ell-1)/(\ell-2)\). [Montgomery–Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

On odd squarefree \(d\), expand \(S(n)^2=\sum_{d\mid n}g(d)\), with \(g(\ell)=2/(\ell-2)+1/(\ell-2)^2\). Counting multiples gives
\[
 \sum_{X<n\le X+H}S(n)^2
 \le H\prod_{\ell>2}(1+g(\ell)/\ell)+\prod_{2<\ell\le X+H}(1+g(\ell))
 \ll H+(\log(X+H))^{O(1)}\ll H .
\]
Consequently the square sum over even targets is \(O(HP^2)\). Targets below \(cP\) contribute at most \(cHP\) to (2). Taking \(c\) small and applying Cauchy–Schwarz to the remaining terms proves (1). A choice of \(y\) with \(b<y<\min(1,\theta/s)\) exists exactly when \(\theta>bs\) in the short-window range. For fixed \(\theta>1\), keep any fixed \(0<y<1\). Count all pairs with \(p\in(Y,2Y]\) and \(q\in(X+H/3,X+H/2]\). The prime number theorem gives (2) directly, and the same square bound applies. Finally apply (1) at \(X=g\). A retained even integer is at least \(g'\), which gives the stated gap bound. It also bounds the largest consecutive gap with left endpoint at most \(X\) by \(O_\theta(X^\theta)\).

| Long exponent | Short exponent | Infimum for this transfer | Status here |
|---:|---:|---:|---|
| \(21/40\) | \(1/20\) | \(21/800\) | Published inputs |
| \(21/40-d\) | \(1/20\) | \(21/800-d/20\) | Published qualitative slack, \(d>0\) unspecified |
| \(13/25\) | \(1/20\) | \(13/500\) | Improved long input required |
| \(21/40\) | \(2/43\) | \(21/860<1/40\) | Improved short input required |
| \(13/25\) | \(2/43\) | \(26/1075\) | Both improved inputs required |
| \(519/1000\) | \(1/22\) | \(519/22000<3/125\) | Both improved inputs required |

In particular, even proving the two nominal endpoints would yield equality of their product with \(26/1075\), with a **strict** inequality on the output exponent. Keeping the published long exponent, breaking \(1/40\) requires \(s<1/21\); breaking \(26/1075\) requires \(s<208/4515\).

## 2. Distribution estimates at the proposed scales

Write \(V\) for the scale of the one-dimensional prime problem and \(L=\log V\). All polynomial factors have dyadic lengths in fixed powers of \(V\), and products have total length comparable to \(V\). Let \(D(z)=\sum d_n n^{-z}\); coefficients are bounded by a fixed divisor power unless stated otherwise. In this section a short-side estimate is a high-frequency second moment on \(\Re z=1\) bounded by \(L^{-A}\). A long-side estimate is the corresponding first absolute moment. The time cutoff is \(V^\tau\), respectively \(\tau=1-s\) and \(\tau=1-b\), with strict slack where needed. These definitions specify what each region delivers. The Type I estimate below also applies directly to sharp intervals.

**Passage to windows.** Take a nonnegative smooth \(W\) supported inside \((0,1)\), with positive integral. Compare counts at relative width \(\lambda\) to those at \(\lambda_0=L^{-C_0}\), each divided by its own length \(\lambda x\) or \(\lambda_0x\). As functions of \(\log x\) their Mellin multipliers on the line \(1+it\), up to conjugation, are
\[
 K_\lambda(t)=\int W(v)(1+\lambda v)^{it}\,dv .
\]
Their difference is \(O_W(\lambda_0 |t|)\) for \(|t|\le L^{C_1}\); it is \(O_W(1)\) elsewhere. Partial integration gives \(K_\lambda(t)\ll_{J,W}(1+\lambda|t|)^{-J}\). The absolute sum of coefficients on the line 1 is \(L^{O(1)}\). Choose \(C_0\) after \(C_1,A\), and truncate above \(\lambda^{-1}V^\delta\) for an arbitrarily small fixed \(\delta>0\). The low-frequency and tail errors are \(O(L^{-A})\) in both norms. Fourier inversion now transfers the long-side bound uniformly, and Plancherel in \(\log x\) transfers the short-side bound outside \(O_A(VL^{-A})\) starts by increasing the precision. One can pass to integer starts for these smoothed sums: a unit move changes a normalized sum by \(O(V^{o(1)}/(\lambda V))\), using the derivative of \(W\) and the divisor bound. Short additive intervals of length \(x^\beta\) contain a multiplicative window of a fixed comparable dyadic length. Backward long intervals follow by translating a forward subwindow inside them. Strict exponent margins absorb constants, dyadic summation and the truncation slack. For the nonnegative prime-product branches used below, comparison main terms follow from the ordinary prime number theorem with its classical zero-free-region error at length \(xL^{-C_0}\). Smooth upper and lower approximations to an interval give the sharp-interval main term to any prescribed fixed relative precision. This argument does not assign distribution to an unsummed remainder of a signed sieve.

**Type I with a free cofactor.** For fixed integer \(h\asymp V^\beta\), put \(E(u)=\sum_{m\le M} a_m(\sum_{u<n\le u+h,\ m\mid n}1-h/m)\). For every \(\epsilon>0\),
\[
 \sum_{V<u\le2V}|E(u)|^2\ll_\epsilon (V+M^2)h V^\epsilon .
 \tag{3}
\]
Expand each divisibility condition in additive characters and group equal reduced fractions \(a/q\). The constant term cancels exactly. The coefficient at \(a/q\) is bounded by \(V^{\epsilon/4}q^{-1}|\sum_{j=1}^h e(aj/q)|\), since \(\sum_{m\le M,\ q\mid m}|a_m|/m\ll V^{\epsilon/4}/q\) after budgeting the logarithm. For nonzero residues the geometric sum equals that for \(h\bmod q\). Orthogonality gives a summed square \(\le q\min(h,q)\). Apply the dual additive large sieve with spacing \(M^{-2}\) and sum \(q^{-1}\min(q,h)\). Thus the desired variance holds with arbitrary log saving for \(m_0=\log_V M<(1+\beta)/2\). On the long side the error at each start is at most \(\sum_{m\le M}|a_m|\ll M V^\epsilon\), sufficient for \(m_0<b\). These bounds include all coefficients of the stated type. [Montgomery–Vaughan](https://doi.org/10.1112/S0025579300004708)

**A mixed Type I estimate with two coefficient sequences and a free factor.** Let \(A,B,K\) have exponents \(m,h,1-m-h>0\); \(K\) is an unweighted zeta segment. The mixed fourth moment needed for the segment, with a dyadic amplifier of length \(N\), is
\[
 \int_{U/2}^U |K(1/2+it)|^4 |N(1/2+it)|^2dt
   \ll_\epsilon V^\epsilon (U+N^2 U^{1/2})\qquad(K\le4U).
 \tag{4}
\]
Use BHP Lemma 2 for the segment (including its reflection argument); the underlying full-zeta amplifier theorem is Watt's *Journal of Number Theory* 53 (1995), 179–210. Watt's *Acta Arithmetica* 72 paper is a separate application to short intervals. Jia Lemma 2 uses the earlier Deshouillers–Iwaniec estimate, with an additional term depending on the segment length. Keeping the free-factor hypothesis is essential. [BHP, pp. 535–537](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=5) · [Watt's amplifier theorem](https://doi.org/10.1006/jnth.1995.1086) · [Watt's short-interval paper](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7223.pdf) · [Deshouillers–Iwaniec](https://doi.org/10.1112/S0025579300012298)

On the short side apply Cauchy to \(\int |ABK|^2\) on the critical line. Use the ordinary mean square of \(A^2\) and (4) with amplifier \(B^2\). The exponent budget is
\[
 \tfrac12\{\max(\tau,2m)+\max(\tau,4h+\tau/2)\}<1. \tag{5}
\]
In particular \(2m+\tau<2,\ 8h\le\tau<1\) suffice. On the long side use Hölder with moments of \(|A|^2, |B|^2|K|^4, |B|^2\) and weights \(1/2,1/4,1/4\). The budget is
\[
 2\max(\tau,m)+\max(\tau,2h+\tau/2)+\max(\tau,h)<2. \tag{6}
\]
In particular \(2\tau<1,\ m+\tau<1,\ 4h\le\tau\) suffice. Normalizing to the line 1 divides the second moment by order \(V\) and the first by order \(\sqrt V\). For a free segment one may pass between the two coefficient normalizations by partial summation, uniformly in dyadic subsegments. The ordinary mean-value bound for divisor-bounded coefficients has only fixed logarithmic factors.

For clarity about short time ranges in (5)–(6), if \(K>4U\), the elementary first-derivative estimate gives \(|K(1/2+it)|\ll\sqrt K/U\) on this block. The trivial bounds on \(A,B\) with fixed log factors give a short-side integral \(\ll VL^{O(1)}/U\). For the long side use the mean square of \(A\), the supremum of \(B\), and Cauchy to get \(O(\sqrt V L^{O(1)}(M^{-1/2}+U^{-1/2}))\), \(M=V^m\). Take \(U\ge L^{C_1}\). For \(K\le4U\) the bounds from (4) increase with \(U\), so testing the upper endpoint suffices. The segment bound may have a global amplifier-length cutoff in its formulation: take a global \(T>\max(U,M,N^2)\) of fixed-power size in BHP's proof, or use its direct \(N>U^{1/2}\) argument. The allowed \(V^\epsilon\) accounts for dyadic powers of the divisor function.

**A two-factor Type II band on the short side.** Write \(H=V^\alpha,\ M=V^{1-\alpha}\), and let \(P\) be a dyadic prime polynomial on \(H\) (unweighted primes or their logarithmic weights), \(M(z)\) an arbitrary divisor-bounded polynomial. For \(1/22\le s\le 1/20\) we obtain a comparison at every exponent \(\beta>s\) if
\[
       0<\alpha\le \min(1/10,(1+18s)/19). \tag{7}
\]
Lengths stay bounded away from zero in any one application. Here is the proof, including the dependence on \(s\). On the line \(1+it\), write \(v\asymp\sqrt M\,|M(1+it)|\), \(w\asymp\sqrt H\,|P(1+it)|\) and separate ordinates by one. For \(L^{C_1}\le |t|\le 2V\) the prime factor has \(w\ll\sqrt H L^{-D}\) for arbitrary fixed \(D\) on increasing \(C_1\), by the zero-free-region estimate in Jia (1)–(2) and partial summation. Split amplitudes into \(O(L^2)\) dyadic levels down to \(V^{-C}\), discarding the trivial smaller tail. One may bound each unit-interval integral by its maximum and split the maximizing points into two 1-separated sets. For \(k\ge10,\ (k+1)\alpha\ge1,\ k\alpha\le1\), ordinary mean-value and Halász bounds on \(M,P^k\) bound the cardinality by \(L^{O_k(1)}F\), where
\[
 F=\min\{(M+T)v^{-2},\, Mv^{-2}+MTv^{-6},\,
          (H^k+T)w^{-2k},\,H^kw^{-2k}+H^kT w^{-6k}\}.
\]
Here \(T=V^{1-s-\xi}\) for \(0<\xi<\beta-s\), with room for truncation; \(F\) is used uniformly up to \(T\). The coefficient squared norms of the powers cost only fixed log factors. The target is \(v^2w^2 F\ll VL^{-D'}\). Split according to whether \(F\) is at most twice the length term in each of the two pairs of bounds. The following upper bounds suppress absolute constants.

| Length terms usable | Upper bound for \(v^2 w^2F\) |
|---|---|
| Both | \(v^{1/k} w M^{1-1/(2k)} H^{1/2}\) |
| Neither | \(M^{1/(2k)}T\) |
| Only \(M\) | \(M H^{1/3}T^{1/(3k)}\) |
| Only \(H^k\) | \(M^{1/(2k)}H T^{1-1/k}\) |

For the first row take a weighted geometric mean of the two length terms with \(P^k\)-weight \(1/(2k)\); the prime supremum supplies the log saving. For the second use the three time terms \(Tv^{-2},MTv^{-6},Tw^{-2k}\) with weights \(1-3/(2k),1/(2k),1/k\). For the third combine \(Mv^{-2}\) and \(H^kT w^{-6k}\) with weights \(1-1/(3k),1/(3k)\), and use \(v\ll \sqrt M L^{O(1)}\). For the last replace \(Tw^{-2k}\) in the second argument by \(H^kw^{-2k}\). When \(F\) exceeds twice a length term, the relevant time term indeed bounds \(F\) up to a factor two.

The last three inequalities require respectively \(1-\alpha\le2ks,\ 2k\alpha\ge1-s,\ (2k-1)(1-\alpha)\ge2(k-1)(1-s)\). The time slack gives a power saving even in endpoint cases. For \(k=10\) the first follows from \(\alpha\ge1/11\), the third from the cutoff in (7). For \(k\ge11\), \(k\alpha\le1,\ \alpha\le2s\), whence \((2k-1)\alpha\le1+2(k-1)s\). The middle inequality follows from \(k\alpha+\alpha\ge1\) and \(\alpha\le1/10\). This proves (7) by integrating the separate levels. In particular the upper lengths are \(20/209,178/1843,79/817\) at \(s=1/22,9/194,2/43\), respectively. The method is Jia's published four-case argument with the inequalities rederived. Going to \(s=2/43\) while retaining Jia's full earlier cutoff \(9/85\) fails this test at \(\alpha=1/10\): the \(k=9\) time exponent contributes \((1-\alpha)/18=1/20\), and the \(k=10\) endpoint exceeds \(79/817\). [Jia, Lemma 1, pp. 22–24](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf#page=2)

On the long side a directly provable Type II region has a prime factor \(R=V^\rho\) and two groups of lengths \(V^\mu,V^\nu\), with \(\mu+\nu+\rho=1,\ \mu,\nu>\tau=1-b\). On the line \(1/2\) use the prime supremum and Cauchy on the two groups. The squared group norms are \(\ll(V^\mu+T)L^{O(1)}\) and \(\ll(V^\nu+T)L^{O(1)}\). This gives the required long \(L^1\) saving. In particular at \(b=519/1000\) this permits a small, nonzero factor of exponent less than \(38/1000\), subject to the two grouping conditions.

## 3. A scalar large-values test and an uncovered positive-volume cell

Guth–Maynard's paper was received in 2024 and published in *Annals of Mathematics* **203** (2026), 623–675. Its Theorem 1.1 controls a one-separated value set of a scalar polynomial of length \(N\) with 1-bounded coefficients. At raw height \(J\) it gives
\[
 R\ll T^{o(1)}\big(N^2J^{-2}+N^{18/5}J^{-4}+T N^{12/5}J^{-4}\big).
\]
The zero-density corollary \(T^{30(1-\sigma)/13+o(1)}\) gives the prime asymptotic ranges \(17/30+\epsilon\) uniformly and \(2/15+\epsilon\) almost everywhere. For the latter statement see Corollary 1.4 for its precise exceptional-set conclusion. Neither exponent reaches the needed sieve scales. Heath-Brown's twelfth moment is \(\int_0^T|\zeta(1/2+it)|^{12}dt\ll_\epsilon T^{2+\epsilon}\); on a continuous level \(|\zeta|\ge V^w\) it yields a measure exponent \(2\tau-12w+\epsilon\). Its integrand has an actual zeta function. A general prime polynomial of the same length does not meet that hypothesis. All the tests here are scalar, with modulus one. [Guth–Maynard, journal record](https://annals.math.princeton.edu/2026/203-2/p06) · [Theorems 1.1–1.2 and Corollaries 1.3–1.4](https://arxiv.org/pdf/2405.20552v2) · [Heath-Brown, Q. J. Math. 29 (1978), 443–462](https://doi.org/10.1093/qmath/29.4.443)

For an explicit usable region let a grouped factor have raw length \(V^a\), raw height \(V^v\), and its complementary group raw height \(V^w\). A raw polynomial uses coefficients at \(\Re z=0\); equivalently for dyadic lengths twist the coefficients by the length divided by the index on the line 1. With normalization constant bounded in each dyadic box, the log-height exponents agree. Set
\[
 G(\tau,a,v)=\max(2a-2v,\;18a/5-4v,\;\tau+12a/5-4v).
\]
To bound the normalized moment of order \(d=1,2\), it suffices on this cell to have \(G+d(v+w)<d\). Divisor-bounded coefficients can be rescaled by \(V^{o(1)}\), absorbed only when there is a strict exponent margin. Dyadic amplitude classes and separated maxima cost fixed log powers. The following maxima include the normalization before subtracting \(d\). Convexity of a maximum of affine functions reduces their verification to the eight corners of each box.

| Side | \(\tau\) | Box for \((a,v,w)\) | Maximum |
|---|---:|---|---:|
| Short | \(21/22\) | \((7500,5625,1750)/10000\), radius \(5/10000\) in each coordinate | \(109051/55000<1.99\) |
| Long | \(481/1000\) | \((4000,3000,4500)/10000\), radius \(2/10000\) in each coordinate | \(24807/25000<0.995\) |

**Obstruction to termwise monomial value counting.** Let three prime factors have length exponents \(l_i\in[1/3-1/1000,1/3+1/1000]\) with sum one. Test simultaneous raw heights \(V^{l_i-1/12}\). The normalized order-two moment needs a cardinality saving over \(V^{1/2}\) by a prescribed log power, and the order-one moment needs the analogous saving over \(V^{1/4}\). For a monomial in these polynomials of positive total integer degree \(j\) and length exponent \(l\), its raw-height deficit is \(j/12\). The mean-value, Halász and Guth–Maynard bounds have respective cardinality exponent budgets
\[
 \max(j/6,\tau-l+j/6),\quad
 \max(j/6,\tau-2l+j/2),\quad
 \max(j/6,j/3-2l/5,\tau-8l/5+j/3).
 \tag{8}
\]
The common length term suffices to show failure of a strict saving for all \(j\ge3\) on the short side and \(j\ge2\) on the long side. For short degrees 1 and 2, insert \(l\le j(1/3+1/1000)\) and \(\tau=41/43\). Even for degree 2 the three time terms are at least \(39871/64500,19871/32250,14789/26875\), all above \(1/2\); the degree-one bounds are larger. On the long side take \(\tau=12/25,\ j=1\); the lower bounds are \(937/3000,467/1500,174/625\), all above \(1/4\). The constant cardinality bound \(T\) also exceeds the requirement. Increasing \(\tau\) for the more ambitious candidates only increases these budgets. A sufficiently small perturbation to a slightly longer actual interval still leaves the low-degree inequalities strict. The high-degree equality in a divisor- or \(T^{o(1)}\)-loss estimate gives no negative log power at the tested heights. The heights are far below the heights excluded by prime-factor supremum estimates.

The rectangle with \(a\in[33362,33366]/100000,\ q\in[33285,33290]/100000\) and residual \(c=1-a-q\) lies in this family. It has \(q<c<a\), so it is a genuine three-prime configuration in the positive Buchstab branch of §4. Its normalized long-reference mass exceeds or equals \(100000/1852349141571\) in the limit by the box bound below. This identifies lengths of positive volume for which the tested **family of estimates** lacks a joint-height bound. It does not give a lower bound for the number of actual large values. Alternative moment estimates, aggregation of signed terms, and a controlled discard can all change the sieve problem.

**A separate long-side failure.** In BHP (1.1) the ambient range starts at \(0.524\). On p. 550, in the proof of Lemma 16, the comparison
\[
 1/3-(2b-1)\le(3b-1)/2
\]
requires \(b\ge11/21\), even before allowing a loss \(2\epsilon\). At \(b=13/25\) it fails by \(1/75\). If the variable originally bounded by \(1/3\) has exponent \(r\), the repaired strict test is \(r<(7b-3)/2=8/25\) at this \(b\). The separate comparison on p. 551 in the proof of Lemma 17 is \((2-2b)/3-(2b-1)\le(3b-1)/2\). Its boundary is exactly \(13/25\); it supplies no room there for the printed \(2\epsilon\). These calculations concern specific proof steps, not an impossibility theorem for long prime intervals. [BHP, §§1, 4, 6](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=19)

Li's short v6 uses classical mean-value and Halász estimates in §3, a mixed moment in §4 and the separate integrals (17), (18), (20) in §6. Its reverse Buchstab recovery is essential to its displayed final margin. Long v8 uses further role reversals, arithmetic regions and losses up to dimension eight; §3 explicitly mentions the twelfth moment as an improvement it does not pursue there. Quoting their final losses or redoing the arithmetic on these quoted losses would leave the leaf admissibility and the integration enclosures as inputs. The author's publication list labels both as preprints. They supply no premise of (1) or of the positive leaf estimates in this manuscript. [Li, short v6, §§3–6](https://arxiv.org/html/2407.05651v6) · [Li, long v8, §§3–5](https://arxiv.org/html/2308.04458v8) · [Author's publication list, items 10 and 14](https://runbolicarey.com/)

## 4. Pointwise prime minorants and an outward-rounded integral

For integer \(n\in[V,2V]\), let \(R_z(n)\) be one if it has no prime divisor strictly less than \(z\), zero otherwise. Take \(Z=\lfloor\sqrt{2V}\rfloor+1,\ z=\lceil V^{1/5}\rceil\). For large \(V\), \(R_Z(n)=1_{\mathbb P}(n)\), including perfect squares. For \(z<Z\) the least prime of \(n\) in the sieving range gives
\[
 R_z(n)=R_Z(n)+\sum_{\substack{z\le p<Z\\p\mid n}}R_p(n/p).
\]
When \(p\mid n\), all primes less than \(p\) avoid \(n/p\) exactly when they avoid \(n\). In particular this convention handles powers of \(p\). Expanding the last sieve at \(z\) gives
\[
 R_Z=R_z-D_{z,Z}+C_{z,Z},\quad
 D_{z,Z}(n)=\sum_{\substack{z\le p<Z\\p\mid n}}R_z(n/p),\quad
 C_{z,Z}(n)=\sum_{\substack{z\le q<p<Z\\pq\mid n}}R_q(n/(pq)). \tag{9}
\]
Set \(\nu_L=R_z-D_{z,Z}\). For \(\nu_S\) add to \(\nu_L\) those paths of \(C_{z,Z}\) on which \(p,q\) have exponents in the outer rectangle of §5 and the remaining quotient is prime. Thus \(\nu_L\le\nu_S\le1_{\mathbb P}\) pointwise. To expand \(\nu_L\) further, use (9) on \(R_z\) at \(w=\lceil V^{1/40}\rceil\). Partition \(C_{w,z}\) into the disjoint deep selection of §5 and its complement. The complete identity is
\[
 \nu_L=R_w-D_{w,z}+C_{\rm deep}+(C_{w,z}-C_{\rm deep})-D_{z,Z}. \tag{10}
\]
All terms and their signs are retained. The complement in (10) is nonnegative, but its distribution is not estimated here.

**Comparison mean.** Normalize by the length of the comparison interval divided by \(\log V\). This can be the interval \((V,2V]\), or a smooth region of relative length \(L^{-C_0}\) within the dyadic range; the smooth count is additionally divided by \(\int W\). Endpoints shifted by \(o(V)\) with dyadic size comparable to \(V\) give the same limiting exponents. Write \(a=\log_V p,\ b_2=\log_V q,\ c=1-a-b_2\). The limiting mass of \(C_{z,Z}\) is
\[
 \mathcal D=\int_{\mathcal P}\frac{1+\psi(c/b_2)}{a b_2 c}\,da\,db_2,\qquad
 \mathcal P=\{1/5\le b_2\le a\le1/2,\ a+2b_2\le1\},
\quad
 \psi(u)=\begin{cases}0&1\le u\le2,\\ \log(u-1)&2<u\le3.\end{cases} \tag{11}
\]
Here is a derivation which avoids a numerical approximation to Buchstab's function. A prime residual factor contributes \(1/(ab_2c)\). For two residual primes with ordered exponents \(b_2\le t\le c/2\), the additional inner integral is \(\int_{b_2}^{c/2}dt/[t(c-t)]=c^{-1}\log((c-b_2)/b_2)\). A residual equal to one forces both primes into fixed multiples of \(\sqrt V\), contributing \(O(1/L)\) in normalized units. Three residual primes force all five factors into fixed multiples of \(V^{1/5}\). Fix four of them and count the last by the prime number theorem in the comparison interval; the four harmonic sums each contribute \(O(1/L)\). Larger numbers of factors are impossible for large \(V\). Repeated prime factors cost \(O(V\sum_{m\ge z}m^{-2})\), negligible even in the log-short reference interval. For the terms giving (11), fix all but the last prime. Its available interval has length equal to the comparison length divided by the fixed product. On boxes a fixed distance from the exponent boundaries the prime number theorem gives the stated kernel after partial summation in the fixed primes. Boundary boxes have \(O(\delta)\) limiting upper mass at mesh \(\delta\): the remaining exponents lie in a compact subset of \((0,1]\), prime harmonic sums over each exponent interval are \(O(\delta+1/L)\), and a finite union of linear faces has a collar of volume \(O(\delta)\). Take \(V\to\infty\) before \(\delta\to0\). This also handles all fixed multiples in the dyadic and square-root cutoffs.

For an integer enclosure use \(\psi(c/b_2)\le \max(0,(1-a-3b_2)/b_2)\). Subdivide exponent space into squares of side \(1/120\), assigning lower indices \(i=\lfloor120a\rfloor,\ j=\lfloor120b_2\rfloor\). Every point of \(\mathcal P\) has \(24\le j\le i\le60,\ i+2j\le120\). Put \(k=118-i-j,\ e=(120-i-3j)_+\). Throughout the square,
\[
 a\ge i/120,\quad b_2\ge j/120,\quad c\ge k/120,\quad
 (1-a-3b_2)_+\le e/120 .
\]
The contribution of the entire square to the upper enclosure is at most \(120(j+e)/(ij^2 k)\). Include every square satisfying the index tests, even ones only touching a boundary. For each multiply the bound by \(10^7\), take its integer floor and add one. The 383 integers sum to \(9\,180\,223\). Consequently
\[
 \liminf\langle\nu_L\rangle\ge819777/10^7,\qquad
 \liminf\langle\nu_S\rangle\ge819777/10^7+500/15529659. \tag{12}
\]
The second term is the outer credit proved next. The outward rounding covers cell interiors and boundaries. The program and kernel compute the sum independently. This proves positive comparison mass at the reference scale; positivity on a particular short interval requires an additional signed distribution inequality.

## 5. Two evaluated sieve branches and the missing comparison

For a labelled product of \(k\) primes with \(k-1\) independent exponent coordinates in a rectangle, let \(\alpha_k=1-\sum_{i<k}\alpha_i\). If the sizes distinguish the factors and the residual range has positive lower endpoint, the normalized comparison mean is
\[
 \int_{\mathcal B}\frac{d\alpha_1\cdots d\alpha_{k-1}}
                         {\alpha_1\cdots\alpha_k}.
\]
The proof is the last-prime count and partial summation used in §4. A lower bound is the volume divided by the product of the \(k\) upper length exponents. A boundary of the rectangle has zero limiting mass.

* **Short outer credit at \(1/22\).** Take \(a\in[478,479]/1000\), \(b_2\in[201,202]/1000\); the remaining prime exponent \(c\) is in \([319,321]/1000\). Thus \(1/5<b_2<c<a<1/2\) and the path belongs to \(C_{z,Z}\). Its mass is at least \(500/15529659>1/32000\). All three factors are genuine primes inside this sieve identity. At height exponent \(\tau=21/22\) one has \(2a,3c,5b_2>\tau\) with fixed slack. Write their dyadic prime polynomials as \(A,C,B\) on the critical line. Apply Hölder to \(\int|ACB|^2\) with weights \(1/2,1/3,1/6\) on the moments \(\int|A|^4,\int|C|^6,\int|B|^{10}\), and pull out \(\|B\|_\infty^{1/3}\). The mean-value theorem bounds each powered norm by its powered length times a fixed log power since all exceed the time cutoff. The supremum gives arbitrary log saving above \(L^{C_1}\). The resulting bound is \(VL^{-A_0}\) for any fixed precision \(A_0\). In this argument each dyadic group is within a fixed multiple of its assigned length, and boxes with total product away from \([V,2V]\) make no contribution to the physical comparison. Near the printed endpoints all inequalities persist under \(O(1/L)\) changes. Section 2 transfers the credit to almost all short windows at the tested scale.

* **Common inner credit at \(519/1000\) and \(1/22\).** Take five independent exponents \(a,b,c,d,r\), each within \(1/2000\) of \((510,460,386,322,60)/2000\). The residual exponent \(e=1-a-b-c-d-r\) is in \([257,267]/2000\). The ordering is \(1/40<r<e<d<c<1/5<b<a\). In (10) choose the prime of size \(V^c\) first, then that of size \(V^r\); the four remaining prime factors all exceed that lower cutoff. Distinct labelled ranges determine their ordering. The normalized mass is at least \(64000/479596946369877\). For the long integral group \(a+b,c+d+e,r\). The first two exceed \(481/1000\), so §2's long Type II argument applies. For the short integral \(1-r>21/22\); group all five other primes and apply their ordinary mean square, multiplied by the prime supremum squared on \(r\). This gives \(VL^{-A_0}\) on the critical line. Summation over the fixed number of dyadic factor coordinates costs a fixed log power. This inner credit is already included in the first term of (12); adding it again would count it twice.

For instance it would suffice, at the desired long scale, to prove a lower comparison for \(\nu_L\) with normalized shortfall at most \(1/25\) at *every* start. At the desired short scale the analogous comparison for \(\nu_S\) is needed outside \(O_A(VL^{-A})\) starts. Either can use a smooth subwindow with normalized reference mean as in §2. The first constant in (12) exceeds \(2/25\), so such bounds give a strictly positive prime count. The terms still needing control include the rough base and the full negative single-prime sum in (9), or their signed combination after expansion (10). The finite positive credits and the principal debit bound do not estimate their shortfalls.

In particular, on the nearly equal three-prime configurations in §3, \(R_z(n)=1\) and the debit contains three paths for three distinct factors below \(Z\). Treating the free residual in (4) as an arbitrary prime polynomial would remove a coefficient condition precisely where it matters. The obstruction (8) identifies a failure of one proof strategy. No universal obstruction to a different sieve decomposition is asserted.

## 6. Sharpness for unrestricted gaps of prime-supported subsets

**Proposition.** Suppose the genuine primes satisfy the two lower-bound inputs of §1 at \(0<s<b<1\). For any fixed \(0<\theta<bs\) there exist a single subset \(\mathcal P'\subset\mathbb P\) and arbitrarily large integer \(X\) such that

1. \(\mathcal P'\) satisfies both inputs with the same exponents and exceptional-set orders, with possibly smaller positive lower-bound constants;
2. \((X,X+\lfloor X^\theta\rfloor]\cap(\mathcal P'+\mathcal P')=\varnothing\), with **no restriction on either summand**.

Thus the infimum exponent in this deduction is sharp even for unrestricted gaps. The construction requires strict inequality at the lower side and leaves the case of equality open. The model retains prime support and both lower-bound orders. The full prime sequence has additional information.

**One stage.** Choose fixed \(\theta/s<\lambda<b\) and \(\theta<t<\lambda s\). Let \(X\) be a large integer, \(M=\lfloor X^\lambda\rfloor,\ T=\lfloor X^t\rfloor,\ H=\lfloor X^\theta\rfloor\). Partition the integer line into blocks \([jT,(j+1)T)\); give each used block an independent fair red/blue colour. Apply the following rule to a genuine prime \(p\).

* Retain \(p>X+H\). For \(p\le X+H\) require \(p+M\le X\). This removes an end interval of length \(M+H\).
* Subject to that requirement, retain \(p\le M\) without any colour test.
* For \(M<p\le X/2\) require a red block and \(p\bmod T\ge H\).
* For \(X/2+H<p\le X-M\) require the block of \(X-p\) to be blue. Discard the central interval \((X/2,X/2+H]\).

Suppose \(p\le q\) survive and \(p+q=X+d,\ 1\le d\le H\). Both are at most \(X+H\), so \(q+M\le X\) forces \(p>M\). The upper bound for the sum and the central deletion force \(p\le X/2\); the lower bound forces \(q>X/2\). Thus \(p\) is red and \(X-q\) is blue. But \(X-q=p-d\) is in the very same block as \(p\), by its distance from the left block boundary. This proves exclusion for every colouring, including for \(p=q\).

**Preserving counts.** Choose \(t<z_0<\lambda s\) and consider all intervals \(K\) of integer sites in \([0,4X]\) with \(D=|K|\ge X^{z_0}\). Let \(E\) be the union of the central and end deletions, \(N(K)\) the original prime count in \(K\), and \(N_{\rm free}(K)\) the original number retained there without any colour test. Put \(N_E(K)=\#(\mathbb P\cap K\cap E)\). The deterministic red-edge deletions meet at most \((D/T+2)(H+1)\) sites in \(K\). For block \(j\), let \(a_j\) count potentially red primes in \(K\) after these deletions and \(b_j\) count potentially blue primes in \(K\) at reflected positions. The centred surviving count is a sum of independent terms \(\pm(a_j-b_j)/2\). This formula includes intervals meeting **both** colour regions. One has \(|a_j-b_j|\le T\) and \(\sum_j(a_j-b_j)^2\le T\sum_j(a_j+b_j)\le TD\).

The moment generating function is at most \(\exp(z^2TD/8)\), since \(\cosh v\le e^{v^2/2}\). Applying Markov's inequality to both signs and optimizing \(z\) bounds deviations of size \(u\) by \(2\exp(-2u^2/(TD))\). For fixed \(0<\gamma<\min(t-\theta,(z_0-t)/2)\), take \(u=DX^{-\gamma}\). There are \(O(X^2)\) choices of endpoints, so some colouring simultaneously gives
\[
 \#(\mathcal P'\cap K)=\tfrac12\{N(K)+N_{\rm free}(K)-N_E(K)\}
                       +O(DX^{-\gamma}). \tag{13}
\]
Here \(\mathcal P'\) denotes the output of this stage. The error absorbs the red-edge deletions. In the interior of either colour region the count approximates \(N(K)/2\) at power-saving precision. Hence coarse arbitrary-log variance errors about a reference can also be halved on such interior intervals, with a power-saving additional error.

An input interval meeting this stage's changes has ambient size \(V\gg M\) and \(V\ll X\), since all input lengths are \(o(V)\). Each relevant native length is \(\gg X^{\lambda s}\) and thus passes the size test in (13). If a **long** input interval meets \(E\), then \(V\asymp X\), and the lost count is \(O(M+H)=o(V^b/\log V)\). Otherwise \(N_E=0\). All long lower bounds consequently survive with a fixed fraction of their original constants. For **short** intervals that meet \(E\), charge their starts to the exceptional set. They occur only at \(V\asymp X\); for a fixed input \(\beta\in(s,1)\) their number is \(O(M+H+X^\beta)=O_{A,\beta}(X(\log X)^{-A})\) for every fixed \(A\). All other good short intervals retain the required prime count by (13).

Choose a sequence with \(X_{j+1}^\lambda>(X_j+H_j)^3\) and a good colouring at each stage. Their changed ranges are disjoint. A local input interval eventually meets at most one stage, as does a dyadic range enlarged by one input length. The intersection of the resulting prime subsets therefore retains the asserted uniform bounds and all the exclusions. It is infinite by the long lower bound; the doubles of its primes give even sums on both sides of each sufficiently late empty interval. The consecutive gaps in its even two-prime sums are at least \(H\) across those intervals. \(\square\)

For a fixed summand scale \(Y=X^y,\ y\ge b\), there is also a local version throughout \(\theta<ys\): colour only \(p\in(Y,2Y]\) red at distance at least \(H\) from a block boundary and \(q\in[X-2Y,X+H-Y]\) by the reflected blue condition. Take \(\theta<t<ys\); (13) now holds with \(N_E=0\), using \(t<z_0<ys\). It excludes every restricted representation. This variant leaves the original short exceptional starts available and needs no extra starts for an end interval.

At the admissible scales §1 uses \(|E_{\rm short}\cap(U-\mathbb P)|\le |E_{\rm short}|\). Its arbitrary log saving already beats the \(1/\log X\) density of long shifts. Below the product, the proposition shows why a finer use of that same coarse exceptional-start count alone cannot yield the missing first moment. It gives neither a counterexample nor a lower bound for the gaps of the full Goldbach sequence.

## 7. Reproducible arithmetic and formal scope

The [integer/rational auditor](sub140_short_lab.py) rebuilds the [stored certificate](results.json). It checks outward rounding on 383 cells, the three-prime and six-prime boxes, the two scalar value regions, the balanced small-degree time terms, and the failures of the BHP comparisons. It also checks (9) on 9,499 pairs of cutoffs and integers, including repetitions and squares.

Two finite examples use actual primes. At \((X,Y,H)=(4096,192,32)\) the long signed sum is 6. The signed sums in the six prime rows are \(2,0,1,2,0,-2\). Removing the three starts below 1 proves a first-moment lower bound of 3. The surviving rows contain 18 prime pairs, and the full window has 130 restricted pairs. At \((X,Y,T,H)=(16384,256,32,4)\) the original even targets have 11 and 5 restricted representations. The reflected selection has zero, while every tested interval of 128 sites retains at least eight small primes or three large primes on its respective side. Without a summand restriction the same two even integers have 285 and 148 unordered representations in all primes. The unrestricted selection of §6 retains 904 of the 1,900 candidate primes and excludes all these representations. Section 6 supplies the separate asymptotic existence proof.

The [Lean library](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1.lean) uses only Lean's Init library and has no package dependencies. Its decidable Nat.Prime predicate uses all proper divisors. The equivalence with the unrestricted divisor characterization and the square-root detection theorem are proved.

| Kernel content | Source |
|---|---|
| Prime factors, the one- and two-step pointwise identities, exact detection, and signed selections in (9)–(10) | [Primes](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Primes.lean), [Buchstab](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Buchstab.lean), [Weights](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Weights.lean) |
| Coverage of all rational exponent points by mesh indices, the denominator enclosure, all rounded cells, and principal margins | [Cubature](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Cubature.lean) |
| Continuous rational Watt and prime-power inequalities, credit-box lengths, the large-value tests, all monomial degrees, threshold products | [Regions](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Regions.lean) |
| Counting distinct prime shifts, genuine dyadic summands, the truncated second moment, every-window and consecutive-gap implications | [Shifts](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Shifts.lean), [Moments](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Moments.lean) |
| Signed sieve sums on integer tiles, reflected exceptional starts, aggregation across tiles, and the resulting window moments | [Transfer](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Transfer.lean) |
| Reflected block exclusion and unrestricted two-prime exclusion for an entire stage | [Coupling](../../lean/SubOneFortiethShort1Plus1/SubOneFortiethShort1Plus1/Coupling.lean) |

The real integrals, prime number theorem passages, analytic mean-value estimates, and the colouring existence proof are mathematical arguments in this manuscript. For the signed transfer, each tile has its own long candidates and exceptional starts. A long signed sum of at least \(G+\#E\) leaves at least \(G\) distinct prime rows. A short signed sum of at least \(K\) on each of these rows contributes at least \(GK\) genuine representations. The implementation allows different rows on every tile. Summing these floors and adjoining a square bound supplies both multiplicity and the consecutive-gap implication. A residual tile may have floor zero. For (1), §1 supplies the analytic inputs on paper. At the improved scales the two signed comparisons remain unproved. The [axiom audit](../../lean/SubOneFortiethShort1Plus1/VerifyAxioms.lean) traverses the dependencies of the public mathematical declarations and checks their union against Lean's three standard axioms.

From the research directory, run the first command. Run the other commands from the Lean package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub140_short_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubOneFortiethShort1Plus1
~~~
