# Genuine two-prime multiplicity below the Grimmelt window: positive proportion and the missing character estimate

Write \(I=(Y,2Y]\cap\mathbb Z\), \(L=\log Y\), \(H_X=\lfloor X^\theta\rfloor\), and
\[
 r_Y(n)=\#\{p\in I:p,\ n-p\text{ are prime}\}.
\]
Here \(Y=\lfloor X^y\rfloor\) with fixed \(0<y<1\). On the windows considered below \(n-p>2Y\) eventually, so each counted pair determines one unordered representation. All multiplicity statements concern genuine primes, including the second summand.

**Result.** With published inputs, if \(21/40<y<1\) and \(y/20<\theta\le1\), every sufficiently large window \((X,X+H_X]\) contains \(\gg H_X\) even integers with \(r_Y(n)\gg Y/\log^2 X\). Thus one can choose \(y\) whenever \(\theta>21/800\). Using Li's long-interval preprint gives \(\theta>13/500\), and using Li's short-interval preprint as well gives \(\theta>26/1075\). Section 1 proves these positive-proportion statements. The estimates do not bound the complement by \(o(H_X)\).

**Status of the almost-all problem.** We construct a single signed, rough, pointwise prime minorant with exact rational mean \(19/20\) and a 16-leaf certificate for its unnormalized mean. We prove the required exceptional-character budget, a uniform Type I bound, a family of Type II bounds, and a region where the published Guth–Maynard estimate saves a power even after summing over every character. These results do not establish Grimmelt's (22) for that minorant at any fixed \(\sigma_0<1/9\). Section 6 gives an explicit uncovered region and distinguishes a failure of the estimates from a counterexample to the conjectured conclusion. The almost-all multiplicity thresholds justified by the starting argument remain \(7/120\) using published inputs and \(13/225\) using Li v8. [Grimmelt, published paper](https://doi.org/10.2422/2036-2145.202002_001) · [Li v8, Theorems 3 and 6](https://arxiv.org/pdf/2308.04458v8) · [AF1, §§2–4, for the summand restriction](../wave12_1plus1_vector_sieve_short/THEOREMS.md)

## 1. A positive proportion with many representations in every window

For nonintegral \(X\), the output window contains the same integers as \((\lfloor X\rfloor,\lfloor X\rfloor+H_X]\). Let \(b\) be a long-prime exponent and \(s\) a short-prime exponent. We use the following precise inputs.

* In intervals of length comparable to \(V^b\) of the specified form near \(V\), there are \(\gg V^b/\log V\) primes for every sufficiently large \(V\). For \(b=21/40\), use the **quantitative inequality on p. 562** of Baker–Harman–Pintz. Their final calculation is for forward intervals. For \(b=13/25\), use \(q=1\) of Li v8 Theorem 3, for backward intervals. Either form gives \(\gg Y/\log X\) primes in an interval of any fixed positive constant times \(Y\) near \(X\), uniformly when \(y>b\). Pack consecutive intervals from the appropriate end, retaining full ones, and discard \(O(X^b)\) endpoints in length. [Baker–Harman–Pintz, Proc. Lond. Math. Soc. 83 (2001), p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31) · [Li v8, §7](https://arxiv.org/pdf/2308.04458v8)
* For \(s=1/20\), Jia's theorem in volume **76** says that for any sufficiently small fixed \(\beta-s>0\) and arbitrarily large fixed \(A\), outside \(O_A(YL^{-A})\) integer starts \(u\in(Y,2Y)\), the interval \((u,u+u^\beta]\) contains at least \(0.005u^\beta/\log u\) primes. Li's short-interval v6 Theorem 1.1 supplies the corresponding order of magnitude for \(s=2/43\). A closed left endpoint can be removed at a cost of one prime. [Jia, Acta Arith. 76 (1996), p. 21](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf) · [Li, arXiv:2407.05651v6, Theorem 1.1](https://arxiv.org/pdf/2407.05651v6)

**Theorem 1.** For \(b<y<1\) and \(ys<\theta\le1\), there exist positive constants \(c,\eta\), independent of \(X\), such that
\[
 \#\{X<n\le X+H_X:2\mid n,\ r_Y(n)\ge cY/\log^2 X\}\ \ge\eta H_X
\]
for all sufficiently large \(X\), with the inputs above.

**First moment.** Choose \(s<\beta<\min(\theta/y,1/2)\) close enough to \(s\) for the selected input. Set \(h=\lceil(2Y)^\beta\rceil\) and divide the target window into full integer blocks \((U,U+h]\). Then \(h=o(H_X)\). For each block take primes \(p'\) with \(5Y/4<U-p'<3Y/2\); the long input gives \(\gg Y/\log X\) choices. The map \(p'\mapsto u=U-p'\) is injective, even though these starts are arithmetically selected. The total number of excluded starts is \(O_A(YL^{-A})=o(Y/\log X)\). Each remaining choice gives \(\gg h/L\) primes \(p\in(u,u+u^\beta]\subset I\). Each sum \(p+p'\) lies in the block and is even. Consequently, uniformly in \(U\), with \(P=Y/\log^2 X\),
\[
 \sum_{\substack{U<n\le U+h\\2\mid n}}r_Y(n)\gg hP. \tag{1}
\]

**Second moment.** For even \(n\) in the block put \(S(n)=\prod_{\ell\mid n,\ \ell>2}(\ell-1)/(\ell-2)\), over primes. The two forbidden residues \(0,n\bmod\ell\) of \(p\) give the pointwise upper bound \(r_Y(n)\ll P S(n)\). Here are the sieve details. With \(z=Y^{1/4}\), both counted primes exceed \(z\), so for \(\ell\le z\) there are \(\omega_\ell=1\) forbidden residues if \(\ell\mid n\), and 2 otherwise. In particular \(\omega_2=1\). The arithmetic large sieve gives
\[
 r_Y(n)\ll (Y+z^2)/G,\qquad
 G=\sum_{d\le z}\mu^2(d)\prod_{\ell\mid d}\frac{\omega_\ell}{\ell-\omega_\ell}.
\]
For clarity, on each allowed residue the centered function \(1-(\ell/(\ell-\omega_\ell))1_{\rm allowed}\) takes the constant \(-\omega_\ell/(\ell-\omega_\ell)\), and its normalized squared norm is \(\omega_\ell/(\ell-\omega_\ell)\). Multiplying over \(\ell\mid d\), its Fourier expansion contains only primitive additive frequencies mod squarefree \(d\). Cauchy therefore lower bounds the sum of squared Fourier coefficients of the prime-pair indicator at these frequencies by \(r_Y(n)^2\prod_{\ell\mid d}\omega_\ell/(\ell-\omega_\ell)\). Summing in \(d\) and using frequency spacing \(z^{-2}\) proves the displayed inequality. [Montgomery–Vaughan, *The large sieve*, Mathematika 20 (1973)](https://doi.org/10.1112/S0025579300004708)

Restrict the Euler factors to \(\ell\le z^\gamma\) and normalize their expanded weights to a probability. The expected value of \(\log d\) is \(\sum_{\ell\le z^\gamma}\omega_\ell\log\ell/\ell\ll\gamma\log z+O(1)\). For sufficiently small fixed \(\gamma>0\), at least half the weight has \(d\le z\). Hence \(G\gg\prod_{\ell\le z^\gamma}(1-\omega_\ell/\ell)^{-1}\). To bound its reciprocal, use \(1-2/\ell\le(1-1/\ell)^2\) for \(\ell>2\) and multiply by \((\ell-1)/(\ell-2)\) when \(\ell\mid n\); the factor at 2 is absolute. The prime harmonic product gives the claimed \((\log Y)^{-2} S(n)\).

Expand \(S(n)^2=\sum_{d\mid n}g(d)\) on odd squarefree \(d\), with \(g(\ell)=2/(\ell-2)+1/(\ell-2)^2\ll1/\ell\). Uniformly for \(U\asymp X\),
\[
 \sum_{U<n\le U+h}S(n)^2
 \le h\sum_{d\ge1}g(d)/d+\prod_{2<\ell\le3X}(1+g(\ell))
 \ll h+(\log X)^{O(1)}\ll h .
\]
The first series converges and \(h\) grows as a fixed power of \(X\). Thus \(\sum r_Y(n)^2\ll hP^2\). The targets with \(r_Y(n)<cP\) contribute at most \(chP\) to (1). Choose \(c\) below half its implied constant and apply Cauchy to the others. There are \(\gg h\) of them. Sum the disjoint full blocks, whose lengths total \(H_X-o(H_X)\). This proves the theorem.

| Inputs for Theorem 1 | \(b\) | \(s\) | Threshold after choosing \(y\) |
|---|---:|---:|---:|
| Published BHP and Jia | \(21/40\) | \(1/20\) | \(21/800\) |
| Li long v8 and published Jia | \(13/25\) | \(1/20\) | \(13/500\) |
| Li long v8 and Li short v6 | \(13/25\) | \(2/43\) | \(26/1075\) |

All three inequalities in the last column are strict lower thresholds for \(\theta\). At related scales, Pintz describes the deduction of **one** Goldbach number from prime-interval inputs, and Li v8 Theorem 7 states existence at \(26/1075\). The moment proof supplies the target density and the lower bound for the number of distinct pairs per retained target. [Pintz, *Landau's problems on primes*, §3](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.676.pdf) · [Li v8, Theorem 7](https://arxiv.org/pdf/2308.04458v8)

## 2. The precise transference condition and its Mellin normalization

Use \(h_0=\lceil Y^{2a}\rceil\), \(a=\sigma_0/2+\epsilon\), \(0<a<1/2\), and fix any sufficiently large log-precision \(B\). Grimmelt's Lemma 3.3 requires support on \(\sqrt{h_0}\)-rough numbers of \(I\), \(\sum|\nu|^2\ll YL^b\) with \(b\le B-1\), a constant \(c>0\), and for every \(q\le\sqrt{h_0}\) a set \(E_q\), \(|E_q|\ll\sqrt q L^{-2B}\), for which
\[
 \sum_{\chi\bmod q,\,\chi\notin E_q}\sum_t
 \left|\sum_{n\in[t-q\sqrt{h_0}/3,t]}
       \big(\nu(n)\chi(n)-\delta_\chi c\,1_I(n)\big)\right|^2
 \ll q^2h_0\,Y L^{-B-1}. \tag{2}
\]
Here \(\delta_\chi=1\) for the principal character. Both weights have zero extension. The paper labels the precision \(A\), its norm exponent \(B\), and prints both a sum over \(t\) and a trailing \(dy\) in (22). For integer endpoints its inclusive interval has \(\ell=\lfloor q\sqrt{h_0}/3\rfloor+1\) integers. The estimates below work for that convention and for real starts by treating the two neighboring integer lengths. Lemma 4.1 estimates the upper-bound sieve on rational frequencies, Lemma 4.2 uses level \(h_0^{1/10}\) and cutoff \(Q=L^B\) to construct the nonnegative model, and Corollary 4.3 combines the two local Fourier bounds. Their scale condition \(Y^\delta<h_0<Y^{1-\delta}\) holds with fixed sufficiently small \(\delta>0\). The value \(1/9\) enters Lemma 5.1 when it supplies \(\nu\) from Harman §10.6. [Grimmelt v2, (20)–(24), Lemmas 4.1–5.1](https://arxiv.org/pdf/1910.05187v2) · [Harman, *Prime-Detecting Sieves*, Ch. 10](https://doi.org/10.1515/9781400845934.201)

Put \(d_\chi(n)=\nu(n)\chi(n)-\delta_\chi c1_I(n)\) and \(D_\chi(s)=\sum d_\chi(n)n^{-s}\). A sufficient low-frequency condition for (2) is
\[
 \sum_{\chi\notin E_q}\int_{|t|\le U}|D_\chi(1/2+it)|^2dt
       \ll Y L^{-B-1},\qquad U=(Y/\ell)L^C . \tag{3}
\]
The factor before the integral in the additive-window energy is of order \(\ell^2\). There is no extra \(q^{-1}\), \(Y^{-1}\), or inner frequency window in (3).

**Proof of sufficiency, including tails.** Write \(F(x)=\sum_{n\le x} d_\chi(n)\). Integrating \(|F(x+\ell)-F(x)|^2\) over real \(x\) gives exactly the sum over integer starts. Only \(x\asymp Y\) contribute. For \(2\ell\le z\le3\ell\), split the difference at \(x+z\), bound the square by twice the sum of the two squares, and average \(dz/\ell\). In each term put \(y=x\) or \(x+\ell\) and \(\delta=(x+z-y)/y\). Then \(dz=y\,d\delta\), \(y\asymp Y\), and \(\delta\asymp\ell/Y\). The resulting bound is
\[
 \ll (Y^3/\ell)\int_{\delta\asymp\ell/Y}\int_0^\infty
       |F((1+\delta)y)-F(y)|^2\,dy/y^2\,d\delta .
\]
Plancherel on \(\log y\) gives the inner integral as \(1/(2\pi)\) times the integral of
\(\left|D_\chi(s)((1+\delta)^s-1)/s\right|^2\) on \(s=1/2+it\). This follows first for one point mass by integrating \(y^{-s-1}\) from \(n/(1+\delta)\) to \(n\), and then by linearity. The multiplier is \(O(\min(\ell/Y,(1+|t|)^{-1}))\). After the \(\delta\) integral the bound is
\[
 \ll\int_\mathbb R\min\{\ell^2,Y^2/(1+|t|)^2\}|D_\chi(1/2+it)|^2dt .
\]
For each dyadic tail \(|t|\asymp V\ge U\), the fixed-modulus mean-value theorem applied to \(\nu\) bounds the unweighted integral over all twists by \((qV+Y)L^b\log^3(2qVY)\). Treat the subtracted principal reference separately with the untwisted theorem and \(\|1_I\|_2^2=Y\). Summing with the \(Y^2/V^2\) factor costs
\(O(Y^2 L^{O(1)+b}(q/U+Y/U^2))\). Relative to \(Y\ell^2\) these terms have factors \((q/\ell)L^{-C}\) and \(L^{-2C}\); dyadic logarithms beyond \(Y\) are summable with this weight. Taking \(C\) large proves the assertion. [Matomäki–Radziwiłł–Tao, Lemma 2.10 and Proposition 5.1](https://arxiv.org/pdf/1707.01315v3) · [Published version](https://doi.org/10.1112/plms.12181)

For \(T_q=Y/\ell\), \(qT_q\asymp Y^{1-a}\) uniformly, and \(q^2T_q\ll Y\). The log factor \(L^C\) must be restored when using (3). Applying the same mean-value theorem to the whole polynomial at \(U\) yields only \((Y+qU)L^{O(1)}\). Its \(Y\) term has precisely the size for which (3) requires a log saving. Proposition 5.1 of MRT concerns an additive Fourier integral about an offset frequency and has an inner Dirichlet-frequency window. That proposition and the direct start-average calculation above address different quantities.

## 3. An explicit signed prime minorant and its 16-cell density certificate

Let \(z=\lceil Y^{3/10}\rceil\). For \(n\in I\) define \(R_z(n)=1\) if \(n\) has no prime factor \(<z\), zero otherwise. Discard all positive recovery terms after two steps of Buchstab's identity:
\[
 b_z(n)=R_z(n)-\sum_{\substack{z\le p\le\sqrt n\\p\mid n,\ p\ {\rm prime}}}R_z(n/p),\qquad b_z=0\text{ off }I. \tag{4}
\]
Divisors in this sum are distinct. On an integer with a prime factor \(<z\) every term is zero. On a prime \(b_z=1\), on a rough composite at least one divisor is subtracted. Hence \(b_z\le1_{\mathbb P}1_I\). There can be at most three prime factors with multiplicity on its rough support for large \(Y\). A semiprime, including a square, has weight zero. In a squarefree rough triple \(pqr=n\) the largest factor is at most \(n/z^2<\sqrt n\), so the weight is \(-2\). Triples with a repeated factor contribute \(O(Y/z)\) integers, by summing \(2Y/p^2\) over \(z\le p\le\sqrt{2Y}\). In particular \(|b_z|\le2\).

With \(u=\log p/L,\ v=\log q/L\) for the two smallest factors, set
\[
 \Delta=\{u\ge3/10,\ u\le v,\ u+2v\le1\},\qquad
 I_3=\int_\Delta \frac{du\,dv}{uv(1-u-v)} .
\]
The prime number theorem gives
\[
 (\log Y)Y^{-1}\sum_{I} b_z(n)\longrightarrow d=1-2I_3. \tag{5}
\]
Indeed, for \(p\le q\) and \(pq^2\le Y\), the possible last primes lie in \((Y/(pq),2Y/(pq)]\), all at least \(q\). PNT gives their number as \((1+o(1))Y/[pq\log(Y/(pq))]\) uniformly here since the endpoints grow as fixed powers. For boundary pairs \(Y<pq^2\le2Y\), the same expression is a uniform upper bound up to a constant. To pass to the integral, the prime harmonic measures \(\sum_{Y^a<p\le Y^b}1/p\) converge to \(\log(b/a)\) on any fixed subinterval bounded away from zero. Apply upper and lower rectangle sums on a fixed mesh and then shrink the mesh. The strip \(1<u+2v\le1+\log 2/L\), the diagonal, and the rounded cutoff carry zero limiting area. This also proves the asserted upper bound for boundary pairs. Each squarefree triple has one ordered pair of smallest factors.

The vertices of \(\Delta\) are \((3/10,3/10),(1/3,1/3),(3/10,7/20)\), in positive orientation; its area is \(1/1200\). Bisect each side twice by midpoint subdivision into four triangles per triangle. On a cell let \(a_1,b_1\) be the respective minimum vertex coordinates, and \(w=1-u-v\). Since \(a_1\le u\le v\le w,\ b_1\le v\), transferring \(u-a_1\) and then \(v-b_1\) to the largest coordinate gives
\[
 uvw-a_1b_1(1-a_1-b_1)
 =v(u-a_1)(w-a_1)+a_1(v-b_1)(w+u-a_1-b_1)\ge0.
\]
Thus the cell area divided by \(a_1b_1(1-a_1-b_1)\) is an upper integral bound. For a lower bound divide area by the product of the three coordinate maxima at the vertices. The root alone gives \(I_3\le5/216\) and \(d\ge103/108\). The 16 cells give
\[
 d\ \ge\frac{16688988567568792137103072033}{17484862940743835974778400960}>19/20 .
\]
The [exact vertices and both mass bounds](results.json) determine the enclosure without floating point. The Lean coverage proof gives explicit child barycentric coordinates for every point, including boundary points; the four oriented child areas equal one fourth of the parent area.

For every sufficiently large integer \(Y\) let \(S_Y=\sum_I b_z>0\) and put
\[
            \nu(n)=\frac{19Y}{20S_Y}\,b_z(n). \tag{6}
\]
By (5) the positive rational coefficient is less than \(\log Y\) eventually. Hence (6) is pointwise at most \(\Lambda'(n)1_I(n)\) with \(\Lambda'(p)=\log p\) and \(\Lambda'(n)=0\) on composites. It has **exact** mean \(19/20\), \(\sum_I|\nu|^2\le4Y\log^2Y\), and is \(\sqrt{h_0}\)-rough for any of the proposed exponents and sufficiently small \(\epsilon>0\). This normalization also removes any secondary term in the global mean. All three properties belong to the same weight. Formula (5) tests the ordinary mean; it does not test moving intervals in characters.

## 4. Zero removal and a principal-character construction

**Proposition 2 (all fixed moduli in the range).** Fix \(B,K>0\). Remove characters whose \(L\)-function has a zero with \(\Re s\ge1-K\log L/L,\ |\Im s|\le6Y\). For every \(q\le\sqrt{h_0}\) the number removed is \(O_{B,K}(\sqrt q L^{-2B})\). Constants may be ineffective.

Indeed, Jia volume **77**, p. 208, uses for each individual modulus the bound
\[
 \sum_{\chi\bmod q}N(1-\lambda,T,\chi)
 \ll_\xi(qT)^{(12/5+\xi)\lambda}\log^{14}(qT)
\]
and the Siegel/zero-free region of width \(c_\mu/\max(q^\mu,\log^{4/5}(|t|+2))\). With \(T=6Y\), we have \(qT\le Y^2\) eventually. Use \(\xi=1/10\). At \(\lambda=K\log L/L\) the density bound costs \(O_K(L^{5K+14})\). If \(D=2(5K+15+2B)\), this fits for \(q\ge L^D\). Otherwise take \(\mu=1/(2D)\); the guaranteed width is \(\gg L^{-4/5}\), exceeding the requested strip. There are then no removed characters. The pole of the principal \(L\)-function is treated as a main term. Imprimitive local factors have no zeros in this strip. For a fixed-width strip and \(q=Y^r\), applying the density estimate at \(T\asymp Y^{1-a}/q\) would require \((12/5+\xi)(1-a)\lambda<r/2\) for a power margin. The inequality \(q^2T\ll Y\) alone does not imply that margin. [Jia, *On the exceptional set of Goldbach numbers in a short interval*, Acta Arith. 77 (1996), pp. 208–210, (1)–(5)](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7731.pdf#page=2)

A useful consequence is a log saving in a dyadic log-prime polynomial of length \(P\ge Y^{u_*}\), for fixed \(u_*>0\). Uniformly on the good nonprincipal characters, \(|t|\le2Y\),
\[
 \left|\sum_{p\asymp P}(\log p)\chi(p)p^{-1/2-it}\right|
       \ll P^{1/2}L^{-J}
\]
for any fixed \(J\) upon increasing \(K=K(J,u_*)\). On a good principal character use \(|t|\ge L^{C_J}\). In detail, apply Jia's explicit-formula estimate (4) at \(1+1/\log Y\) to all subintervals of the fixed dyadic support, then partial-sum the real power to \(1/2\). The principal integral on that line is \(O(1/(1+|t|))\). At that line the prime-power terms with exponent at least two contribute \(O(P^{-1/2}\log^2 P)\), before the change of line. The harmless change of \(1/\log N\) to a comparable reciprocal log is also partial summation. This argument treats prime coefficients and gives a supremum bound. It does not turn an arbitrary nonsmooth factor into an \(L\)-function.

**Proposition 3 (a different, prime-supported weight for the principal part).** If \(s<a<1/2\), the scalar short-prime input of §1 supplies a *single* weight \(0\le\nu_{\rm bl}\le\Lambda'1_I\) and a fixed rational \(c>0\) satisfying the principal-character contribution to (2) simultaneously for all \(q\le\sqrt{h_0}\). With \(s=1/20\) this includes the proposed \(\sigma_0=1/10\) with its positive \(\epsilon\). With \(s=2/43\) it also includes \(2/21\). It does not cover \(1/11\) for arbitrarily small \(\epsilon\).

Take \(s<\beta<a\) close to \(s\), \(m=\lceil(2Y)^\beta\rceil\). Call an integer start good if its entire \(m\)-site block lies in \(I\) and its total log-prime weight is at least \(cm\). All but \(O_A(YL^{-A})\) eligible starts are good by §1, allowing a bounded number of endpoints. For Jia one may use \(c=1/2000\); for the preprint choose a fixed rational smaller than the implied uniform mass constant. Among the \(m\) alignments of the grid choose one with at most the number of bad eligible starts divided by \(m\) bad full blocks. Together with the two fringes, the set \(F\) of sites outside good selected blocks has size \(\ll_A YL^{-A}+2m\). On a selected good block put \(\nu_{\rm bl}(p)=\log p\) times \(cm\) divided by that block's log-prime mass. Put zero elsewhere. All weights are at most the original prime weights, the global mean tends to \(c\), and the norm and roughness hypotheses hold. Every principal character under consideration is 1 on these primes.

For the length-\(\ell\) integer interval \(J_t\), put \(D_t=|F\cap J_t|\). Full good blocks have mass exactly \(cm\), the defect on each partial good block has absolute value at most \(cm\), and missed sites cost \(cD_t\). There are at most two partial blocks. Since \(D_t\le\ell,\ \sum_tD_t=\ell|F|\), the start energy is at most
\[
      8c^2(Y+\ell)m^2+2c^2\ell^2|F|.
\]
Now \(\ell\gg Y^a,\ m/\ell\ll Y^{\beta-a}\), and one can fix \(A>B+1\). This proves (2) for the principal part, even with clipped intervals. It proves the full character sum for \(q=1,2\), which have only the principal character. No comparison transfers this balancing to the nonprincipal characters or to (6).

## 5. Regions of all-modulus control

**Type I.** Consider \(\sum_{md=n}a_m\) with \(m\asymp M,\ \sum|a_m|\ll ML^{C_1}\), and the \(d\)-factor the indicator of an interval (the interval may depend on \(m\)). Restrict \(n\) to \(J_t\cap I\). For each \(m\), sum \(\chi(d)\) over the resulting interval in \(d\). On nonprincipal characters complete blocks of \(q\) residues vanish, and the remaining interval has length less than \(q\). Orthogonality gives squared \(\ell^2(\chi)\)-norm at most \(\varphi(q)q\) for the remainder. Multiplication by \(\chi(m)\) is a contraction. Minkowski and summation over the \(O(Y)\) starts give
\[
   \sum_{\chi\ne\chi_0}\sum_t |\text{Type I window sum}|^2
          \ll Yq^2 M^2 L^{2C_1}.
\]
This gives (2)'s scale for \(M\le Y^{a-\eta}\) with fixed \(\eta>0\). The principal interval count for each \(m\) has the residue-density main term \(\varphi(q)/q\) times its integer interval length, with \(O(q)\) error; integer rounding costs \(O(1)\). The sum of the constituent principal main terms still has to match the centered model of the **whole** minorant. Partial summation permits interval weights of bounded variation with the corresponding variation factor.

**Type II with one log-prime factor.** Write \(P\asymp Y^u,\ M\asymp Y^{1-u}\), with \(u\ge u_*>0\). Use separated dyadic factors \(A(s,\chi)\) of length \(M\) and \(P(s,\chi)\) of length \(P\). The first may have fixed divisor-bounded coefficients, the second has log-prime coefficients on an interval. The following are sufficient for the good nonprincipal characters on \(|t|\le U\) and for the good principal character on \(L^{C_J}\le |t|\le U\). Let \(a_0=\sigma_0/2,\ a=a_0+\epsilon\), \(k=\lfloor1/u\rfloor\ge2\):
\[
 1-u\le2ka_0,\qquad 1-a_0\le2ku,\qquad
 (2k-1)u\le1+2(k-1)a_0 . \tag{7}
\]
The integral of \(|AP(1/2+it,\chi)|^2\) over those pairs is \(\ll_{J,u_*,\epsilon}Y L^{-J}\). Constants in the powers of the divisor function are fixed. The choice of \(E_q\) is common to these factors.

Here are the bounds before specializing \(q\). For a joint dyadic value class write \(V,W\) for the magnitudes at \(1/2+it\), taking sets separated by one for each character; there is no spacing condition between different characters. The number of such pairs is \(O(L^{C_2}F)\), where \(D=q(2U+2)\) and
\[
 F=\min\{(M+D)V^{-2},\,MV^{-2}+MDV^{-6},\,
            (P^k+D)W^{-2k},\,P^kW^{-2k}+P^kD W^{-6k}\}.
\]
These are the mean-value and Halász bounds for \(A\) and \(P^k\) from Jia volume 77, proof of Lemma 5, immediately before (7). Normalizing coefficients by \(\sqrt{M/m}\) or \(\sqrt{P/p}\) is bounded on dyadic intervals. Convolution in powers gives fixed divisor bounds and their log-power second moments. This is precisely the input to the two mean-value estimates there. A product of finitely many separated divisor-bounded factors can be grouped into \(A\). This includes certain four-, five- and six-factor boxes but imposes a condition on the distinguished prime length. [Jia, Acta Arith. 77, pp. 210–212](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7731.pdf#page=4)

To pass to the integral, subdivide \([-U,U]\) into unit intervals and split even and odd intervals. For each occupied interval of a given joint value class choose a point of the class. Its contribution to the integral is \(O(V^2W^2)\); the selected points have the required spacing. Levels below \(Y^{-2}\) give a negligible total by the trivial bounds, and only \(O(L^2)\) dyadic value pairs remain. Put \(A_1=M/V^2,\ A_2=P^k/W^{2k}\). The four cases for \(V^2W^2F\) are:
\[
\begin{array}{c|c|c}
 &F\le2A_2&F>2A_2\\ \hline
 F\le2A_1&
 O(V^{1/k}W M^{1-1/(2k)}P^{1/2})&
 O(ML^{O(1)} P^{1/3}D^{1/(3k)})\\
 F>2A_1&
 O(D^{1-1/k}P M^{1/(2k)})&
 O(D M^{1/(2k)}).
\end{array}
\]
In the first cell interpolate \(A_1,A_2\) with weights \(1-1/(2k),1/(2k)\). Proposition 2 supplies an arbitrarily large log saving in \(W\), while \(V\ll M^{1/2}L^{O(1)}\). In the upper-right cell interpolate \(MV^{-2}\) and \(P^kD W^{-6k}\) with weights \(1-1/(3k),1/(3k)\), then bound the remaining power of \(V\) trivially. In the lower cells interpolate \(D V^{-2},DM V^{-6}\) and the applicable \(P^kW^{-2k}\) or \(DW^{-2k}\) with weights \(1-3/(2k),1/(2k),1/k\). In each use of a remainder \(F>2A_i\) absorbs the corresponding first term in the sum that bounds \(F\). Now \(D\ll Y^{1-a}L^C\) at **every** \(q\). The lower-right, upper-right and lower-left cells respectively give the three tests (7). With \(a=a_0+\epsilon\) they have strict power savings, uniformly for bounded \(k\le1/u_*\). This proves the assertion.

| \(\sigma_0\) | Certified whole range \(u_*\le u\le u_{\max}\) | Smallest \(k\) | All remaining \(k\) |
|---|---:|---:|---:|
| \(1/10\) | \(u_{\max}=9/85\) | 9 | \(\ge10\) |
| \(2/21\) | \(u_{\max}=13/133\) | 10 | \(\ge11\) |
| \(1/11\) | \(u_{\max}=20/209\) | 10 | \(\ge11\) |

For the first reciprocal band, all tests are affine in \(u\), so its two endpoints suffice. On every remaining band, \(ku\le1,\ (k+1)u\ge1,\ 2ka_0\ge1,\ u\le 2a_0\). Thus \(2ku\ge1\) and \((2k-1)u=ku+(k-1)u\le1+2(k-1)a_0\). These calculations cover continuum ranges, including transition points. For instance \(u=1/12\) works for every row, with three, four or five other dyadic factors grouped into \(A\). The cutoff \(Y^{3/10}\) in (4) is above all three short-prime caps: these Type II tests do not certify the density cells of that weight. The low-frequency principal main term requires separate treatment whenever the estimate is used.

**A published Guth–Maynard bound valid for every modulus on a high-value region.** Now let \(M\asymp Y^m,\ N\asymp Y^{1-m}\), with two separated divisor-bounded factors. Write \(Y^v,Y^w\) for the levels of \(\sqrt M\,|A(1/2+it,\chi)|,\sqrt N\,|B(1/2+it,\chi)|\), respectively. Write \(q=Y^r\), temporarily use \(a=\log_Y\sqrt{h_0}\) exactly, and suppose \(1/22\le a\le1/18\). The following three intervals specify one region:
\[
 |m-3/4|\le1/2000,\qquad |v-9/16|\le1/2000,\qquad |w-7/40|\le1/2000 .
\]
Apply Guth–Maynard Theorem 1.1 to the first factor separately for each character and sum. Its raw coefficient bound is \(Y^{o(1)}\), which is absorbed by rescaling the level. Up to \(Y^{o(1)}\), the exponents of the three resulting cardinality terms are
\[
 r+2m-2v,\quad r+18m/5-4v,\quad 1-a+12m/5-4v. \tag{8}
\]
This retains the factor \(q\) in the first two terms. In the last term \(qU\ll Y^{1-a}L^C\). Negating ordinates or splitting at zero treats both signs. Lengths within a fixed dyadic multiple can be split into finitely many pieces. Add \(2(v+w)\) to (8). Maximizing the three affine forms on the indicated region and on \(0\le r\le a,\ 1/22\le a\le1/18\) gives respectively \(2146/1125,\ 11162/5625,\ 109051/55000\). Each is \(<2-1/100\). After division by \(MN\asymp Y\), the contribution to the critical-line integral is \(O(Y^{1-1/200})\), absorbing divisor, log and finite-level losses. Thus a per-character theorem can control some large-\(q\) cells. For explicit four-, five- and six-factor examples, split the first length exponent \(3/4\) into respectively three, four or five equal parts, and keep the second exponent \(1/4\). The stated joint height conditions concern the grouped factors. The deduction uses the actual conductor loss. [Guth–Maynard, Ann. of Math. 203 (2026), Theorem 1.1](https://annals.math.princeton.edu/2026/203-2/p06)

## 6. A failure of the generic implication and an uncovered sieve region

**A fixed-modulus counterexample to a proposed Type II shortcut.** Let \(q=3\) and take both factors to be the indicators of the class \(1\bmod3\) on \([M,1.1M]\) and \([N,1.1N]\), with \(MN=Y\) and \(M,N\asymp\sqrt Y\). Their convolution has nonnegative coefficients, total mass \(\gg Y\), and the nonprincipal character is 1 at every nonzero coefficient. Discarding a possible endpoint \(n=Y\) costs at most \(Y^{o(1)}\). Summing moving windows of length \(\ell\) over their starts counts each coefficient \(\ell\) times. Cauchy over \(O(Y)\) starts gives energy \(\gg Y\ell^2\). Restricting to interior starts still gives the same order since the support has a positive-mass interior subrectangle. For fixed \(q=3\), \(E_q\) must be empty eventually. This disproves the implication from separated lengths, divisor bounds and \(qT_q<Y\) to (2), even for balanced lengths inside the suggested Type II interval.

The same failure can occur on a genuine prime weight: take \(\nu=\log p\) on primes \(p\in I,\ p\equiv1\bmod3\), zero elsewhere. The fixed-progression prime number theorem gives mass \((1/2+o(1))Y\). The same nonprincipal character preserves the mass, and the preceding Cauchy lower bound applies. Exact normalization to a smaller positive constant is possible as in (6). Rough support, pointwise minorization, norm and positive density do not enforce (2).

**A balanced region left by the analytic certificate.** For two factors of lengths \(Y^{1/2}\) at simultaneous raw heights \(Y^{3/8}\), one needs cardinality \(o(Y^{1/2})\) with a prescribed logarithmic saving to conclude (3) by value counting. For a monomial of total positive integer degree \(j\) in those two factors, length and raw level have exponents \(j/2\) and \(3j/8\). The fixed-modulus hybrid mean-value and Halász bounds at those levels both give the exponent budget
\[
  \max\{j/4,\ 1-a-j/4\}.
\]
The per-character published bound summed over the characters gives
\[
 \max\{r+j/4,\ r+3j/10,\ 1-a-3j/10\}.
\]
For \(j=1\) the time terms exceed \(1/2\). For \(j\ge2\) the length term \(j/4\) is at least \(1/2\). At \(j=2\) equality in a bound carrying a positive log or \(Y^{o(1)}\) factor does not yield a negative log power. These are **upper-bound budgets**, not lower bounds on the actual value count. Testing the later character-family theorem does not rescue these monomial tests: Chen–Gupta–Li v2 Theorem 1.1 requires primitive characters and length \(\ge(qT)^{2/3}\), which fails at \(j=1\). At \(j\ge2\) its first term \(N^2/V^2\) already has exponent \(j/4\). In general it also contains two terms depending on a divisor \(q_1\mid q\), so the unrestricted substitution \(T\mapsto qT\) in Guth–Maynard is not its statement. [Chen–Gupta–Li, arXiv:2507.08296v2, Theorem 1.1](https://arxiv.org/html/2507.08296v2#S1)

For a concrete location in (4), take primes \(0.9\sqrt Y<p\le\sqrt Y\) and \(1.2\sqrt Y<d\le1.3\sqrt Y\). Then \(pd\in I,\ p<\sqrt{pd}\), and the rough quotient \(d\asymp\sqrt Y\) has to be prime if its factors are all \(\ge z\), since \(z^2>\!1.3\sqrt Y\) eventually. The negative branch has a two-prime dyadic box of exactly the balanced shape. The prime supremum from §4 controls a factor at its trivial height with log saving; the tested height is a power below that. Positive and negative terms can cancel on semiprimes in the combined weight. Thus this box obstructs the termwise proof presented here and does not disprove (2) for the signed weight. Recovering those cancellations, finding different estimates, or supplying a different pointwise minorant would require a proof of the joint estimate.

**Other inputs checked.** Jia volume 76 obtains its \(1/20\) exponent with a scalar weighted mixed moment of Deshouillers–Iwaniec (Lemma 2); the paper explicitly distinguishes its classical \(1/18\) result. Volume 77 actually treats character families, but uses \(Y=N^{7/12+\epsilon}\), target length \(N^{7/108+12\epsilon}\), and the associated modulus/height ranges. Its published Goldbach theorem is not volume 76's exponent with variable characters inserted. Harman–Watt–Wong proved a genuine hybrid twisted fourth-moment estimate. Its dependence on amplifier length and modulus must be retained when matching a mixed moment in a particular leaf. MRT Lemmas 2.10–2.11 and Corollary 2.12 give specified second/fourth moments. None of these citations by itself verifies all remaining leaves for (6). Chen–Gupta–Li's density estimate with exponent \(7/3\) has a \((qT)^\xi\) loss for fixed \(\xi>0\); §4 instead used the published logarithmic near-one estimate. Runbo Li's later trilinear preprint concerns a different range of short intervals and trilinear coefficient conditions. [Jia, volume 76, pp. 21–25](https://matwbn.icm.edu.pl/ksiazki/aa/aa76/aa7613.pdf) · [Jia, volume 77](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7731.pdf) · [Harman–Watt–Wong, Q. J. Math. 55 (2004)](https://doi.org/10.1093/qmath/hah004) · [MRT, §2](https://arxiv.org/pdf/1707.01315v3) · [Chen–Gupta–Li v2](https://arxiv.org/abs/2507.08296v2) · [Li, arXiv:2610.18923v2](https://arxiv.org/abs/2610.18923v2)

## 7. The conditional almost-all conclusion and its two long-side inputs

Suppose **in addition** that a pointwise minorant at the scale of §2 has (2) for every required precision, with a fixed positive lower bound for \(c\) and a fixed global norm exponent. Take \(y>b,\ \theta>y\sigma_0\), and choose \(\epsilon>0\) sufficiently small that \(h_0=o(H_X)\). Tile the output with windows \((U,U+h_0]\); cover a final remainder by a window ending at \(X+H_X\). The sum of the window lengths is at most \(2H_X\). In each use the common long core \(J=(U+h_0-2Y,U-Y]\). For every output \(n\) and every \(m\in J\) one has \(n-m\in I\); \(|J|=(1-o(1))Y\). Both dyadic scale and short weight are common throughout.

Let \(a_L=\Lambda'1_J,\ b_S=\Lambda'1_I,\ T=c1_I\Lambda_Q\) and \(P^+\) be Grimmelt's nonnegative model, where \(\Lambda_Q(k)=\sum_{q\le Q}\mu(q)c_q(k)/\varphi(q)\). If \(\omega\le a_L\) is the long minorant, the exact identity
\[
 a_L*b_S-\{\omega*T+a_L*(\nu-P^+)+\omega*(P^+-T)\}
       =a_L*(b_S-\nu)+(a_L-\omega)*P^+\ge0
\]
handles signed weights. For a short error \(f\), let \(J_f\) be the supremum of the local integral of \(|\widehat f|^2\) on arcs of radius \(1/(2h_0)\). A nonnegative Fourier majorant for the output interval and Cauchy–Schwarz give
\[
 \sum_{U<n\le U+h_0}|g*f(n)|^2
 \ll h_0\,\|g\|_2^2\big(\|f\|_2^2 J_f\big)^{1/2}.
\]
Indeed take a translated squared bandlimited Schwartz function, at scale \(h_0\), which majorizes the interval. Its frequency kernel is \(O(h_0)\) with support \(\|\alpha-\beta\|\le1/(2h_0)\); Cauchy on the inner integral gives \((J_f\|g\|_2^2)^{1/2}\), and full-circle Parseval bounds the outer integral. Grimmelt's Lemmas 3.3, 4.2 and Corollary 4.3 give arbitrary log saving in \(J_f\) from (2). The model has global squared norm \(O(YL^{O(1)})\) uniformly in the exponent of \(Q\) apart from constants. For example for \(\Lambda_Q\), complete-period orthogonality gives \(O(Y\sum_{q\le Q}1/\varphi(q))\) plus \(O(Q^{O(1)})\); for the sieve majorant use its divisor coefficient bound and its normalizing product \(O(\log Q)\). The core long squared norms are \(O(YL^{O(1)})\). Thus each error exceeds \(Y/L\) on at most \(O_A(h_0L^{-A})\) targets after increasing the input precision. [Grimmelt, Proposition 2.1 and §§3–5](https://arxiv.org/pdf/1910.05187v2)

* **Published long input.** For \(y>21/40\), tile \(J\) at an intermediate exponent \(21/40<b'<y\) close to \(21/40\); on each tile use prefixes of the long weight of Grimmelt's Lemma 5.1 with a translated auxiliary endpoint. The lower principal density is \(>9/100\) and nonprincipal prefix errors for \(q\le Q\) have arbitrary log saving. The individual supports, total norm and uniformity under tiling are detailed in AF1 §3. Expanding \(\omega*T\) at reduced rationals gives \(c C_J\sum_{q\le Q}\mu^2(q)c_q(n)/\varphi(q)^2\), up to \(O(Y/L)\), with \(C_J\gg Y\). Completing the singular series costs \(o(1)\) outside \(O_A(h_0L^{-A})\) targets: use \(|c_q(n)|\le(q,n)\), split common divisors at \(h_0^{1/4}\) and average the square of the small-divisor count. The large-divisor error is \(h_0^{-c_1}X^{o(1)}\) for a constant \(c_1>0\), and the small-divisor count has second moment \(O(h_0\log^3 X)\) by counting multiples of least common multiples. The complete series on even \(n\) is bounded below by 1 using the Euler factors. This yields weighted multiplicity \(\gg Y\). [Grimmelt, Lemma 5.1 and proof of Theorem 1.1](https://arxiv.org/pdf/1910.05187v2) · [AF1, §3](../wave12_1plus1_vector_sieve_short/THEOREMS.md)
* **Long input using Li v8.** For \(y>13/25\), Li's Theorem 3 gives a lower bound on every reduced progression, not a signed character asymptotic. On the long core the normalized log-prime masses satisfy \(\delta/\varphi(d)\le M_d(r)\le C/\varphi(d)\) for every fixed polylogarithmic modulus range, with \(\delta,C>0\) independent of the range. Tile Li's estimate for the lower bound and apply the elementary upper sieve to each progression for the upper bound. Use \(a_L*\nu\) directly. In its model term \(B_Q=Y^{-1}\sum_{p\in J}\log p\,\Lambda_Q(n-p)\), complete the small primes up to \(w=D_0\log\log X\), \(W=\prod_{p\le w}p\). The excess denominators \(Q<q\le WQ\) cost \(O(Q^{-1/2}+(WQ)^4/h_0)\) in mean square, by orthogonality and the upper bounds for \(M_q\). Condition on an even class \(t\bmod W\) and set \(G_t=\{r\bmod W:(r,W)=(t-r,W)=1\}\). The normalization \(W|G_t|/\varphi(W)^2\ge1\) leaves a constant row at least \(\delta\). Each remaining squarefree row \(s>1\) has zero mean in every prime coordinate dividing \(s\) and magnitude at most \(C\prod_{p\mid s}2/(p-1)\). In the \(m\)-th moment only tuples in which each prime occurs at least twice survive a complete period. For even \(m\le\eta w\), and fixed large \(z\), the envelope is
\[
 (C/z)^m\prod_{w<p\le Q}
   \left(1+\sum_{j=2}^m {m\choose j}(2z/(p-1))^j\right)
       +O(C^m WQ^{2m}/h_0).
\]
This follows by paying \(z^{-m}\) for the at least \(m\) incidences, then summing independently over possible subsets of rows at each prime. The product is \(\le e^m\) for sufficiently small fixed \(\eta\); choose \(z\) so \(2eC/(z\delta)<1/4\). With \(m\asymp\eta w\) and then \(D_0\) large, Markov gives \(B_Q\ge\delta/4\) outside \(O_A(h_0L^{-A})\) even targets. Long prime input uses moduli at most \(WQ\); the much larger periods in the moment concern the target average. The localized estimate bounds \(a_L*(\nu-T)\). [Li v8, Theorem 3](https://arxiv.org/pdf/2308.04458v8) · [AF1, §§4.1–4.3, including the finite-period errors](../wave12_1plus1_vector_sieve_short/THEOREMS.md)

Dividing by the maximum weight per genuine pair, \(\log^2(2X)\), and summing the output cover proves the conditional almost-all multiplicity. Optimizing the strict choice of \(y\) gives the following products.

| Short input \(\sigma_0\) | Published long \(21/40\) | Li v8 long \(13/25\) | Status of almost-all conclusion |
|---:|---:|---:|---|
| \(1/9\) | \(7/120\) | \(13/225\) | Existing short input, Grimmelt Lemma 5.1 |
| \(1/10\) | \(21/400\) | \(13/250\) | Requires (2) |
| \(2/21\) | \(1/20\) | \(26/525\) | Requires (2) |
| \(1/11\) | \(21/440\) | \(13/275\) | Requires (2) |

A published-long exponent below **both** reference numbers requires \(\sigma_0<104/945\); the three candidate values all meet this arithmetic test. The exponent identities contain no analytic admissibility assertion. The centered summand scale in AG1, the large-value analysis in AB3 and the power-saving exceptional-set range in AH2 use different intervals or estimates; none directly supplies the missing (2). [AB3](../wave8_1plus1_guth_maynard_short/THEOREMS.md) · [AG1](../wave13_1plus1_unconditional_sub916_centered/THEOREMS.md) · [AH2](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

## 8. Reproducibility and formal scope

The [Python verifier](sub7120_short_lab.py) recomputes the [stored certificate](results.json) using integer operations and exact fractions. It checks the cancellation of internal cell edges, orientations and area conservation, the integral enclosure, the endpoint inequalities and the infinite reciprocal-band criterion of (7), and all 32 corners of (8). Separate finite witnesses test repeated prime factors, normalized mass, the modulus-three example, the principal block construction and the genuine two-prime moment inequality.

The local [Lean package](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1.lean) uses toolchain 4.36.0 and an empty package list. Its kernel-verified statements have the following scopes.

* [Buchstab identities and rough support](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1/Buchstab.lean) and [scaled minorization and exact mean](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1/Weight.lean) apply to the weight (4), including squares and repeated factors. The prime predicate quantifies over all proper divisors.
* [Rational cubature](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1/Cubature.lean) proves coverage by child barycentric coordinates, exact child areas, the equivalence of the linear inequalities with membership in the root triangle, the ordered-product enclosure at every rational point, and the exact fraction in (5)'s lower bound. The PNT passage from integers to the integral is the analytic proof in §3.
* [Modulus and value ranges](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1/Regions.lean) proves the conductor exponent identities, exceptional-set log budget, the continuous rational inequalities (7), the three inequalities (8), the balanced obstruction for every positive degree, and the threshold products. The inequalities extend to the real profiles by continuity (or the same algebra). They formalize the parameter checks for the cited estimates.
* [One-sided progression transfer](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1/Wheel/Transfer.lean) and [localized two-term Bessel–Parseval](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1/Local/Energy.lean) are the finite transfer theorems, with their distributional and integral hypotheses visible. The wheel modules reuse the AG1 arithmetic and the Fourier modules reuse AF1, in the package's namespace. [Finite multiplicity](../../lean/Sub7120ShortGoldbach1Plus1/Sub7120ShortGoldbach1Plus1/Multiplicity.lean) counts actual dyadic small summands without duplicates and proves the positive-proportion conclusion from first and second moments. The uniform analytic moment inputs to Theorem 1 are proved in §1. No asymptotic prime-distribution input is postulated in the Lean package.

The [axiom audit](../../lean/Sub7120ShortGoldbach1Plus1/VerifyAxioms.lean) references all 724 declarations in the 14 declaring package modules. It checks the safe declaration group and separately guards the transitive axiom reports for the six compiler-generated recursion implementations. The optional live inventory check obtains declarations by defining module, compares names with the guarded inventory and checks each transitive axiom set. The allowed union is propext, Classical.choice and Quot.sound. The imported package and the standalone Lean audit depend only on Init, Std and the local package. The optional external inventory query uses the toolchain's own compiler API to read its declaration table.

From the Lean package directory, build and check the library. Run the final two commands from the research directory.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub7120ShortGoldbach1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub7120_short_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub7120_short_lab.py --verify-lean-inventory
~~~

The rational laboratory is independent of the build. The almost-all assertion for a strict sub-\(1/9\) short side has no Lean theorem here: its missing analytical hypothesis is (2).
