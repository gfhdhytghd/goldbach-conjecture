# AN1 · Centered prime pairs in shrinking windows and the two signs of the even Fredholm spectrum

## 1. Results and normalizations

Let \(Y<N\le 2Y\), with \(N\) even, \(L=\log Y\), and let \(E(Y;H)\) count the totals without **distinct primes** \(p,q\) with \(p+q=N\) and \(|p-N/2|,|q-N/2|\le H\). Define the ordered prime sum and its singular series by
\[
 R_H(N)=\sum_{\substack{p+q=N\\ |p-N/2|\le H}}\log p\log q,\qquad
 S_N=2\prod_{\ell>2}\big(1-(\ell-1)^{-2}\big)
          \prod_{\ell\mid N,\ \ell>2}\frac{\ell-1}{\ell-2}.
\]
The products run over primes. \(S_N\ge1\), by comparison with the telescoping product of \(1-j^{-2}\) over all integers \(j\ge2\). GRH below concerns all primitive Dirichlet characters, including the character of conductor one. The real-variable estimates are asymptotic, with bounded \(Y\) absorbed into their constants.

**Theorem A.** Put \(\alpha_*=1/4\), or put \(\alpha_*=1/2\) using Raghavan's v2 covering theorem. Fix \(0<\sigma,\beta,\rho<\alpha_*\). Assume GRH. For each \(Y\exp(-L^\sigma)\le H\le Y/3\), apart from
\[
                   O_{\sigma,\beta,\rho}(\sqrt Y\,e^{-L^\beta})
\]
totals, \(R_H(N)=2HS_N(1+O(e^{-L^\rho}))\), and both summands can be chosen to be distinct primes. One may set \(\rho=\sigma\) for the constants in the question. The exceptional set in this statement may depend on \(H\). Section 4 also gives a simultaneous version. The factor counting the blocks is absorbed in the exponential, including when \(\sigma>\beta\). [Aquila, §§2–5](https://hexagonmath.org/pdf/2611.01316v1) · [Sanders, §8](https://arxiv.org/pdf/1212.0458) · [Raghavan, Theorem 1.4](https://arxiv.org/html/2512.11217v2)

**Theorem B1 (transition to polynomial windows).** Let \(H\ge Y^{1/2+\varepsilon}\), \(H\le Y/3\), \(M=Y/H\). Assume GRH. If \(\log(2M)\ll L^\nu\), \(0<\nu<1\), the two progression estimates of §3 give
\[
 E(Y;H)\ll M\sqrt Y\,e^{-L^\beta}
\]
for \(0<\beta<\min(1/4,(1-\nu)/3)\), or \(0<\beta<\min(1/2,1-\nu)\) with Raghavan. The bound remains useful above either shrinking exponent of Theorem A. For fixed \(\theta\in(1/2,1)\), the same *blockwise energy inequalities* admit explicit sets of size \(\asymp_\theta M\sqrt Y L^3\) at \(H=Y^\theta\). Section 5 proves this for all strides, constructs a sharp localization example, and treats the quantifiers in cross-block averaging.

**Theorem B2 (a polynomial range by a different input).** Under Dirichlet GRH there is an absolute \(c>0\) with
\[
 E(Y;\sqrt Y)\ll Y^{1-c}.
 \tag{1}
\]
Consequently every fixed \(1/2<\theta<1/2+c\) admits a **power** saving over \(Y^{3/2}/Y^\theta\), hence also a factor \(\exp(-L^\beta)\) for every \(0<\beta<1\). This proof uses the quantitative short-interval inverse theorem of Matomäki–Radziwiłł–Shao–Tao–Teräväinen (MRSTT) and the GRH mean square with a *fixed* Mellin twist. It does not take a supremum of a dyadic variance over different strides chosen at different origins. We give the argument in §6. The exponent \(c\) here is an existence constant, not a numerical estimate or an optimal endpoint. We do not obtain a sub-Bessel estimate for every fixed \(\theta\), or determine an exact arithmetic threshold \(\theta_*\). The witnesses in §5 concern specified estimates, not a lower bound on arithmetic exceptions. [MRSTT, Theorem 4.2 and Lemma 4.4](https://arxiv.org/html/2411.05770v2)

**Theorem C.** On the even profile space for the fixed open window \(N/3<p<2N/3\), the ordinary trace-class determinant of \(T=A-B\) has positive zeros exactly at positive reciprocal eigenvalues, and negative zeros at the negative reciprocals. The closed segment \([0,1/a]\), \(a=\lambda_1(A)=\Lambda_N^*S_N\), is zero-free exactly when there is a retained interior arithmetic atom. With only genuine ordinary-prime atoms retained, this is an exact two-prime criterion. With the original coprime von Mangoldt atoms it includes proper powers; §7 gives the budget for removing them and the precise version for a variable window. At the five benchmark totals the **closed complex discs**, in the variable \(w=az\), have certified radii \(11.451,\ 42.196,\ 5.676,\ 13.941,\ 38.837\), respectively. Each proof uses both signs. The positive segment at 32768 reaches \(62.731\), illustrating the importance of the negative spectrum. The statements and finite calculations in §§7–8 are unconditional, except for the indicated almost-all estimate.

The classical comparison for centered prime pairs, allowing equality, is \(E_{\rm equal\ allowed}\le(243/10)Y^{3/2}L^3/H\) when \(Y\ge4\cdot10^{18}\) and \(\sqrt Y L^3\le H\le Y/4\). Its specified weight is a trapezoid and its frequency model is piecewise on Farey cores. In §2 we prove a bound for the **physical truncated Ramanujan model**, which is the residual used in a progression. [Wave 4 R, §§1–5](../../lean/ShortIntervalGoldbach/SHORT_INTERVAL_GRH.md) · [AM1, §§2–4](../wave19_1plus1_aquila_energy_liliu/THEOREMS.md)

## 2. Local arithmetic and Fourier estimates

Use \(e(t)=e^{2\pi i t}\), \(\vartheta(n)=\mathbf1_{n\ {\rm prime}}\log n\). In §§2–5 suppose \(H\ge Y^{1/2+\varepsilon}\) for fixed \(\varepsilon>0\), and
\[
 Q=\lfloor H/\sqrt Y\rfloor,\quad L^4\le D_0=Y^{o(1)},\quad
 R=\lfloor H/(\sqrt Y D_0)\rfloor,\qquad
 F(n)=\sum_{d\le R}\frac{\mu(d)c_d(n)}{\varphi(d)}.
 \tag{2}
\]
Theorem A eventually meets the lower bound with, for example, \(\varepsilon=1/4\). Split the target interval into \(O(M)\) consecutive blocks of length at most \(H/100\). Let \(c\) be the half-total at a block center. A fixed test interval \(I\) of length \(O(H)\) holds the first prime. Use a smooth weight \(W\) equal to one at every \(N-p\) needed in the test, supported in an interval of length \(O(H)\) at locations \(\asymp Y\), with derivatives \(W^{(j)}\ll_j H^{-j}\). For the full window one can use a bump equal to one out to \(1.05H\) from \(c\), supported out to \(1.2H\); \(c\ge Y/2,\ H\le Y/3\) keep its support positive. Set \(f=W(\vartheta-F)\), \(g=\mathbf1_I\vartheta\). We use counting measure on the integers, unit Haar measure on the frequency circle, and positive exponential in the Fourier transform except where the sign is explicitly reversed.

**Arithmetic comparison.** Uniformly in the permitted block, interval and even total \(v\),
\[
 (f*g)(v)=R_I(v)-|I|S_v+
  O\!\left(HL^3/D_0+H\,Y^{-c_\varepsilon}\right),
 \quad R_I(v)=\sum_{p\in I,\ v-p\ {\rm prime}}\log p\log(v-p).
 \tag{3}
\]
For each \(d\le R\), prime mass in a reduced residue class differs from \(|I|/\varphi(d)\) by \(O(\sqrt Y L^2)\) under GRH, uniformly in the endpoints. This follows from the Dirichlet explicit formula truncated at height \(O(Y)\) at half-integer endpoints, or from the cited GRH PNT; deleting higher powers costs \(O(\sqrt Y L^2)\). Here the prime argument exceeds \(d\). The reduced-class average of \(c_d(v-p)\) is \(\mu(d)c_d(v)/\varphi(d)\), by expanding the primitive additive characters. The reduced-class average of the absolute value is at most \(\sum_{k\mid d} k/\varphi(k)\): use \(c_d(n)=\sum_{k\mid(d,n)}k\mu(d/k)\) and count the invertible residue classes in each progression. Summing over \(d\le R\) costs \(O(RL)\), by \(\sum_{k\le R}1/\varphi(k)\ll L\). This last bound follows from expanding \(k/\varphi(k)=\sum_{s\mid k}\mu^2(s)/\varphi(s)\) and the convergent product for \(\sum_s\mu^2(s)/(s\varphi(s))\). Finally the absolute Ramanujan tail is \(\ll_\eta R^{-1+\eta}\tau(v)\), by \(|c_d(v)|\le(d,v)\) at squarefree \(d\), \(\varphi(d)^{-2}\ll_\eta d^{-2+\eta}\), and summing multiples of divisors of \(v\). Since \(R\ge Y^{\varepsilon/2}\) eventually and \(\tau(v)\ll_\eta Y^\eta\), this gives the second error. Endpoint conventions cost at most \(O(L^2)\) in the prime sum. [Ernvall-Hytönen–Palojärvi, Theorem 3](https://arxiv.org/abs/2003.01925)

**Pointwise Fourier comparison.** Uniformly on the circle,
\[
 \|\widehat f\|_\infty\ll L\sqrt{H\sqrt Y}+\sqrt Y D_0 L^2,\qquad
 \sum |f|^2+\sum |g|^2\ll HL .
 \tag{4}
\]
To see the first assertion, choose \((a,q)=1,\ q\le Q,\ |\xi-a/q|=|\xi'|\le1/(qQ)\). For primitive \(\chi\), the explicit formula on the critical line, applied to \(W(t)e(\xi't)\), has zero contribution
\[
 \ll L\sqrt{HB},\qquad B=Y/H+|\xi'|H .
\]
Here is the localization in that estimate. Write \(t=x e^v\) around the support midpoint \(x\asymp Y\), pull out the linear phase \(2\pi\xi' x v\), and use the Mellin amplitude \(\sqrt t\,W(t)e(\xi't)e^{-2\pi i\xi'xv}\). Its squared \(L^2(dv)\) norm is \(O(H)\) and its derivative has squared norm \(O(HB^2)\). Multiplication by \(e^{|v|}\) preserves both inequalities. The Fourier transform of \(e^{-|v|}\) is the Poisson kernel up to normalization. Summing absolute values at the shifted zero ordinates therefore costs at most a constant times the integral of the Fourier modulus against \(\log(2q(2+|y|+|\xi'|Y))\), by the unit-height zero count and Poisson decay. Weighted Cauchy with \(1+(y/B)^2\), followed by Plancherel, proves the display since \(B+|\xi'|Y\) is polynomial in \(Y\). Trivial zeros cost \(O(1)\). Expansion on the units costs at most \(\sqrt q\) by character orthogonality. Induction and nonunit errors cost \(O((1+\sqrt q)L^2)\); deletion of prime powers costs \(O(\sqrt Y L^2)\), absorbed here for polynomial slack above \(\sqrt Y\). The pole term is \(\mu(q)\widehat W_{\mathbb R}(\xi')/\varphi(q)\), and \(qB\ll\sqrt Y\).

It remains to subtract the Fourier transform of \(WF\). A model fraction matching \(-a/q\) cancels this pole up to \(O(1)\) by Poisson summation, if \(q\le R\). For \(q>R\) the uncancelled pole is \(O(\sqrt Y D_0 L)\). For a dyadic denominator shell \(d\asymp D\le R\), the other fractions have distance \(\gg1/(qD)\) from \(-\xi\), and pairwise spacing \(\gg D^{-2}\). The Fourier weight is \(O(H(1+H\|\cdot\|)^{-2})\) and each coefficient is \(O(L/D)\). Bound a nearest term using its distance. For the others sum the squares of inverse ranks using the spacing. The shell costs
\[
 O\big(L(q^2D+D^3)/H\big).
\]
Summing geometrically gives \(O(\sqrt Y L)\) since \(q,R\ll H/\sqrt Y,\ H\le Y\). This verifies (4) for the actual \(f\). For the squared norms the additive large sieve (or the row sums of a smooth interval majorant) gives \(\sum_{n\in\mathrm{supp} W}|F(n)|^2\ll(H+R^2)\sum_{d\le R}\mu(d)^2/\varphi(d)\ll HL\). The GRH endpoint PNT gives \(\sum\vartheta(n)^2\ll HL\) on all these intervals. In particular (4) implies the squared bound \(O(H\sqrt Y L^4D_0^2)\) in the question. In the fixed polynomial regime its first term dominates. Bessel applied to \(f*g\), with a fixed left-hand test bin of length \(\asymp H\) strictly to the left of every center, now gives \(O(\sqrt Y L^3)\) missing distinct-prime totals per block by (3). This will be our polynomial baseline.

## 3. Two progression estimates

Let exceptional totals \(a+qk,\ k\in D\subset[-t,t]\), belong to one test block. At each assume the same sign of \(f*g\) and \(|(f*g)(a+qk)|\ge d_0H\). Set \(T=4t\) for \(t\ge1\); assume \(qT\ll H\) with an absolute small constant when localizing starts. Define
\[
 P_x=T^{-1}\sum_{i=1}^T f(x+qi)e(i\alpha),\quad
 Q_x=T^{-1}\sum_{j=1}^T g(a-x-qj)e(j\alpha),\qquad
 K_P=H^{-1}\sum_x |P_x|^2
\]
and similarly \(K_Q\). All-start sums include their entire supports. The nonnegative integrands also bound any restriction of starts.

**Exact normalization.** With inverse Fourier sign in \(\widehat f(\xi)=\sum_x f(x)e(-x\xi)\),
\[
 \sum_x|P_x|^2=\int_{\mathbb T}|\widehat f(\xi)|^2
    \left|T^{-1}\sum_{i=1}^T e(i(q\xi+\alpha))\right|^2d\xi .
 \tag{5}
\]
This is Parseval after translation. The multiplier is the usual Fejér kernel divided by \(T\), hence has integral \(1/T\) for every nonzero integer \(q\), by orthogonality. It includes no \(1/q\). Thus \(K_P\ll\sqrt Y L^4D_0^2/T\) and \(\int K_P,\int K_Q\ll L/T\). On setting \(V=(T/H)\sum_x P_x\overline{Q_x}\), its \(k\)-th coefficient is \((1-|k|/T)_+(f*g)(a+qk)/H\). Cauchy gives \(\|V\|_1\ll L,\ \|V\|_2^2\ll TL\sup K_P\). Pair with \(\sum_{k\in D}e(k\alpha)\), use its exact fourth moment \(\mathcal E(D)=\#\{i-j=k-l:i,j,k,l\in D\}\), and interpolate \(\|V\|_{4/3}^4\le\|V\|_1^2\|V\|_2^2\). The taper is at least \(3/4\). In particular
\[
              |D|^4\ll d_0^{-4}L^7D_0^2\sqrt Y\,\mathcal E(D).
 \tag{6}
\]
This holds at stride one and \(T\asymp H\) in **every** block, without \(M\).

**Short progression variance.** For starts in an interval of length \(O(H)\) at scale \(Y\), \(mJ\ll H\), normalized by \(1/H\), one has for the unweighted progression sum
\[
 H^{-1}\sum_x\left|\sum_{j\le J}(\vartheta-F)(x+mj)\right|^2
 \ll MJL^2+J^2\left[L^3/\sqrt Y+
     \mathbf1_{m>R}\min(mL/R^2,\ \tau(m)L/R)\right]+JL^2 .
 \tag{7}
\]
For clarity, the **dyadic** primitive-character Selberg integral for the increment of \(\psi(x,\chi)\) of length \(s=mJ\), less its principal pole, is \(O(YsL^2)\). One proof groups critical-line zeros into unit bins under a smooth majorant in \(\log(x/Y)\); its Fourier coefficients decay quadratically, so the squared norm of a zero sum is at most a constant times the sum of the squared absolute bin masses. Below height \(Y/s\) write the endpoint difference as the integral over \(0\le v\le s\) of \((x+v)^{-1/2+i\gamma}\), then apply Minkowski and the \(O(L)\) unit-bin count. Above that height use the endpoints separately: the normalized norm at height \(U\) is \(O(\sqrt{Y/U}\log(2mU))\). Sum dyadically. The explicit formula in distributions and the summable norm bounds justify the sharp increment. Character orthogonality gives the same dyadic bound for the **sum** over reduced residue classes. Induction costs \(O(\omega(m)L)\ll\sqrt{s}L\) per character. For starts of class \(b\bmod m\), integrate over \([x,x+m)\); the class members of the increment are unchanged almost everywhere there. Divide by \(m\), enlarge the integral to the dyadic range, and divide by \(H\). This gives \(MJL^2\) for the discrepancy from \(JU_m(x)\), where \(U_m=m\mathbf1_{(x,m)=1}/\varphi(m)\). On nonunits the prime values vanish. Removing proper powers on the local support costs \(O(J^2 L^3/\sqrt Y)\) in the squared norm, by Cauchy and the count \(O(L+HL/\sqrt Y)\) there (one interval count for the bases of each exponent). [Goldston–Yıldırım, *Primes in short segments of arithmetic progressions*](https://doi.org/10.4153/CJM-1998-031-9) · [Aquila, §3](https://hexagonmath.org/pdf/2611.01316v1)

In \(F\), the fractions with denominator dividing \(m\), when completed, sum to \(U_m\). The omitted part has averaged squared magnitude \(O(\sum_{d\mid m,d>R}\mu(d)^2/\varphi(d))\) by complete periods; \(m\ll H\) suffices. Bound the number of such divisors by either \(m/R\) or \(\tau(m)\). For the rest write \(d=ev,\ e=(m,d),\,v>1\). As the numerator ranges over units mod \(d\), its frequency after multiplication by \(m\) runs over units mod \(v\) with multiplicity \(\varphi(e)\). The squared \(J\)-term normalized geometric average, summed over these units, is \(O(v/J)\): for \(v\ge J\) include all residues and use orthogonality; for \(v<J\) sum \(O((v/J)^2/\min(a,v-a)^2)\). The resulting sum of coefficient squares is at most
\[
 J^{-1}\sum_{e\mid m}\varphi(e)^{-1}
         \sum_{v\le R}\mu(v)^2v/\varphi(v)^2\ll J^{-1}L^2.
\]
For the last harmonic sum expand \((v/\varphi(v))^2\) with multiplicative increments \(O(1/p)\) at the prime divisors. The local large-sieve multiplier is \(O(1+R^2/H)=O(1)\). Multiplying by \(J^2\) completes (7).

For \(\alpha\) choose \(|\alpha-b/r|\ll1/(r\sqrt T)\), \(r\ll\sqrt T\), and cut the slots into pieces of length \(\asymp r\sqrt T\) (or the full range at the endpoint). On each prefix split into classes mod \(r\); their lengths are \(J_i\ll\sqrt T\) and their common stride is \(m=qr\). The phase error and \(W\) together have bounded variation on a piece. For the latter, partial summation uses the pointwise bound on its derivative \(O(q/H)\) inside Minkowski, so dependence of the weight on the start does not require a maximal variance hypothesis. The normalized \(L^2\) norm from the first term of (7), after recombining, is \(O(\sqrt M L/T^{1/4})\), using \(\sum\sqrt{J_i}\le\sqrt{r\sum J_i}\). The squared terms in \(J_i\) stay squared terms after averaging. Since \(m\ll H/\sqrt T\),
\[
 \sup_\alpha K_P\ll M(L^3+LD_0^2)/\sqrt T .
\]
The intrinsic prime term persists when \(qr\le R\); only the omitted-divisor term vanishes. Together with (5) and trivial Cauchy this gives the uniform implication
\[
 |D|^4\le C\,\min(\sqrt Y,\ M\sqrt T,\ T)\,\mathcal E(D),\qquad
 C\ll d_0^{-4}L^7D_0^2
 \tag{8}
\]
after increasing the absolute constant. The \(T\) alternative also follows combinatorially from \(|D-D|\ll T\). The second argument in the minimum, unlike the first, retains the spatial normalization cost.

## 4. Heavy slices, the two inverse steps and moving endpoints

Let \(z\) signed exceptional targets with a common test interval lie in one block. If \(z\ge\sqrt Y e^{-u}\), taking \(q=1,\ T\asymp H\) in (6) gives \(\mathcal E\ge z^3/K\), \(K=\max(2,C\sqrt Y/z)\). Balog–Szemerédi–Gowers supplies \(B\) of cardinality \(b\ge z/K^{O(1)}\) and \(|B-B|\le K^{O(1)}b\). For \(k=\log(2L)+\log(2|B-B|/b)\),
\[
             k\ll u+\log C+\log L,\qquad
             \log b\ge L/2-O(u+\log C+\log L).
 \tag{9}
\]
This first inverse step has no \(\log M\) term. [Reiher–Schoen, Theorem 1.2](https://doi.org/10.1007/s00493-024-00092-5)

For any ordinary progression \(P\) of \(T_0\) terms and nonempty \(V\subset B\), intersect each translate of \(P\) with the physical block. A stride larger than its diameter has fiber size at most one. Otherwise the intersection is a consecutive segment of \(t\le T_0\) terms with \(qt\le H/50\), including the possible extra last spacing. Apply (8) to its exceptional indices with \(T=4t\) and use \(\mathcal E(D)\le |D|^3\). Summing the fibers counts \(T_0|V|\) incidences, hence
\[
              \sqrt{T_0}\ll CM\,|V-P|/|V| .
 \tag{10}
\]
It is important that (10) is needed for the progression extracted from this particular \(B\).

Here are the finite structure estimates used with (10). All logarithmic exponents denoted by \(A_0\) below are absolute.
* In the Konyagin–Sanders argument there is an integer progression with
  \(\log T_0\gg(\log b)/(k^3\log^{A_0}(2k))-O(\log(2k))\) and
  \(|B-P|/b\le\exp(O(k\log^{A_0}(2k)))\), in the range \(k^3\log^{A_0+2}(2k)=o(\log b)\) under consideration (increase \(A_0\) if necessary).
* With Raghavan put \(f_0=C_0k\log(2k)\). One can take \(V\subset B\) and \(P\) with \(\log T_0\gg(\log b)/f_0-O(1)\) and \(\log(|V-P|/|V|)\ll f_0\) when \(f_0=o(\log b)\).

For the first estimate use the order-\(\lceil k\rceil\) Ruzsa model in a prime cyclic group of order \(\ell\asymp|sB-sB|,\ s=\lceil k\rceil\), retaining \(\gg b/s\) points. Plünnecke bounds the model log inverse density by \(O(sk)\). Konyagin's iteration gives symmetric neighborhoods \(S,T'\) in the model of \(B_0\), with \(S\subset r(B_0-B_0)\) in model coordinates, \(|S+T'|\ll |S|\), \(\log(|S|/|T'|)\ll k^3\log^{O(1)}(2k)\), and \(r\ll\log^{O(1)}(2k)\). Take \(U\subset S\) in one translate of \(T'\), \(|U|\gg|T'|\). Fourier inversion on \(\mathbf1_{S+U}*\mu_{-S}*\mu_{-U}\), with \(\mu\) normalized uniform measures, places a Bohr neighborhood in \(4S\): its value at zero is 1, the first two factors have Fourier \(\ell^1\) norm \(O(1)\), and the large spectrum of \(\mu_U\) lies in the signed span of \(d\ll\log(2\ell/|U|)\ll k^3\log^{O(1)}(2k)\) frequencies by Chang's lemma. Requiring each frequency displacement \(\ll1/(d+1)\) changes the value by less than 1. Pigeonholing the multiples of this \(d\)-tuple into \(m^d<\ell\) boxes with \(m=\lfloor(\ell-1)^{1/d}\rfloor\) gives a progression of length \(\gg m/(d+1)\). Its lift is an integer progression since comparison of two consecutive differences uses at most \(16r\le s\) summands per side for large \(k\). The lift lies in \(4rB-4rB\), giving the claimed growth by Plünnecke. Here the model uses Bertrand's theorem and the standard dense-subset Freiman modeling lemma; the detailed elementary versions of both the iteration and lifting argument are in the cited treatment. [Aquila, §5](https://hexagonmath.org/pdf/2611.01316v1) · [Sanders, Proposition 8.5](https://arxiv.org/pdf/1212.0458) · [AM1, §3 and appendix](../wave19_1plus1_aquila_energy_liliu/THEOREMS.md)

For the second estimate, cover \(B\) by \(\exp(f_0)\) translates of a convex progression \(P_0\) of rank \(d\le f_0\) and size \(\le e^{f_0}b\); pass to one fiber \(V\) of size \(\ge e^{-f_0}b\). The finite subgroup part in the integers is trivial. Write \(P_0=\psi(Q_0\cap\Gamma)\). A maximal packing by lattice translates of \((t/2)Q_0\) covers \(aQ_0\cap\Gamma\) by at most \((1+2a/t)^d\) translates of \(tQ_0\cap\Gamma\). Work in the span of the lattice points. It follows that \(|P_0+P_0|\le 5^d|P_0|\). For \(n=\lfloor|P_0|^{1/d}/4\rfloor\), some point in \(Q_0/n\) has nonzero integer image, or the cover gives \(|P_0|\le(1+2n)^d\), a contradiction. Its first \(n\) multiples give \(P\subset P_0\). Since \(\log |P_0|\ge\log b-f_0\), this proves the estimates. [Raghavan, Question 1.2, Theorem 1.4 and Definition 2.6](https://arxiv.org/html/2512.11217v2)

Consequently the necessary conditions for such a heavy slice are respectively
\[
\begin{split}
 \log b&\ll k^3\log^{A_0}(2k)
       \big[k\log^{A_0}(2k)+\log(2CM)\big],\\
 \log b&\ll f_0\big[f_0+\log(2CM)\big].
\end{split}                                                        \tag{11}
\]
These inequalities expose where the two normalizations enter.

**Sharp, moving window.** Put \(\epsilon=e^{-L^\rho}\), \(D_0=L^5\epsilon^{-2}\). In each physical block grid the half-centers at spacing at most \(\epsilon H/50\), using \(O(1+\epsilon^{-1})\) labels. For the nearest grid point \(c'\), the two fixed intervals \(I_\pm=[c'-H\mp\epsilon H/25,c'+H\pm\epsilon H/25]\) sandwich the true moving interval. The upper interval can include both boundary points. Their lengths differ from \(2H\) by at most \(2\epsilon H/25\). Positivity of prime weights shows that a relative error \(>2\epsilon\) forces a signed error \(\gg\epsilon HS_N\) in one of the fixed intervals. Equation (3) has error \(o(\epsilon H)\), so \(d_0\gg\epsilon\) suffices. This sandwich controls the mass in the endpoint strips without a pointwise estimate for the pair count in those strips. It gives \(\log C=O(L^\rho+\log L)\).

Choose \(\max(\beta,\sigma,\rho)<\gamma<\alpha_*\). With \(u=L^\gamma\), the right side of the applicable line of (11) is \(o(L)\) whereas (9) gives \(\log b\ge L/2-o(L)\). Every signed label has fewer than \(\sqrt Y e^{-L^\gamma}\) members eventually. Summing over \(O(M/\epsilon)\) labels costs \(\exp(O(L^\sigma+L^\rho))\); the result is \(\ll\sqrt Y e^{-L^\beta}\). The diagonal adds at most \(O(L^2)\) to an ordered prime sum, whereas the main term is \(\gg H\). This proves Theorem A. For a simultaneous statement grid the admissible radii geometrically by ratio \(1+\epsilon\), including the two endpoints. There are \(O(1+\epsilon^{-1}L^\sigma)\) radii. Take the union before spending the slack in \(\gamma\) and use monotonicity of \(R_H\) between consecutive radii.

**Existence in the transition range.** Choose a fixed bin of length \(H/10\) between \(c-H/2\) and \(c-H/4\) in each block. Passing its test supplies distinct centered primes. Take \(d_0\) an absolute constant, \(D_0=L^5\), and \(u=L^\gamma\), \(\beta<\gamma\). For the first line of (11) the exponents to beat are \(4\gamma\) and \(3\gamma+\nu\); for the second they are \(2\gamma\) and \(\gamma+\nu\). The conditions in B1 allow all applicable exponents to be strictly less than 1. Summing \(O(M)\) uniform caps proves B1.

There is also a logarithmic saving when the growth of \(M\) falls outside every fixed range \(\log M\ll L^\nu,\ \nu<1\). For any fixed \(J>0\), take \(u=(J+1)\log L\) in (9), so \(k=O_J(\log L)\). Then (11) gives \(E(Y;H)\ll_J M\sqrt Y/L^J\) if
\[
 \log(2M)=o\!\left(\frac{L}{(\log L)^3(\log\log L)^{A_0}}\right),
\]
or, using Raghavan, if \(\log(2M)=o(L/(\log L\log\log L))\). Indeed in each line of (11) both the pure \(k\) term and the term containing \(\log M\) are \(o(L)\). These conditions still force \(\log M=o(L)\).

## 5. Exact obstructions to two local estimates

**Localization of zero bins.** On a unit logarithmic interval take
\[
 Z_j(v)=\sum_{k=0}^{m-1} e(k(v-v_j)),\qquad v_j=(j+1/2)/m .
\]
Then \(\int_0^1|Z_j|^2=m\), but the normalized mean on its \(j\)-th interval of length \(1/m\) is \(\gg m^2\). Indeed the magnitude is \(\gg m\) on \(|v-v_j|\le1/(10m)\) by taking real parts. The ordinates are \(2\pi\) apart. Even with one ordinate per unit bin, replacing the dyadic squared norm by a local mean can cost the full factor \(m\asymp Y/H\). For **each fixed** label \(j\) the sum of the local integrals over the partition is exactly the dyadic integral. Choosing label \(j\) on block \(j\) attains the loss on every block. The same calculation works on a shorter fixed log range by dilation. The coefficients here are abstract Fourier coefficients; no assertion about actual zeros or their multiplicities is needed.

More concretely, for a common \(m,J\) the dyadic prime variance in (7) can be summed over disjoint start blocks *before division*, for cost \(O(MJL^2)\) in the **sum** of normalized block variances and cost \(O(JL^2)\) in their average. Shifts from a common progression dissection preserve bounded overlap. For \(K\) selectable labels the simple argument costs as much as \(\min(K,M)\) relative to a typical column mean. A matrix with diagonal \(M\) and all other entries zero saturates this when \(K=M\); for \(K\mid M\) use \(K\) disjoint groups of \(M/K\) entries equal to \(K\). The Fourier packets above realize the diagonal phenomenon with true orthogonality. At every fixed \(\theta>1/2\), even \(T_0=\exp(o(L))\) permits \(M\) distinct strides with \(qT_0\ll H\), since \(H/(MT_0)\to\infty\). Forcing \(q\le R\) still leaves polynomially many choices. Neither exchanging \(\sum_b\) and \(\sup_q\), nor eliminating only the omitted divisors in (7), gives the desired uniform bound.

**All-stride energy witness for every polynomial exponent.** Fix \(1/2<\theta<1\), \(H=Y^\theta\). Choose a fixed integer \(d>2/(1-\theta)\). By Bertrand choose a prime base \(s\asymp_d H^{1/d}\) with \(s^d\le H/200\). In base \(s\) use \(d\) digits, each in \([0,h-1]\), where \(h=\lfloor(\sqrt Y L^3)^{1/d}\rfloor\). Eventually \(2h<s\). The box has \(h^d\asymp\sqrt Y L^3\) points. Keep a largest parity class and translate it to even totals inside an interval of length \(H/100\). The operation preserves all upper bounds for difference counts.

For a slice \(a+qD\) with indices in an interval of \(T\) consecutive integers, each index difference is uniquely determined by its residue modulo \(s^j\), where \(j\) is the least integer with \(s^j>2T\). Strip \(s^{v_s(q)}\) from differences of physical points: the lower signed digits are zero successively modulo \(s\), and the next \(j\) signed digits determine the reduced residue since \(q/s^{v_s(q)}\) is invertible. Extra digits are padded by zeros. Hence
\[
 |D-D|\le \min\{(2h)^d,(2h)^j,2T\}
 \ll_d\min\{\sqrt Y L^3,\ M\sqrt T,\ T\}\quad(1\le T\ll H).
 \tag{12}
\]
Indeed \(j\le d+O_d(1)\) and \(\log(2h)/\log s=1/(2\theta)+O_d(\log L/L)\). Thus the middle power is \(\ll_d Y^{1/(2d)}T^{1/(2\theta)}L^{O_d(1)}\); dividing by \(\sqrt T\) costs at most \(Y^{1/(2d)}M^{1/2}L^{O_d(1)}\ll M\). Difference-histogram Cauchy gives \(|D|^4\le |D-D|\mathcal E(D)\). Install independent translates in \(\asymp M\) disjoint blocks. They satisfy the blockwise requirements (6), (8) even after shortening the last slice and yet contain \(\asymp_\theta M\sqrt Y L^3\) even integers. Thus those local inequalities alone cannot even remove a power of \(\log Y\) from the polynomial Bessel bound. This example and the variance array establish separate implications; we do not claim that a single prime residual realizes both.

Nor does small doubling prescribe a universal list of subpolynomial strides. A set of consecutive multiples of a prime \(s\asymp H/(\sqrt Y L^3)\), of cardinality \(\asymp\sqrt Y L^3\), has doubling at most two. A progression with \(T_0=Y^{o(1)}<s\) terms and stride coprime to \(s\) meets it in at most one term per translate. For such a progression its translate-incidence argument has no density gain. This illustrates the problem with stipulating a convenient stride in the inverse step. In (11) \(\log M=(1-\theta)L\) for **every fixed** \(\theta<1\); the contradiction in §4 no longer follows. This is a threshold for that argument, not an impossibility theorem for primes. The next proof actually beats the bound at some fixed exponents.

Even the existence of a single arithmetic threshold needs a proof. For example, fix \(1/2<b<c<d<1\), put \(s(\theta)=b\) for \(\theta<c\) and \(s(\theta)=d\) otherwise, and take the first
\(\lfloor\min(Y^{3/2-\theta},Y^{3/2-s(\theta)})\rfloor\) even totals of the dyadic interval. These form nested sets as the radius increases and obey the Bessel upper bound. For fixed \(0<\beta<1\) their counts have an \(\exp(-L^\beta)\) saving exactly on \((1/2,b)\cup[c,d)\). Thus monotonicity of the exception count alone does not imply monotonicity after division by the changing benchmark. The sets in this example are abstract.

## 6. A polynomial saving near the square-root width

We give details because merely applying the logarithmic-error almost-all theorem of MRSTT would fall short of (1). In this section \(X\asymp Y\), the starting point is real \(x\in[X,2X]\), and \(h\) is an integer comparable to \(\sqrt X\). All comparisons below allow fixed absolute factors in this last relation.

**Twisted dyadic Selberg estimate.** For fixed real \(t\), \(|t|\le X^2\), fixed \(m\le X\), a residue \(a\bmod m\), and integer \(1\le s\le h\), set
\[
 U(x,s)=\sum_{\substack{x<n\le x+s\\n\equiv a\bmod m}}\Lambda(n)n^{it}
 -\frac{\mathbf1_{(a,m)=1}}{\varphi(m)}\int_x^{x+s}v^{it}\,dv .
\]
Then
\[
 \frac1X\int_X^{2X}\max_{0\le s\le h,\ s\in\mathbb Z}|U(x,s)|^2dx
     \ll h\log^{C_1}X .
 \tag{13}
\]
The constant is uniform in \(a,m,t\); \(t\) is fixed *inside* the integral. In the primitive-character explicit formula the critical zeros now have frequencies \(\gamma+t\) and endpoint denominators \(1/2+i(\gamma+t)\). The unit-bin count near frequency \(v\) is \(O(\log(2m(2+|t|+|v|)))\). The bin proof following (7) applies with this count, including low frequencies \(|\gamma+t|\le X/s\); for high dyadic shells \(V\) sum \(\sqrt{X/V}\log(2m(2+|t|+V))\). This gives the fixed-\(s\) mean square \(O(sL^2)\) for primitive characters. Equivalently, test the prime explicit formula against \(v^{it}\) times the increment indicator in distributions first; the absolute summability of the high-shell **norms** justifies removing the truncation. Trivial zeros in a difference contribute \(O(1)\), also at ordinate \(-t\) by the integral version. Replacing an induced character or handling a nonunit class costs \(O(\omega(m)\log X)=O(L^2)\) per increment; this is harmless with \(O(sL^4)\) for \(s\ge1\). Character averaging gives the result for a single class. For the maximum, decompose every integer prefix into dyadic subintervals of \([0,2^{\lceil\log_2 h\rceil})\), at most one per length. Cauchy costs \(O(L)\). At one length \(s_0\) the sum of the individual shifted-start bounds is \(O((h/s_0)s_0L^4)\). Sum the levels. A noninteger prefix can be moved to an integer offset with \(O(L)\) error in the prime and pole terms. This proves (13).

**Fourier estimate on most starts.** There are absolute numbers \(\eta>0,\ d>0\) with \(R_1=\lfloor X^d\rfloor\), \(F_1=\sum_{j\le R_1}\mu(j)c_j/\varphi(j)\), such that
\[
 \sup_{\alpha\in\mathbb R/\mathbb Z}
   \left|\sum_{x<n\le x+h}(\Lambda(n)-F_1(n))e(\alpha n)\right|< hX^{-\eta}
 \quad\text{outside a set of measure }O(X^{1-\eta}).
 \tag{14}
\]
The cutoff \(R_1\) here is deliberately larger than the pointwise-model cutoff (2) at the square-root width. We will estimate its effect on *most* starts as well.

We specify the quantitative input used to prove (14). At fixed degree and dimension one, apply Lemma 4.4 of MRSTT to \(\Lambda\) with their fixed \(\varepsilon=1/20\). It decomposes \(\Lambda\) on \([X/2,3X]\) as a sum of \(\log^{O(1)} X\) components. The type I parameter is \(O(X^{1/3+1/40})\), the type \(I_2\) parameter is \(O(X^{1/40})\), and a type II factor is supported between \(X^{1/200}\) and \(O(X^{1/3})\). The norm bounds in their Definition 4.1 cost fixed logarithms. Also \(F_1(n)=\sum_{k\mid n,k\le R_1}b_k\) is one more type I component: expanding \(c_j\) gives
\[
 |b_k|\le\frac{k}{\varphi(k)}\sum_{v\le R_1/k}\frac{\mu^2(v)}{\varphi(v)}
 \ll L^2
\]
for squarefree \(k\), and zero otherwise. Take \(d<1/5\). These type parameters then have fixed power margins in the alternatives (4.3), (4.4), and Theorem 4.2(iv) of that paper when \(h\asymp\sqrt X\). [MRSTT, Definition 4.1, Theorem 4.2(i),(iii),(iv), Lemma 4.4](https://arxiv.org/html/2411.05770v2)

Suppose the set violating (14) has measure \(\ge X^{1-\eta}\). Select a maximizing phase \(\alpha_x\) there, constant between consecutive integer starts for integer \(h\). Pigeonhole a single large component. Its correlation is \(\ge hX^{-2\eta}\) on a set of measure \(\ge X^{1-2\eta}\), for large \(X\). Apply the cited inverse theorem with \(\delta=X^{-2\eta}\), the degree-one circle sequence and character \(e(\cdot)\). The maximal sum in its hypothesis includes the full interval. Fix an absolute constant \(A\ge10\), large enough for all its polynomial losses at these fixed type parameters, **before** taking \(\eta\) small. The fixed power margins exclude the short-length alternatives. There is a single real \(t\) with \(|t|\le X^{1+A\eta}\), and a subset of measure \(\ge X^{1-A\eta}\) on which the phase \(e(\alpha_x n)n^{-it}\) has total variation summed over the residue classes of some \(q\le X^{A\eta}\) at most \(X^{A\eta}\). Allowing \(q\) to vary on the subset only weakens the conclusion. For type I or \(I_2\) take \(t=0\): the horizontal character gives \(q\ll X^{A\eta}\) with \(h\|q\alpha_x\|\ll X^{A\eta}\), which gives the variation bound after enlarging \(A\). For type II the result is exactly the common twist of Theorem 4.2(iii), with \((X/h)^2\asymp X\). The original full residual still has correlation at least \(hX^{-\eta}\) for each such \(x\). Abel summation by residue class therefore forces a prefix and class in which the sum of \((\Lambda-F_1)n^{it}\) has magnitude \(\ge hX^{-(A+1)\eta}\).

Set \(d=2A\eta,\ B=100(A+1)\). We now contradict the last assertion for each **fixed** \(t\) allowed above. The exceptional measure bounds are uniform in \(t\); we need no union over real \(t\). Choose \(\eta\) so small that \((10B+100A+100)\eta<1/100\), decreasing it further for the fixed margins of Theorem 4.2. Implicit fixed constants are absorbed by strict exponent slack.
* If \(|t|\le (X/h)X^{B\eta}\), use (13) at \(t=0\). By Chebyshev and summation over \(q\le X^{A\eta}\) and their classes, every unweighted prefix error from its pole is \(<hX^{-(B+4A+5)\eta}\) outside a set of measure \(O(X^{1-2A\eta})\). Indeed the excluded fraction is \(\ll h^{-1}L^{C_1}X^{(2B+10A+10)\eta}\). For \(F_1\) the error from the same pole is \(O(R_1L^2)\) deterministically: count each congruence \(k\mid n,\ n\equiv a\bmod q\) with endpoint error at most one. Its mean agrees with the pole density since all Fourier denominators dividing \(q\) are retained, and their sum is \(U_q\). Noninteger prefixes cost at most \(O(R_1L^2+L)\). The variation multiplier of \(n^{it}\) on the interval is \(O(1+X^{B\eta})\), giving a twisted discrepancy \(o(hX^{-(A+1)\eta})\).
* If \(|t|>(X/h)X^{B\eta}\), (13) at this twist bounds the prime prefix errors by \(hX^{-4A\eta}\) off another set of measure \(O(X^{1-2A\eta})\). The pole itself is \(O(X/|t|)\), uniformly for prefixes. For the integer model let \(m\) range up to \(X^{3A\eta}\), covering every \([q,k]\). Discard starts with
\[
       \big\|mt/(2\pi x)\big\| < X^{10A\eta}/h
\]
for at least one such \(m\). For fixed \(m\) and width \(\Delta\), monotonicity and the derivative on \([X,2X]\) bound the excluded fraction by \(O(\Delta(1+X/(m|t|)))\). Summation gives \(O(X^{13A\eta}/h+L X^{(10A-B)\eta})=O(X^{-2A\eta})\). At the remaining starts replace the logarithmic phase by its linear tangent at \(x\); the residual exponential has variation \(O(1+|t|h^2/X^2)=O(X^{A\eta})\). Each prefix sum on a residue class modulo \(m\) is thus \(O(h X^{-9A\eta})\), by the geometric-sum bound and Abel summation. Multiplying by \(\sum_{k\le R_1}|b_k|\ll X^{2A\eta}L^2\) bounds every corresponding model prefix. This again contradicts the required correlation.

These estimates exclude strictly less than the subset of measure \(X^{1-A\eta}\). They prove (14). The decomposition and the inverse theorem are used at polynomial \(\delta\), as allowed by their statements, **before** the GRH major-arc estimate. An error \(O(hL^{-A'})\) substituted directly for (14) would not prove the next power saving.

**Conversion to distinct centered primes.** Take \(h=\lfloor\sqrt Y/10\rfloor\), \(I_x=[x+h/4,x+3h/8]\), and \(|N-(2x+h)|\le h/16\). The first slot lies strictly below \(N/2\); its partners lie in \((x,x+h]\), above \(N/2\). Both slots are within \(\sqrt Y\). By (13) at \(t=0\), outside a further set of measure \(O(X^{1-2A\eta})\) all classes for all \(j\le R_1\) have prime mass on \(I_x\) within \(O(hX^{-4A\eta})\) of the appropriate pole. Use at most \(O(R_1^2)\) classes and difference two prefixes. Removing powers affects this by \(O(L^3)\): on a length-\(O(\sqrt X)\) interval each exponent contributes \(O(1)\) possible integer bases. The error from completing the model in (3) is now \(O(R_1 L h X^{-4A\eta})+O(hY^{-c_d})=o(h)\); the second term is the same divisor tail with polynomial \(R_1\). Consequently, for a missing total,
\[
   \left|\big((\Lambda-F_1)\mathbf1_{(x,x+h]}*
                    \vartheta\mathbf1_{I_x}\big)(N)\right|\gg h .
\]
A proper power in the first convolution factor contributes only \(O(L^3)\) at each \(N\). For a good start, (14), Bessel and the elementary bound \(\sum_{p\in I_x}(\log p)^2\ll h L^2\) give at most \(O(hL^2 X^{-2\eta})\) missing totals in this target interval. A bad start has \(O(h)\) targets. Integrate over starts, covering the required range by a bounded number of dyadic intervals with \(X\asymp Y\); each missing target has a full interval of starts of length \(h/16\). Division gives \(O(Y^{1-\eta}+Y^{1-2\eta}L^2)\). For example \(c=\eta/2\) in (1) absorbs all fixed constants. Monotonicity of existence gives \(E(Y;Y^\theta)\ll (Y^{3/2}/Y^\theta)Y^{-(c+1/2-\theta)}\) in the stated range. This step uses monotonicity only for existence, never for the relative error in a representation asymptotic.

## 7. The ordinary determinant on the even space

Fix even \(N>e^{10}\). The original operator uses the open window \(N/3<n<2N/3\). Let \(J=[1/3,2/3]\), \(W_N(u)=(Nu)^{-2/\log N}+(Nu)^{-1/4}\), \(h_N=1/W_N\), and \(\overline{b}(u)=(b(u)+b(1-u))/2\). The even profile space is \(H^1_0(J)^{\rm even}\) with norm squared
\[
 Q(\phi)=(2\pi)^{-1}\int_J h_N|u\phi'-\phi/2|^2
 =\pi^{-1}\int_{1/2}^{2/3}(p|y'|^2+V|y|^2)=E(y)/\pi,
 \quad p=\overline{u^2h_N},\quad V=\overline{3h_N/4+u h_N'/2}.
\]
The half-profile \(y\) has a single fixed Dirichlet endpoint at \(2/3\); the free variational boundary at \(1/2\) is Neumann. Integration by parts and reflection prove the equality. The coefficients are smooth and positive. Write \(h_u\) for the Riesz representer of evaluation at \(u\) in this norm. Then \(h_{1-u}=h_u\), and \(u\mapsto h_u\) is norm-continuous by the one-dimensional Sobolev estimate. Put
\[
 w_n=\mathbf1_{(n(N-n),N)=1}\Lambda(n)\Lambda(N-n),\quad
 A=S_N\int_J h_u\otimes h_u\,du,\quad
 B=N^{-1}\sum_{n/N\in J} w_n h_{n/N}\otimes h_{n/N},\quad T=A-B .
 \tag{15}
\]
These are the even compressions of the continuum and arithmetic terms of the Li–Liu window in profile coordinates. Evaluation vanishes at both endpoints, and the midpoint is a nonunit. The integral converges in trace norm by continuity there; \(B\) is positive finite rank. Thus \(T\) is self-adjoint and trace class. In particular
\[
  D(z)=\det\nolimits_1(I-zT)=\prod_{\lambda_j\ne0}(1-z\lambda_j),\quad
  D(0)=1,\quad D'(0)=-\operatorname{tr}T .
 \tag{16}
\]
Here \(\det_1\) denotes the ordinary trace-class determinant, without an exponential correcting each factor. Diagonalize \(T\); finite spectral sections converge in trace norm and \(\sum|\lambda_j|<\infty\). The elementary exponential bound on products of \(1+|z\lambda_j|\) gives uniform convergence on bounded discs. For fixed \(z\), cut the tail so \(\sum_{j>k}|z\lambda_j|<1/2\). Every partial tail has modulus at least \(1-\sum_{j>k}|z\lambda_j|>1/2\), so there are no extra zeros. Uniform convergence on a neighborhood gives the eigenvalue multiplicities as the zero multiplicities. [AL1, §§1–3](../wave18_1plus1_liliu_even_trace_class/THEOREMS.md)

The mixed Sturm–Liouville problem has a positive simple first mode \(\phi_*\) and a spectral gap. A ground minimizer is nonnegative by the modulus inequality, and an interior zero gives zero derivative and contradicts uniqueness of the ODE. A Neumann value determines its solution up to scale. Let \(a=\lambda_1(A)=2\pi S_N/\kappa_1=\Lambda_N^* S_N\) and \(t=\max(0,\sup\sigma(T))\). Then
\[
             -\|B\|I\preceq T\preceq aI,\qquad
    t=a\quad\Longleftrightarrow\quad\langle B\phi_*,\phi_*\rangle=0.
 \tag{17}
\]
At equality compactness gives an eigenvector at \(a>0\). Its Rayleigh quotient forces equality for \(A\) and zero for \(B\), so the vector lies in the ground eigenspace. Conversely positivity gives \(B\phi_*=0\) at zero ground mass. Since the ground is positive in the open interval, (16)–(17) give
\[
 D\ne0\text{ on }[0,1/a]\ \Longleftrightarrow\ t<a\
 \Longleftrightarrow\ \exists n\text{ interior with }w_n>0 .
 \tag{18}
\]

Here are the quantitative Rayleigh inequalities used by the kernel criterion. With unit ground vector \(e\), gap \(g=a-\lambda_2(A)>0\), \(m=\langle Be,e\rangle\) and \(b=\|B\|\), they are \(g m\le(g+b)(a-t)\) and \(a-t\le m\). Testing at \(e\) gives the second inequality. For \(m>0\), Cauchy in the positive form of \(B\) gives \(B\succeq (Be\otimes Be)/m=:B'\), with \(b'=\|B'\|\le b\). On the plane spanned by \(e,Be\), the compression of \(g(I-e\otimes e)+B'\) has trace \(g+b'\) and determinant \(gm\), whence its smaller eigenvalue is at least \(gm/(g+b')\). When the span is a line, extend it by any orthogonal direction to make this same two-dimensional calculation. Off the plane the operator is \(gI\). Comparing with \(aI-T\) proves the first inequality. If \(m=0\) it follows from \(t\le a\).
In the original operator the last condition permits two coprime-to-\(N\) **prime powers**. With \(B\) formed just from distinct ordinary-prime pairs it is exactly centered genuine-prime Goldbach in the open window: distinct prime summands are automatically coprime to their sum. For a smaller closed radius retain only prime atoms satisfying \(|n-N/2|\le H\) inside the open profile window. If the requested endpoints touch or exceed the profile boundary, take a larger symmetric profile interval strictly containing the tested interval in \((0,N)\), with its own \(A\) and \(a\); the proof is identical. An unmodified determinant cannot detect arbitrary smaller windows: at \(32768\) its original segment is zero-free, but \(16383,16384,16385\) in the radius-one window are divisible respectively by \(3,2,5\).

If equal summands are allowed, the distinct-prime segment test has one exact correction. For \(N=2c\), the inclusive assertion holds precisely when the prime-only segment is zero-free **or \(c\) is prime**. The midpoint always meets the centered inequalities. Equivalently, add the midpoint evaluation to the prime-only \(B\) with mass \((\log c)^2/N\) when \(c\) is prime; (18) for this modified operator then covers equality directly. The original coprimality factor removes that atom.

Normalize \(\max\phi_*=1\), \(c_N=\int_J\phi_*^2>1/20\), and \(G=N^{-1}\sum_n w_n\phi_*(n/N)^2\). Testing the unit ground gives \(G\ge c_N S_N(1-t/a)\). If this lower bound exceeds the total ordered mass \(N^{-1}\sum_{\rm proper}w_n\) involving a proper power, genuine distinct primes follow. Conversely a single genuine interior pair implies a strict drop by (17). A strict drop caused only by a proper-power atom would not prove primality.

Universally every positive zero satisfies \(z\ge1/t\ge1/a>15.60/S_N\) (use \(1/0=\infty\)). AL1 gives \(\Lambda_N^*<0.064096\), and \(15.60\cdot0.064096<1\). On the good set of Theorem A one can also require AM1's fixed-window contraction, by adding its exceptional set to ours. There the positive zeros obey \(z\ge[(1-1/17203200)a]^{-1}\). The guaranteed zero-free range is **strictly below** this enlarged bound; equality in a non-strict spectral cut can give an endpoint zero. This contraction constant uses the fixed-window theorem; a shrinking bin alone has relative mass of order \(H/N\). Positive spectrum exists because \(A\) has infinite rank and \(B\) has finite rank. A zero-free positive ray extending to infinity is therefore impossible. A positive-top estimate alone gives no symmetric disc: \(A=\operatorname{diag}(1,0)\), \(B=\operatorname{diag}(1,3)\) has \(t=0\) and a zero at \(-1/3\). The largest open origin-centered disc has radius \(1/\max(t,\max(0,-\inf\sigma(T)))\). [AL1, continuum bound](../wave18_1plus1_liliu_even_trace_class/THEOREMS.md) · [AM1, Theorem A](../wave19_1plus1_aquila_energy_liliu/THEOREMS.md)

## 8. Two-sided continuum, exact Schur complements and numerical certificates

Write \(\mu=a/S_N,\ \tau_+=t/S_N,\ \tau_-=\max(0,-\inf\sigma(T))/S_N\). To test either sign at \(s>0\) compare the continuum forms
\[
 \mathcal P_+(s)=\eta E(y)-\int |y|^2+\sum_j m_j|y(u_j)|^2,\qquad
 \mathcal P_-(s)=\eta E(y)+\int |y|^2-\sum_j m_j|y(u_j)|^2,\qquad
 \eta=s/(2\pi).
 \tag{19}
\]
At each right-half atom \(u_j=n/N>1/2\) the mass is \(m_j=w_n/(NS_N)\). The two reflected atoms cancel the factor two on the continuum integral in this normalization. The tests are equivalent to \(sI\mp T/S_N\succeq0\). Delete the atoms in the first test for the continuum ground.

Use 512 uniform cells on the half interval and insert **every** nonzero atom for the signed tests. The ground test uses its own unaugmented mesh. On a cell of length \(h\) write the function as its affine interpolant \(u\) plus a bubble \(v\) vanishing at both ends. Constant-coefficient derivative energies split. Put \(D=\eta p^-\|v'\|_2^2,\ k=\eta p^-/h\). Poincaré gives \(c\|v\|_2^2\le dD,\ d=ch^2/(\pi^2\eta p^-)\).
* For the first lower comparison take \(c=1-\eta V^->0,\ d<1\). Weighted Cauchy gives \(D-c\|u+v\|_2^2\ge-c\|u\|_2^2/(1-d)\).
* For the second lower comparison take \(c=1+\eta V^->0\). From \(\|u\|\le\|u+v\|+\|v\|\), weighted Cauchy gives \(D+c\|u+v\|_2^2\ge c\|u\|_2^2/(1+d)\). This test needs no smallness assumption on \(d\).
* For spline upper comparisons take \(v=0,\ p^+,V^+\) and integrate the affine mass exactly.

The stiffness and mass stencils are \(\left(\begin{smallmatrix}1&-1\\-1&1\end{smallmatrix}\right)\) and \(\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)\); the latter carries \(h/6\) and the signed effective mass coefficient. Both are positive semidefinite. Lower matrices round the signed scalar coefficients of these forms and of each atom down; upper matrices round up. The positive-sign matrix scale is \(10^{12}\), the negative-sign scale \(10^9\). The code uses outward interval arithmetic, checks integer sizes and constructs the grid and atom positions in exact integer coordinates. The sieve marks powers of prime bases coprime to \(N\). The singular series uses a finite Euler product through \(10^6\) and a reciprocal-square tail. The rebuilder imports directed elementary arithmetic and the positive-pencil implementation; it reads no previous results JSON. [Sieve and density](../wave17_1plus1_liliu_subspace_projection/window_operator_lab.py) · [Physical mesh](../wave18_1plus1_liliu_even_trace_class/even_trace_operator_lab.py) · [Positive pencil and pivots](../wave19_1plus1_aquila_energy_liliu/aquila_liliu_lab.py)

A negative subspace of a full pencil injects by interpolation into a negative subspace for its lower matrix; the pencil is positive on bubbles. Negative subspaces of the spline upper matrix remain negative for the full pencil. Dropping the Dirichlet endpoint leaves a tridiagonal matrix with pivots \(p_1=d_1,\ p_{i+1}=d_{i+1}-c_i^2/p_i\). Congruence gives inertia by their signs. The auditor propagates enclosing rational intervals, using monotonicity on each side of zero, and rejects an unresolved sign. Bisection uses integer ticks and rechecks the signs at both endpoints for **each** of \(\mu,\tau_+,\tau_-\).

| \(N\) | \(10^9\mu\) | \(10^9\tau_+\) | \(10^9\tau_-\) | positive endpoint in \(w=az\) | disc radius in \(w\) | distinct primes |
|---:|---:|---:|---:|---:|---:|---|
| 22028 | [64036366,64121038] | [5584172,5592058] | [1575878,1578828] | 11.451 | 11.451 | 10957 + 11071 |
| 30030 | [62062903,62144805] | [1138730,1141404] | [1467028,1470819] | 54.374 | 42.196 | 15013 + 15017 |
| 32768 | [61533924,61615084] | [979314,980917] | [10824805,10840290] | 62.731 | 5.676 | 16249 + 16519 |
| 33646 | [61375858,61456796] | [4396157,4402502] | [900315,902100] | 13.941 | 13.941 | 16763 + 16883 |
| 65536 | [57712247,57788035] | [1482861,1485985] | [1135013,1138210] | 38.837 | 38.837 | 32693 + 32843 |

Both columns of radii round **strictly inward**. Every row has \(100\tau_+<9\mu\). For the closed disc, multiplying its radius by either upper signed magnitude gives strictly less than the lower ground bound. In the original \(z\) coordinate the positive endpoints are \(135.415,\ 171.074,\ 772.124,\ 172.026,\ 509.688\). The respective disc radii are \(135.415,\ 132.759,\ 69.868,\ 172.026,\ 509.688\). These use an upper bound for \(S_N\). At 65536 the sieve finds 278 ordered genuine pairs and zero pairs with a proper power. Each other row also passes the proper-power budget of §7.

**Exact all-mode Schur complement.** Write \(A/S_N=D\oplus A_2\) in the leading \(K\) continuum modes and their orthogonal complement, and \(B/S_N=\left(\begin{smallmatrix}M_0&C^*\\C&B_2\end{smallmatrix}\right)\). For \(s>\lambda_{K+1}(A/S_N)\),
\[
 S_K(s)=sI-D+M_0-C^*(sI-A_2+B_2)^{-1}C .
 \tag{20}
\]
In the determinant variable \(z=1/(S_N s)\) the head Schur complement of \(I-zT\) is \(S_K(s)/s\). In particular, writing \(T_{22}\) for the physical tail compression, \(D(z)=\det_1(I-zT_{22})\det(S_K(s)/s)\) whenever the tail is invertible and \(z\ne0\). Block Gaussian elimination proves this identity. Its two unit triangular factors differ from the identity by finite-rank square-zero operators, so both determinants equal one. At \(z=0\) the original determinant is one.
The inverse is bounded by the tail gap. Completing the square identifies the Schur form with the minimum of \(\langle(sI-T/S_N)(x,y),(x,y)\rangle\) over every tail vector \(y\). The full and head negative indices agree. At the tests below both inertia comparisons for \(A/S_N\) count exactly \(K\) directions above \(s\), and the certified \((K+1)\)-st pure eigenvalue lies below even the lower signed cut in the first table. Both signed comparisons give one negative direction at that lower cut, while the full pencil has none at the upper cut. Thus these tests bracket a sign change of the actual Schur pencil.

For a quantitative matrix enclosure, let \(\tau_\pm\le u_\pm,\ s>u_+\). The above minimum is at least \((s-u_+)\|x\|^2\). Testing \(y=0\) bounds it above by \((s+u_-)\|x\|^2\). These rational Loewner enclosures cover (20) **with the tail inverse included**.

| \(N\) | \(K\) | \(10^9s\) | \(\ell I\preceq10^9 S_K(s)\preceq uI\), \([\ell,u]\) |
|---:|---:|---:|---:|
| 22028 | 2 | 5593058 | [1000,7171886] |
| 30030 | 4 | 1142404 | [1000,2613223] |
| 32768 | 4 | 981917 | [1000,11822207] |
| 33646 | 2 | 4403502 | [1000,5305602] |
| 65536 | 3 | 1486985 | [1000,2625195] |

In any orthonormal head basis every diagonal is in the displayed interval and every off-diagonal has modulus at most \((u-\ell)/2\) in these units: subtract \((u+\ell)I/2\) and use its norm. Dividing both interval endpoints by the test tick gives the enclosure for the actual Fredholm head at the corresponding positive \(z\). The determinant in spectral tick units lies in \([\ell^K,u^K]\). These are enclosing intervals, not reconstructions of the individual resolvent entries. [Exact results](results.json)

## 9. Verification and scope of the kernel proofs

The independent package pins Lean 4.36.0, imports only Init/Std in the library and uses Lean's own metaprogramming library for the audit. The discrete Fejér identity is bilinear over a finite character system, with Fourier inversion for arbitrary input, the geometric root identity and the separate slot-orthogonality condition for its mass. On a finite cyclic group two slots can coincide after multiplication by \(q\); on the integers nonzero \(q\) suffices. The Python checks compare both sides exactly in cyclotomic rings at 7 and 11, including twisted filters, signed signals and a full-period example.

The kernel checks heavy block and label extraction, absorption of all labels in the saving denominator, the adaptive diagonal variance witness and the fixed-window sandwich. The determinant library proves that a finite product vanishes exactly at a zero factor, that every partial tail is bounded below by one minus its absolute mass, and the infinite-product zero criterion when partial determinants converge in magnitude and the tail mass is small. Trace class supplies these analytic hypotheses in (16). The prime-only segment criterion forms a finite ground mass over ordinary, distinct primes satisfying both centered constraints. The kernel derives its two-way equivalence from the two Rayleigh inequalities in §7, compact spectral attainment and the product zero criterion.

For each benchmark Lean decodes **two entire signed lower matrices** and a separate negative spline witness on the pure upper matrix. Its rational square-completion argument proves PSD on all rational vectors; polynomial continuity extends this to real vectors. The kernel also checks all five Schur tick enclosures by minimizing the signed bounds over the tail. The physical comparison (19) connects these checks to the strict ratio and inward endpoints. Init/Std has no built-in `Nat.Prime`. The package defines it by the ordinary divisor criterion and proves that trial division up to the integer square root implies this criterion. The kernel checks primality of both summands, the sum, distinctness, the open-window inequalities and shared radius 135. The largest actual offset among the five witnesses is 135. The GRH explicit formula, the short-interval inverse theorem, the Hilbert-space realization and the physical interval construction are mathematical or numerical inputs at their stated interfaces. [Formal entry point](../../lean/ShrinkingShortAquilaGRH1Plus1/ShrinkingShortAquilaGRH1Plus1.lean) · [Axiom auditor](../../lean/ShrinkingShortAquilaGRH1Plus1/VerifyAxioms.lean) · [Certificate rebuilder](shrinking_aquila_lab.py)

From the workspace root on the specified host run the commands below. The Python program uses NumPy and the read-only interval modules named in §8. Its ordinary mode writes the results and packed Lean data; verification compares both byte for byte.

~~~sh
scope() {
  systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
(cd tracks/wave20_1plus1_shrinking_short_aquila_grh && scope python3 shrinking_aquila_lab.py --verify)
cd lean/ShrinkingShortAquilaGRH1Plus1
scope lake build
scope lake env lean VerifyAxioms.lean
scope lake env leanchecker --fresh ShrinkingShortAquilaGRH1Plus1
~~~

All four commands returned status 0 with the 10 GiB cgroup limit. The package contains ten Lean source files including the auditor. The audit inspected 420 package declarations, including 257 public and 15 private theorem declarations with compiler-generated theorems counted. Its complete axiom set was `propext`, `Classical.choice` and `Quot.sound`. The fresh checker accepted the root module with all imports. The certificate audit regenerated four finite Fourier examples and both signed pencil tests at all five totals. All eight library modules also passed separate replays from their imports. As an ancillary CLI check, `leanchecker --help` fell through to its default package scan and exited 139 on this host. The specified root `--fresh` replay also returned 0 in verbose mode.
