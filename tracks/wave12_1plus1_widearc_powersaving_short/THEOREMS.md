# AF3. Wide arcs and the binary Goldbach exceptional set in a short interval

For an integer \(X\ge 2\) put \(H=\lfloor X^\theta\rfloor\). Let \(E(X,H)\) count even \(n\ge4\) in \((X,X+H]\) having no representation \(n=p+p'\) with both \(p,p'\) prime. Equal summands are allowed. Write \(e(x)=\exp(2\pi i x)\). All assertions of effectivity below include the implied constant and the starting point for each fixed rational choice of the parameters. For a real exponent the same proofs apply with rational parameters chosen inside the strict inequalities.

**Theorem 1 (localization of the conductor-weighted argument).** If \(4/5<\theta\le1\), then \(E(X,H)\ll_{\theta,d,\mathrm{eff}} X^{\theta-d}\) for every
\[
 0<d< D_F(\theta)=\min\left\{\frac{2(5\theta-4)}{25},\frac{4\theta-3}{13}\right\}.
\]
One explicit choice is \(d_F=99D_F/100\). The infimum \(4/5\) and the supremum \(D_F\) are exact for the AE1 constraints with localization and the full-block minor-arc energy. The active constraint changes at \(29/30\).

**Theorem 2 (native-scale wide arcs).** If \(1/3<\theta\le1\), define
\[
 D_W(\theta)=\min\{(\theta-1/3)/2,1/96000\},\qquad d_W(\theta)=99D_W(\theta)/100.
 \tag{1}
\]
Then \(E(X,H)\ll_{\theta,\mathrm{eff}} X^{\theta-d_W(\theta)}\). When \(\theta>1/2\) the elementary Vaughan estimate also permits every \(0<d<D_V(\theta)=\min\{(\theta-1/2)/2,1/48000\}\). Thus one explicit effective rate on the entire range \(\theta>1/3\) is \(99\max\{D_W,D_V,D_F\}/100\), interpreting the displayed affine formulas directly. In fact every positive \(d<D_W\) is available. The cap in (1) pays for summing character pairs on the added arcs. The proof combines native-scale central major terms, an estimate for the **signed** Fourier coefficients of their outer extensions, and Mikawa's local second moment.

| Output range | Power saving for two genuine primes |
|---|---|
| \(4/5<\theta\le1\) | Every \(d<D_F(\theta)\) with \(d>0\), effective |
| \(1/2<\theta\le1\) | Every \(0<d<D_V(\theta)\), effective, using the elementary short-window estimate |
| \(1/3<\theta\le1\) | The explicit \(d_W(\theta)\), effective |
| \(H\ge X^{7/24+7d_0}\) | Languasco's published effective \(d_0>0\) gives \(E\ll H^{1-d_0/600}\) |
| \(1/5<\theta\le1\) | Matomäki's published theorem gives existence of a positive saving |
| \(17/90<\theta\le1/5\) | A two-scale major-arc estimate is still required in §7 |

The last two literature statements use their published hypotheses. The value \(d_W\) is explicit even very close to \(1/3\). At \(\theta=9/10\), Theorem 1 permits every \(d<1/25\). At \(\theta=1\) it recovers the \(12/13+\varepsilon\) exponent. [Languasco, original paper](https://doi.org/10.1007/s00605-003-0038-1) · [Languasco, Theorem 1.8 and proof outline](https://www.dei.unipd.it/~languasco/lavoripdf/R18.pdf) · [Matomäki, *Monatsh. Math.* 155 (2008), 167–189, public main statement](https://doi.org/10.1007/s00605-008-0561-1)

## 1. The central estimate and its localization

Here and in §6 the central estimate is the pointwise part of [the AE1 proof, §§2–5](../wave11_1plus1_effective_sub092/THEOREMS.md). We specify the inputs needed from that proof. Take \(Z=2X\), \(P_c=Z^w\), \(B=1/w\), \(g=fw\), \(0<f\le1/2\). For
\[
                  B>\max(4+5f,\,5+5f/2)                         \tag{2}
\]
there is a computable sufficiently small fixed \(h_0(B,f)>0\). On \(Z/2<n\le Z\) the following alternatives hold.

* If a primitive real character of conductor \(r\le P_c\) has a zero with \(\Delta=(1-\beta_1)\log P_c<h_0\), use the smooth von Mangoldt sum and central arcs \(|\xi|\le P_c/(qZ),\ q\le P_c\). Remove \((n,r)>P_c^{1/2}\). For \(r\le Z^g\) the real central Fourier coefficient is \(\gg Z\Delta\) and \(\Delta\gg Z^{-g/2}/\log Z\). For \(r>Z^g\) it is \(\gg Z\) off multiples of \(r^*=\prod_{p\mid r,\ p\ge5}p\), where \(r^*\ge r/24\).
* Otherwise use the prime sum over \((W_1,W]\), \(W=2Z,\ W_1=W^{1-\epsilon_0}\) of Pintz's Theorem 1. Use \(|\xi|\le P'/(qW),\ q\le P'\), for its choice \(W^{w-e_P}\le P'\le W^w\). Here \(e_P>0\) may be arbitrarily small with \(w-e_P>g\). After at most \(C_{B,f}\) progression discards of spacing \(\gg_{B,f} Z^g\), the central Fourier coefficient is \(\gg_{B,f} Z\). This is a statement on every remaining even target.

For clarity, (2) comes from the three rows \((c,K,A)=(2,2(1+f),f/2),(2(1+f),2,f/2),(4,1+f,f/4)\) in AE1 (11). An interior strip exists precisely when \(B>c+K+6A\). The last row estimates a regular sum before squaring. Montgomery's bulk density adds \(B>5+5f/2\). The real-zero square term has a constant margin when \(r^*\nmid n\), and the completion error is \(O_\epsilon(Z^{1+\epsilon}(n,r)/P_c)\). In the other branch the retained bounded-height conductors divide \(Ln\) for a fixed \(L\). Each excluded lcm \(D>Z^g\) thus discards a progression of spacing \(D/(D,L)\ge D/L\). These pointwise statements precede Bessel's inequality in AE1, which is why they can be applied to a different output interval. The effective real gap and the two central-branch inputs are derived from the following primary results. [Jutila, Theorems 1–2 and §§5–6](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Thorner–Zaman, Lemma 2.3 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4) · [Pintz I, (1.22), Theorem 1, (7.7) and §§10–11](https://arxiv.org/pdf/1804.05561) · [Maynard, published-version manuscript, Proposition 3.5 and §§5–7](https://ora.ox.ac.uk/objects/uuid%3Af34a2af4-c36d-4f9b-bad7-016a7a989203/files/m22685a8edf2e5142a452f7a8fd0f6ea3)

Each progression of spacing \(d\) through zero contributes exactly \(\lfloor(X+H)/d\rfloor-\lfloor X/d\rfloor\le H/d+1\). The gcd discard costs \(O_\epsilon(X^\epsilon(HP_c^{-1/2}+1))\) by summing over divisors of \(r\). The large-\(r\) multiples cost \(24H Z^{-g}+1\). The lcm discards cost \(O_{B,f}(HZ^{-g}+1)\). No estimate for the distribution of exceptions inside a progression enters.

On the original complement, Vaughan's bound and Bessel give total square energy \(O_\epsilon(Z^{3-w+\epsilon})\), with the additional loss \(e_P\) in the second branch. On the small-\(r\) branch the square of the forced coefficient is \(\gg Z^{2-g}/\log^2 Z\), so the worst count from energy is \(O_\epsilon(X^{1-w+g+\epsilon})\). In the no-close branch choose \(e_P<g\). A proper prime power in either slot contributes \(O(\sqrt Z\log^3 Z)\) at each target, since fixing that power fixes its partner. The bound also follows by replacing smooth prime-power sums by prime-only sums on any arcs using Cauchy–Schwarz and Parseval, at a cost \(O(Z^{3/4}\log^C Z)\) in a coefficient. Both errors fit the small-\(r\) gap. [Montgomery–Vaughan, §3](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz II, (2.2)–(2.6)](https://arxiv.org/pdf/1804.09084)

Collecting terms gives \(d<g,\ d<w-g-(1-\theta)\), under \(4w+5g<1,\ 5w+5g/2<1,\ 2g\le w\). Larger \(f\) cannot improve this envelope, since replacing \(f>1/2\) by \(1/2\) relaxes (2), improves the small-conductor energy and preserves or improves the smaller of the arithmetic savings \(fw,(1-f)w,w/2\). Eliminating \(w,g\) gives \(d<D_F\). Conversely for \(0<d<D_F\), put \(g=(d+D_F)/2,\ w=1-\theta+2g\). All inequalities are strict where required. This proves Theorem 1 including the optimization. The endpoint \(4/5\) is approached as \(f\downarrow0,\ B\downarrow5\).

## 2. Which frequencies move to the major arcs

For integer \(P,Q_0\ge1\), put
\[
 {\cal M}(P,Q_0)=\bigcup_{q\le P}\bigcup_{a\bmod q}^{*}
   \{\alpha:\|\alpha-a/q\|\le1/(qQ_0)\},\qquad {\cal m}=\mathbb T\setminus{\cal M}.
\]
Distinct fractions on the circle have distance at least \(1/(qq')\), and the radii sum to \((q+q')/(qq'Q_0)\). Thus \(2P<Q_0\) suffices for strict disjointness. For every frequency a reduced \(a/q,\ 1\le q\le Q_0\) gives \(\|\alpha-a/q\|\le1/(qQ_0)\). For example, bracket \(\alpha\) by Farey neighbors \(a/b,c/d\) of order \(Q_0\). The mediant has distances \(1/[b(b+d)]\) and \(1/[d(b+d)]\), with \(b+d>Q_0\). On the complement \(q>P\), and the error is at most \(q^{-2}\). These statements include the wrapped arc at zero and its boundary.

The detector in AE2 Proposition 2 placed the rescaled ordinates of a zeta zero of height \(T\le Y^{1/3}\) in a frequency band with \(|\alpha|\le2T/Y\). If \(Y/Q_0\ge 2Y^{1/3}\), the entire band belongs to the zero arc. Its lower bound is then unavailable on the clipped complement. This removes that particular zero-free-strip implication. A different pitfall remains for an **unclipped** integral. At \(\alpha=2/Q_0\) assume \(P=o(Q_0)\) and \(Q_0\le Y\). The center lies in the complement, but when \(H=o(Q_0)\) the \(1/(2H)\) interval contains \([0,1/(16Y)]\). The real part of \(\sum_{Y<p\le2Y}\log p\,e(p\beta)\) on this segment is \(\gg Y\) by elementary phase comparison and the prime number theorem. Its integral of the square is \(\gg Y\). This rules out the proposed center-only estimate at \(Q_0=Y^{3/5-o(1)}\), \(H=Y^{1/3+o(1)}\). [AE2, Propositions 1–2, with the detector interval derived there](../wave11_1plus1_powersaving_short/THEOREMS.md) · [Thorner–Zaman, Theorem 4.2](https://arxiv.org/pdf/2208.11123v4)

For \(P=Y^\pi,\ 0<\pi<2/5,\ Q_0\le Y^{3/5}\), Vaughan's three terms \(Yq^{-1/2}+Y^{4/5}+(Yq)^{1/2}\) are \(O(YP^{-1/2})\) on a minor approximation. Squaring and integrating over a window gives only \(O(Y^2P^{-1}H^{-1}\log^8 Y)\). The next section uses the additional averaging over starting points.

## 3. The short-window mean square

Write \(F_I(\alpha)=\sum_{p\in I}\log p\,e(p\alpha)\), where \(I\subset[N,2N]\) is any interval. The sliding-window identity gives, for \(h\ge1\),
\[
 \int_{|\beta-\alpha|\le1/(2h)}|F_I(\beta)|^2\,d\beta
 \ll h^{-2}\int_{\mathbb R}\left|\sum_{t<n\le t+h}a_n e(n\alpha)\right|^2dt .       \tag{3}
\]
Here \(a_n=\log p\) on the selected primes and zero elsewhere, or any other finite coefficients with their own Fourier polynomial on the left. In fact the Fourier transform in \(t\) of the moving sum is the polynomial times the transform of a length-\(h\) interval. Its modulus multiplier on this band is \(|\sin(\pi h\xi)/(\pi\xi)|\ge2h/\pi\). Plancherel proves (3).

**Lemma 3 (Mikawa).** For \(|\alpha-a/q|\le q^{-2},\ (a,q)=1,\ 1\le h\le N/2\), the left side of (3) is at most
\[
 \ll (\log(2N))^C N\left(N^{1/3}/h+q^{-1/2}+(q/h)^{1/2}
                          +N^{-1/1000}+h/N\right)+O(N^{1/2}\log^3(2N)).     \tag{4}
\]
Mikawa's Lemma 5 bounds the physical integral over \(N\le t\le2N\) with unrestricted \(\Lambda\) by \((\log N)^F\{hN(N^{1/3}+h q^{-1/2}+(hq)^{1/2})+h^2N^{1-\varepsilon}+h^3\}\). Page 29 chooses \(v=N^{2\varepsilon}\) with \(0<\varepsilon<1/200\), so \(1/1000\) is admissible. Pages 24–29 use divisor bounds, geometric sums and Heath-Brown's identity, all effective. To restrict to \(I\), keep interior starts as a subset of this nonnegative integral and charge the two endpoint strips \(O(h^3\log^2 N)\). This also covers intervals shorter than \(h\). Apply (3) first to the restricted \(\Lambda\). Removing higher powers then costs \(O(N^{1/2}\log^3 N)\) in the frequency integral by Parseval and \(|a+b|^2\le2(|a|^2+|b|^2)\). Bounded-variation smooth weights follow by integration of interval cutoffs and the triangle inequality in \(L^2\). [Mikawa, *On prime twins*, Lemma 5, p. 23 and proof pp. 24–29, original scan](https://tsukuba.repo.nii.ac.jp/record/15921/files/2.pdf#page=5)

**An elementary Vaughan alternative.** Here is a direct estimate without Lemma 3, useful when \(h\) exceeds \(N^{1/2}\). Take \(U=V=N^{2\pi}\), \(0<\pi<1/16\), and write \(\Lambda=\mu_{\le U}*\log-\mu_{\le U}*1*\Lambda_{\le V}+\Lambda_{\le V}+(\mu_{>U}*1)*\Lambda_{>V}\). This follows by expanding \(\log=1*\Lambda,\ \mu*1=\mathbf1_{\{1\}}\). The third term vanishes on the block for large \(N\). Suppress factors \(O_\epsilon(N^\epsilon)\), allowing finite changes of \(\epsilon\). The divisor bound here is effective by splitting prime factors at \(2^{O(1/\epsilon)}\).

For Type I group by \(d\le UV\), obtaining coefficients \(\ll_\epsilon N^\epsilon\). Geometric summation (and partial summation for the log) bounds the moving sum by \(O_\epsilon(N^\epsilon(h/q+UV+q))\) by summing \(\min(h/d+1,1/(2\|d\alpha\|))\) over \(d\le UV\). In each block of length \(\lfloor q/2\rfloor\) the points have spacing \(\ge1/(2q)\). All except a closest point cost \(O(q\log(2q))\) per block. In the initial block nonzero \(d\le q/2\) have distance at least \(1/(2q)\) from zero as well. The closest terms in the remaining blocks cost \(O((h/q)\log(2N)+UV/q+1)\). The cases \(q=1,2\) follow by the trivial summation. This proves the assertion uniformly over both endpoints.

In a Type II dyadic rectangle write \(m\asymp M,\ n\asymp L,\ M\le L,\ ML\asymp N,\ M\gg\min(U,V)\). Both coefficient sequences are \(O_\epsilon(N^\epsilon)\). Apply Cauchy in \(m\) before integrating over all \(t\). For the diagonal \(n=n'\) the bound is \(O_\epsilon(N^{1+\epsilon}Mh)\). For \(n'=n+k,\ 1\le k\ll h/M\), the overlap of the intervals for \(t\) has length \((h-mk)_+\). Requiring both products to lie in \(I\) restricts \(m\) to an interval. Partial summation in \(m\) gives \(O(h\min(M,\|k\alpha\|^{-1}))\) for this sum of weighted phases. The Cauchy factor \(M\) and the number \(O(L)\) of choices of \(n\) cost \(O(N^{1+\epsilon})\) together. The same spacing argument, allowing one term of size \(M\) in every block, gives a total
\[
 \ll_\epsilon N^{1+\epsilon}h\,(M+h/q+h/M+q).
\]
Summing the logarithmically many rectangles by Cauchy and dividing by \(h^2\) gives for the frequency integral
\[
 \ll_\epsilon N^{1+\epsilon}
 \left((1/q+N^{4\pi}/h+q/h)^2+q^{-1}+N^{-2\pi}+\sqrt N/h+q/h\right)
   +O(N^{1/2}\log^3 N).                                                \tag{5}
\]
In particular if \(N^\pi<q\le Q_0\le hN^{-\pi},\ h\ge N^{1/2+\pi}\), then (5) is \(O_\epsilon(N^{1-\pi+\epsilon})\). Dyadic constants and integer parts are absorbed by the arbitrary \(\epsilon\).

For either estimate let \(m'\) be **any** measurable subset of \({\cal m}\), and \(G\) another prime polynomial. With \(r_{m'}(n)=\int_{m'} F G\, e(-n\alpha)d\alpha\),
\[
 \sum_{X<n\le X+H}|r_{m'}(n)|^2
 \ll H\|G\|_2^2\sup_{\alpha\in m'}\int_{\substack{\beta\in m'\\
                  \|\alpha-\beta\|\le1/(2H)}} |F(\beta)|^2\,d\beta.       \tag{6}
\]
Indeed majorize the indicator of the output window by a constant multiple of \(\operatorname{sinc}^2((n-X-H/2)/(2H))\), with \(\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)\). Poisson summation yields a kernel of modulus \(O(H)\) supported in the indicated frequency neighborhood on the circle. Symmetrize and use \(2|F_\alpha G_\alpha F_\beta G_\beta|\le |F_\alpha G_\beta|^2+|F_\beta G_\alpha|^2\). Thus (6) applies separately to each subset, including a difference of arc systems. With \(Y=X^y,\ h\le H\), a short slot on \([Y,2Y]\) and a long slot on a reflected interval of length \(O(Y)\) (when \(H\le Y\)), \(\|G\|_2^2\ll Y\log^2 X\). Equation (4) supplies the requested \(HY^2P^{-c}\) bound whenever its five displayed ratios save a power of \(P\). In particular one can take \(H=Y^{1/3+\eta}, Q_0\le HY^{-\eta/2}, P\le Y^{\min(\eta/4,1/2000)}\) for \(0<\eta<1/10\), with any \(c<1/2\). These are genuine two-scale **minor** estimates. [Matomäki–Radziwiłł–Tao, Proposition 3.1 (54)](https://arxiv.org/pdf/1707.01315v3#page=32)



## 4. A log-free density estimate with a linear exceptional-zero factor

Let \(Q,T\ge3\), \(d\le Q\) range over primitive conductors, \(u=1-\Re\rho\), \(|\Im\rho|\le T\). Suppose the real primitive conductor \(r\le Q\) has a real zero \(\beta_1\), and \(\Delta=(1-\beta_1)\log(QT)\) is sufficiently small. Omit this one zero and count all others with multiplicity in \(N'(v)=\#\{u\le v\}\).

**Proposition 4.** Uniformly for \(0<v\le1/1000\),
\[
 N'(v)\ll_{\rm eff}\Delta\,(Q^{4.20}T^{2.29})^v,\qquad
 N'(v)>0\ \Longrightarrow\ \Delta (Q^{1.90}T^{0.77})^v\gg_{\rm eff}1.       \tag{7}
\]
Alternatively, for every sufficiently small fixed \(\epsilon>0\), on a sufficiently thin effective strip \(0<v\le v_\epsilon\),
\[
           N'(v)\ll_{\epsilon,\rm eff}\Delta\,(Q^2T)^{(189/88+\epsilon)v}. \tag{8}
\]
The rational \(189/88\) is the optimum of the two displayed Pintz density envelopes combined with his repulsion bound in the limit \(v\downarrow0\). This is a derived joint constant. A literature-wide best constant is not known from these sources.

**Proof.** Thorner–Zaman's zero-free region for the enclosing joint cutoff \(\max(Q,T)\) ensures \(1-\beta_1<u\) for every retained zero when \(\Delta\) is sufficiently small. Their effective bound \(1-\beta_1\ge100/(\sqrt r\log^2r)\) for the exceptional conductor ensures the large-\(r\) threshold in what follows, effectively. If \(r\) stays bounded, small \(\Delta\) and sufficiently large \(QT\) are incompatible. For each other zero, let \(k=\operatorname{cond}(\chi_r\chi_d)\le rd\). Pintz's Theorem 4, (2.26)–(2.27), with
\[
 V=(r^2d k(|\gamma|+2)^2)^{3/8}\ll Q^{15/8}T^{3/4},
\]
gives \(1-\beta_1\gg_e(1-6u)V^{-(1+e)u/(1-6u)}/\log V\), including a different zero of the same character and the principal character. Take a sufficiently small \(e\le1/1000\). On \(u\le1/1000\), the two exponent coefficients are \(<1.90,0.77\). Replacing \(u\) by \(v\ge u\) gives the support implication in (7).

Pintz's Corollary 1 (2.10) bounds the ordinary family count on this strip by \(O((Q^{2.30}T^{1.52})^v)\). Indeed its exponents before slack are \((3+e)(3-4v)/(4(1-4v)(1-2v))\) and \((3+e)/(2(1-4v))\). They increase to values strictly below these cutoffs at \(v=1/1000\). Even when starting with distinct pairs in his Theorem 1, his Lemma 1, (3.9)–(3.10), bounds each multiplicity by \(O(1+v\log(QT))\), absorbed using an arbitrarily small part of the strict exponent margins. Multiply by the lower bound for \(1\) supplied by the support implication for a nonempty strip. An empty strip satisfies the same upper bound. This proves (7).

For (8) write \(z=\log Q/\log(Q^2T)\in[0,1/2]\). In units of \(\log(Q^2T)\) the limiting count coefficients in (2.10) and Theorem 2 (2.12), with \(M=Q,\ K=Q^2\), are \(3/2-3z/4\) and \(3/4+2z\). The additional repulsion coefficient is \(3/4+3z/8\). Their lower envelope plus the latter coefficient attains its maximum at \(z=3/11\), with value \(189/88\). The further option (2.13) contributes the limiting ordinary coefficient \(6z\), which exceeds the active one at that vertex. Choose \(e\) sufficiently small, then \(v_\epsilon<e^3\) sufficiently small. Compactness of the two affine pieces, or just their endpoints, pays all slack and multiplicities. Pintz's density proof in §3 uses effective character-sum bounds, Ford's explicit Hurwitz-zeta bound (3.4), local zero counts and Halász's inequality. In §4 his (4.20) bounds \(B/(1-\beta_1)\) below using the positive first summand, before division in (4.21). The principal/same-character cases (4.25)–(4.29) use the effective low-height repulsion or the indicated positive-series bound. The denominator \(1-6u\) is uniformly positive here. No lower bound of Siegel type for \(L(1,\chi_r)\) is used. [Pintz, *Some new density theorems for Dirichlet L-functions*, (2.9)–(2.13), Theorem 4 pp. 5, 17–18, and §§3–4](https://arxiv.org/pdf/1804.05552) · [Thorner–Zaman, Lemma 2.3 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4)

For \(Q=X^\lambda,T=X^t\), put \(A=4.20\lambda+2.29t,\ K=1.90\lambda+0.77t\). If \(A<1\), freezing the cumulative count at \(v_0=1/1000\) beyond that endpoint and integrating \(X^{-u}=\int_u^\infty (\log X)X^{-v}dv\) gives
\[
 \sum_{u\le v_0}' X^{-u}
 \ll_{\rm eff} \frac{\Delta}{1-A}
       \left(\frac{\Delta}{c_0}\right)^{(1-A)/K}.                       \tag{9}
\]
The lower integration limit is \(\log(c_0/\Delta)/(K\log X)\). If it exceeds \(v_0\) the sum is empty. Thus the sum is \(o(\Delta)\) as the permitted upper bound for \(\Delta\) tends to zero, uniformly in the scale. The corresponding argument without the prefactor gives only the power \((1-A)/K\), which exceeds 1 exactly when \(A+K<1\). With \(A=K=ct\) these two tests are \(2ct<1\) and \(ct<1\), respectively. For example \(t=13/30,\lambda=10^{-7}\) passes (9) but fails the decoupled test with \(c=2\). Finite rounding or a constant factor in a cutoff can be absorbed by strict slack. The signed outer-arc proof below uses an \(L^2\) estimate and hence admits still larger ordinate heights.

A height-dominant near-one strip admits an even smaller directional cost. In Pintz (2.17) choose any sufficiently small fixed \(e\le1/1000\), restrict \(v<e^3\), and absorb multiplicities with a part of the slack. Multiplication by the same repulsion bound gives \(N'(v)\ll_e\Delta(Q^{8}T^{0.78})^v\), since the ordinary coefficients are \(6(1+e)\) and \(2e(1+e)\). Thus \(t=0.82,\lambda=10^{-7}\) also permits (9) with \(A=8\lambda+0.78t\) on this thinner strip. This calculation concerns zeros close to one. Its strip width depends on \(e\). [Pintz, Corollary 2 (2.17) and Theorem 4](https://arxiv.org/pdf/1804.05552)

Gallagher's Theorem 6, (24), p. 335, gives the ordinary joint density bound. Bombieri's Theorem 14 (p. 40) gives an effectively computable absolute exponent and a linear factor at a *joint* height and conductor limit. His numerical remark concerns its ordinary density part. Motohashi's theorem on p. 164 is a prime number theorem in progressions with a linear factor, and p. 165 describes its sieve proof without a zero-density argument. It supplies no displayed \(c=2+\epsilon\) of the requested hybrid form. Thorner–Zaman Theorem 1.2 gives an explicit repelled estimate with exponent 170 on its joint parameter. Choosing that parameter below the ordinate height would omit zeros. [Gallagher, *Invent. Math.* 11 (1970), p. 335](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0011/LOG_0035.pdf#page=8) · [Bombieri, *Le grand crible*, Theorem 14, p. 40](https://smf4.emath.fr/system/files/filepdf/AST_1987__18__1_0.pdf#page=41) · [Motohashi, *Invent. Math.* 44 (1978), 163–178, Göttingen original, pp. 164–165](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0044/LOG_0016.pdf#page=3) · [Thorner–Zaman, (1.2) and Theorem 1.2](https://arxiv.org/pdf/2208.11123v4)

## 5. Extending the native-scale central arcs

This section estimates the Fourier coefficient created by extending a central arc. Its sign and the native length of **both** summands matter. Use \(L\) for the scale of the prime sum, either \(Z\) or \(W\) of §1. Fix \(\kappa=10^{-6}, v_0=10^{-3}\), \(P=\lfloor L^\lambda\rfloor,\ 0<\lambda\le1/24000\). Suppose a central dissection has \(|\xi|\le P_c/(qL), q\le P_c\), with \(L^{1/6-1/300}\ll P_c\ll L^{1/6}\). Here \(P_c\) denotes either actual central cutoff. Let \(Q_0\ge cL^{13/40}\), \(L/Q_0\le C L^{27/40}\). Let \({\cal A}={\cal M}(P,Q_0)\setminus{\cal C}\), where \({\cal C}\) is this central dissection.

**Lemma 5.** For the fixed smooth sum in §1 the Fourier coefficients of \(S^2\mathbf1_{\cal A}\) are \(O_{\rm eff}(L^{1-1/40000})\), uniformly in the target. For a sharp interval in \([1,L]\) they are \(O_{\rm eff}(L^{1-\kappa/2}\log^C L+L^{1-1/40000})\). Both assertions hold for prime weights and for von Mangoldt weights. The constants may depend on the fixed weight and the absolute constants in the cutoff inequalities.

**Geometry and smoothing.** A small wide arc cannot meet a distinct central arc since \(q'/Q_0+qP_c/L<1\) for \(q'\le P_c,\ q\le P\). The small centers themselves are disjoint. Each added arc consists of at most two intervals in \(\nu=L\xi\) with \(L^{3/20}\le|\nu|\le C L^{27/40}\) for sufficiently large \(L\). Empty intervals are harmless. For a sharp cutoff replace its indicator by a smooth \(v(x)\), \(x=m/L\), supported in \([L^{-\kappa},1]\), \(0\le v\le1,\ |v^{(j)}|\ll_j L^{j\kappa}\). For example convolve an interior subinterval with a nonnegative fixed bump of radius \(L^{-\kappa}/4\), after removing the segment below \(2L^{-\kappa}\). This changes \(O(L^{1-\kappa}+1)\) coefficients of size \(\ll\log L\). Parseval and Cauchy–Schwarz bound the change of a Fourier coefficient of the square on any measurable subset by \(O(L^{1-\kappa/2}\log^2 L)\). A fixed compactly supported smooth weight already meets these bounds. The same argument with prime powers alone costs \(O(L^{3/4}\log^C L)\).

**Character expansion.** On each interval write the unit-residue sum by character orthogonality, then induce to primitive characters. The coefficient of each character has magnitude at most 1, from \(\varphi(q)^{-1}|\sum_{a\bmod q}^*\chi(a)e(ba/q)|\le1\). Removing nonunit prime powers and missing Euler factors costs \(O(q\log^2 L)\) pointwise including the character sum. Replacing the product using \(|S|\ll L\log L\) and total wide measure \(\ll P/Q_0\) costs \(O(L^{27/40}P^2\log^C L)\) in one Fourier coefficient. There are at most \(O(P^4)\) character pairs counted with their rational centers.

For each primitive character use scaled transforms
\[
 M_\rho(\nu)=L^{-u+i\gamma}\int v(x)x^{-u+i\gamma}e(\nu x)\,dx,
 \qquad \rho=1-u+i\gamma.
\]
In the expansion of \(L^{-1}\sum_m\Lambda(m)\chi(m)v(m/L)e(\nu m/L)\), the pole has coefficient \(+1\), each nontrivial zero coefficient \(-1\). Truncate at \(T=L^{7/10}\). Here are error details for the expanding frequency range. Apply Mellin inversion to \(-L'/L(s,\chi)\) (the logarithmic derivative of the Dirichlet function), shift from 2 to \(-7/2\), and take heights tending to infinity between zeros. The effective unit-interval count is \(O(\log(q(2+|t|)))\), by the functional equation and the usual argument principle, also given by Thorner–Zaman Lemma 2.8. Intermediate horizontal lines may be chosen at distance \(\gg1/\log(q(2+|t|))\) from zero ordinates. The local logarithmic-derivative expansion and the decay of the smooth transform make their integrals tend to zero. On the left line the functional equation, Stirling and the absolutely convergent reflected series give \(O(\log(q(2+|t|)))\). Twice integrating the weight in \(\log x\) bounds its Mellin transform there by \(O(L^{10\kappa}(1+|\nu|)^2(1+|t|)^{-2})\). The normalized line integral is \(O(L^{-9/2+10\kappa}(1+|\nu|)^2\log L)\). The finitely many trivial zero terms are \(O(L^{-1+6\kappa})\) after normalization. For \(|\gamma|>T\), the derivative of \(\gamma\log x+2\pi\nu x\) in \(\log x\) has size at least \(|\gamma|/2\). Integration by parts four times gives \(O(L^{10\kappa}|\gamma|^{-4})\) per normalized mode. Indeed all higher derivatives of the phase are \(O(|\nu|x)\) and the first four derivatives of the amplitude cost at most \(L^{6\kappa}\) in \(L^1(d\log x)\). Sum in unit bins. Even after multiplying by the square root of the frequency length, the resulting errors have \(L^2(d\nu)\) norm \(O(L^{-1/2})\) on these intervals. This argument is uniform in primitive characters, including the principal one. [Thorner–Zaman, Lemmas 2.8–2.9 and §2](https://arxiv.org/pdf/2208.11123v4) · [Pintz I, (4.16) and Lemmas 4.15–4.16](https://arxiv.org/pdf/1804.05561)

**Zeros away from 1.** Let \(B_\chi\) be the sum of the transforms with \(u>v_0\), and \(D_\chi\) the sum over any subset of all retained transforms with coefficients of modulus \(\le1\) (it may include the pole). Over the whole \(\nu\)-line, Plancherel bounds the squared norm of such a sum by
\[
        \ll L^{6\kappa}\log^C L\sum_{\rho} L^{-2u}.                         \tag{10}
\]
To see this, the Gram integral after Plancherel is \(\int v(x)^2x^{-u-u'}e^{i(\gamma-\gamma')\log x}dx\) times the exterior factors. In log coordinates two integrations by parts and the support and derivative bounds give \(O(L^{6\kappa}(1+|\gamma-\gamma'|)^{-2})\), for \(0\le u,u'\le1\). The sum of this kernel along each row, without \(L^{6\kappa}\), is \(O(\log^C L)\) by the unit-interval count for one character. Apply \(2ab\le a^2+b^2\) to the exterior absolute values. This is the step that uses the native scale.

For \(v\le1/5\), the cumulative family count is \(O(L^{av})\), \(a=(2.01)(7/10+2\lambda)<1.41\), by Jutila (1.8). For \(1/5\le v\le1/2\), Montgomery's estimate \((P^2T)^{3v/(1+v)}\log^9(2PT)\) gives coefficient \(b=(5/2)(7/10+2\lambda)<1.76\). For \(v>1/2\) the total number is \(O(P^2T\log^C L)\). In each of the first two regions integrate the count against \(L^{-2u}\), freezing at the upper endpoint. On \(u>v_0\) this gives
\[
 \sum_\rho L^{-2u}\ll \log^C L
   \{ L^{-(2-a)v_0}+L^{-(2-b)/5}+P^2T/L\}.
\]
For the unrestricted sum include \(O(\log^C L)\) from \(0\le u\le v_0\). These family bounds dominate the sum for each character. Consequently \(\|B_\chi\|_2\,\|D_\psi\|_2\ll L^{-1/5000}\), also if the two characters coincide. Indeed \((2-a)v_0/2-12\kappa>1/5000\) with strict room for the logarithms. In each product this treats all terms involving at least one bulk zero by Cauchy–Schwarz, after partitioning the product into two such products and one near-near product. [Jutila, Theorem 1 (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Pintz I, Lemma 4.16](https://arxiv.org/pdf/1804.05561)

**Pairs near 1.** Each character has \(O(L^{av_0}+1)\) remaining slots. Regard the pole as \((u,\gamma)=(0,0)\). For any of the added intervals \(I_\nu\) we estimate
\[
 \int_{I_\nu} M_{\rho_1}(\nu)M_{\rho_2}(\nu)e(-n\nu/L)\,d\nu.           \tag{11}
\]
If both ordinates have magnitude at most \(L^{1/16}\), direct integration by parts four times in \(x\) against \(e(\nu x)\) gives \(|M_\rho(\nu)|\ll L^{10\kappa}(1+|\gamma|)^4|\nu|^{-4}\). Integrating the product against \(d\nu\) for \(|\nu|\ge L^{3/20}\) gives \(O(L^{20\kappa+1/2-21/20})\).

Otherwise let \(K=\max|\gamma_i|\ge L^{1/16}\). Convolve the two physical transforms by fixing \(b=x_1+x_2\). The phase in \(x=x_1\) is \(\phi(x)=\gamma_1\log x+\gamma_2\log(b-x)\). The remaining amplitude has supremum plus total variation \(O(L^{6\kappa})\) on the supporting interval, uniformly in \(b\). For ordinates of the same sign (including zero), \(|\phi''|\ge K\) since both arguments are \(\le1\). For opposite signs \(|\phi'|\ge K\), and \(\phi'\) is monotone on at most two subintervals, since \(\phi''=0\) has at most one solution there. The elementary first and second derivative tests bound this convolution by \(O(L^{6\kappa}K^{-1/2})\). The second derivative test follows by discarding \(|\phi'|\le\sqrt K\), of length at most \(2/\sqrt K\), and integrating by parts on the two monotone pieces. Exterior weights \(L^{-u_i}\le1\). The inverse transform of the sharp interval in (11) has modulus \(\le\min(|I_\nu|,1/(\pi|b-n/L|))\). Its integral over \(0\le b\le2\) is \(O(\log L)\), uniformly in \(n\). This proves a bound \(O(L^{6\kappa-1/32}\log L)\) per pair. It applies to incomplete frequency intervals, which is essential at the edges. After summing the pairs the saving exceeds \(1/50\).

Return to unscaled coefficients (\(L^2\) from the prime transforms, \(L^{-1}\) from \(d\xi\)). The weaker bulk saving is \(1/5000\), and \(1/5000-4\lambda>1/40000\). The truncation and induction errors fit that margin. This proves Lemma 5.


## 6. Proof of Theorem 2

For any \(0<d<D_W(\theta)\) set \(g=(d+D_W)/2,\ \lambda=4g,\ s=2g,\ w=1/6,\ f=g/w\). Thus \(\lambda<1/24000,\ 1/3+s<\theta,\ d<g\), and (2) holds. For the printed rate take \(d=d_W\). Apply §1 on \(Z/2<n\le Z\) and use its selected polynomial of native length \(L\in\{Z,2Z\}\). In the second branch choose \(e_P<\min(g,1/300)\). Define
\[
 h=\lfloor L^{1/3+s}\rfloor,\quad Q_0=\lfloor L^{13/40}\rfloor,\quad
 P=\lfloor L^\lambda\rfloor,\quad \tau_s=27/40 .
\]
Here \(h\le H,\ 2P<Q_0,\ PQ_0=o(L)\) eventually. The major arcs for the computation are \({\cal C}\cup{\cal M}(P,Q_0)\). Lemma 5 applies, including both signs of the added frequencies. Its error is \(o(L\Delta)\) on the small-conductor branch, since \(\Delta\gg L^{-\lambda/8}/\log L\). The close-zero branch uses a fixed smooth weight and \(1/40000>\lambda/8\). The sharp branch requires \(o(L)\), which absorbs the \(O(L^{1-\kappa/2}\log^C L)\) smoothing cost. All central lower bounds from §1 survive after reducing their constants. Use prime-only weights on both summands. The proper-power replacement error of §5 fits these same gaps.

For \(\alpha\) on the wide complement choose the Dirichlet approximation of §2. In the small-slot polynomial employ dyadic subintervals of \([1,L]\). The combined part below \(L^{1-\lambda}\) contributes \(O(L^{1-\lambda}\log^2 L)\) to any local frequency integral by Parseval. Above this cutoff we have \(N\gg L^{1-\lambda}\) and \(N\le L\). In (4) the respective saving powers of \(L\) are at least \(s,\lambda/2,(1/3+s-13/40)/2,(1-\lambda)/1000,1-\lambda-1/3-s\), up to absolute factors. The prime-power term also fits. Bounded variation of the original cutoff and a Cauchy sum over \(O(\log L)\) intervals cost only logarithms. Thus for any \(m'\subset{\cal m}\), using \(1/H\le1/h\),
\[
 \sup_{\alpha\in m'}\int_{m'\cap\{\|\beta-\alpha\|\le1/(2H)\}}
        |S(\beta)|^2d\beta\ll L^{1-\lambda/2}\log^C L,\qquad
 \sum_{X<n\le X+H}|r_{m'}(n)|^2\ll H L^{2-\lambda/2}\log^{C'}L.          \tag{12}
\]
Take \(m'=\mathbb T\setminus({\cal C}\cup{\cal M})\). An even exception remaining after the progression discards has total weighted coefficient zero. It forces a minor coefficient of size \(\gg L\Delta\) on the small-\(r\) branch or \(\gg L\) on either constant-margin branch. By (12) the energy cost is \(O_\epsilon(HX^{-\lambda/2+g+\epsilon})\) in the first case and \(O_\epsilon(HX^{-\lambda/2+\epsilon})\) in the others. The gcd discard costs \(O_\epsilon(X^\epsilon(HX^{-w/2}+1))\), the large-conductor discard \(O(HX^{-g}+1)\), and the no-close discard \(O_{f}(HX^{-g}+1)\). Here both principal costs save \(g>d\). This proves (1) and the asserted open range. Conversely this numerical budget requires \(d<g,\ d<\lambda/2-g,\ d<s-g,\ \lambda\le1/24000,\ s<\theta-1/3\). Eliminating \(g,\lambda,s\) gives precisely \(d<D_W\). This optimality concerns the stated budget and cap. Each starting point follows by strict power comparisons and effective inputs.

**The elementary range and the choice of width.** With \(Q_0=\lfloor L^{13/40}\rfloor\), (5) gives a larger modulus saving when \(\theta>1/2\). For \(0<d<D_V(\theta)\), put \(g=(d+D_V)/2,\ \lambda=2g,\ f=6g,\ h=\lfloor L^{1/2+\lambda}\rfloor\). Then \(h\le H\), \(\lambda<1/24000\), \(q/h\ll L^{-\lambda}\), and \(\sqrt N/h\ll L^{-\lambda}\) throughout the retained dyadic blocks \(N\gg L^{1-\lambda}\). Use \(\pi=\lambda\) in (5). The Type I term and \(N^{-2\pi}\) also fit \(O(L^{-\lambda})\). Parseval for the initial portion and (6) now give \(O_\epsilon(HL^{2-\lambda+\epsilon})\). The small-conductor count saves \(\lambda-g=g>d\), and the large-conductor progression saves \(g\). The fixed smooth annulus error fits the smaller main term because \(1/40000>\lambda/4\). This proves the assertion about \(D_V\).

More generally fix \(13/40\le b\le3/5\) and take \(Q_0=\lfloor L^b\rfloor\). The two sufficient rate suprema from this proof are
\[
 \min\{(\theta-1/3)/2,(\theta-b)/4,1/96000\},\qquad
 \min\{(\theta-1/2)/2,(\theta-b)/2,1/48000\},                         \tag{13}
\]
respectively, whenever positive. Indeed choose \(g\) strictly between the desired rate and the corresponding minimum, and set \(\lambda=4g\) or \(2g\), respectively. For (4) choose the physical length exponent \(\sigma\) strictly between \(\max(1/3+2g,b+4g)\) and \(\min(\theta,7/10)\). For (5) use \(\max(1/2+2g,b+2g)\) as the lower endpoint. The displayed inequalities guarantee both intervals are nonempty. In both cases every local term then saves at least \(2g\) before arbitrarily small logarithmic losses. The annulus is a subset of the ranges in Lemma 5 with the same lower edge at each center. This proves (13), including the proposed \(\tau_s=2/5+\varepsilon\) for small fixed \(\varepsilon>0\). The obstruction in §2 concerns unclipped center-only estimates when \(H\ll Q_0\). The optimized width \(b=13/40\) makes the \(q/h\) restriction harmless for the two main rates.

There is also a conclusion for the specified wide arcs alone. The removed portion \({\cal C}\setminus{\cal M}\) lies in \({\cal m}\), so apply (12) afresh with that subset. Chebyshev's inequality at half the corresponding union-arc lower bound charges at most the same energy count above. Off these additional targets the Fourier coefficient on \({\cal M}\) itself has the indicated positive lower bound. This explains why a lower bound on *every* retained target on \({\cal M}\) was unnecessary.

## 7. What the two-scale calculation establishes

For \(Y=X^y\), Lemma 3 and (6) allow the target exponent \(\theta>y/3\) for small enough moduli and \(Q_0\le HX^{-\eta}\) with fixed \(\eta>0\). A zero in a prime sum supported near \(X\), with length \(Y\), has phase derivative \(\gamma/(2\pi x)+\xi\). Near the center it already needs ordinates of size \(X/Y\). At the outside of the \(q=1\) arc, \(|\xi|=1/Q_0\), and stationary ordinates there have magnitude \(\asymp X/Q_0\). The two relevant lower exponents for the long slot are therefore \(1-y\) and \(1-\theta\) (the latter has extra positive slack in (4)).

The near-zero calculation really does work at a proposed *central* height, including the full real-zero factor. For example take \(\theta=19/100,\ y=341/600,\ t=173/400,\ Q=X^{10^{-7}},\ T=X^t\). Then \(1-y<t<13/30\) and \(y/3<\theta\). Equations (7)–(9) give \(o(\Delta)\) on \(u\le1/1000\). On \(1/1000<u\le1/5\), Jutila gives cumulative slope \((2.01)(2\lambda+t)<0.88\). On \(1/5<u<1/2\), Theorem 1.2 of Chen–Gupta–Li v2 applies at each \(d\le Q<T\), since \(d\) is \(T\)-smooth. Summing over moduli costs \(Q\), giving \(O_\epsilon(X^{\lambda+\epsilon+(30/13)(t+\lambda)v})\) at \(v=1-\sigma\). At \(v=1/5\) the exponent margin against \(X^{-v}\) already exceeds \(1/4000\), and increases thereafter. The remaining zeros cost \(O(X^{2\lambda+t-1/2}\log^C X)\). Partial summation as in §4 shows all three ranges have savings larger than \(\lambda/2\), sufficient against the effective individual real gap \(\Delta\gg X^{-\lambda/2}/\log X\). This verifies the scalar long-slot zero sum at this cutoff. The \(30/13\) conclusion used here includes the factor \((dT)^{o(1)}\), harmless on a compact strip. [Chen–Gupta–Li v2, Theorem 1.2, pp. 3–4](https://arxiv.org/pdf/2507.08296v2#page=3) · [Jutila, (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974)

For the same example \(1-\theta=81/100>13/30\). Substituting the central height into the whole wide arc would discard stationary long-slot zeros. There is a second precise obstruction to importing Lemma 5. In the variable \(\log(x/X)\) the translated cutoff has length \(O(Y/X)\). Two Mellin modes with ordinate difference \(\ll X/Y\) then have essentially constant relative phase on it. A unit interval in the Gram estimate (10) is replaced by an interval of width \(X/Y\). For a nonnegative fixed bump in the translated coordinate this follows directly from \(|e^{it\log(x/X)}-1|\ll |t|Y/X\). Furthermore §1's positive central formula was for two native-scale slots. For unequal slots one needs a new central lower bound and control of the peripheral signed coefficients or their local second moment. Allowing an ineffective Siegel constant can lower the degree of polynomial accuracy needed relative to a real zero, but supplies neither of those Fourier estimates.

Consequently solving \(y>17/30,\ \theta>y/3\), whose projected lower endpoint is \(17/90\), proves a scale compatibility statement. It does not give an unconditional saving in \(17/90<\theta\le1/5\). The strongest unconditional range established by a primary theorem cited here is Matomäki's \(\theta>1/5\). There is no converse in this calculation ruling out smaller \(\theta\). Languasco's published \(7/24+7d_0\) theorem already uses unequal slots and a separate peripheral estimate. The public proof outline identifies a weighted prime sum there and the stricter \(y>7/8\) requirement of that argument. [Matomäki, public main theorem](https://doi.org/10.1007/s00605-008-0561-1) · [Languasco, Theorem 1.8, proof outline (i)–(iv)](https://www.dei.unipd.it/~languasco/lavoripdf/R18.pdf)

Two further comparisons specify the quantifiers. At the long end Pintz II Theorem 1 gives \(E(X,H)\ll X^{18/25}\) just by inclusion in \([1,2X]\), so \(d=\theta-18/25\) is available for \(\theta>18/25\) with an ineffective starting point. At the short end a **conditional block** can satisfy a much better estimate. If a quadratic character has a Siegel zero \(1-1/(\eta\log r)\), \(X^a\le r\le X^b,\ 0<a\le b\le1/10\), and \(\eta\) is sufficiently large in terms of \(a\), then \(E(X,H)\le24HX^{-a}+1\) on that block for every \(1\le H\le X\). Indeed apply Matomäki–Merikoski Theorem 1.4 at each even \(n\in(X,X+H]\), with \(\log n/\log r\in[10,2/a]\). Off multiples of \(r^*\) a missing prime \(\ell\ge5\) makes the absolute signed correction at most \(1/(\ell-2)\le1/3\). The other factors are at most one. The theorem's error is \(o(1)\) relative to the main term upon increasing \(\eta\) and then \(X\), uniformly on that fixed range. The \(O(\sqrt X\log^3 X)\) proper-power contribution is smaller than the positive main term. The exact progression bound of §1 finishes. This does not cover all blocks at \(19/100\). [Pintz II, Theorem 1 (1.9)](https://arxiv.org/pdf/1804.09084) · [Matomäki–Merikoski v2, Theorem 1.4 and (6)](https://arxiv.org/pdf/2112.11412v2)

## 8. Finite verification and scope of formalization

The [Python laboratory](widearc_powersaving_lab.py) uses rational arithmetic for the full feasible polytope, the native schedule, density inequalities and circular arc endpoints. It independently enumerates the vertices for the full optimum and balances the two native conductor costs \(g,\lambda/2-g\). It checks (13) at four widths and projects the two-scale inequalities independently. It also checks the box multiplier, Parseval identity and local inequality directly on 12 complex-modulated discrete Fourier grids. The [certificate](results.json) includes 29,904 pairs of circular arcs, 4,734 Farey neighbor intervals, 112 progression covers and 308 genuine two-prime target checks. In 105 of the period tests the spacing exceeded \(H\) and there was still one hit.

The laboratory integrates the actual logarithmically weighted prime polynomial by its finite autocorrelation, with a separate direct quadrature check at each scale. For instance at \(Y=4096,H=64,P=5,Q_0=67\) the \(2P/Y\) window has uncut mass \(4188.1256092\), narrow-clipped mass \(282.6384040\), and wide-clipped mass zero. At \(2/Q_0\) both clipped masses are \(384.3205280\). These are individual centers. The first one lies inside the wide major arcs and the experiment does not compute the supremum in (12).

The [Lean package](../../lean/WideArcPowerSaving1Plus1/WideArcPowerSaving1Plus1.lean) proves torus separation for every lift, constructs a reduced Dirichlet approximant by bounded mediant recursion, and proves finite sliding-window Parseval and a finite Gallagher inequality. The latter works over ordered fields with explicit angle-addition and orthogonality data. In the local band there is a unit vector for which all \(4L\) offsets have nonnegative projection, with projection at least \(1/2\) on the middle \(2L\). On the ordinary trigonometric grid this holds for \(|\xi|\le1/(2h),\ h=4L\) by rotating about the midpoint of the offsets. A second kernel theorem derives band membership from the two component errors of a single frequency step. Real and imaginary modulated inputs are both included. The continuum version is proved in (3).

The rational optimization and repulsion comparisons are kernel proofs. The transfer counts the explicit predicate \(\exists p,q,\ \mathrm{Prime}(p)\land\mathrm{Prime}(q)\land p+q=n\). A scale \(h=\lfloor x^{a/b}\rfloor\) is encoded by \(0<b,\ h^b\le x^a<(h+1)^b\). A further theorem selects their largest effective rate for each rational θ. The three individual transfers take the major lower bound, the exact progression-floor budget, and the residual energy as analytic inputs. Thus the formal results prove the finite implication at the rates of Theorems 1 and 2. The analytic verification of those inputs, including the infinite zero sums, is in §§1–6. [Farey](../../lean/WideArcPowerSaving1Plus1/WideArcPowerSaving1Plus1/Farey.lean) · [Gallagher](../../lean/WideArcPowerSaving1Plus1/WideArcPowerSaving1Plus1/Gallagher.lean) · [Schedules](../../lean/WideArcPowerSaving1Plus1/WideArcPowerSaving1Plus1/Schedule.lean) · [Transfers](../../lean/WideArcPowerSaving1Plus1/WideArcPowerSaving1Plus1/Localization.lean) · [Transitive axiom audit](../../lean/WideArcPowerSaving1Plus1/VerifyAxioms.lean)

Lean 4.36.0 accepted the build and the fresh kernel recheck. The audit covered 471 package declarations with transitive axioms limited to \(\mathrm{propext},\ \mathrm{Classical.choice},\ \mathrm{Quot.sound}\). The manifest has zero external packages. From the Lean package run the first three commands below. Run the last from the workspace root.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh WideArcPowerSaving1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 tracks/wave12_1plus1_widearc_powersaving_short/widearc_powersaving_lab.py --verify
~~~
