# Wave 22 AP1. Centered sums of two distinct primes

Let \(E(Y;H)\) count even integers \(Y<N\le2Y\) admitting no ordinary primes \(p<q\) with \(p+q=N\) and both distances to \(N/2\) at most \(H\). Dirichlet GRH includes the principal primitive character. All asymptotic constants may depend on the fixed interval exponent. Put \(e(t)=\exp(2\pi i t)\).

**Theorem A (Dirichlet GRH).** For \(1/3<\theta\le1\),
\[
                       E(Y;Y^\theta)\ll_\theta Y^{1-c(\theta)} .
\]
For \(1/3<\theta<1/2\), use
\[
 g=\theta-\tfrac13,\quad a=4g/3,\quad b=\theta-g/4,\quad
 r=\lceil4(\theta+a)/g\rceil,\quad m=2+\lceil(1-\theta)/a\rceil,\quad
 V=2(4r+2)6^{m-1},\qquad c_0=a/(10V).
\]
Take the larger of \(c_0\) and \((\theta-243/500)/[(1/2-243/500)8100]\). For \(1/2\le\theta\le1\) take \(c=1/8100\). At \(7/20\) the saving is \(1/(325800\cdot6^{31})\), exceeding the saving in AO1 by a factor greater than \(10^{9000}\). At \(1/2\) the factor is \(51516000000000000096/8100>6.3\cdot10^{15}\). At \(49/100\) the near-half branch gives \(1/28350\). On \(1/2\le\theta<1/2+1/8100\) the exponent beats \(3/2-\theta\) by \(1/8100+1/2-\theta\). These are sufficient exponents. The local rectangle loss is linear in its number of refinements. The number of **scale lifts** still gives the single exponential \(6^{m-1}\).

**Theorem B (unconditional binary box).** Write \(x\asymp W,\ H=W^\vartheta,\ 1/4\le\vartheta\le1/3,\ \kappa=10^{-7}\). Restrict \(m,n\) to intervals in dyadic boxes of scales \(M,W/M\), respectively. If \(1\le M\le H W^\kappa\), then, uniformly in the start and in these interval cuts,
\[
 \left|\sum_{x<mn\le x+H}e(\alpha mn)\right|\ll H W^{-\kappa/8}
\]
outside the arcs \(1\le q\le W^\kappa,\ H\|q\alpha\|\le W^\kappa\). In the strip \(HW^{-\kappa}\le M\le HW^\kappa\), §6 gives an explicit leading term for **every** \(\alpha\), with error \(O(HW^{-\kappa})\). The strip includes denominators larger than the interval length. A fixed cofactor \(d\) uses \(x/d,h/d,d\alpha\) in this statement whenever the local scales satisfy its hypotheses.

**Status at one third.** For the balanced binary box, §7 allows the frequency to range adaptively over any fixed collection of \(HW^{-22d}\) minor-arc bins, outside \(O_d(W^{1-d})\) starts. Under Dirichlet GRH, (11a) treats actual balanced ternary boxes on rational arcs of intermediate denominator. Section 7 also proves lower bounds for the unsigned near-collision counts in the proposed fourth, sixth and eighth moments, including a separate test after double Poisson. We have no full-circle minor-arc estimate for either balanced box at \(\theta=1/3\), and no extension of Theorem A through that endpoint.

**Theorem C (unconditional finite totals).** Section 8 gives nine two-sided Fredholm certificates for the even profile of radius \(N/6\). At 210000 the closest pair is \(104827+105173\), of offset 173. At \(2^{18}\) it is \(130973+131171\), of offset 99. Both conclusions use the ordinary divisor definition of primality.

## 1. Two lattice counts

**Thin strip.** Suppose \(K\ge gP\) distinct integers \(n\) in an interval of length \(O(P)\) satisfy \(|n\xi-k_n-v|\le e_0\) for integers \(k_n\). If \(gP\) is sufficiently large and \(e_0/g\) sufficiently small, then some positive integer \(u\) and integer \(v_1\) satisfy
\[
                u\ll g^{-1},\qquad |u\xi-v_1|\ll e_0/(gP).          \tag{1}
\]
The location of the interval and the intercept \(v\) are arbitrary. Translate the two extreme points so that their difference is \(G(u,v_1)\) in primitive integer coordinates, \(G>0,\ u>0\). Their horizontal distance is \(\Delta=Gu\). The determinant label \(j=u(k_n-k_{\min})-v_1(n-n_{\min})\) has \(|j|\le4u e_0\), by the two endpoint errors and the error at \(n\). For a fixed \(j\), abscissae differ by multiples of \(u\), so at most \(G+1\) occur. Put \(J=\lfloor4u e_0\rfloor\). If \(J\ge1\), then \(K\le(2J+1)(G+1)\le6JG\le24\Delta e_0\), a contradiction. Thus all points lie on the primitive line, \(G\ge K-1\), and dividing the endpoint difference gives (1). This saves one full factor \(g^{-1}\) in comparison with AO1 (3).

**Selecting two columns.** Suppose a row has \(d_n\ge c\delta A\) neighbors in \([A,2A]\). Partition the columns into \(O(A/T)\) consecutive groups of at most \(T\) integers, with \(C/\delta\le T\le A\). The number of ordered same-group pairs is \(\gg d_n^2 T/A\). Differences of absolute value \(<c_1\delta T\) contribute at most \(d_n(1+2c_1\delta T)\). Choose \(c_1\) small and \(C\) large. After discarding these pairs and reversing negative differences, \(\gg d_n^2T/A\) remain. There are \(O(AT)\) possible column pairs. For a selected set of \(K\) such rows, a single pair at distance \(c_1\delta T\le u\le T\) keeps \(\gg\delta^2 K\) rows. Their **original** degrees do not decrease when other rows are removed. For the initial graph with \(\delta A^2\) edges, trim the rows below \(\delta A/4\); the remaining sum of squared degrees is \(\gg\delta^2 A^3\). The initial pair therefore keeps \(\gg\delta^2 A\) rows, even if the occupied rows are sparse.

For the long-pair suggestion, one can count without groups. If \(S\) is the total edge count, there are at least \(S^2/(A+O(1))\) ordered pairs on a row, and at most \(S(1+\delta A/2)\) with difference \(<\delta A/4\). For \(S\ge\delta A^2\) and large \(\delta A\), some two columns at distance at least \(\delta A/4\) share at least \(\delta^2 A/4\) rows. Counting edges alone compares different quantities. On dividing a congruence by this long difference \(u\), there are \(u\) branches. For example the columns \(u,2u\) with column labels zero impose no restriction on which values \(j_n/u\) are used at their common rows. This example concerns inference from the pair alone.

## 2. Rectangle refinement with original row degrees

Use the notation \(D=X^\eta\), with \(\eta>0\) fixed. We suppress multiplicative factors \(X^{o(1)}\) in *exponent budgets*. All comparisons between powers that must absorb such factors are strict. The number of stages is bounded in terms of \(\theta\).

Suppose the local graph on \([A,2A]^2\) has density \(\delta\ge D^{-2v-o(1)}\), and
\[
 \|m f(n)-n g(m)\|\le\epsilon,\qquad \epsilon\le D^{v+o(1)}/L .
\]
For an integer \(r\ge1\) the following conditions suffice (each with power slack):
\[
   A>D^{8rv},\quad L>D^{(8r+5)v},\quad L^r/A>D^{(4r^2+17r-12)v}.  \tag{2}
\]
There exist \(q_*\ll1/\delta\), a slope \(\lambda\), and \(\gg_r A\delta^{2r}\) distinct original rows with
\[
                     \|q_* f(n)-n\lambda\|\ll_r q_*\epsilon/A .     \tag{3}
\]
In particular the error is proportional to the **actual denominator**. No denominator from a later refinement multiplies it.

Apply the initial pair selection with \(T=\lceil C/\delta\rceil\). Let \(q_*\) be the difference and \(\lambda_0\) the difference of column labels. Write \(F(n)=\{q_* f(n)-n\lambda_0\}\) in centered representatives. On the retained rows \(|F|\le2\epsilon\). The column label \(G(m)=q_* g(m)-m\lambda_0\) satisfies the edge relation with error \(q_*\epsilon\). Keep the first column \(m_*\) of the initial pair as an anchor. Every row selected below remains connected to \(m_*\).

At intermediate selection \(i=1,\ldots,r-1\), the prospective new fraction of rows is at least \(\gamma_i=c_i\delta^{2i+2}\), by §1 with the original degrees. Let \(\mu\) bound the current row size. If \(A\mu\le c\gamma_i^2\), go straight to the anchor. Otherwise take \(T=\lfloor c\gamma_i^2/\mu\rfloor\) and select two columns at distance \(u\gg\delta T\). For their label difference \(\omega\) one has
\[
        \|uF(n)-n\omega\|\le 2q_*\epsilon,\qquad |uF(n)|\le c\gamma_i^2.
\]
Hence \(\|n\omega\|\le c\gamma_i^2+2q_*\epsilon\). By (1), some \(b_0\ll1/\gamma_i\) has \(|\{b_0\omega\}|\ll(c\gamma_i^2+2q_*\epsilon)/(\gamma_i A)\). Both \(b_0uF(n)\) and \(n\{b_0\omega\}\) have magnitude \(<1/4\), and \(2b_0q_*\epsilon<1/4\). The congruence thus lifts to absolute error \(2b_0q_*\epsilon\). Subtract \(n\{b_0\omega\}/(b_0u)\) from the row label and the same slope times \(m\) from the column label. The new size is at most
\[
          C_i \delta^{-(4i+6)}\epsilon\mu .
\]
The bound follows from \(u\gg\delta\gamma_i^2/\mu,\ q_*\ll\delta^{-1}\). The second condition in (2) makes the multiplier \(o(1)\), gives \(q_*\epsilon=o(\gamma_i^2)\), and keeps \(\gamma_i^2/\mu\gg1/\delta\). The first condition supplies enough distinct hits in (1). Thus integers and constant factors in these selections cause no loss of a power.

After \(r-1\) intermediate selections the bound is \(O_r(\epsilon^r\delta^{-(r-1)(2r+6)})\). By the last condition in (2) its product with \(A\) is \(o(\delta^{4r})\); the exponent is \(r+2[(r-1)(2r+6)+4r]\). In the anchor step use \(u=m_*\asymp A,\ \omega=G(m_*)\), with the existing edge error \(q_*\epsilon\). Apply exactly the same absolute lifting to the current rows, whose density is \(\gg_r\delta^{2r}\) (or larger at an early stop). Division by \(m_*\) proves (3) without another pair selection. The initial selection and each intermediate selection cost two powers of the **initial** density, rather than a power of the remaining row density. This accounts for the linear \(2r\).

The qualitative antecedent for this graph problem is the monomial contagion theorem. Its statement allows the density exponent to depend on the scale separation. In Part I, §8 treats the hyperbolic neighborhood; in the arXiv version Theorem 8.1 is the partition and (8.5) is its slope stripe. The explicit rectangle losses above are derived here. [Part II, Theorem 5.2](https://arxiv.org/html/2411.05770v2#S5.SS2) · [Part I, §8](https://arxiv.org/pdf/2204.03754#page=74)

## 3. A common twist, with separate degree and denominator budgets

Let \(h\asymp X^\theta,\ B=X/h,\ h_j=A^jh,\ X_j=A^j X\). We use the AO1 §2 order-four Heath-Brown identity with restricted Möbius variables \(\le(3X)^{1/4}\). Each dyadic box has coefficients \(\ll X^{o(1)}\). A subproduct of scale \([X^a,X^b]\) gives a bilinear term with that side of scale \(A\); splitting its support into \([A,2A]\) pieces costs only bounded factors. If there is no such subproduct, the product of the small factors is \(<X^a\) by the first-crossing test \(2a<b\). All remaining factors are smooth interval indicators or an interval with a log. There are at most two since \(b>1/3\), and at least one. Constant factors in these scale comparisons do not change the exponent tests.

Use the Ramanujan model \(F(n)=\sum_{j\le R}\mu(j)c_j(n)/\varphi(j)=\sum_{d\mid n,\ d\le R}b_d\) of AO1, with \(|b_d|\le X^{o(1)}\). Suppose the full residual on \((x,x+h]\) has additive Fourier supremum at least \(hD^{-1/2}(\log X)^{-2}\) on measure \(\ge X/D\). Pigeonhole a single box or the model at cost \(X^{o(1)}\). Keep its selected frequency and the full residual correlation at each retained start. A maximal \(h\)-separated subset has \(\ge B D^{-1-o(1)}\) starts. All selections can be made measurably since there are finitely many integer intervals.

For a bilinear box use AO1's graph between levels \(j,j-1\). Edges, one lower choice per upper vertex and multiplier, satisfy
\[
       |y-aw|\ll_\theta h_j,\qquad
       \|q_j(a\alpha_y-\alpha_w)\|\ll_\theta q_j/h_{j-1}.             \tag{4}
\]
Each level has \(O_\theta(B)\) separated points. Initially \(q_0=1\). We show the initial total edge count is \(\ge AB D^{-2-o(1)}\). This uses a maximal prefix estimate in place of separate endpoint and phase pigeonholes.

Write the box as \(u*v\), and \(L=h/A\). For a given \(x,a\) round \(x/a\) to a grid of spacing \(L\), producing \(w\). The \(v\)-sum has endpoints in \([w-2L,w+2L]\). Partition frequencies in bins of width \(1/J,\ J=\lceil 10L\rceil\). At grid frequency \(r/J\) let \(M_r(w)\) be the maximum absolute prefix sum of \(v(n)e(rn/J)\) over the padded interval. A subinterval sum at any point in the bin is \(O(M_r(w))\), by partial summation and bounded phase variation over the interval. Moreover \(\sum_{r<J}M_r(w)^2\ll L^2 X^{o(1)}\). Pad the list of coefficients with zeros to a power of two. Each prefix is a sum of at most one dyadic block per level. Cauchy over the levels, followed by discrete Parseval on each block, gives \(O(J\log^2 X\sum |v(n)|^2)\); the *nonzero* support has length less than \(J\). Independently at each nonempty \(w\) choose its grid frequency with probability proportional to \(M_r(w)^2\). By Cauchy and \(|u|\ll X^{o(1)}\), the sum over \(a\) of squared inner correlations at each retained \(x\) is at least \(A L^2 D^{-1-o(1)}\). Thus the expected degree is at least \(A D^{-1-o(1)}\). This proves the stated total for some choice, with the tolerance in (4).

Let the total density at level \(j\) be at least \(D^{-v_j-o(1)}\), with \(v_0=2\). In one lift, pairs of incidences sharing a lower vertex number \(\gg A^2B D^{-2v_j-o(1)}\) by Cauchy. If \((y_1,a_2)\) and \((y_2,a_1)\) share \(w\), round \(a_1y_1\) to the next \(h_{j+1}\)-grid point \(z\). Then \(a_i y_i\) are both within \(O_\theta(h_{j+1})\) of \(z\). For fixed \(z,a_1,a_2\) there are \(O_\theta(1)\) choices of each \(y_i\) by separation, then \(O_\theta(1)\) choices of \(w\). At each \(z\) select one candidate \(y_i(a_i)\) per multiplier on each side, independently; some choice keeps a constant fraction of its multiplier pairs. With row and column labels \(q_j\alpha_{y_i(a_i)}\), subtract (4) at the common \(w\). The resulting local graph meets the rectangle hypothesis with \(\epsilon\ll_\theta q_j/L,\ L=h_{j-1}\). Dyadically classifying the local densities produces at least \(B D^{-2v_j-o(1)}/\delta\) vertices at one comparable density \(\delta\ge D^{-2v_j-o(1)}\). Keep their common choice of \(q_*\) by pigeonholing at cost \(O(1/\delta)\).

Give \(z\) frequency \(\lambda/(q_*q_j)\) from (3). For lift number \(i=j+1\), using \(r_i\) refinements, we have at least \(B D^{-2v_j-o(1)}\) such upper vertices, **each** with at least \(A D^{-4r_i v_j-o(1)}\) multipliers. Old lower vertices retain their existing edges. Consequently
\[
 v_{j+1}=(4r_i+2)v_j,\qquad q_{j+1}=q_*q_j\le q_j D^{2v_j+o(1)}.
\]
The new error in (4) is \(O_\theta(q_{j+1}/(A L))\) by (3). This also verifies the input error for the next rectangle since \(q_j\le D^{v_j+o(1)}\). Only the first lift will need more than one refinement in our schedules.

After \(m\) lifts, put \(M=A^m,\ P=M/B\) and
\[
 C=\sum_{i=1}^m 4r_i v_{i-1},\qquad G=2\sum_{i=1}^m v_{i-1},
 \qquad Q=q_m\le D^{G+o(1)}.
\]
Fix a final vertex. Descend to original starts. There are at least \(M D^{-C-o(1)}\) multiplier tuples, and at most \(X^{o(1)}\) tuples per integer product \(b'\) since \(m\) is fixed and \(M=X^{O_\theta(1)}\). All earlier denominators divide \(Q\). Telescoping (4), with preceding products \(\ll_\theta A^{i-1}\) cancelling the scales in the errors, gives for one original \(x\) at each retained product
\[
 |z-b'x|\ll_\theta M h,\qquad \|Q(b'\alpha_z-\alpha_x)\|\ll_\theta Q/h .
\]
For each \(x\) the candidate products occupy length \(O_\theta(P)\) about \(z/x\). If \(P>D^C\) with power slack, at least \(B D^{-C-o(1)}\) distinct \(x\) occur. Some \(x\) has at least \(P D^{-C-o(1)}\) products, since there are \(O_\theta(B)\) starts. Apply (1) to that single fiber. If \(QD^C/h\) has a power saving, there is \(b_0\le D^{C+o(1)}\) with
\[
           \lambda=\{b_0Q\alpha_z\},\qquad |\lambda|\le D^{C+o(1)}Q/(hP).
\]
Use the same representative for every product. Put \(q=b_0Q,\ t=2\pi z\lambda/q\). Replacing \(b'\) by \(z/x\) costs \(O_\theta(P|\lambda|)\), so on every retained start
\[
 q,\quad h\|q(\alpha_x-t/(2\pi x))\|,\quad
              q|t|h^2/X^2\ \le D^{G+C+o(1)}.                         \tag{5}
\]
In particular \(|t|\le X^{O_\theta(1)}\). The sum over classes mod \(q\) of sup norms and total variations of \(e(\alpha_x n)n^{-it}\) on the class progression is \(O(q+h\|q(\alpha_x-t/(2\pi x))\|+q|t|h^2/X^2)\). Indeed, remove the nearest integral phase increment on each progression, and bound the change of the derivative of \(t\log n\) by \(O(|t|h/X^2)\). Thus (5) bounds this sum. Its error budget retains the denominator \(q\) in the definition of \(t\).

## 4. The model and the primes at the same twist

We use the following consequence of Dirichlet GRH, for \(l\le R\), every class \(a'\bmod l\), and any *fixed* \(|t|\le X^{O_\theta(1)}\):
\[
 \frac1X\int_{x\asymp X}\max_{v\le 2h,\ v\ge0}
 \left|\sum_{\substack{x<n\le x+v\\ n\equiv a'\bmod l}}
                   (\Lambda(n)-F(n))n^{it}\right|^2 dx
                  \ll_{\theta,\varepsilon} h R X^\varepsilon.       \tag{6}
\]
There is no supremum over \(t\) in (6). To prove it, first form the untwisted Dirichlet series on the class. Each summand of \(F\) contributes \(b_d d^{-s}\) times the ordinary Dirichlet series on a single progression for \(n/d\), or zero. A progression with residue \(w\bmod k\) contributes
\[
  \frac{(w,k)^{-s}}{\varphi(k/(w,k))}
       \sum_{\chi\bmod k/(w,k)} \overline{\chi(w/(w,k))}\,L(s,\chi).
\]
The residue of the model is its period mean, equal to \(\mathbf1_{(a',l)=1}/\varphi(l)\). Indeed, only the additive frequencies of denominators dividing \(l\) survive in that mean; the Ramanujan product over primes dividing \(l\) is \(l/\varphi(l)\) on units and zero otherwise, before multiplying by \(1/l\). Here \(l\le R\) is essential. For \(\Lambda\) on reduced classes use character orthogonality and \(-L'/L\); on nonunit classes only powers of primes dividing \(l\) occur. Its residue is the same. All poles cancel before Mellin inversion.

For each fixed \(\delta_0,\epsilon_0>0\), on \(\Re s=1/2+\delta_0<1\), the \(L\)-values are \(O_{\delta_0,\epsilon_0}((2l(2+|\Im s|))^{\epsilon_0})\). Here is the uniform GRH argument. Remove the principal pole with \(((s-1)/(s+1))^{d_\chi}\). Periodicity and partial summation bound this analytic function polynomially in \(l(2+|\Im s|)\) on \(\Re s>1/2\) in the strip up to 2. It has no zeros there. On discs centered at \(2+i t_0\) of radius \(3/2\), Schwarz's lemma applied to the logarithm as in AO1 (11) bounds its Euler-normalized logarithm by \(O_{\delta_0}(\log(2l(2+|t_0|)))\) up to the line \(1/2+\delta_0/2\). The logarithm is bounded on the line 2 by the Euler product. Interpolate its two bounds on the strip after multiplying by the Gaussian \(\exp((s-i t_0)^2)\). At \(1/2+\delta_0+i t_0\) the bound is a fixed power less than one of that logarithm, up to a constant. Exponentiating gives the assertion, including imprimitive characters. The logarithmic derivatives have a polylogarithmic bound on the test line by Cauchy's estimate. Thus the pole-cancelled series is bounded there by \(R^{1/2}X^{o(1)}(2X(2+|\Im s|))^{O(\epsilon_0)}\), using \(\sum_{d\le R}|b_d|d^{-1/2}\le R^{1/2}X^{o(1)}\). Nonunit prime-power series converge absolutely there with a logarithmic bound.

For a multiplicative increment of log-length \(b'\), its Mellin multiplier is \((e^{b's}-1)/s\) times the pole-cancelled series at \(s-it\). Start at 2 and shift by testing against a smooth compactly supported function in \(\log x\), as in AO1 §6. The multiplier is \(O(\min(b',(1+|\Im s|)^{-1}))\) on the test line for \(X^{-1}/O(1)\le b'\le O(1)\). Plancherel, splitting the frequency integral at \(1/b'\), gives normalized second moment \(\ll X b' R X^\varepsilon\) at \(x\asymp X\), on taking \(\delta_0,\epsilon_0\) sufficiently small for the specified \(\varepsilon\) and height exponent. Dyadically bisect a log interval of length \(\asymp h/X\) down to physical length \(O(1)\). Each prefix uses at most one piece at each depth. The sum of the mean squares of all pieces at each depth is \(O(h R X^\varepsilon)\); the terminal remainder is \(X^{o(1)}\) by the divisor bound. This proves (6) with an arbitrarily small adjustment of \(\varepsilon\). The corresponding pole-subtracted \(\Lambda\)-only bound \(O(h\log^C X)\) at \(t=0\) is AO1 (10). [AO1, §§2, 3, 5–7](../wave21_1plus1_subsqrt_centered_grh/THEOREMS.md)

Write \(R=\lfloor X^\rho\rfloor\). For the bilinear alternative, shift the selected starts back by all real distances in \([0,h/4]\). Their disjoint origin intervals cover measure at least \(X D^{-C-o(1)}\). If
\[
          (G+C)\eta<\rho,\qquad \rho+(3G+4C+1)\eta<\theta,          \tag{7}
\]
then \(q\le R\). At this *one* \(q,t\), Chebyshev in (6), union over its \(q\) classes, and (5) make the exceptional origin fraction at most \(X^{-\theta+\rho+(3G+3C+1)\eta+o(1)}\). More explicitly, take a prefix threshold smaller than \(hD^{-1/2-G-C}\) by a sufficiently small fixed power of \(X\), and take \(\varepsilon\) smaller still in (6). A surviving origin controls every subinterval at its original start by the difference of two prefixes. Abel summation contradicts the full residual threshold there. The same comparison implies \(QD^C/h\) has a power saving, as required in §3.

For a one- or two-smooth-factor box, pigeonhole \(d\asymp T\) at cost \(X^{o(1)}\). Each inner sum is at most \((h/T)X^{o(1)}\) by the divisor bound, provided \(T\ll h\) with power slack. Thus at least \(T D^{-1/2-o(1)}\) distinct cofactors give unweighted correlation \(\ge(h/d)D^{-1-o(1)}\) after partial summation on the one or two factor intervals. A cofactor coefficient is \(X^{o(1)}\); these statements also follow by separating the terms smaller than the indicated threshold. For one factor the geometric sum yields \(\|d\alpha_x\|\ll D^{1+o(1)}T/h\). For two factors use AO1 §3 with its **local** parameter \(D_1=D^{1/5}\). Its input threshold is \((h/d)/D_1^6\). Its physical Farey and progression scales exceed \(D_1^{1000}\) if
\[
       b-(1+\theta)/4>200\eta,\qquad (3\theta-1-2a)/4>200\eta .     \tag{8}
\]
Indeed \(Q_{\rm phys}\asymp M/((x/d)(h/d))^{1/4}\), and \(K_{\rm phys}\asymp((h/d)^3/(x/d))^{1/4}\); the smaller smooth factor exceeds a constant times \(X^b\). The resulting \(l_d\le D^{13}\) has \(\|l_d d\alpha_x\|\le D^{29}T/h\). One factor has the same bounds with \(l_d=1\), including the separate one-factor model with \(T\ll R\).

For \(T<D^{30}\), one good cofactor gives \(q,h\|q\alpha_x\|\le D^{60}\) for large \(X\). Otherwise fix \(l_d\) at density \(\ge D^{-14}\); apply (1) with \(P\asymp T\). The tolerance is \(o(D^{-14})\) if \(\max(a,\rho)+44\eta<\theta\). This gives the same bounds on \(q,h\|q\alpha_x\|\). Use (6) at \(t=0\) and all classes of moduli up to \(D^{60}\le R\). Variation summed over classes is \(O(D^{60})\). Outside a fraction \(X^{-\theta+\rho+241\eta+o(1)}\) of origins (with arbitrarily small power slack as above), partial summation contradicts the residual threshold. The selected origin fraction here is \(D^{-1-o(1)}\), so \(\rho+242\eta<\theta\) suffices. This proves the required Fourier bound outside \(O(X/D)\) starts.

## 5. Scale checks and conversion to distinct ordinary primes

For the general branch take \(\rho=\theta/8\), first refinement count \(r\) as in Theorem A, then \(m-1\) counts equal to one. Write \(u=\log_X A\), ignoring \(O(1/\log X)\) endpoint changes. We have \(a\le u\le b,\ a\le4\theta/9,\ 2a<b,\ b>1/3\). The two clearances in (8) are \(g/2,\ g/12\). Both exceed \(200\eta\) at \(\eta=a/(10V)\). In fact \(m\ge5,\ r\le 6m,\ r\ge 12\): use \(a=4g/3,\ \theta\le1-\theta\), and \(m-2\ge(1-\theta)/a\). At the first lift \(L\gg X^{g/4}\) and \(L^r/A\gg X^a\), by the ceiling defining \(r\). The first instance of (2) holds with room since \(6^{m-1}\ge 6m\ge r\) and \(V=2(4r+2)6^{m-1}\). At every later lift \(L\gg X^\theta,\ L/A\gg X^{g/4}\) and \(v\le V/6\). In particular \(9v\eta\le 3a/20<g/4\), proving the last condition of (2) at \(r_i=1\); the others are weaker than the available length margins.

Here \(C\le6V/5,\ G\le2V/5\) by the geometric sum. The final fiber exponent \(m\cdot u-(1-\theta)\) is at least \(2a\). These bounds and \(a\le4\theta/9\) imply (7), the fiber test and \(4\rho+\eta<\theta\). Also \(\max(a,\rho)+44\eta<\theta,\ 60\eta<\rho,\ \rho+242\eta<\theta\). This verifies all global tests. The first instance of (2) charges a quadratic in \(r\) only against the **initial** exponent \(v_0=2\).

For \(243/500<\theta\le1/2\) the additional schedule takes \(a=19/100,\ b=81/200,\ \rho=107/1000\). Its \(\eta\) is the affine branch in Theorem A. The entries use the true lengths \(L=X^{\theta+(i-2)u+o(1)}\) at lift \(i\ge1\).

| Range of \(u\) | \(r_i\) | \(v_m\) | \(C\) | \(G\) | minimum \(\log_X P\) at \(1/2\) |
|---|---:|---:|---:|---:|---:|
| [.19,.24] | 1,1,1 | 432 | 344 | 172 | .07 |
| [.24,.28] | 2,1,1 | 720 | 576 | 284 | .22 |
| [.28,.405] | 5,1 | 264 | 216 | 92 | .06 |

For example in the middle row at \(1/2\), \(860/8100<107/1000\) and \(107/1000+3157/8100<1/2\). In the last row the smallest \(5\log_X L-u\) at the first lift is \(0.07>346/8100\). The physical clearances at \(1/2\) are both \(0.03>200/8100\). All tests are affine in \(u\) and affine in \(\theta,\eta\) at the displayed endpoints. Checking (2), (7), (8), the fiber test and the final inequalities of §4 at the two endpoints of each multiplier range suffices. At \(\theta=243/500,\eta=0\) the first five-refinement length difference can vanish. Its affine interpolation with the strict upper endpoint is positive on the open lower side. The rational checks include both endpoints and this distinction. At \(\theta\ge1/2\) use monotonicity of prime-pair existence.

**Prime conversion.** Use \(h=\lfloor Y^\theta/16\rfloor\) for the exponent being proved, and cover the relevant origins by \(O(1)\) dyadic ranges \(X\asymp Y\). Take \(I_x=(x+h/4,x+3h/8]\), and target \(|N-2x-h|\le h/16\). Every tested left prime is strictly below \(N/2\); the partner is strictly above \(N/2\), lies in \((x,x+h]\), and both offsets are less than the requested radius. At zero twist use AO1 (10) with the prefix threshold \(hR^{-1}X^{-\epsilon_1}\) on all classes for \(j\le R\). The removed fraction is \(O(h^{-1}R^4X^{3\epsilon_1})=O(D^{-1})\) since \(4\rho+\eta<\theta\). Proper powers change a prefix by \(O((1+h/\sqrt X)\log^3 X)\) by counting integer bases for each exponent. This fits the threshold for both schedules. The resulting prime log-weight on \(I_x\) has the pole mass in every such class, with the stated error.

Expand the model \(F(N-p)\) against the left prime sum. At each \(j\), the absolute sum over class coefficients is \(O(j\,\tau(j)/\varphi(j))=X^{o(1)}\), by the divisor formula for \(c_j\). The principal answer is \(|I_x|\sum_{j\le R}\mu(j)^2c_j(N)/\varphi(j)^2\); the class errors sum to \(o(h)\). The infinite series equals the binary singular series \(\mathfrak S(N)\ge1\) for even \(N\), with tail \(O_\epsilon(\tau(N)R^{-1+\epsilon})\) as in AO1 §7. If the ordinary pair is missing, the \(\Lambda\) convolution against left primes can use only proper powers, of total log-product weight \(O((1+h/\sqrt X)\log^3 X)=o(h)\). Thus the residual convolution has magnitude \(\gg h\) at such a target. By Parseval, its sum of squares over all targets at a good start is at most \((hD^{-1/2}\log^{-2}X)^2\cdot O(h\log^2 X)\). Hence only \(O(h/D)\) targets there can be missing. The bad starts of measure \(O(X/D)\) see \(O(h)\) targets each. Every missing even total is tested on a full interval of origins of length \(h/16\). Integration and division by that length prove Theorem A.

For fixed \(\theta>1/2\) one can also take the minimum with the previously established distinct-prime bound \(O_\theta(Y^{3/2-\theta}\log^3Y)\). At \(\theta=1\) the fixed radius \(Y/3\) is available, with the stronger shrinking-window estimate in AN1. [AN1, §2 and Theorem A](../wave20_1plus1_shrinking_short_aquila_grh/THEOREMS.md)

## 6. A binary minor-arc estimate below one third

We give details for Theorem B. First assume \(HW^{-\kappa}\le M\le HW^\kappa\). Replacing the \(n\)-interval cut by its test at \(x/m\) changes at most \(O(1+HM/W)=O(1)\) values of \(m\) at either endpoint, each costing \(O(1+H/M)\). The surviving \(m\)'s form an interval \(I\) inside the original box. Replace the unit window indicator by its convolution \(\Phi\) with a smooth, nonnegative, mass-one bump of radius \(\nu=W^{-2\kappa}\). The two transitions in product space cost \(O((1+H\nu)W^{o(1)})\) by the divisor bound. We use the convention \(\widehat\Phi(y)=\int\Phi(t)e(-ty)\,dt\).

Choose a reduced Dirichlet approximant \(a/q\), \(q\le Q=\lceil\sqrt H\rceil,\ |\beta|=|\alpha-a/q|\le1/(qQ)\). Poisson in \(n\) is exact:
\[
 e(\beta x)\sum_{m\in I}\frac Hm
 \sum_{\ell\equiv-am\pmod q}\widehat\Phi\!\left(H\left(\frac{\ell}{qm}-\beta\right)\right)
                                      e\!\left(-\frac{x\ell}{qm}\right).              \tag{9}
\]
Indeed \(\ell=qk-am\), with all \(k\in\mathbb Z\). The phase in the inner sum is independent of the displacement \(\beta\). The weight still varies continuously with \(\beta\). The term \(\ell=0\), after returning to a sharp window, is
\[
           \left(\int_x^{x+H}e(\beta t)\,dt\right)
                            \sum_{\substack{m\in I\\q\mid m}}\frac1m .                 \tag{10}
\]
Changing the smoothed integral here costs \(O(H\nu)\).

Put \(F_0=W^{4\kappa}\). The tail \(|H(\ell/(qm)-\beta)|>F_0\) is negligible. Indeed \(|\widehat\Phi(t)|\ll_j(1+|t|)^{-1}(1+\nu|t|)^{-j}\). For fixed \(m\) the transform arguments have spacing \(H/m\). Integral comparison on each tail, including its first grid point, bounds the total after the factor \(H/m\) and the sum over \(m\) by \(O_j((H+M)(\nu F_0)^{-j})\). A fixed \(j=10\) suffices.

Write \(U=1+H|\beta|,\ B_0=M/q,\ L_0=M/(qU)\). We have \(qU\ll\sqrt H\) and \(L_0\gg W^{1/8-\kappa}\). The nonzero \(\ell\)'s number \(O(F_0 q M U/H)\), since they are nonzero integers in a centered interval of that radius. For each, \(m\) lies in a single progression mod \(q\). Its allowed interval in progression steps has length \(O(F_0 L_0)\). If \(U\ll F_0\), the full length \(O(M/q)\) suffices. Otherwise \(|\ell|\asymp qMU/H\), and monotonicity of \(\ell/(qm)\) gives the asserted interval length. Divide it into \(O(F_0)\) pieces of length at most \(L_0\).

Along \(m=m_0+qj\) the phase \(-x\ell/(qm)\) has derivative of order \(k\) of constant sign and size \(\asymp_k T B_0^{-k}\), where \(T=|x\ell|/(qM)\). Here \(W/(O(qM))\le T\ll W(U+F_0)/H\ll W\). Choose the first \(k\ge2\) with \(\lambda=T B_0^{-k}\le W^{-1/100}\). Since \(B_0\gg W^{1/8-\kappa}\), \(k\le9\). For \(k>2\), \(\lambda>W^{-1/100}/B_0\); in particular
\[
                 \lambda L_0^k \gg W^{3(1/8-\kappa)-1/3-\kappa-1/100}.
\]
For \(k=2\), \(\lambda L_0^2=T/U^2\gg W/(MH)\) since \(qU^2\ll H\). For any subinterval of length \(Y_0\ge L_0 W^{-1/100000}\) in one piece we therefore have \(\lambda Y_0^k\gg W^{1/50}\), as well as \(Y_0\gg W^{0.12}\). The classical derivative test for comparable upper and lower \(k\)-th derivatives gives, for \(k\ge3\), a normalized bound
\[
     O_k\left(Y_0^{-2/2^k}+\lambda^{1/(2^k-2)}
                                      +(\lambda Y_0^k)^{-2/2^k}\right).
\]
Use the second-derivative bound \(O(\sqrt\lambda+(\lambda Y_0^2)^{-1/2})\) for \(k=2\), and conjugate the phase when necessary. All three terms for \(k\le9\) save more than \(W^{-1/100000}\). For shorter subintervals the trivial bound suffices. Every prefix in a piece is consequently \(O(L_0 W^{-1/100000})\). [Arias de Reyna, derivative estimate](https://arxiv.org/abs/2407.02094)

The total variation and sup norm of the weight on a cut piece are \(O((H/M)F_0)\), since \(|\widehat\Phi|+|\widehat\Phi'|\ll1\) and its argument runs monotonically through an interval of length \(2F_0\). Partial summation, the number of pieces and the number of \(\ell\)'s give a total nonzero-mode bound
\[
            \ll F_0^3 M W^{-1/100000}\ll H W^{-\kappa}.
\]
This proves (10) with additive error \(O(HW^{-\kappa})\) for the original sharp box. On the stated minor arcs (10) is \(O(HW^{-\kappa})\) since it is bounded by \(O(H(1/q+1/M)/(1+H|\beta|))\).

For \(M<HW^{-\kappa}\) use geometric summation directly. If the total exceeds a sufficiently large constant times \(HW^{-\kappa/8}\), at least \(\gg M W^{-\kappa/8}\) different \(m\)'s satisfy \(\|m\alpha\|\ll W^{\kappa/8}M/H\): use the trivial cap \(O(H/M)\) per \(m\) and discard smaller geometric sums. For \(M\le W^{\kappa/2}\) one of these multipliers gives the required rational arc. Otherwise their density and tolerance meet (1); it gives \(q\ll W^{\kappa/8}\) and \(H\|q\alpha\|\ll W^{\kappa/4}\). This completes Theorem B. Log weights can be inserted by partial summation with their logarithmic loss. In particular the raw uncentered supremum in the question cannot be small on the full circle: the zero slope in (10) supplies a main term of order \(H\) on overlapping boxes of fixed relative width.

## 7. What averaging over the starts buys, and where positive moments stop

First, the literal all-frequency bound for a raw smooth convolution fails even in the balanced boxes. Take \(k=2\) or 3 and each of its factors in \([(1.3W)^{1/k},(1.4W)^{1/k}]\). There are \(\asymp W\) tuples with products in \([1.3W,1.4W]\). At frequency zero each contributes to starts of measure exactly \(H\) inside \([W,2W]\). The integrated sum is \(\asymp WH\), and its pointwise upper bound is \(H W^{o(1)}\) by the divisor bound. A bound \(H/W^\delta\) outside \(O(W^{1-\delta})\) starts would instead give \(o(WH)\) for every fixed \(\delta>0\). This explains the minor-arc restriction on box estimates and the subtraction of the model in the prime estimate.

**A positive balanced-binary test with adaptive frequency.** Let \(W^{1/4}\le H\le W^{1/3},\ H\le M\ll\sqrt W\) and \(0<d<1/1000\). Choose any fixed collection of at most \(H W^{-22d}\) bins of length \(1/H\). Rigorous upper bounds below apply to their union even when the bin actually used is selected separately at every start. Exclude major frequencies with \(q\le W^{10d},\ H\|q\alpha\|\le W^{17d}\) for some \(q\). Outside a set of starts in \([W,2W]\) of measure \(O_d(W^{1-d})\), the supremum on the remaining portions of **all the chosen bins** of the binary box sum is \(O_d(HW^{-d})\). Both factor cuts may be arbitrary subintervals of their given dyadic boxes. In particular this test covers \(M\asymp\sqrt W\), even below one third. It needs polynomially fewer than all \(H\) bins.

To prove it, smooth the product window with \(\nu=W^{-3d}\), truncate the first Poisson sum at \(F_0=W^{6d}\) transform units, and handle the end cuts as in §6. Take the number of tail integrations sufficiently large in terms of \(1/d\) since \(M/H\) is now a power of \(W\). Each reduced slope \(s=k/m=b'/q'\) has total coefficient in absolute value \(\ll H/q'\) before inserting the transform weight; indeed \(\sum_{m\sim M,\ q'\mid m} H/m\ll H/q'\) for \(q'\ll M\). On \(q'\sim T\) slopes are \( \gg T^{-2}\) apart. An enlarged bin of length \(O(F_0/H)\) contains \(O(1+F_0 T^2/H)\) of them. Denominators \(q'\le W^{10d}\) cannot occur in the truncated sum on the tested minor arcs. Those between \(W^{10d}\) and \(H W^{-10d}\) contribute in absolute value
\[
           \ll \log W\,(H W^{-10d}+ F_0 H W^{-10d})=o(HW^{-d}).
\]
For the remaining slopes in one enlarged bin the sum of squared coefficient bounds is
\[
             \ll \log W\,(W^{20d}+H F_0)\ll H F_0\log W .            \tag{11}
\]
Distinct slopes are \(\gg M^{-2}\gg W^{-1}\) apart. On integrating any fixed sum of \(a_s e(-sx)\) over \(W\le x\le2W\), divided by \(W\), the kernel has absolute row sum \(O(\log W)\): off the diagonal its entries are \(O(1/(W|s-s'|))\). Thus the second moment is \(O(\log W\sum|a_s|^2)\).

This estimate also bounds the maximal sum over a subinterval of the \(m\)'s and a subinterval of slopes, with a factor \(\log^{O(1)}W\). To see this, order each index set, pad to powers of two, and decompose each subinterval into dyadic blocks. Apply Cauchy to its \(O(\log^2 W)\) selected rectangles and sum estimates over all rectangles. At each fixed pair of depths the sum of the squared coefficient bounds is at most (11), since the contributions \(H/m\) to any one slope are nonnegative and are partitioned into disjoint blocks. This justifies the \(x\)-dependent factor cuts as well. The transform weight has sup norm plus variation \(O(F_0)\) on the enlarged bin, uniformly in the frequency displacement. Abel summation in the slope, (11) and the maximal estimate give normalized second moment \(O(H F_0^3\log^{O(1)}W)\) per bin. Chebyshev at \(HW^{-d}\) followed by the union bound gives \(O(W^{-2d+o(1)})\) for the removed fraction. The deterministic smoothing and tail errors fit the claimed threshold. With one Poisson on a balanced triple the denominator size is \(W^{2/3+o(1)}\), and this row-sum argument would incur another \(W^{1/3+o(1)}\).

In particular the binary test removes the minor portions of all Dirichlet arcs \(|\alpha-a/q|\le 1/(q\sqrt H)\) with \(q\le\sqrt H W^{-24d}\). Their union meets at most \(O(Q_1^2+Q_1\sqrt H)\) fixed bins, \(Q_1=\sqrt H W^{-24d}\), by summing the arc widths and at most two end bins for each fraction.

**An intermediate-denominator theorem for actual ternary boxes (Dirichlet GRH).** Let \(H,W,d\) be as above, and let \(f\) be the convolution of two or three fixed dyadic interval indicators, with the product of their scales \(\asymp W\). This includes three balanced scales \(W^{1/3}\). The following also holds for \(f=\Lambda\). Outside a set of starts of measure \(O_d(W^{1-d})\),
\[
 \sup_{\substack{(a,q)=1,\ W^{3d}\le q\le \sqrt H W^{-8d}\\
                   |\alpha-a/q|\le 1/(q\sqrt H)}}
       \left|\sum_{x<n\le x+H} f(n)e(\alpha n)\right| \ll_d H W^{-d}.                 \tag{11a}
\]
Both the conductor and the displacement may depend on \(x\). In particular this tests ternary minor frequencies far outside a shrinking neighborhood of zero. It leaves the critical moduli of order \(\sqrt H\).

Here are details of the character estimate used for (11a). For any nonprincipal character \(\chi\) of modulus at most \(W^{O(1)}\) and any interval \(I\) inside a dyadic scale \(Z\ll W^{O(1)}\),
\[
        \left|\sum_{n\in I}\chi(n)n^{-1/2-\delta_0-it}\right|
          \ll_{\delta_0,\epsilon}(W(2+|t|))^\epsilon
\]
for fixed \(0<\delta_0<1/2,\ \epsilon>0\). Interpolate its indicator by a smooth compactly supported weight equal to it on the integers, using half-integer endpoints and transitions of bounded physical width. In the log coordinate its Fourier transform is \(O(\min(1,1/|v|,(Z+1)/v^2))\), by two integrations by parts. Mellin convolution with \(L(s+iv,\chi)\) is valid initially on \(\Re s>1\) and continues to the test line without a pole. The uniform GRH bound of §4 and arbitrary higher integrations for the tails justify continuation on compact substrips, or equivalently contour movement for the smooth Mellin transform. Its weighted \(L^1\) cost is \(O_\epsilon((Z+1)^{O(\epsilon)})\). This proves the estimate. The product of a fixed number of these nonprincipal polynomials has the same bound after adjusting \(\epsilon\). Plancherel and dyadic prefixes as in §4 therefore give normalized maximal second moment \(\ll L'W^\epsilon\) for its coefficients on intervals of length \(L'\ge1\) on the corresponding product scale. For the prime weight use the nonprincipal logarithmic derivatives of AO1 (10).

For general \(q\), successively extract \(d_i=(n_i,q_{i-1})\) from the factors, with \(q_0=q,\ q_i=q_{i-1}/d_i\). Write \(n_i=d_i u_i,\ g=\prod d_i,\ k=q/g\). The remaining variables satisfy \((u_i,q_i)=1\), and their product is a unit mod \(k\). Expand \(e(a\prod u_i/k)\) in characters modulo \(k\). A nonprincipal \(\chi\bmod k\) induces a nonprincipal character on each modulus \(q_i\), so the preceding product estimate applies on scale \(W/g\). At a reduced numerator the principal coefficient is \(\mu(k)/\varphi(k)\), including \(k=1\). Its total contribution, even after inserting the displacement twist, is \(\ll (H/g+1)W^{o(1)}/\varphi(k)\) per allocation and \(\ll HW^{o(1)}/q\) in all, since \(q\le\sqrt H\) and there are only \(\tau(q)^{O(1)}\) allocations. For \(\Lambda\) use the same principal coefficient on the units and bound the nonunit prime powers by \(O(\log^2 W)\).

For a vector of nonprincipal character sums \(T_\chi\) on a common interval, write \(U_a\) for their combination with the additive-twist expansion coefficients. Fourier orthogonality gives \(\sum_{a\bmod k}|U_a|^2=(k/\varphi(k))\sum_{\chi\ne\chi_0}|T_\chi|^2\); each residue occurs \(g\) times as \(a\) ranges mod \(q\). This identity is applied **on the individual log-dyadic prefix pieces**, before taking any supremum. For each \(q\) divide the physical window into \(B_q=\lceil1+\sqrt H/q\rceil\) fixed translates of length \(L=H/B_q\). On each translate \(|\alpha-a/q|L\le1\), so partial summation costs a constant times its maximal prefix. For the allocation above the prefix lengths are \(\ll L/g\), with \(L/g\gg1\). At each depth of the log dissection the sum of normalized mean squares of the pieces for one character is \(O((L/g)W^\epsilon)\). Orthogonality, Cauchy over depths, and the \(O(1)\)-length end remainders bound the sum over \(a\bmod q\) of the nonprincipal maximal second moments on that translate by \(O(q(L/g)W^{2\epsilon})\). In the end remainders the additive nonprincipal weight is the original unit twist minus its unit mean and has modulus at most two. The same estimate with \(g=1\) holds for the prime case. Cauchy over the divisor-bounded number of allocations costs \(W^{o(1)}\). Cauchy over the \(B_q\) translates now bounds the normalized sum over numerators by \(q B_q H W^{o(1)}\), with an arbitrarily small power loss understood. Summing \(q\le\sqrt H W^{-8d}\) costs \(O(H^2 W^{-8d+o(1)})\). Chebyshev proves (11a), since the principal term is \(O(HW^{-3d+o(1)})\). This argument does not use a union bound over a continuum of displacements.

**Unsigned moment diagnostic.** Consider the actual first Poisson slopes \(k/m\) before rational reparametrization, initially at cofactor one. In a bin of width \(1/H\), the Fourier weights are of size \(H/M\) on the central part of a suitable smooth packet. For \(M/H\) growing by a fixed power, even restricting to prime denominators in \([M,2M]\) gives \(K\gg M^2/(H\log M)\) distinct reduced slopes in any interior bin, by the prime number theorem. One may use a smaller constant fraction of the width. The same lower bound up to \(W^{o(1)}\) holds for denominators consisting of two primes in disjoint dyadic subintervals of scale \(W^{1/3}\): their products are distinct, and numerators divisible by either prime occupy at most \(O(M/(HW^{1/3})+1)\) positions per prime factor and denominator. This is only a count of oscillatory frequencies.

The \(p\)-fold sums in one bin lie in an interval of length \(O_p(1/H)\). Partition it into intervals of width \(1/W\). Cauchy gives at least \(\gg_p K^{2p} H/W\) close pairs of \(p\)-tuples. This survives removal of small-denominator arcs: there are \(\gg H\) eligible bins after excising polynomially small rational major arcs of sufficiently small powers (one can restrict to bins separated from every such arc). In an upper-bound method that **pays positive absolute mass** for all near collisions, their total cost divided by \(H^{2p}\), up to \(W^{o(1)}\), is at least
\[
              \frac{M^{2p}}{W H^{\,2p-2}} .                           \tag{12}
\]
Here the factors are the number of bins, the coefficients \((H/M)^{2p}\), and their near-collision count. This is a lower bound for the count used in that proof strategy. It is not a lower bound for a moment on the translated interval \([W,2W]\). Signed terms outside the counted cells can cancel, and oscillation inside a chosen integral must be handled correctly.

For \(p=2\), **if** one had the proposed uniform fourth-energy upper bound \(W^{o(1)}(M^4/H^2+M^8/(H^3 W))\) per bin on the appropriately stripped slopes, the normalized cost would be \(W^{o(1)}(H^{-1}+M^4/(WH^2))\). It would save a power for \(4\log_W M<1+2\vartheta\), including \(M\le W^{3/8-\epsilon}\) at \(\vartheta\ge1/4\). The upper bound does not follow from bin width. Without stripping, a rational \(b'/q'\) repeated at all multiples \(m\) of \(q'\) gives \(\gg(M/q')^4\) exact quadruples in its bin. Even at small positive powers of \(W\) for \(q'\) this can exceed the claimed per-bin budget, for example \(M=W^{3/8}, H=W^{1/4}, q'\asymp W^{1/100}\). A four-variable spacing estimate for one monomial would also require a reduction from these independently varying numerators and denominators. We do not use such an upper bound.

For \(M\asymp W^{1/2}\), (12) grows as \(W^{(p-1)(1-2\vartheta)}\) for every \(p>1\) in the target range. At \(M\asymp W^{2/3}\) and \(\vartheta=1/3\) its exponent is \((2p-1)/3\). Taking a sixth or eighth moment does not cure this absolute-counting loss. The \(x\)-independence of the frequency of each individual exponential in (9) is genuine. The number of possible bins and the concentration of their \(p\)-fold sums both matter after integration.

**Double Poisson test.** For a smooth binary box at \(\alpha=a/q+\beta\), split both variables into residues and apply two-dimensional Poisson. For a smooth amplitude \(w(u,v)\) including the short window, the result is
\[
 \frac1q\sum_{j,k\in\mathbb Z} e(-\bar a jk/q)
       \iint w(u,v)e(\beta uv-(ju+kv)/q)\,du\,dv .                   \tag{13}
\]
This follows by evaluating the complete bilinear residue sum, including its normalization. In a balanced box set \(t=uv\). The positive modes have a stationary point \(u=\sqrt{kt/j}\) in the \(u\)-integral, with phase \(-2\sqrt{jkt}/q\). Test the genuine minor rational centers \(q\asymp\sqrt H,\ \beta=0\), taking prime \(q\) if desired. Modes \(j,k\asymp\sqrt{W/H}\) with ratio in a fixed interior interval have \(n=jk\asymp K_0=W/H\). In this band the stationary-phase coefficient has scale \(H/(q\sqrt{W/H})\asymp H/\sqrt W\), since the large parameter is \(\sqrt{nW}/q\asymp W/H\). This scale can be tested on a nonnegative smooth product weight with its ratio cutoff positive at the stationary point and a sufficiently narrow fixed support in the normalized short-window coordinate: the \(t\)-phase varies by a small constant there. Rescale \(u\) by \(\sqrt W\) and \(t-x\) by \(H\); the second derivative in the former variable is bounded above and away from zero after division by \(W/H\), uniformly on interior compact ranges. These choices exclude boundary or degenerate stationary points. There are \(K_0^{1-o(1)}\) distinct products in such a band by the fixed-order divisor bound.

Even if the positive near-collision test is restricted to tuples satisfying \(\sum_{i\le p}n_i\equiv\sum_{i>p}n_i\bmod q\), its normalized cost still grows for \(\vartheta\le1/3\). Indeed, partition the \(p\)-tuples both by their residue and by intervals of width \(1/\sqrt W\) for \(\sum 2\sqrt{n_i}/q\), the resolution in the variable \(\sqrt x\). There are \(O_p(q K_0)\) cells, hence at least \(K_0^{2p-o(1)}/(q K_0)\) matching pairs per modulus. Sum with weight \(q^{1-o(1)}\) over the rational centers per modulus and over \(H^{1/2-o(1)}\) moduli. The resulting count weighted by \((H/\sqrt W)^{2p}/H^{2p}\) is at least \(W^{p-1-o(1)}H^{3/2-2p}\). At one third the excess exponents for moments four, six and eight are \(1/6,\ 1/2,\ 5/6\). This diagnostic even grants the congruence usually sought from summing over numerators. Replacing the signed complete sums by such a positive count loses information. Formula (13) alone supplies no bound of the requested strength.

**Ternary boundary.** In the order-four split, for each fixed \(1/4<\theta\le1/3\) one can take \(s>0\) so small that \(2s<\theta-s,\ 4(\theta-s)>1\) and the restricted factors are below \(X^{\theta-s}\) with power margin. A box without a medium subproduct then has at most three large smooth factors, by the same first-crossing test. The triple with exponents \((1/3,1/3,1/3)\) is present and avoids the medium range. On an integer progression of \(2J\) steps and direction \(v\ne0\) in this balanced box, the log product has second derivative at most \(-c|v|^2 W^{-2/3}\) on the interpolated segment. Its midpoint gap from the endpoint mean is \(\gg J^2 |v|^2 W^{-2/3}\). If the integer products all lie in a common interval of length \(H\), this is \(O(H/W)\). The resulting threshold \(J\ll\sqrt{H/W^{1/3}}/|v|\) is sharp in order on \((m-j)m(m+j)=m^3-mj^2\). This is an exact one-third boundary for that long-line test. AO1 §8 treats an arc near zero for the **polar-subtracted full \(d_3\)**. Equation (6) above controls bounded rational arcs for the **full prime residual**. Neither statement removes the balanced ternary minor arcs. No obstruction here is an arithmetic lower bound for \(E\).

## 8. Nine even Fredholm and closest-prime certificates

Use the AO1 §9 even Sobolev space on \([1/3,2/3]\), the continuum operator \(A\), and its coprime von Mangoldt atom operator \(B\); write \(T=A-B,\ S=\mathfrak S(N),\ a_N=\lambda_1(A)\). Put \(\mu=a_N/S,\ \tau_+=\max(0,\sup\sigma(T))/S,\ \tau_-=\max(0,-\inf\sigma(T))/S\). Spectral entries in the next table are ticks of \(10^{-9}\). The strict closed radii refer to the variable \(w=a_N z\); their three entries, in thousandths, are the positive segment, magnitude of the negative segment and complex disc. The physical \(z\) endpoints are in the JSON as well.

| \(N\) | \(\mu\) band | \(\tau_+\) band | \(\tau_-\) band | head rank | cut | Schur interval | radii in thousandths |
|---:|---:|---:|---:|---:|---:|---:|---:|
|22028|64036366–64121038|5584172–5592058|1575878–1578828|2|5593058|1000–7171886|11451, 40559, 11451|
|30030|62062903–62144805|1138730–1141404|1467028–1470819|4|1142404|1000–2613223|54374, 42196, 42196|
|32768|61533924–61615084|979314–980917|10824805–10840290|4|981917|1000–11822207|62731, 5676, 5676|
|33646|61375858–61456796|4396157–4402502|900315–902100|2|4403502|1000–5305602|13941, 68036, 13941|
|65536|57712247–57788035|1482861–1485985|1135013–1138210|3|1486985|1000–2625195|38837, 50704, 38837|
|100000|55682298–55755228|967383–968939|4764559–4772322|4|969939|1000–5742261|57467, 11667, 11667|
|131072|54488583–54559831|3398356–3402952|250341–251557|2|3403952|1000–3655509|16012, 216605, 16012|
|210000|52588516–52657082|868625–870135|132365–134203|4|871135|1000–1005338|60437, 391857, 60437|
|262144|51767268–51834672|671433–673483|731067–734396|5|674483|1000–1408879|76864, 70489, 70489|

The fixed pure mesh has 512 cells. The two additional atom-augmented matrix dimensions are 1603 and 927. For every row the positive and negative lower pencils have certified nonnegative quadratic forms at the respective upper ticks, and the pure upper spline admits an explicit vector of strictly negative energy at the lower ground tick. For seven further pencils per total the integer continuants \(P_0=1,\ P_1=d_1,\ P_i=d_iP_{i-1}-e_{i-1}^2P_{i-2}\) are nonzero. The exact rational congruence gives pivot \(P_i/P_{i-1}\) and counts its sign. In the order (ground upper cut, positive lower cut with each comparison, negative lower cut, pure tail at lower positive cut, both pure comparisons at the Schur cut) the counts are \((0,1,1,1,K,K,K)\). The comparison with the continuum uses cellwise directed coefficient rounding, interpolation plus a zero-boundary residual, and the Poincaré bound on that residual as in AO1 §10. The negative count at a lower signed cut uses the upper comparison.

At the tabulated cut \(s>\tau_+\) the tail pencil is strictly positive, because the \((K+1)\)-st pure eigenvalue is below the lower positive cut and the subtracted-atom operator is positive. Minimizing the full form over this tail gives the true \(K\)-dimensional Schur form \(S_K(s)\), bounded between \((s-\tau_+)I\) and \((s+\tau_-)I\). The lower estimate follows from the global positive bound, the upper by taking zero tail. Thus the head determinant factor is between \((l/s)^K\) and \((u/s)^K\) for the tabulated interval \([l,u]\); eliminating the tail also contributes its nonvanishing Fredholm factor. Both sides of the global signed enclosure give the complex disc. The integer radius for each segment is \(\lfloor(1000\mu_{\rm lo}-1)/\tau_{\rm hi}\rfloor\) in the common tick scale, so its boundary is included. [Continuum comparison and determinant factorization in AO1](../wave21_1plus1_subsqrt_centered_grh/THEOREMS.md)

| \(N\) | closest \(p<q\) | offset | ordered ordinary pairs | ordered pairs involving a proper power | proper mass upper | ground mass lower |
|---:|---:|---:|---:|---:|---:|---:|
|22028|10957 + 11071|57|100|6|0.011745633|0.060262122|
|30030|15013 + 15017|2|552|12|0.017340280|0.251353259|
|32768|16249 + 16519|135|156|10|0.012865839|0.064963752|
|33646|16763 + 16883|60|154|2|0.000623274|0.061284414|
|65536|32693 + 32843|75|278|0|0|0.064316325|
|100000|49877 + 50123|123|514|0|0|0.086489813|
|131072|65521 + 65551|15|454|8|0.003745336|0.061893243|
|210000|104827 + 105173|173|2164|18|0.005706471|0.207756193|
|262144|130973 + 131171|99|830|0|0|0.065157261|

The normalized ground of sup norm one has squared mass \(>1/20\) on this profile by the pure Rayleigh comparison. Its arithmetic mass is at least \(S(1-\tau_+/\mu)/20\). Subtracting the directed upper bound for the entire proper-power mass leaves a strictly positive ordinary-prime contribution in every row. The midpoint carries no coprime von Mangoldt mass. Independently, trial division proves both prime predicates, and checking all smaller positive offsets proves minimality for the closed centered window. [Integer matrix checks](../../lean/SubThirdTowerFreeCenteredGRH1Plus1/SubThirdTowerFreeCenteredGRH1Plus1/MatrixChecks.lean) · [Closest-pair theorem](../../lean/SubThirdTowerFreeCenteredGRH1Plus1/SubThirdTowerFreeCenteredGRH1Plus1/Closest.lean) · [All numerical enclosures](results.json)

## 9. Formal scope and reproduction

Lean 4.36.0 checks the primitive-line capacity argument for arbitrary finite lists of lattice points, the rank-one implication, the common-slope edge identity, and the real absolute lifting step with its auxiliary denominator cancelled. It checks the rational exponent formula and benchmark comparisons, each half-schedule endpoint, the affine slack implication, and the exponent obstruction for every rational moment parameter \(p\ge2\). The integer prime predicates, both centered inequalities, minimality at each total, and the rational pencil congruences are kernel proofs. The Schur and Fredholm statements use their explicit continuum comparison premises. The analytic estimates over actual primes, Poisson summation, Mellin inversion, GRH consequences and the continuum-to-matrix comparison are manuscript arguments. The directed physical stencil construction uses the read-only AO1/AN1 numerical routines. [Lattice lemmas](../../lean/SubThirdTowerFreeCenteredGRH1Plus1/SubThirdTowerFreeCenteredGRH1Plus1/ThinStrip.lean) · [Exponent checks](../../lean/SubThirdTowerFreeCenteredGRH1Plus1/SubThirdTowerFreeCenteredGRH1Plus1/Budgets.lean) · [Axiom audit](../../lean/SubThirdTowerFreeCenteredGRH1Plus1/VerifyAxioms.lean)

The Python verifier rebuilds the nine sets of stencils and the JSON byte for byte. Its independent finite diagnostics use exact fractions and integer histograms. At \(W=216,\ H=6\), the bin \([2/6,3/6)\) on denominators \(13,17,19\) has 244 ordered fourth-moment pairs of tuples within \(1/W\). On denominators \(35,55,77\) it has 4640. The sixth and eighth counts are included in the machine-readable output. These are counts of nearby frequencies, rather than oscillatory moment evaluations. A separate test finds 59 affine-strip hits on primitive direction \((17,2)\). [Rebuilder](subthird_towerfree_lab.py) · [Exact data](results.json)

From this track directory run

    systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 subthird_towerfree_lab.py --verify

From the new Lean package directory run

    systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
    systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
    systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubThirdTowerFreeCenteredGRH1Plus1

All four guarded commands exited with status zero. Python reproduced both generated files. The Lake build completed 28 jobs. The audit checked 876 declarations, including 430 public and 98 private theorem declarations. The dependency union was exactly `propext`, `Classical.choice`, and `Quot.sound`. The fresh kernel check passed on the same package. The Lake manifest has an empty package list.
