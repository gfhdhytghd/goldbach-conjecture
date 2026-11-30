# Centered binary Goldbach in polynomial windows under Dirichlet GRH

## 1. Statements

Let \(E(Y;H)\) count even \(Y<N\le2Y\) for which there are no ordinary primes \(p<q\) with \(p+q=N\) and both distances from \(N/2\) at most \(H\). All asymptotics below concern \(Y\to\infty\). GRH means that the Dirichlet \(L\)-functions of primitive characters, including the Riemann zeta function, have all nontrivial zeros on the critical line.

**Theorem 1.** Assume Dirichlet GRH. For \(1/3<\theta\le1\), set
\[
 k=\max\{16,\lceil24/\theta\rceil,\lceil8/(\theta-1/3)\rceil\},\qquad
 s=1/k,\qquad \eta_0(\theta)=\frac{1}{k\,10^{19k+32}}.
 \tag{1}
\]
Put \(c_*=1/51516000000000000096\), approximately \(1.94\cdot10^{-20}\). Take \(c(\theta)=c_*\) on \([1/2,51/100]\) and \(c(\theta)=\eta_0(\theta)\) elsewhere. Then \(E(Y;Y^\theta)\ll_\theta Y^{1-c(\theta)}\). In particular the saving over the exponent \(3/2-\theta\) is \(\delta(\theta)=c_*+1/2-\theta>0\) for \(1/2\le\theta<1/2+c_*\). Section 7a obtains the larger square-root benchmark by testing the actual interval length and optimizing the stopping scale of the inverse argument. The endpoint is the limit of the strict comparison for this constant bound in its neighborhood. The result supplies no optimality claim about arithmetic exceptions.

| \(\theta\) | \(k\) | explicit \(c(\theta)\) |
|---:|---:|---:|
| \(7/20\) | 480 | \(1/(480\cdot10^{9152})\) |
| \(3/8\) | 192 | \(1/(192\cdot10^{3680})\) |
| \(2/5\) | 120 | \(1/(120\cdot10^{2312})\) |
| \(9/20\) | 69 | \(1/(69\cdot10^{1343})\) |
| \(1/2\) | 48 | \(1/51516000000000000096\) |
| \(1/2+c_*/2\) | 48 | \(c_*\), with sub-Bessel margin \(c_*/2\) |

**Theorem 2.** For the Li–Liu energy used in AN1, the continuum ground eigenvalue for the even Dirichlet window of radius \(H\le N/3\) is of order \(\mathfrak S(N)(H/N)^2\). On the simultaneous good set of AN1 Theorem A, taken down to a slightly smaller radius, the operator norm of the signed discrepancy is \(O(\exp[-(\log Y)^\rho])\) times this eigenvalue, uniformly at every requested radius. Both signs of the spectrum enter this estimate. Section 9 gives the determinant bounds and the distinction between open and closed arithmetic endpoints.

**Theorem 3.** At the seven specified finite totals the original AN1 even determinant has the zero-free closed segments and discs in §10. The assertion is unconditional. The rational inertia certificates use integer leading minors, exact square completion and directed comparison with the full Sobolev space.

The Fourier argument below is a quantitative specialization of scale propagation and of the hyperbola dissection of Matomäki, Radziwiłł, Shao, Tao and Teräväinen. We give the linear-frequency arguments, including the losses at each propagation, in §§2–7. No unspecified exponent in an inverse theorem enters (1). The fixed choices \(1/3+1/40\) for type I and \(1/40\) for type \(I_2\) in AN1 do not give a margin for every \(\theta>1/3\). Also a bound for \(1/L(1/2+1/\log X+it,\chi)\) by conductor to the power \(\varepsilon\), uniformly independently of \(X\), is false as stated. At a fixed zeta zero of order \(m\) the inverse grows as a constant times \((\log X)^m\). Section 6 uses a logarithmic derivative. [Higher uniformity I, §8](https://doi.org/10.1017/fmp.2023.28) · [Higher uniformity II, §§4–6](https://arxiv.org/html/2411.05770v2) · [Platt, rigorous isolation of zeta zeros](https://research-information.bris.ac.uk/ws/files/78836669/platt_zeta_submitted.pdf)

## 2. Scales, decomposition and one elementary inverse estimate

Write \(e(u)=\exp(2\pi i u)\), \(\|u\|=\mathrm{dist}(u,\mathbb Z)\), \(X\asymp Y\), \(x\in[X,2X]\), \(h\asymp X^\theta\), \(1\le h\le X\), \(D=X^\eta,\ \eta=\eta_0(\theta)\), \(R=\lfloor X^{2s}\rfloor\). Any fixed comparison constants for \(h\) are allowed. We prove
\[
 \sup_\alpha\left|\sum_{x<n\le x+h}(\Lambda(n)-F(n))e(\alpha n)\right|<h/D
 \quad\text{except on a set of measure } O_\theta(X/D),\qquad
 F(n)=\sum_{j\le R}\frac{\mu(j)c_j(n)}{\varphi(j)}.                  \tag{2}
\]
Here \(c_j(n)=\sum_{(b,j)=1\bmod j}e(bn/j)=\sum_{d\mid(j,n)}d\mu(j/d)\). The cutoff is polynomial even below the square root. Write \(F(n)=\sum_{d\mid n,\ d\le R}b_d\). At squarefree \(d\),
\[
 |b_d|\le\frac d{\varphi(d)}\sum_{u\le R/d}\frac{\mu(u)^2}{\varphi(u)}=X^{o(1)}.
\]
Other \(b_d\) vanish. We use the elementary fact \(d_l(n)=n^{o(1)}\) for each fixed convolution order \(l\). Indeed \({v+l-1\choose l-1}\le l^v\). For all sufficiently large primes this is at most \(p^{\epsilon v}\), and at each smaller prime polynomial growth in \(v\) gives the same bound times a constant. The identical large/small prime split gives \(n/\varphi(n)\ll_\epsilon n^\epsilon\). Fixed powers of logarithms, divisors of integers of size \(X^{O_\theta(1)}\), and constants depending on \(\theta\) can therefore be absorbed in **one** factor \(D\) whenever so indicated. All density and correlation losses that depend on \(D\) are counted separately.

Use Dirichlet convolution, with identity \(\mathbf e\), \(\mathbf1(n)=1\), and \(\mu_0=\mu\,\mathbf1_{n\le(3X)^{1/4}}\). The function \(\mathbf e-\mu_0*\mathbf1\) is supported above \((3X)^{1/4}\), so its convolution fourth power vanishes for \(n\le3X\). Multiply the binomial identity by \(\Lambda\) and use \(\Lambda*\mathbf1=\log\). This gives the four terms with coefficients \((-1)^{j-1}{4\choose j}\) and factors \(\mu_0^{*j}*\mathbf1^{*(j-1)}*\log\), \(1\le j\le4\). Cut the factors into dyadic intervals, including the integer 1. Boxes disjoint from \([X,3X]\) may be discarded. Upper endpoints have product between \(X\) and \(C X\) with absolute \(C\), and every restricted Möbius endpoint is \(O(X^{1/4})\). Logarithmic exponents of endpoints are nonnegative.

If a subproduct has size between \(X^s\) and \(X^{\theta-s}\), group it as one side of a bilinear convolution (type II). Its dyadic support can be split further into a bounded number of pieces \([A,2A]\), with \(A\gg X^s,\ h/A\gg X^s\). Otherwise, every endpoint is small (\(<X^s\)) or large (\(>X^{\theta-s}\)). The small endpoints multiply to less than \(X^s\), since their first partial product crossing that boundary would be below \(X^{2s}\). Three large endpoints would exceed \(C X\), since \(3(\theta-s)>1\). At least one is large and each large factor is a plain interval or a log on an interval. This gives one smooth factor (type I) or two (type \(I_2\)), with cofactor \(d\le X^s\). These conclusions tolerate dyadic constants since \(24s\le\theta\) and \(1/3+8s\le\theta\). The additional type I sum \(F\) has cofactor at most \(R\). Every grouped coefficient is bounded by \(X^{o(1)}\) by the divisor estimate.

If (2) fails on measure at least \(X/D\), choose a phase with large correlation at each of these starts. There are finitely many different intervals of integers. Pigeonholing among the \(\log^{O(1)}X\) boxes leaves one component of correlation \(\ge h/D^2\) on a set \(E\) of measure \(\ge X/D^2\), for large \(X\). At these same starts the **full residual** still has correlation \(\ge h/D\).

**Dense multiples.** Suppose \(\|n\xi-v\|\le e_0\) on at least \(gP\) distinct integers in an interval of length \(O(P)\). If \(P\gg g^{-2}\) with sufficiently large constant and \(e_0\ll g\) with sufficiently small constant, some \(1\le q\ll1/g\) satisfies
\[
                         \|q\xi\|\ll e_0/(g^2P).                    \tag{3}
\]
Two consecutive hits have gap \(q\ll1/g\). Put \(w=\|q\xi\|\le2e_0\). The result holds if \(w=0\). In each class modulo \(q\), unroll the rotation of step \(w\) on the real line. At most \(O(1+Pw/q)\) translates of the target arc are met, with \(O(1+e_0/w)\) hits each. Summing over classes gives \(gP\ll q+Pw+Pe_0+q e_0/w\). Absorb the first three terms by the two hypotheses. The conclusion is uniform in the initial point of the interval and in \(v\).

## 3. Type I and the two smooth factors

One smooth factor on an interval, with a possible log, is handled by partial summation. The cofactor coefficients are \(X^{o(1)}\) and \(\sum_{d\le R}1/d\ll\log X\). Thus some \(d\le R\) has an unweighted geometric sum of magnitude at least \(h/(dD^5)\) on a subinterval. This gives
\[
            q\le R,\qquad h\|q\alpha_x\|\le X^{2s}D^{200},
            \quad(q=d).                                               \tag{4}
\]
For two smooth factors, the same harmonic averaging and partial summation removes the cofactor and both weights. At some \(d\le X^s\), write \(W=x/d,\ H'=h/d,\ \gamma=d\alpha_x\). There is a sum of \(e(\gamma mn)\) of magnitude \(\ge H'/D^6\) on \(W<mn\le W+H'\), restricted to intervals in the two original dyadic boxes. Denote the smaller dyadic scale by \(M\), so \(M\ll\sqrt W\), \(m\asymp M,\ n\asymp W/M\). Both original large scales are \(\gg X^{\theta-s}\).

Choose an integer \(Q\asymp M/(WH')^{1/4}\), and put
\[
 K=H'Q/M,\qquad P=WQ^2/M^2 .
\]
Here \(Q\gg X^{(3\theta-1)/4-s}\gg X^{5s}\), \(K\asymp(H'^3/W)^{1/4}\gg X^{(3\theta-1-2s)/4}\), and \(P\gg Q^2\). In particular \(K,Q,P\) exceed \(D^{1000}\). We have \(K^2P\asymp H'\).

Partition slopes \(n/m\) by the reduced Farey fractions \(a/q\), \(q\le Q\), using the mediant between successive fractions as the boundary (translate the partition by integers). The assigned slope differs by \(O(1/(qQ))\). This follows from the determinant-one identity and the denominator sum \(>Q\) for consecutive fractions. For completeness, the neighbors of a reduced fraction are obtained by solving \(aq'-a'q=\pm1\) with the largest admissible denominator \(q'\) in the residue class. Any intervening fraction has denominator at least \(q+q'\) by expressing its primitive vector in that unimodular basis. Empty stripes are ignored. Then \(a\asymp Wq/M^2>0\), up to absolute constants. In each stripe the lines \(qn+am=b\) consist of lattice progressions of step \((q,-a)\). The dyadic cuts, slope cut and quadratic product condition cut each such line into at most two progressions.

Here are bounds uniform even for \(q\ll Q\). Set \(v=M/Q,\ u=\sqrt{aqW},\ J=M^3/(WQ^2q)\). The identity
\[
             b^2=4aq\,mn+(qn-am)^2,\qquad |qn-am|\ll v
\]
shows that \(b=2u+O((aqH'+v^2)/u)\). Since \(aqH'\ll v^2,\ v^2/u\asymp J\gg1\), there are \(O(J)\) lines. We also need \(O(KJ)\) points. For \(|b-2u|\ll1+aqH'/u\) there are \(O(1+aqH'/u)\) possible \(b\), each with \(O(1+\sqrt{H'/(aq)})\) points, since \(qn-am\) has spacing \(2aq\) and its square lies in an interval of length \(O(aqH')\). Writing \(r=q/Q\), the product is \(O((1+rK)(1+K/r))=O(KJ)\). For the remaining lines split \(|qn-am|\asymp v_1\) dyadically up to \(O(v)\). Away from the preceding range, \(b-2u=O(v_1^2/u)\) and \(v_1^2/u\gg1\). The point count in this shell is \(O((v_1^2/u)(1+H'/v_1))\), using the local length of the square-root interval. Geometric summation gives \(O((v^2+H'v)/u)=O(KJ)\). Cutting all progressions to length \(\le\lceil K\rceil\) therefore still costs only \(O(J)\) pieces per direction.

There are \(O(Wq/M^2)\) numerators for each denominator. In total there are \(O(H'/K)\) pieces, and denominators \(q<Q/D^8\) account for \(O(H'/D^8)\) points. Discard also sums of modulus \(<K/D^8\) per piece. The remaining directions each account for \(O(H'D^8/P)\) points, so at least \(P/D^{16}\) directions carry a sum of size \(\ge K/D^8\), for large \(X\). Along a piece the phase is quadratic, with leading coefficient \(-\gamma aq\). Squaring its sum and collecting by positive difference \(v_2\) yields inner geometric sums bounded by \(\min(\lceil K\rceil,1/(2\|2\gamma aq v_2\|))\), interpreting division by zero as infinity. The diagonal contributes \(O(K)\). Hence at least \(K/D^{18}\) differences satisfy \(\|2\gamma aq v_2\|\le D^{18}/K\). By (3) there is \(q'\le D^{20}\) with \(\|2q'\gamma aq\|\le D^{56}/K^2\). Fix \(q'\) by pigeonholing. The product \(aq\ll P\) occurs at most \(X^{o(1)}\) times, so there are at least \(P/D^{39}\) distinct products. Apply (3) to these products with density \(D^{-40}\). It gives \(q''\le D^{42}\) and
\[
             \|2q'q''d\alpha_x\|\le D^{140}/(K^2P)\ll D^{140}/H'.
\]
Thus (4) holds also here, with \(q=2q'q''d\le R\). This proves the type \(I_2\) assertion including the dependence on the cofactor.

## 4. Recovering one linear frequency from a dense rectangle

This lemma is the part of the inverse argument that needs quantitative control even for linear phases. We work on the circle. A representative denoted by braces lies in \([-1/2,1/2)\).

Let \(A\ge2\). A bipartite graph on two copies of the integers of \([A,2A]\) has at least \(A^2/Z\) edges. On its edges suppose
\[
                         \|m f(n)-n g(m)\|\le Z/L.
\]
The labels need only be defined on vertices with edges. We will use \(Z=V^{10}\), with \(V\to\infty\). Set
\[
 r=2+\lceil 2\log A/\log L\rceil,\qquad V'=V^{10^{2r+7}}.
\]
If \(A,L\ge(V')^{1000}\), there exist an integer \(1\le q_0\le Z^{12}\), a real \(\lambda\), and at least \(A^2/(V^{300})^{100^r}\) edges, up to a harmless factor absorbed in \(V'\), on whose row vertices
\[
                        \|q_0 f(n)-n\lambda\|\le
                            (V^{300})^{100^r}/(A L).                 \tag{5}
\]
In particular the number of distinct such rows exceeds \(A/(V^{300})^{100^r+1}\) for large \(X\).

Here is the elementary row selection used in the proof. From an edge set of size \(A^2/U\) first remove rows of degree \(<A/(4U)\). For \(U^{12}\le T\le A\), partition the columns into \(O(A/T)\) consecutive groups of length at most \(\lceil T\rceil\). Cauchy applied to all row/group occupancies counts \(\gg A^2T/U^2\) ordered pairs of edges in the same group and row. Delete differences \(<T/U^3\) in absolute value, including zero. These account for \(O(A^2(1+T/U^3))\). Reverse negative differences. Pigeonholing over at most \(O(AT)\) possible initial columns and differences yields two fixed columns with difference \(u\) between \(T/U^4\) and \(2T\), incident to the same \(\ge A/U^4\) rows. Retaining all pruned edges of these rows leaves at least \(A^2/U^6\) edges. With integer \(T\) one may take \(u\le T\) by using groups of at most \(T\) consecutive integers.

Initially take \(T=\lfloor Z^{12}\rfloor\) (rounding here only changes the absolute constants in the counting argument). Subtraction at the two columns gives \(\|q_0 f(n)-n\lambda_0\|\le2Z/L\) on the retained rows, with \(q_0=u\le Z^{12}\). Put \(F(n)=\{q_0 f(n)-n\lambda_0\}\), \(G(m)=q_0 g(m)-m\lambda_0\). The relation for these two labels has error at most \(Z^{13}/L\). We start with \(U=Z^{30}\), density at least \(1/U\) and row size \(|F(n)|\le\mu=U/L\).

At each refinement retain the property that \(F,G\) come from the same slope subtraction, the error is \(\le U/L\), and the retained edge set has density at least \(1/U\). Put
\[
             T=\left\lfloor U^{-40}\min(\mu^{-1},A)\right\rfloor .
\]
The bounds below maintain \(\mu\le L^{-1/2}\), and \(L,A\ge(V')^{1000}\), so \(T\ge U^{12}\). If \(\mu=0\) the convention is \(\mu^{-1}=\infty\). At the selected columns \(m_0,m_0+u\) put \(\omega=G(m_0+u)-G(m_0)\). For the selected rows
\[
        \|uF(n)-n\omega\|\le 2U/L,\qquad |uF(n)|\le 2U^{-40}.
\]
Apply (3) to \(\omega\) on these \(\ge A/U^4\) rows. There is \(1\le b\le U^6\) with \(|\{b\omega\}|\le U^{-28}/A\). Both \(buF(n)\) and \(n\{b\omega\}\) have magnitude \(<1/8\), so their difference is bounded in **absolute value** by \(2bU/L\). Subtract the linear slope \(\{b\omega\}/(bu)\) from the two labels (multiplied by their respective vertex indices). The new row size is at most
\[
              \frac{U^{48}}{L}\max(\mu,1/A).
\]
Recenter row representatives if needed. The edge congruences persist and at least \(A^2/U^6\) edges remain. Replace \(U\) by \(U^{100}\). All these operations keep \(q_0\) fixed. Before the last refinement the parameter is at most \((V^{300})^{100^{r-1}}\), well below \(V'\). The multiplier \(U^{48}/L\le L^{-1/2}\). Within the first \(r-1\) refinements the row size is at most \(1/A\), and one more gives (5). This also proves the asserted invariant \(\mu\le L^{-1/2}\). Only row frequencies are needed at the lifted scale.

**Shorter iteration for the scale range near one half.** The same proof permits
\[
 r=\max\{1,\lceil 100\log A/(99\log L)\rceil\},\qquad
 V'=V^{150\cdot100^r},\qquad A,L\ge (V')^{100}.
\]
To verify the constants, before the last refinement every active \(U\) is at most \(V^{300\cdot100^{r-1}}\). Thus \(U^{48}\le(V')^{144/150}\le L^{1/100}\), and the initial \(Z^{30}/L\le L^{-99/100}\). At each refinement the row-size multiplier is at most \(L^{-99/100}\). If the size already reached \(1/A\), a further refinement keeps it there. After the initial selection and \(r-1\) refinements it is at most \(1/A\), since \(L^{99r/100}\ge A\). Throughout, \(U^{52}\le(V')^{156/150}\), so \(\min(\mu^{-1},A)\gg U^{52}\) with power slack and the chosen \(T\ge U^{12}\). Also \(L\gg U^{41}\), as needed in applying (3) to the two columns. At the **last** refinement the error is \(\le U^{48}/(AL)\) and the selected edge density is \(\ge U^{-6}\). Thus the error numerator is at most \(V^{144\cdot100^r}\). The row count is at least \(A/(3V^{18\cdot100^r})\). Both fit \(V'\). The initial common denominator costs at most \(V^{120}\). Fixing it and carrying the previous denominator in §5 also fits \(V'\). Keeping the actual last-step bounds avoids charging for a further update after the last refinement.

## 5. Bilinear terms and a common Mellin twist

Write the component as a convolution with coefficients \(u(a),v(b)\), supported on \(A\le a\le2A\) in the first variable, with \(|u|,|v|\le D\) on the active ranges. Further dyadic splitting and the fixed number of pieces are included in the pigeonholing in §2. Write \(B=X/h\), \(X_j=A^j X,\ h_j=A^j h\) for \(j\ge-1\). Constants in distances and ranges in this section depend only on \(\theta\). All configurations at level \(j\) are \(h_j\)-separated sets in \([c_jX_j,C_j X_j]\) with one frequency per point, hence have at most \(O_\theta(B)\) points. An upper vertex \(y\) connects to a lower vertex \(w\) at multiplier \(a\in[A,2A]\) when
\[
    |y-aw|\le C_j h_j,\qquad
    \|q_j(a\alpha_y-\alpha_w)\|\le V_j/h_{j-1}.                    \tag{6}
\]
The denominator \(q_j\le V_j\) is common at that level. We require at least \(B/V_j\) upper vertices, each with at least \(A/V_j\) distinct multipliers. The constants \(C_j\) in the spatial coordinate can grow with the iteration index, which stays bounded in terms of \(\theta\).

**First configuration.** A maximal \(h\)-separated subset of the bad component starts has \(\gg B/D^2\) points. At each such \(x\), at least \(A/D^5\) multipliers give an inner \(v(b)e(a\alpha_x b)\)-sum of size \(\ge h_{-1}/D^4\) on \((x/a,(x+h)/a]\). Indeed the other terms contribute \(O(h/D^3)\) after multiplication by \(u(a)\), and each term contributes \(O(hD^2/A)\). Round \(x/a\) up to a grid point \(w\in h_{-1}\mathbb Z\). Round both endpoints of the inner sum on a grid of step \(h_{-1}/D^8\) based at \(w\), inside the padded interval \([w-2h_{-1},w+2h_{-1}]\). The error is \(O(D(1+h_{-1}/D^8))\). Round the frequency to a multiple of \(1/J_0\), where \(J_0=\lceil h_{-1}D^8\rceil\). After factoring out the phase at \(\lfloor w\rfloor\), this error is \(O(D h_{-1}^2/J_0)\). The rounded sum has modulus \(\ge h_{-1}/(2D^4)\).

For each of \(O(D^{16})\) endpoint choices, discrete Parseval on \(\mathbb Z/J_0\mathbb Z\) bounds the number of successful rounded frequencies by \(O(J_0h_{-1}D^2/(h_{-1}^2/D^8))=O(D^{18})\). The padded interval has length \(<J_0\). Select one frequency at random from the union of the successful frequencies at each \(w\) with any successes. The expected number of retained \((x,a)\) exceeds \(AB/D^{44}\), so some choice attains that bound. Discard upper vertices with fewer than \(A/D^{50}\) retained multipliers. The discarded edge count is \(O(B A/D^{50})\). This proves (6) for \(j=0\) with \(q_0=1,\ V_0=D^{60}\), lower scale \(L=h/A\) and all upper vertices original bad starts.

**One lift.** Suppose (6) holds between levels \(j\) and \(j-1\), and use \(V=V_j,\ L=h_{j-1}\). Fix one lower neighbor per admissible upper vertex and multiplier. There are at least \(AB/V^2\) incidences. Cauchy on the lower endpoint gives \(\gg A^2B/V^4\) ordered pairs of incidences sharing \(w\). Denote these by \((a_2,y_1,w),(a_1,y_2,w)\). Then \(a_1y_1,a_2y_2\) are within \(O_\theta(h_{j+1})\). Group by the first \(h_{j+1}\)-grid point \(z\) at or above \(a_1y_1\). With this one-sided rounding, \(z\ge X_{j+1}\) also when \(h\) is comparable to \(X\). There are \(O_\theta(B)\) such grid points. For fixed \(z,a_1,a_2\) there are \(O_\theta(1)\) choices for \(y_i\) by separation near \(z/a_i\), then \(O_\theta(1)\) choices for \(w\). Thus at least \(B/V^6\) values of \(z\) each carry at least \(A^2/V^6\) distinct multiplier pairs. For each \(z\) independently choose one \(y_1(a_1)\) and one \(y_2(a_2)\) from the bounded lists. Independent uniform choice on the two sides retains \(\ge A^2/V^7\) pairs for some choice. Their labels obey
\[
      \|a_2 q_j\alpha_{y_1(a_1)}-a_1 q_j\alpha_{y_2(a_2)}\|\le2V/L .
\]
Apply §4 with \(Z=V^{10}\). At every retained \(z\) it produces a row denominator \(b_z\le Z^{12}\) and slope \(\lambda_z\). Fix the same \(b_z=b\) by pigeonholing among the upper vertices. Give \(z\) the label \(\alpha_z=\lambda_z/(bq_j)\). Equation (5) gives (6) between levels \(j+1\) and \(j\), with \(q_{j+1}=bq_j,\ V_{j+1}=V'\) and tolerance denominator \(A L=h_j\). The loss \(Z^{12}\) in the vertex count and the row multiplicity \(O(A)\) in passing from edges to distinct multipliers are covered by \(V'\). Every neighbor used at the preceding level keeps its own earlier edges.

**Exponent budget.** Stop at the least \(m\) such that \(M=A^m\ge X\). Then \(m\le k+1,\ M\le O(X^2)\). At the first lift \(r\le2k+4\) since \(L\gg X^s,\ A\ll X\). At each subsequent lift \(L\ge h>A\) and \(r\le4\). Consequently
\[
      V_m\le D^{10^{\,2+(4k+8+7)+15k}}
           =D^{10^{19k+17}},\qquad V_m^{1000000}<X^{s/1000}.        \tag{7}
\]
The second inequality follows directly from (1). In particular every input \(A,L\gg X^s\) meets the scale assumptions \(A,L\ge(V')^{1000}\) before each application. The iteration uses no compactness limit in the density parameter.

**One twist for many separated starts.** Fix any final upper vertex \(z\). It exists even if the lower bound for the vertex count is fractional. Descend to the original level 0 along one chosen neighbor for each multiplier. This gives at least \(M/\prod_{j=1}^m V_j\) multiplier tuples. Their integer products \(b\in[M,2^mM]\) have at most \(d_m(b)=X^{o(1)}\) preimages, by the fixed-order divisor estimate and the deterministic neighbor choice. Put \(U=V_m,\ Q_0=\prod_{j=1}^m q_j\). Since \(V_{j+1}\ge V_j^2\), \(\prod V_j\le U^2\). Keeping one original start \(x\) per product leaves at least \(M/U^4\) distinct products with
\[
       |z-bx|\ll_\theta M h,\qquad
       \|Q_0(b\alpha_z-\alpha_x)\|\le U^4/h.                         \tag{8}
\]
For the second bound multiply (6) along the path by the product of the lower multipliers and by \(Q_0/q_j\). The former is at most \(2^{j-1}A^{j-1}\), cancelling \(A^{j-1}\) in \(h_{j-1}\). Sum the errors. The first inequality follows by the same telescoping, in the spatial coordinate.

For fixed \(x\) these \(b\)'s occupy an interval of length \(O_\theta(M/B)\) centered at \(z/x\). Thus there are at least \(B/U^5\) different original starts. Since there are \(O_\theta(B)\) separated starts in total, **one** of them has \(\ge (M/B)/U^5\) products. Apply (3) to this fiber with \(P=M/B\ge h\), \(g=U^{-6}\), and target \(Q_0\alpha_x\). This gives \(b_0\le U^7\) and a representative \(\lambda=\{b_0 Q_0\alpha_z\}\) with \(|\lambda|\le U^{18}B/(Mh)\). Now use this same representative in (8) for **all** retained products. With \(q=b_0Q_0\le U^9\) and \(t=2\pi z\lambda/q\), this gives
\[
       |t|\le U^{20}B^2,\qquad
       \|q(\alpha_x-t/(2\pi x))\|\le U^{21}/h.                       \tag{9}
\]
Indeed replacing \(b\) by \(z/x\) costs \(O_\theta((M/B)|\lambda|)\). Along each residue class modulo \(q\), remove the closest integral multiple in the linear derivative of the phase. Over \([x,x+h]\), the derivative of \(t\log n\) changes by \(O(|t|h/X^2)\). Consequently the **sum over classes** of the initial sup norms and the total variations of \(e(\alpha_x n)n^{-it}\) is at most
\[
        O(q+h\|q(\alpha_x-t/(2\pi x))\|+q|t|h^2/X^2)\le U^{32}.
\]
This proves the required degree-one bilinear reduction. All surviving starts share one Mellin twist before the mean-square estimate is applied. The local frequency shape has a precedent in the linear theory of bounded multiplicative functions. [Matomäki, Radziwiłł and Tao, §4](https://arxiv.org/pdf/1812.01224)

## 6. A fixed-twist maximal mean square under GRH

For \(|t|\le X^2,\ l\le X,\ a\bmod l\), on any dyadic range of starts \(x\asymp X\) we have
\[
 \frac1X\int\sup_{0\le v\le 2h}\left|\sum_{\substack{x<n\le x+v\\ n\equiv a\bmod l}}
       \Lambda(n)n^{it}-\frac{\mathbf1_{(a,l)=1}}{\varphi(l)}
       \int_x^{x+v}u^{it}\,du\right|^2dx\ll h\log^C X .             \tag{10}
\]
We give a proof to specify the uniformity. Let \(\chi\) be a Dirichlet character modulo \(l\), and \(d_\chi=1\) for the principal character, 0 otherwise. The Euler product at \(\Re w=2\) bounds \(|L(w,\chi)|\) above and below by absolute positive constants. Periodicity gives \(\sum_{n\le u}\chi(n)=d_\chi\varphi(l)u/l+O(l)\) for \(u\ge1\). Partial integration continues \(L\) to \(\Re w>0\) with the possible simple principal pole. On the open disc of radius \(3/2\) about \(2+i v_0\), the analytic function
\[
                G(w)=L(w,\chi)((w-1)/(w+1))^{d_\chi}
\]
has modulus \(\ll l(2+|v_0|)\) by the same integral. Its value at the center has modulus \(\asymp1\). GRH makes \(G\) nonvanishing throughout the disc, also for induced characters since their omitted Euler factors have no zeros in it. For \(f=\log(G/G(2+i v_0))\) with \(f(2+i v_0)=0\) we have \(\Re f<M\ll\log(2l(2+|v_0|))\) after enlarging \(M\). Apply Schwarz's lemma to \(f/(2M-f)\). At distance \(\ge b\) from the edge this bounds \(|f|\ll M/b\). Cauchy's derivative bound with half that distance gives \(|f'|\ll M/b^2\). Thus on \(1/2+1/\log X\le\sigma\le2\)
\[
  \left|-L'/L(\sigma+i v_0,\chi)-d_\chi/(\sigma+i v_0-1)\right|
          \ll \log^2 X\,\log(2l(2+|v_0|)),                           \tag{11}
\]
interpreted by continuation at the pole.

For details of localization let \(d\nu\) consist of atoms \(\Lambda(n)\chi(n)n^{it}\) at integers minus \(d_\chi\,\mathbf1_{u\ge1}u^{it}du\). The increment \(J_b(x)=\nu((x,e^b x])\) has Mellin transform, with measure \(dx/x\) and kernel \(x^{-z}\),
\[
 \frac{e^{bz}-1}{z}\left(-L'/L(z-it,\chi)-\frac{d_\chi}{z-1-it}\right).
\]
This follows by integrating over \(u e^{-b}\le x<u\) on \(\Re z=2\). It remains the transform in the distributional sense on \(\sigma=1/2+1/\log X\) by pairing Mellin inversion with a smooth compactly supported test function in \(\log x\) and shifting the contour. The test transform decays faster than any inverse power on the intervening strip and (11) bounds the horizontal integrals. Hence the inverse on the new line is the actual locally integrable increment. For \(X^{-1}/C_0\le b\le C_0\), its multiplier is \(O_{C_0}(\min(b,(1+|\Im z|)^{-1}))\). Plancherel and (11) give
\(\int |x^{-\sigma}J_b(x)|^2dx/x\ll b\log^C X\). Split the frequency integral at \(1/b\) and sum the geometric high shells with their logarithmic factors. The normalized square integral on \(x\asymp X\) is therefore \(O(Xb\log^C X)\).

To take all prefixes, use an initial log-length \(b_*\asymp h/X\) large enough to cover \([x,x+2h]\) for the start range. Bisect \([0,b_*]\) down to log-length \(\asymp1/X\). Each prefix consists of at most one piece per level and a remainder of physical length \(O(1)\) costing \(O(\log X)\). At level \(i\) there are \(2^i\) shifted pieces each of normalized second moment \(O(Xb_*2^{-i}\log^C X)\), since the corresponding multiplicative shifts keep \(x\asymp X\). Cauchy over levels and summation give the maximal character bound. Character orthogonality and the triangle inequality in \(L^2\) give (10) for reduced classes. For a nonunit class only powers of primes dividing \(l\) occur, contributing \(O(\omega(l)\log X)\) absolutely. This proves (10).

## 7. Eliminating the structured phases and counting exceptions

For every class \(a\bmod l\) with \(l\le R\), the sum of \(F\) over any interval in the class differs from its length times \(\mathbf1_{(a,l)=1}/\varphi(l)\) by \(O(RX^{o(1)})\). Indeed the divisibility expansion counts a single class modulo \([d,l]\), or an empty intersection, with endpoint error at most one per \(d\le R\). To compute the mean, use the frequency expansion instead. Only primitive additive characters of denominators dividing \(l\) survive averaging along the class. Their coefficients sum to
\(\sum_{j\mid l}\mu(j)c_j(a)/\varphi(j)=\prod_{p\mid l}(1-c_p(a)/(p-1))\).
This is \(l/\varphi(l)\) on units, zero otherwise, and the class has spatial density \(1/l\).

For the type I and \(I_2\) alternatives choose an \(h\)-separated subset of \(E\) of size \(\gg B/D^2\). For type II take the starts from (9), at least \(B/U^5\), and keep the **single** \(t\). In each case the intervals of new origins \([x-h/4,x]\) at the selected starts are disjoint up to endpoints. They lie in \([3X/4,2X]\). Their union has measure at least \(X^{1-s/100}\) for large \(X\), by (7). For an origin \(y\) in one of these intervals, every subinterval of \((x,x+h]\) is a difference of two prefixes in \((y,y+2h]\).

* For (4), or for (9) with \(|t|\le B X^{5s}\), apply (10) at zero twist. Outside a set of measure \(\ll Xh^{-1}X^{20s}\log^C X\) every prefix in every class \(l\le R\) differs from its pole by \(<hX^{-8s}\). This is Chebyshev with at most \(O(R^2)\) classes. The model error \(O(RX^{o(1)})=o(hX^{-8s})\). In (4) the total variation plus initial sup norms of \(e(\alpha_x n)\), summed across classes of \(q\), is \(O(q+h\|q\alpha_x\|)\ll X^{3s}\). In (9), multiply the previously bounded variation by \(O(1+|t|h/X)\), using the product variation inequality **on each class**. The resulting sum is \(\ll U^{32}(1+X^{5s})\ll X^{6s}\). Both cases give a full residual correlation \(o(h/D)\) by Abel summation. The excluded fraction is \(O(X^{-3s})\) since \(24s\le\theta\).

* In (9) with \(|t|>BX^{5s}\), apply (10) at this \(t\), which is \(\le X^2\) in absolute value by (7), (9), and \(\theta>1/3\). The same prefix threshold in all classes \(l\le R\) has the same exceptional measure. The pole integral on any subinterval has size \(O(X/|t|)\ll hX^{-5s}\), by its exact primitive. To control the model twist put \(\Delta=X^{3s}/h\). Exclude origins \(y\) with \(\|m t/(2\pi y)\|<\Delta\) for any \(m\le R U^9\). For fixed \(m\), the fraction of such origins is \(O(\Delta(1+X/(m|t|)))\). The map has derivative of size \(\asymp m|t|/X^2\) on this fixed dyadic range and covers \(O(1+m|t|/X)\) integer neighborhoods. Thus the excluded fraction from all \(m\) is
\[
           O\!\left(X^{5s}U^9/h+(\log X)X^{-2s}\right)\ll X^{-3s/2}.
\]
At other origins write \(n^{it}\) as its exponential linear tangent centered at \(y\) times a function of total variation \(O(1+|t|h^2/X^2)\ll U^{21}\) on \((y,y+2h]\). On a class modulo \(m=[d,q]\le R U^9\), any tangent prefix is \(O(1/\Delta)\) by geometric summation. Summing the \(d\)-expansion gives a uniform bound \(O(h X^{-s+o(1)}U^{21})\) for each model prefix on a \(q\)-class. Multiplying all prefix bounds by \(O(U^{32})\) using (9) still gives \(o(h/D)\). In both bullets (7) leaves power slack.

In each case the removed measure is smaller than the union of the origin intervals. Choosing a remaining origin contradicts the original full correlation at its corresponding \(x\). This proves (2).

**From (2) to two distinct ordinary primes.** Take \(h=\lfloor Y^\theta/16\rfloor\), the left prime bin \(I_x=(x+h/4,x+3h/8]\), and targets \(|N-2x-h|\le h/16\). The whole bin lies strictly below \(N/2\). Its reflected partners lie in \((x,x+h]\), strictly above \(N/2\), with both offsets \(<Y^\theta\). Write \(\vartheta(n)=\mathbf1_{n\text{ prime}}\log n\). Outside another set of origins of measure \(\ll Xh^{-1}X^{16s}\log^C X\), (10) gives the correct pole for every class \(j\le R\) on \(I_x\) with error \(O(hX^{-6s})\). Use two prefixes at \(t=0\). Discarding all proper powers changes this by \(O((1+h/\sqrt X)\log^3 X)\), which fits the error. Indeed for each exponent \(b\ge2\) an interval of length \(O(h)\) at scale \(X\) contains \(O(1+h/\sqrt X)\) possible integer bases by the derivative of \(u^{1/b}\), and there are \(O(\log X)\) exponents. The same bound covers log-product weights in a convolution at a single total. This version applies above as well as below the square root.

Let \(f_x=(\Lambda-F)\mathbf1_{(x,x+h]}\), \(g_x=\vartheta\mathbf1_{I_x}\). For each tested even \(N\), the model convolution equals
\[
       |I_x|\sum_{j\le R}\frac{\mu(j)^2 c_j(N)}{\varphi(j)^2}
                         +O(hX^{-6s} R X^{o(1)}).
\]
To see this, expand \(c_j(N-p)\) over reduced \(p\bmod j\). Their mean is \(\mu(j)c_j(N)/\varphi(j)\), by primitive character sums on the additive circle. The sum of the absolute class coefficients is \(\ll j\tau(j)/\varphi(j)\) at each \(j\), by the divisor formula for \(c_j\). All primes in the bin exceed \(R\). The infinite series is the absolutely convergent Euler product
\[
 \mathfrak S(N)=2\prod_{\ell>2}(1-(\ell-1)^{-2})
                   \prod_{\ell\mid N,\,\ell>2}(\ell-1)/(\ell-2)\ge1
\]
for even \(N\). Compare the first product with the telescoping product over all integers \(\ge2\). Its tail is \(O_\epsilon(\tau(N)R^{-1+\epsilon})=o(1)\). In detail use \(|c_j(N)|\le(j,N)\) at squarefree \(j\), replace \((j,N)\) by \(\sum_{d\mid(j,N)}d\), and sum \(j^{-2+\epsilon}\) on multiples of \(d\) (for \(d>R\), use \(d^{-1+\epsilon}\)). Thus for a missing target \(|(f_x*g_x)(N)|\gg h\), since only proper powers could contribute to the von Mangoldt term with no ordinary pair in these bins.

For a good origin Parseval gives \(\sum_N |f_x*g_x(N)|^2\le (h/D)^2\sum_n |g_x(n)|^2\ll h^3D^{-2}\log^2 X\). It sees at most \(O(hD^{-2}\log^2X)\) missing targets. Each bad origin sees \(O(h)\). Every missing \(Y<N\le2Y\) is tested on a full interval of origins of length \(h/16\). These origins can be integrated in a bounded number of dyadic ranges with \(X\asymp Y\). The slack in \(h=Y^\theta/16+O(1)\) gives \(h\le X\). Fubini and (2) prove Theorem 1, including its stated endpoint comparisons. This conversion never infers primality from positivity of an unrestricted prime-power convolution.

## 7a. A larger sub-Bessel interval

We improve the exponent at the square root by using the final fiber test as soon as the multipliers are dense enough. Throughout this refinement \(1/2\le\theta\le51/100\). Take \(s=1/48,\ R=\lfloor X^{2s}\rfloor,\ D=X^{1/51516000000000000096}\). In the order-four split use a medium product in \([X^{19/100},X^{39/100}]\). The greedy test works since \(2(19/100)<39/100\). Three large factors are impossible since \(3(39/100)>1\). All Möbius factors are below the upper cutoff. If there is no medium product the small cofactor is \(\le X^{19/100}\). The larger cofactor here requires the following extra denominator recovery.

At a start of large type I or \(I_2\) correlation, pigeonhole the cofactor \(d\) into a dyadic block \(d\asymp T_0\) at cost at most \(D\). The number of available terms in an inner sum, with the possible logs included in the bound, is at most \((h/T_0)D\) for large \(X\), by the divisor estimate in §2. The cofactor coefficient is at most \(D\). Thus at least \(T_0/D^8\) distinct \(d\)'s have inner correlation \(\ge h/(T_0D^6)\), by the triangle inequality as in the first configuration. Removing the logs by partial summation costs at most another factor \(D\). For each of these \(d\), a single geometric sum, or the lattice calculation of §3 with local density parameter \(D_1=D^2\), gives
\[
             l_d\le D^{130},\qquad
             \|l_d d\alpha_x\|\le D^{300}T_0/h .
\]
Here \(l_d\) is a positive integer frequency denominator. To check the scales for the lattice calculation, \(K\gg X^{(3\theta-1-38/100)/4}\gg X^{3/100}\). Both unrestricted factors exceed a constant times \(X^{39/100}\), so \(Q\gg X^{39/100-(1+\theta)/4}\gg X^{1/100}\). These margins dominate \(D_1^{1000}\). The lower correlation after removing the weights exceeds \((h/d)/D_1^6\). Section 3 gives \(2q'q''\le D_1^{63}\) with error \(O(D_1^{140}d/h)\), as required. For the model \(F\) the single-factor proof applies since \(R\le X^{19/100}\).

If \(T_0<D^{400}\), one successful \(d\) gives a denominator and a value of \(h\|q\alpha_x\|\) both \(\le D^{800}\). Otherwise fix \(l_d\) on \(\ge T_0/D^{140}\) integers. Apply (3) to \(l_d\alpha_x\), \(P\asymp T_0\) with this density and tolerance \(D^{300}T_0/h\). The tolerance is \(o(D^{-140})\). It gives the same bounds \(q,h\|q\alpha_x\|\le D^{800}\). Thus (4) applies with the new \(s,D\).

For type II we have \(X^{19/100}\ll A\ll X^{39/100}\). In (8)–(9), the only use of \(M\ge X\) was to guarantee a sufficiently long interval \(P=M/B\) for (3), in particular \(P\gg U^{12}\). The telescoping, fixed-order divisor bound, and upper bound on \(|t|\) do not require \(M\ge X\). Stop as follows.

| size of \(A\) | lifts | upper bounds for successive \(r\) | \(M/B\) | upper bound for \(\log_D U\) |
|---|---:|---|---|---:|
| \(A\le X^{26/100}\) | 3 | \(2,1,1\) | \(\gg X^{7/100}\) | \(E_s=20\,250\,000\,000\,000\,000\) |
| \(A>X^{26/100}\) | 2 | \(4,1\) | \(\gg X^{2/100}\) | \(E_l=13\,500\,000\,000\,000\,000\) |

Use the shorter iteration in §4 with \(L=h/A,h,Ah\) at the successive lifts. In the first row the initial value of \(100\log A/(99\log L)\) is at most \(100(0.26)/(99(0.50-0.26))+o(1)<2\). In the second it is at most \(100(0.39)/(99(0.50-0.39))+o(1)<4\). At every later lift it is \(<1\). Starting with \(V_0=D^{60}\) gives \(E_s=60(150\cdot100^2)(150\cdot100)^2\) and \(E_l=60(150\cdot100^4)(150\cdot100)\).

Set \(c_*=1/[48(53E_s+2)]\). For \(e=E_sc_*\) in the first row and \(e=E_lc_*\) in the second, \(100e\) is respectively below \(19/100,11/100\). Thus \(A,L\ge U^{100}\) at every lift with power slack. Also \(12e\) is respectively below \(7/100,2/100\), as the product-fiber test requires. Both satisfy \(32e<s,\ 5e<s/10\). The selected origin intervals cover measure at least \(X^{1-s/10}\). In the large-twist test the final model bound is \(O(hX^{-s+o(1)}U^{53})\). We have \(53E_sc_*+2c_*=s\), so even the larger row leaves one full power of \(D\) in reserve after comparison with \(h/D\). In the small-twist test \(U^{32}X^{5s}\ll X^{6s}\). All removed fractions in §7 are \(O(X^{-3s/2})\) or smaller and \(q\le R\). This proves (2) and the prime conversion at the improved exponent. For this stopping schedule the large-twist budget requires \((53E_s+1)\eta<s\). The displayed choice nearly exhausts that constraint. Using the unrefined index 48 alone would give only \(1/(48\cdot10^{944})\).

## 8. The one-third boundary of the decomposition

At \(\theta=1/3\), three unrestricted factors of logarithmic sizes \((1/3,1/3,1/3)\) have no nonempty subproduct of size between \(X^s\) and \(X^{1/3-s}\) for any fixed \(s>0\). All three are too large to put in the small cofactor. They occur among the allowed order-four boxes, for instance with restricted factors equal to one. The same example works for \(1/4<\theta\le1/3\). It is an exact obstruction to the **exhaustive type I / two smooth factors / bilinear split with polynomial margins**. It does not assert that the corresponding terms cannot cancel after summing the identity.

There is also a geometric obstruction to extending the lattice-line approach to balanced triples. Take three factors in a fixed compact multiple of \(X^{1/3}\). On any nonconstant lattice progression of step vector \(v\), interpolate between its ends and set \(f(t)=\sum_{i=1}^3\log(n_i+t v_i)\). On the full real segment,
\[
                 -f''(t)=\sum_i\frac{v_i^2}{(n_i+t v_i)^2}
                      \gg |v|^2 X^{-2/3}.
\]
If the integer products stay in an interval of length \(h\) at scale \(X\), the log values oscillate by \(O(h/X)\) at those integers. On the longest even number of steps \(2J\) use endpoints and their integer midpoint. Twice integrating the curvature bound gives \(f(J)-(f(0)+f(2J))/2\gg J^2|v|^2 X^{-2/3}\). Thus progression length is \(O(1+\sqrt{h/X^{1/3}}/|v|)\). At and below one third this is bounded even before imposing a phase. The order is sharp for unit-size steps, since \((m-j)m(m+j)=m^3-mj^2\) with \(m\asymp X^{1/3}\). Already for the two-factor partition, having a nonempty Farey choice \(M/H'\le Q\le M/(WH')^{1/4}\) requires \(H'^3\ge W\). Useful lengths require a power margin.

The proposed dual length \((X/h)^3\) omits a normalization. For a smooth *untwisted*, conductor-one ternary divisor sum the Mellin weight around \(X\) cuts height at scale \(X/h\), up to rapidly decaying tails. On applying the zeta functional equation to \(\zeta(z)^3\), the dual phase has \(t\)-derivative \(\log(nX)-3\log(|t|/(2\pi))+O(1/|t|)\) up to sign and the relative variation of the support. This follows by differentiating Stirling's formula in the gamma quotient. Stationarity puts the dual index at scale \((|t|/(2\pi))^3/X\), hence the natural largest scale is \(X^2/h^3\), equal to \(X\) at \(h=X^{1/3}\). The calculation for this smooth transform gives no lower bound on an exponential sum, much less on a supremum over arbitrary additive twists. The rigorous obstruction here concerns the factor split and long lattice lines. A polynomial saving for the ternary-divisor residual uniformly on the whole additive circle below one third remains outside this proof. [Lester, variance of divisor sums](https://arxiv.org/abs/1502.01170)

**A positive test below one third.** Under RH alone, write the polar part of \(\zeta(z)^3\) at 1 as \(\sum_{j=1}^3 A_j/(z-1)^j\), and set \(P(v)=\sum_{j=1}^3 A_j v^{j-1}/(j-1)!\). For every fixed \(0<\theta\le1/3\), \(h\asymp X^\theta\), outside a set of starts of measure \(O_\theta(X^{1-\theta/2})\),
\[
 \sup_{\|\alpha\|\le X^{\theta/16}/h}\ \sup_{0\le v\le h}
 \left|\sum_{x<n\le x+v}\big(d_3(n)-P(\log n)\big)e(\alpha n)\right|
 \ll_\theta h X^{-\theta/16}.
\]
This allows the frequency within the indicated arc to depend on the start. It pinpoints the remaining problem for a full-circle supremum.

Here are the moment estimates. Take \(\delta=\epsilon=\theta/32\). On \(\sigma=1/2+\delta\),
\(\zeta(\sigma+it)^3=O_{\delta,\epsilon}((2+|t|)^\epsilon)\).
To derive it from RH use \(G(z)=(z-1)\zeta(z)/(z+1)\) as in §6. Choose the analytic branch of \(\log G\) on the nonvanishing half-plane that agrees for \(\Re z>1\) with the Euler logarithm plus \(\log(z-1)-\log(z+1)\). This logarithm is bounded there. On the line \(1/2+\delta/2\) its modulus is \(O_\delta(\log(3+|t|))\), by the same centered-disc Schwarz estimate as in (11), before differentiation. Apply the strip maximum principle at height \(t\) to \(e^{(z-it)^2}\log G(z)\). On the left boundary the Gaussian makes the supremum \(O_\delta(\log(3+|t|))\). On the right it is \(O(1)\). Interpolating these boundary bounds gives \(O_\delta((\log(3+|t|))^{1-\lambda})\) on \(\Re z=1/2+\delta\) at height \(t\), with \(\lambda=(\delta/2)/(3/2-\delta/2)>0\). This interpolation follows by dividing by the exponential of the affine function interpolating the log bounds and using the maximum principle on growing rectangles. The Gaussian controls their horizontal sides. Exponentiating and restoring the bounded pole factor on the test line gives the claim.

For the measure with atoms \(d_3(n)\) minus \(P(\log u)\mathbf1_{u\ge1}du\), the Mellin transform is \(\zeta(z)^3-\sum_j A_j/(z-1)^j\) on the initial line 2. The subtraction cancels the whole pole. As in §6, for a log-length \(b\) between a constant times \(1/X\) and \(O(1)\), Plancherel on \(1/2+\delta\) bounds the normalized local square integral of its increment by \(O_\theta(X^{1+2\delta}b^{1-2\epsilon})\). Indeed integrate \(\min(b^2,(1+|t|)^{-2})(2+|t|)^{2\epsilon}\), splitting at \(1/b\). For all prefixes, the \(2^i\) pieces at level \(i\) have \(2^ib\asymp h/X\) and \(b^{-2\epsilon}\ll X^{2\epsilon}\). The terminal \(O(1)\)-length remainder is \(X^{o(1)}\) by the divisor bound. Cauchy over the logarithmically many levels yields a maximal normalized second moment \(\ll_\theta hX^{\theta/4}\), since \(2\delta+2\epsilon=\theta/8\). Replacing the integral of \(P(\log u)\) by its sum costs \(O(\log^2 X)\) on every prefix, by integral comparison or its first derivative. Chebyshev at \(hX^{-\theta/8}\) removes a fraction \(O_\theta(X^{-\theta/2})\). Summation by parts costs at most \(1+2\pi h\|\alpha\|\) on the surviving starts. This proves the asserted simultaneous arc bound.

## 9. Variable-radius even operators and one exceptional set

Let \(N\ge2\) be even, \(0<H\le N/3,\ r=H/N\), \(J_r=[1/2-r,1/2+r]\). The even space is \(H^1_0(J_r)^{\rm even}\). Retain the AN1 norm
\[
 Q(\phi)=\frac1{2\pi}\int_{J_r} h_N(u)|u\phi'(u)-\phi(u)/2|^2\,du,
 \qquad h_N(u)=\left((Nu)^{-2/\log N}+(Nu)^{-1/4}\right)^{-1}.
\]
Write an overbar for reflection average. With \(y(v)=\phi(1/2+v)\), \(0\le v\le r,\ y(r)=0\), integration by parts yields
\[
 Q=\pi^{-1}\int_0^r(p|y'|^2+V|y|^2),\quad
 p=\overline{u^2h_N},\qquad V=\overline{3h_N/4+u h'_N/2}
\]
evaluated at \(u=1/2+v\). The variational boundary at 0 is Neumann. The coefficients are uniformly bounded and uniformly positive on the stated windows because \(u\in[1/6,5/6]\), where \(h_N\) and its first two derivatives converge uniformly to \(e^2,0,0\). These convergences follow by differentiating the two powers with \(u\) bounded away from zero. For bounded remaining \(N\), positivity follows directly from \(h_N>0,\ h_N'>0\).

Let \(k_u\) represent evaluation in \(Q\), and put \(w_n=\mathbf1_{(n(N-n),N)=1}\Lambda(n)\Lambda(N-n)\). Set
\[
 A=\mathfrak S(N)\int_{J_r} k_u\otimes k_u\,du,\quad
 B=N^{-1}\sum_{n/N\in J_r}w_n k_{n/N}\otimes k_{n/N},\quad T=A-B .
\]
Reflection identifies \(k_u=k_{1-u}\). Endpoints represent zero. Cauchy on the derivative gives norm continuity of the evaluation map \(u\mapsto k_u\), so the integral converges in trace norm and \(B\) is positive finite rank. The continuum eigenvalues are \(2\pi\mathfrak S(N)/\kappa_j\), where \(\kappa_j\) are the mixed-boundary eigenvalues of \(-(py')'+Vy\). This follows by taking the quotient of \(2\mathfrak S(N)\int_0^r |y|^2\) by \(Q\).

The lowest eigenvalue of \(-d^2/dv^2\) on this half-window is \((\pi/(2r))^2\), by the cosine basis. Derivative comparison below and the first cosine trial above give the ground scale \(a=\lambda_1(A)\asymp \mathfrak S(N)r^2\). More precisely \(p(0)=h_N(1/2)/4\) in the \(v\)-coordinate, and reflection and the uniform second derivative bound give \(p(v)=p(0)+O(r^2)\). Thus as \(r\to0\),
\[
                 a=\frac{8}{\pi p(0)}\,\mathfrak S(N)r^2(1+O(r^2)). \tag{12}
\]
This constant uses the original norm, with no length-dependent renormalization. For large \(N\), \(p_-\ge e^2/5,\ p_+\le 2e^2/5,\ V_+\le e^2\). The second cosine mode and the minimax comparison give \(\kappa_1/\kappa_2\le (2+20r^2/\pi^2)/9<1/4\), so the first gap \(g\ge3a/4\).

**Simultaneous discrepancy.** Use the simultaneous-radius form of AN1 Theorem A. Let \(\alpha_*=1/4\) for the published covering input used there, or \(1/2\) with its specified Raghavan input. Fix \(0<\beta,\sigma,\rho<\alpha_*\), and write \(L_Y=\log Y\). Choose \(\sigma_1,\rho_1\) strictly between \(\max(\beta,\sigma,\rho)\) and \(\alpha_*\). From AN1, apart from **one set** of \(O_{\beta,\sigma,\rho}(\sqrt Y e^{-L_Y^\beta})\) even totals, every radius from \(H_0=Y e^{-L_Y^{\sigma_1}}\) to \(Y/3\) has ordered prime log-weight \(2H\mathfrak S(N)(1+O(e^{-L_Y^{\rho_1}}))\). This is the external arithmetic input to Theorem 2. [AN1, Theorem A and §4](../wave20_1plus1_shrinking_short_aquila_grh/THEOREMS.md)

For each such total let \(M(u)\) be the arithmetic mass \(N^{-1}\sum w_n\) at right-half nodes with \(0<n/N-1/2\le u\). Dividing the ordered count by two counts the distinct right atoms, with at most \(O(\log^2N)\) midpoint error before normalization. Distinct primes are automatically units modulo their sum. Adding the coprime proper-power atoms costs \(O(N^{-1/2}\log^3 N)\) in total by counting powers and their reflections. For \(u\le H_0/N\), monotonicity bounds the entire mass by that at \(H_0/N\). Consequently, for **every** \(Y e^{-L_Y^\sigma}\le H\le Y/3\),
\[
  \sup_{0\le u\le r}|M(u)-\mathfrak S(N)u|
  \ll\mathfrak S(N)r\left(e^{-L_Y^{\rho_1}}+
             e^{L_Y^\sigma-L_Y^{\sigma_1}}+
             Y^{-1/2}e^{L_Y^\sigma}\log^3 Y\right).                 \tag{13}
\]
This estimate applies also to the prime-only mass. The smaller initial radius matters, since an asymptotic for the mass at the smallest *tested* radius alone would allow concentration near its boundary.

Write \(\Delta\) for the supremum in (13). Integration by parts for the cumulative signed measure gives
\[
 |\langle T y,y\rangle_Q|\le 2\Delta\int_0^r|(|y|^2)'|
 \le4\Delta\|y\|_2\|y'\|_2\le(8r/\pi)\Delta\|y'\|_2^2 .
\]
The midpoint has zero arithmetic weight by coprimality for \(N>2\), and \(\Lambda(1)=0\) at \(N=2\). There is no boundary term because \(y(r)=0\) and the mass function starts at zero. Using \(Q\ge (p_-/\pi)\|y'\|_2^2\) and (12)'s two-sided scale comparison, the absolute Rayleigh bound gives \(\|T\|/a\le \tfrac12 e^{-L_Y^\rho}\) for all sufficiently large \(Y\), simultaneously for all these radii. The slack in \(\sigma_1,\rho_1\) absorbs all fixed constants. In \(w=az\), therefore, both the closed disc \(|w|\le e^{L_Y^\rho}\) and the closed positive segment up to the same endpoint have nonvanishing ordinary determinant. Each factor \(1-z\lambda_j(T)\) is nonzero there. The trace-class product converges locally uniformly, and its tails are bounded away from zero at each fixed \(z\) by \(1-\sum_{j>J}|z\lambda_j|\).

To connect with the ground-mass test, put \(t_+=\max(0,\sup\sigma T)\), \(m=\langle Be,e\rangle_Q\) for a unit ground vector of \(A\), and \(b=\|B\|\). Then \(a-t_+\le m\), and \(gm\le(g+b)(a-t_+)\). For the second inequality use \(B\succeq(Be\otimes Be)/m\) when \(m>0\). Adding this rank-one lower bound to \(g(I-e\otimes e)\) gives determinant \(gm\) on the plane spanned by \(e,Be\), extended by a perpendicular direction if necessary, and trace at most \(g+b\). The orthogonal complement has value \(g\). The case \(m=0\) follows from \(T\preceq A\). If the positive-part convention is active, \(gm/(g+b)\le g\le a\) still gives the claim. On the simultaneous set, \(m\ge 3a/4,\ b\le5a/4\) eventually by (13) and the form bound, so these inequalities alone give \(t_+\le3a/4\). The two-sided form bound supplies the stronger complex disc.

The exceptional set can even be chosen independently of the three fixed exponents. Choose \(a_j\uparrow\alpha_*\) strictly from below. For each \(j\) the preceding result with \(\beta=\sigma=\rho=a_j\) holds beyond some \(Y_j\), with exceptional size at most \(\sqrt Y\exp(-\tfrac12(\log Y)^{a_j})\) after enlarging \(Y_j\). Choose the \(Y_j\) increasing to infinity. On each dyadic range parameter \(Y\), use only the set for the largest \(j\) with \(Y_j\le Y\). For any fixed \(\beta,\sigma,\rho<\alpha_*\), eventually \(a_j\) exceeds their maximum by a fixed positive margin. This one choice of exceptional totals then meets the requested size, covers every requested radius, and gives the stated norm bound. This last selection has no explicit starting threshold.

**Prime-only criterion and endpoints.** The ground vector is strictly positive in the interior and simple. A minimizing eigenfunction may be replaced by its absolute value. An interior zero would have zero derivative, contradicting uniqueness of the second-order initial value problem. At the reflecting center the Neumann condition gives the same conclusion. Its value and the Neumann condition determine it up to scalar. Compactness, or the two Rayleigh inequalities, now gives \(t_+=a\) exactly at zero ground mass. Thus for \(B\) retaining only distinct ordinary-prime atoms, the ordinary determinant is nonzero throughout \([0,1/a]\) exactly when an **interior** prime pair exists. On the common good set (13) also supplies interior distinct pairs at every requested radius. Use the retained prime-only mass in this equivalence. The full von Mangoldt criterion in isolation counts proper powers as well.

For a closed arithmetic radius at an arbitrary total, including its two endpoints, take any strictly larger symmetric profile radius \(H'<N/2\) and cut the atoms at the requested \(H\). Use the continuum ground of that larger profile. The same proof gives the exact closed-window equivalence. On the prescribed profile of radius exactly \(H\) such an equivalence for endpoint-only pairs is false. At \(N=131072,H=15\) both closest prime atoms are Dirichlet endpoints and every smaller offset fails. The prime-only determinant on that exact profile vanishes at \(z=1/a\) even though the closed window contains the pair in §10.

## 10. Two-sided finite certificates

Use the fixed profile \(r=1/6\) at each of these seven totals. Write \(S_N=\mathfrak S(N),\ \mu=a/S_N,\ \tau_+=\max(0,\sup\sigma T)/S_N,\ \tau_-=\max(0,-\inf\sigma T)/S_N\). For a positive spectral test \(t\) put \(\eta=t/(2\pi)\). With \(E(y)=\int(p|y'|^2+V|y|^2)\), the two pencils, up to a common positive scalar, are
\[
   \eta E(y)\mp\left(\int |y|^2-\sum_j m_j|y(v_j)|^2\right),
           \qquad m_j=w_{n_j}/(NS_N),\quad v_j=n_j/N-1/2>0 .
\]
The factor two from the even extension enters both the integral and the atoms. Remove the atoms in the first pencil for the pure ground test. Start with 512 half-window cells, insert every nonzero right atom in the two signed pencils and use the unaugmented mesh for the pure pencil. The sieve marks powers of prime bases and enforces the coprimality factor. All breakpoints are exact rational numbers. The singular series uses its Euler product through \(10^6\), with any remaining reciprocal-square tail bounded by comparison with the sum over integers.

**Comparison on the full function space.** On a cell of length \(d\) write \(y=u+v\), where \(u\) interpolates its endpoint values and \(v\) vanishes at both endpoints. Use lower coefficient enclosures \(p^-,V^-\). The constant-coefficient derivative cross term vanishes. Put \(D_v=\eta p^-\|v'\|_2^2\), \(k=\eta p^-/d\), \(b=cd^2/(\pi^2\eta p^-)\). The Dirichlet Poincaré inequality gives \(c\|v\|_2^2\le bD_v\). In the positive-axis pencil \(c=1-\eta V^->0,\ b<1\), and completing the square gives \(D_v-c\|u+v\|^2\ge-c\|u\|^2/(1-b)\). In the negative-axis pencil \(c=1+\eta V^->0\). Weighted Cauchy in \(\|u\|\le\|u+v\|+\|v\|\) gives \(D_v+c\|u+v\|^2\ge c\|u\|^2/(1+b)\). For an upper comparison restrict to \(v=0\) and use \(p^+,V^+\). Every strictly negative full subspace injects by nodal interpolation into a strictly negative subspace of its lower matrix. A strictly negative upper-spline subspace gives the reverse index bound.

The local stiffness stencil has entries \(1,-1;-1,1\) and coefficient \(k\). The mass stencil has entries \(2,1;1,2\) and coefficient \(d/6\) times the effective signed mass. Both unsigned stencils are positive semidefinite. Lower and upper integer matrices round the signed coefficients and the signed atom diagonals outwards. Integer scales are \(10^{12}\) for the positive pencil and \(10^9\) for the negative pencil. Directed interval recurrences count the signs of the nonzero pivots, and every bisection endpoint is retested. The physical enclosures and their elementary functions are taken from the preceding tracks. [AN1 two-sided implementation](../wave20_1plus1_shrinking_short_aquila_grh/shrinking_aquila_lab.py) · [Positive pencil and rounding](../wave19_1plus1_aquila_energy_liliu/aquila_liliu_lab.py) · [Rebuilder for these seven totals](subsqrt_centered_grh_lab.py)

For independent rational checks write \(d_i,c_i\) for the diagonal and off-diagonal entries. The successive leading minors obey \(P_0=1,\ P_1=d_1,\ P_i=d_iP_{i-1}-c_{i-1}^2P_{i-2}\). Every tested pivot is nonzero and equals \(P_i/P_{i-1}\). At pivot \(p\), replacing \(x_i\) by \(x_i+(c_i/p)x_{i+1}\) is an invertible linear change and decreases the next diagonal by \(c_i^2/p\). Iteration proves rational congruence to the diagonal pivot form. The number of sign changes in the consecutive minors is its negative index. All comparisons also hold over the reals by the same rational changes of basis. Alongside the two positive-definiteness tests and one explicit negative ground-trial vector per target, the kernel certifies seven additional matrices per target this way. These locate all three endpoint bands and verify the tail counts.

**Exact elimination of the infinite tail.** Split \(A/S_N=D\oplus A_2\) at its leading \(K\) continuum modes, and write \(B/S_N=\left(\begin{smallmatrix}M_0&C^*\\ C&B_2\end{smallmatrix}\right)\). At \(s>\lambda_{K+1}(A/S_N)\), the tail \(sI-A_2+B_2\) is strictly positive. Minimizing the full form at prescribed head vector gives the Schur complement
\[
 S_K(s)=sI-D+M_0-C^*(sI-A_2+B_2)^{-1}C,\qquad
 (s-\tau_+)I\preceq S_K(s)\preceq(s+\tau_-)I.
\]
For the lower estimate use the full lower form bound and \(s>\tau_+\) at each tabled cut. Taking zero tail gives the upper estimate. Both pure comparison matrices count exactly \(K\) negative directions at the cut. The tail was already below the lower positive signed cut, which has one negative direction in both signed comparisons. At the upper positive cut the lower signed pencil has none. Thus the bracket concerns a change of sign of the actual head after all remaining modes have been eliminated. For \(z=1/(S_Ns)\) and physical tail compression \(T_{22}\), block elimination yields
\[
   \det\nolimits_1(I-zT)=\det\nolimits_1(I-zT_{22})\det\big(S_K(s)/s\big).
\]
The triangular factors differ from the identity by finite-rank square-zero operators and have determinant one. In the table **all spectral entries, the cut and the Schur interval are in ticks of \(10^{-9}\)**. The dimensionless head determinant is between \((l/s)^K\) and \((u/s)^K\) with the tick units cancelling. Each off-diagonal has magnitude at most \((u-l)/2\) ticks in every orthonormal head basis, by subtracting the interval midpoint times the identity.

| \(N\) | \(\mu\) | \(\tau_+\) | \(\tau_-\) | \(K\) | cut \(s\) | Schur interval \([l,u]\) |
|---:|---:|---:|---:|---:|---:|---:|
| 22028 | [64036366, 64121038] | [5584172, 5592058] | [1575878, 1578828] | 2 | 5593058 | [1000, 7171886] |
| 30030 | [62062903, 62144805] | [1138730, 1141404] | [1467028, 1470819] | 4 | 1142404 | [1000, 2613223] |
| 32768 | [61533924, 61615084] | [979314, 980917] | [10824805, 10840290] | 4 | 981917 | [1000, 11822207] |
| 33646 | [61375858, 61456796] | [4396157, 4402502] | [900315, 902100] | 2 | 4403502 | [1000, 5305602] |
| 65536 | [57712247, 57788035] | [1482861, 1485985] | [1135013, 1138210] | 3 | 1486985 | [1000, 2625195] |
| 100000 | [55682298, 55755228] | [967383, 968939] | [4764559, 4772322] | 4 | 969939 | [1000, 5742261] |
| 131072 | [54488583, 54559831] | [3398356, 3402952] | [250341, 251557] | 2 | 3403952 | [1000, 3655509] |

The following endpoints for \([0,R_+]\), \([-R_-,0]\) and \(|w|\le R_{\rm disc}\) include their boundaries. The \(w=az\) endpoints use the lower ground tick and the outward upper signed ticks, with strict integer division rounded inwards. The \(z\) endpoints use the outward upper singular series bound in the physical normalization.

| \(N\) | positive \(w\) | negative \(w\) magnitude | disc \(w\) | positive \(z\) | negative \(z\) magnitude | disc \(z\) |
|---:|---:|---:|---:|---:|---:|---:|
| 22028 | 11.451 | 40.559 | 11.451 | 135.415 | 479.629 | 135.415 |
| 30030 | 54.374 | 42.196 | 42.196 | 171.074 | 132.759 | 132.759 |
| 32768 | 62.731 | 5.676 | 5.676 | 772.124 | 69.868 | 69.868 |
| 33646 | 13.941 | 68.036 | 13.941 | 172.026 | 839.535 | 172.026 |
| 65536 | 38.837 | 50.704 | 38.837 | 509.688 | 665.422 | 509.688 |
| 100000 | 57.467 | 11.667 | 11.667 | 586.252 | 119.028 | 119.028 |
| 131072 | 16.012 | 216.605 | 16.012 | 222.568 | 3010.808 | 222.568 |

**Removing all proper powers.** Normalize the ground eigenfunction by \(\|\phi\|_\infty=1\) and write \(c_N=\int_{J_{1/6}}|\phi|^2=2\|y\|_2^2\). Then \(1\le2\|y\|_2\|y'\|_2\), by integrating from a maximum to the fixed endpoint. Hence \(c_N\ge\sqrt{p_-/\kappa_1}\). The logarithmic derivative \(u h_N'(u)/h_N(u)\) lies between \(2/\log N\) and \(1/4\) for these totals, so \(h_{\max}/h_{\min}\le 2^{1/4}<2\). On this profile \(p_-\ge h_{\min}/4,\ p_+\le5h_{\max}/18,\ V_+\le7h_{\max}/8\). The first cosine trial gives \(\kappa_1/p_-\le20\pi^2+7<400\). In particular \(c_N>1/20\). Testing the normalized ground state gives
\[
  N^{-1}\sum_n w_n|\phi(n/N)|^2 \ \ge\ c_N S_N(1-\tau_+/\mu).
\]
The proper-power column bounds the total ordered normalized log-weight of all allowed pairs with at least one proper power. Since \(|\phi|\le1\), subtracting this upper bound from the ground mass lower bound leaves positive mass at ordinary distinct primes in every row. The ordinary witnesses and their minimal offsets are also verified independently by trial division.

| \(N\) | closest distinct prime pair | offset | ordered prime pairs | ordered pairs with a proper power | proper mass upper | ground mass lower |
|---:|---:|---:|---:|---:|---:|---:|
| 22028 | 10957 + 11071 | 57 | 100 | 6 | 0.011745633 | 0.060262122 |
| 30030 | 15013 + 15017 | 2 | 552 | 12 | 0.017340280 | 0.251353259 |
| 32768 | 16249 + 16519 | 135 | 156 | 10 | 0.012865839 | 0.064963752 |
| 33646 | 16763 + 16883 | 60 | 154 | 2 | 0.000623274 | 0.061284414 |
| 65536 | 32693 + 32843 | 75 | 278 | 0 | 0.000000000 | 0.064316325 |
| 100000 | 49877 + 50123 | 123 | 514 | 0 | 0.000000000 | 0.086489813 |
| 131072 | 65521 + 65551 | 15 | 454 | 8 | 0.003745336 | 0.061893243 |

## 11. Formal statements and reproducibility

The package pins Lean 4.36.0 and has no external Lake dependencies. The exponent module proves positivity of the closed rational formula for every rational input in the stated range, the benchmark values, the stopping margins and the strict sub-Bessel comparison. The factor theorem applies to any finite list of nonnegative rational factor exponents with the specified Möbius cap and total slack. It includes the two cutoff choices and the one-third counterexample. The analytic proof extends these inequalities to real exponents as written above. The windows module proves the quadratic scaling comparison from the mixed-boundary bounds, the Rayleigh inequality for a single good-set predicate and universally quantified radii, and the prime-only segment equivalence and closed-disc implications under the stated spectral hypotheses. [Exponent arithmetic](../../lean/SubSqrtCenteredGRH1Plus1/SubSqrtCenteredGRH1Plus1/Exponents.lean) · [Factor classification](../../lean/SubSqrtCenteredGRH1Plus1/SubSqrtCenteredGRH1Plus1/Factors.lean) · [Variable-radius criteria](../../lean/SubSqrtCenteredGRH1Plus1/SubSqrtCenteredGRH1Plus1/Windows.lean)

The rational matrix argument checks the packed stencils against the continuum comparison interfaces. It proves an invertible linear congruence and counts the negative pivots of each additional test. The seven Schur bounds retain the minimizing tail as a variable. Init/Std has no built-in prime predicate at this version. The package defines \(\mathrm{Nat.Prime}(n)\) by \(n\ge2\) and the assertion that every divisor is 1 or \(n\), proves its trial-division criterion and returns both prime predicates, their inequality, their exact sum and both centered bounds. It proves that no smaller integer radius can work for each target, and that the open radius 15 fails at 131072. [Rational congruence proof](../../lean/SubSqrtCenteredGRH1Plus1/SubSqrtCenteredGRH1Plus1/Inertia.lean) · [Matrix certificates](../../lean/SubSqrtCenteredGRH1Plus1/SubSqrtCenteredGRH1Plus1/MatrixChecks.lean) · [Closest-prime statements](../../lean/SubSqrtCenteredGRH1Plus1/SubSqrtCenteredGRH1Plus1/Closest.lean)

The GRH mean square, the adaptive linear-frequency analysis, the Hilbert-space realization and the passage from the physical coefficient intervals to rational pencils are proved in the manuscript or in the specified interval routines. The Lean proofs take their explicitly stated analytic comparison hypotheses. The finite arithmetic witnesses have no GRH or spectral hypothesis. The following commands reproduce the results from the indicated directories. The verifier rebuilds the JSON and packed Lean source in memory and compares both byte for byte.

```sh
# In tracks/wave21_1plus1_subsqrt_centered_grh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 subsqrt_centered_grh_lab.py --verify

# In lean/SubSqrtCenteredGRH1Plus1
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubSqrtCenteredGRH1Plus1
```

All four commands exited successfully on the pinned toolchain. Python reproduced both files exactly. The build completed 30 jobs. The axiom audit covered 848 declarations, including 435 public and 87 private theorem declarations. Its dependency set was exactly `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel checker passed. [Axiom auditor](../../lean/SubSqrtCenteredGRH1Plus1/VerifyAxioms.lean) · [Exact endpoint and prime-pair data](results.json)
