# AC4. One signed sieve weight in binary Goldbach

For an integer start \(X\), put \(L=\log X\). An exception is an **even** \(N\ge4\) in \((X,X+H]\) lacking the stated representation \(N=p+q\), with both \(p,q\) prime. Almost all below means \(O_{A,\text{exponents}}(HL^{-A})\) exceptions for **each** fixed \(A>0\), uniformly in sufficiently large starts. The proofs of AC4.1 and AC4.2 use unconditional inputs throughout.

| Result | Range | Evidence |
|---|---|---|
| AC4.1, asymmetric Bessel bound | Every finite pair of weights and measurable minor set | Identity and inequality in §1 |
| Centered, both distances from \(N/2\) at most \(H=\lfloor X^\theta\rfloor\) | \(4/7\le\theta<1\) | Baker–Harman's binary coefficient theorem and the covering argument in §2 |
| Proposed centered extension | \(17/30<\theta<4/7\) | Conditional on a positive-density lower weight with the Fourier bounds in §2. A specific block of the published lower weight fails the proposed regrouping |
| AC4.2, \(Y<p\le2Y\), with a weighted **lower bound** of order \(Y\) | \(21/40<y<1,\;Y=\lfloor X^y\rfloor,\;Y^{8/33+\delta}\le H\le Y\) | Alweiss–Luo Theorem 2.3 and MRT Proposition 3.4, coupled in §3 |
| AC4.2, existence after removing the summand restriction | \(\theta>7/55\) | Parameter choice in §3. Specialized binary results already imply this conclusion at \(\theta>7/120\) |

At \(\theta=11/90\) unrestricted existence also follows unconditionally from Grimmelt. The dyadic parameter system used to prove AC4.2 has infimum \(7/55\), so its conclusion at \(11/90\) needs a different input. [Grimmelt, Theorem 1.1](https://arxiv.org/pdf/1910.05187)

For centered summands the same lower weight must have cancellation on every minor arc, including the intermediate band near small denominators. For a small dyadic prime summand, the dyadic prime transform supplies the localized minor-arc estimate. The lower weight at the large summand needs arithmetic-progression estimates and a global second moment. [AB3, §§2–4](../wave8_1plus1_guth_maynard_short/THEOREMS.md) · [Baker–Harman, Theorem 1.2 and §3](https://doi.org/10.1098/rsta.1998.0184) · [Alweiss–Luo, Theorem 2.3](https://arxiv.org/pdf/1707.05437) · [MRT, Proposition 3.4](https://arxiv.org/pdf/1707.01315) · [Grimmelt, Theorem 1.1](https://arxiv.org/pdf/1910.05187)

## 1. Positivity, Fourier coefficients and removal of prime powers

All weights are extended by zero outside their supports. Set \(e(t)=\exp(2\pi it)\), \(S_w(\alpha)=\sum_n w(n)e(n\alpha)\) and \((f*g)(N)=\sum_{m+n=N}f(m)g(n)\). If \(f\ge0\) and \(\rho\le g\) pointwise, then for **every** integer \(N\)
\[
 (f*g)(N)-(f*\rho)(N)=\sum_m f(m)\,[g(N-m)-\rho(N-m)]\ge0.                 \tag{1}
\]
The difference is a sum of nonnegative terms even at composite arguments where \(\rho<0\). A positive total mass for \(\rho\) alone gives no lower bound on an individual convolution coefficient. The single-minorant inequality already appears in the introduction to Baker–Harman–Pintz's Cardiff paper and in Grimmelt's discussion of Jia's method. [BHP, p. 2](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf) · [Grimmelt, (5) and (10)](https://arxiv.org/pdf/1910.05187)

**Theorem AC4.1.** Let \(\mathfrak m\) be measurable in \(\mathbb T=\mathbb R/\mathbb Z\) with normalized Haar measure. For any set \(D\) of distinct output integers, define \(r(N)=\int_{\mathfrak m} S_f S_\rho\,e(-N\alpha)\,d\alpha\). Then
\[
 \sum_{N\in D}|r(N)|^2
 \le \int_{\mathfrak m}|S_f|^2|S_\rho|^2
 \le \|S_\rho\|_{L^\infty(\mathfrak m)}^2\sum_m|f(m)|^2.                  \tag{2}
\]
Indeed \(r(N)\) is the \(N\)-th Fourier coefficient of \(1_{\mathfrak m}S_fS_\rho\). Apply Bessel to the orthonormal integer characters, bound the second factor in the integrand, and apply Parseval to the full-circle integral of the first factor. Orthogonality on the whole circle gives the convolution itself. For \(f=\Lambda 1_I\), \(|I|\ll H\), the last sum is \(O(HL^2)\). Thus \(\sup_{\mathfrak m}|S_\rho|\ll HL^{-J}\) gives \(\sum |r(N)|^2\ll H^3L^{2-2J}\). Baker–Harman use exactly this allocation of the two Fourier norms in their proof of (2.2). [Baker–Harman, pp. 765–767](https://doi.org/10.1098/rsta.1998.0184)

**From prime powers to true primes.** Take \(f=\Lambda 1_I\), \(g=\Lambda 1_J\). In \((f*g)(N)\), the number of possibly contaminated positions is at most
\[
 2(\lfloor\sqrt N\rfloor+1)(\lfloor\log_2 N\rfloor+1).
\]
List every base up to \(\sqrt N\) and exponent from 2 to \(\log_2 N\), and also list their reflections in \(N\). Every term weighs at most \((\log N)^2\). The cost per target is \(O(\sqrt X L^3)\) when \(N\asymp X\). Consequently a lower bound for the mixed convolution exceeding that cost transfers by (1) and leaves a positive sum over **two genuine primes in the specified supports**. The stripping acts on the nonnegative prime-power convolution.

## 2. Centered windows and the missing minorant

Take \(I=[X/2-H,X/2+H]\), \(U=H\), \(f=g=\Lambda 1_I\). Its overlap \(K(N)=\#\{m\in I:N-m\in I\}\) is at least \(H\) throughout the target window. Indeed the integers from \(\lfloor X/2\rfloor+1\) to \(\lfloor X/2\rfloor+H\) and their reflections qualify. For a pair in \(I^2\), both summands are at most \(N/2+H\). Reflection gives the lower midpoint bound for both.

Write \(V_I(\beta)=\sum_{n\in I}e(n\beta)\). Use the union of the arcs \(|\alpha-a/q|\le L^{B'}/U\) around reduced fractions with \(q\le L^B\), on the circle. AB3 (5) gives the model \(\mu(q)V_I(\beta)/\varphi(q)\) for \(S_f(a/q+\beta)\) with error \(O_D(UL^{-D})\) for fixed \(B,B',D\) at \(\theta>17/30\). The underlying prime-sum input is the fixed-character density argument in AB3. Passing from Guth–Maynard's zeta result to all required characters uses that additional argument. [AB3, §2, (4)–(5)](../wave8_1plus1_guth_maynard_short/THEOREMS.md) · [Guth–Maynard, Theorems 1.1–1.2](https://arxiv.org/pdf/2405.20552)

**Sufficient centered input.** For the needed cutoffs, construct a real \(\rho\le g\) with a common scalar \(c_I\asymp1\) such that
\[
 \begin{split}
 S_\rho(a/q+\beta)&=c_I\,\mu(q)V_I(\beta)/\varphi(q)+O_D(HL^{-D})
                    &&(q\le L^B,\ |\beta|\le L^{B'}/H),\\
 \sup_{\alpha\in\mathfrak m}|S_\rho(\alpha)|&\ll_J HL^{-J}.
 \end{split}                                                            \tag{3}
\]
Here \(J\) can be arbitrarily large. One sufficient quantifier order is a weight having the first line for every fixed \(B,B',D\), with the second line for some \(B,B'\) for each \(J\). The arcs can then be enlarged for the singular-series tail. Weights depending on the target precision also suffice when all estimates hold on the **same** arcs for that precision.

With (3), the major coefficient equals \(c_I K(N)\mathfrak S(N)\) up to an error of total squared size \(\ll_D H^3 L^{-D}\), by the calculation in §3 with \(U=H, J=I\). The binary singular series \(\mathfrak S(N)\gg1\) for all even \(N\). Combine this with (2) and apply Chebyshev at a small constant times \(H\). Proper powers cost \(o(H)\) because \(\theta>1/2\). This proves the centered conclusion **under (3)**. Below \(17/30\), this particular deduction also requires a substitute for the raw-prime major-arc estimate. At equality AB3 provides no fixed positive power margin.

### Which weights pass the frequency tests?

* **Matomäki–Maynard–Shao.** Their (5.1) defines the upper weight \(\rho^+\) as the \(x^{1/4}\)-rough indicator plus a nonnegative correction. Proposition 5.1 treats this weight with a smooth cutoff at \(\theta>11/20\). The lower input in Theorem 2.1(2) counts primes on progressions. Its constant is used in a three-summand transference inequality. Neither statement supplies (3) for a lower weight. [MMS, Theorem 2.1, (5.1) and Proposition 5.1](https://arxiv.org/pdf/1610.02017)
* **Bilinear ranges in MMS.** Put \(Q_0=x^{2\theta-1}L^{-5A}\). At a Dirichlet approximation with \(L^{5A}\ll q\le Q_0\), Lemma 5.4 handles Type I up to \(x^{\theta-\varepsilon}\). Lemma 5.5 needs a Type II factor between \(x^{1-\theta+\varepsilon}\) and \(x^{\theta-\varepsilon}\). In Lemma 5.3 their upper weight has Type I support up to \(x^{1/2+\varepsilon}\). Its other pieces have lengths \(E,F,P\), with a prime factor of length \(P>\exp((\log x)^{9/10})\), \(EFP\asymp x\), \(|\log_x E-\log_x F|<1/10+\varepsilon\), and \(\log_x(EF)>9/10-\varepsilon\). Thus \(P\min(E,F)\) is between \(x^{9/20-O(\varepsilon)}\) and \(x^{11/20+O(\varepsilon)}\). These ranges fit at \(17/30\) with room. For small \(q\), the band \(L^{B'}/H<|\beta|\lesssim1/(qQ_0)\) still belongs to the minor set in (3). MMS use Lemmas 5.9 and 5.10–5.12 for their **specific** Type I and trilinear pieces on this band. The far-arc bilinear lemma alone misses it. [MMS, §§5.1–5.3](https://arxiv.org/pdf/1610.02017)
* **A positive lower weight at \(4/7\).** Baker–Harman construct \(A_0\le1_{\mathbb P}\) in (3.19). Lemma 3.9 puts it in their two classes \(\mathcal B,\mathcal C\), and the end of §3 gives (1.7) and \(u(A_0)>1/4\). Their proof of (2.2) controls the far arcs. Formula (2.4) models its transform on the wider small-denominator arcs, including the intermediate band. There the model has size \(\ll \min(W,\|\beta\|^{-1})/\log M\) for summand length \(W=M^\vartheta\). These facts supply the narrow-arc saving in their interval geometry at \(\vartheta=4/7\). Scaling by the log of the left endpoint makes a minorant for \(\Lambda\). They suggest \(9/16\) as a possible improvement after Theorem 1.1. Their proved construction uses \(4/7\). [Baker–Harman, §§1–3, pp. 763–779](https://doi.org/10.1098/rsta.1998.0184)
* **A failed Type II block at a strict target exponent.** Take \(\theta=71/125\), so \(17/30<\theta<4/7\). In the recovered term \(S_{3,1}\) in Baker–Harman §3, take dyadic prime-factor ranges with limiting exponents \((\log_M n_3,\log_M p_1,\log_M p_2)\to(43,30,27)/100\). Here \(p_1p_2^2>M^{4/7}\) satisfies (3.20), \(p_2<p_1\), and an \(n_3\) rough at \(p_2\) is prime in this block since \(43<2\cdot27\). Lemma 3.3's restrictions read \(0.43>3/7\), \(0.30>2/7\), \(4(0.43)+0.30<16/7\), all strict. The old balanced factor is \(n_3\). At the new exponent, the allowed grouping interval, even before the epsilon margins, is \([54/125,71/125]=[0.432,0.568]\). The six proper nonempty subproducts have exponents \(0.27,0.30,0.43,0.57,0.70,0.73\). None qualifies. All inequalities persist on an open patch of the exponent simplex. Actual triples can be realized for arbitrarily large odd parameters. Choose one prime from each of the three dyadic ranges at an auxiliary scale \(T\), by Bertrand's postulate, and take \(M=3n_3p_1p_2\). Then \(M\asymp T\) and the product lies at the right endpoint of \(I_M\). A substitution into the old Type II estimate therefore fails on an actual recovered component. A different decomposition could discard or estimate it, but would need a new density calculation and control of every retained signed term. The obstruction gives no lower bound on the optimal exponent over *all* minorants. [Baker–Harman, (3.7)–(3.9), (3.19)–(3.21)](https://doi.org/10.1098/rsta.1998.0184) · [Exact range certificate](results.json)
* **The limiting range of this regrouping rule.** For every \(1/2\le t<4/7\), set \(a=3/7+(4/7-t)/2,\ b=3/10,\ c=1-a-b\). These affine parameters satisfy \(1/7<c<b<a<2c\), \(3/7<a<4/7\), \(b>2/7\), \(4a+b<16/7\), \(b+2c>4/7\) and \(a<1-t\). Each singleton is below \(1-t\). Its two-factor complement is above \(t\). As all relevant margins are strict, for each fixed \(t\) the published auxiliary \(\varepsilon\) can be taken sufficiently small that the block is in the original recovered region and misses the proposed Type II range. Thus \(4/7\) is the exact boundary for the balanced-subproduct test on the **full limiting recovered region** of this decomposition. Retuning a margin to discard part of the region changes the density calculation. The optimal threshold for a newly designed common lower weight remains undetermined. The [Lean certificate](../../lean/AsymmetricHarmanShort1Plus1/AsymmetricHarmanShort1Plus1/Goldbach.lean) proves the affine inequalities for every rational \(t\). The displayed affine inequalities give the real statement as well.
* **Harman's lower weights at \(5/9\).** Theorem 2 of his Beatty-prime paper proves a positive lower bound in that problem for every \(\theta>5/9\), a range that includes \(17/30\). Sections 2, 4 and 5 give a particularly close comparison. For the large-denominator branch, Lemmas 2–3 and 5 allow Type I up to exponent \(5/9\) and a balanced factor in \([4/9,5/9]\). Section 4 bounds discarded density by \(0.86\). For the small-denominator branch, Lemma 4 asks for twisted integrals of length \(T\) starting at \(T'\) up to \(O(T^2)\). Lemmas 6–9 give Type I up to \(5/9\), Type I/II with \(M\le x^{13/27}\), \(N\le x^{7/27}\), \(MN\le x^{19/27}\). Its Type II* ranges require either \(|\log_x(M/N)|\le1/9,\ MN\ge x^{7/9}\), or \(\max(M,N)\le x^{7/15},\ \min(M,N)\ge x^{8/27},\ MN\ge x^{16/21}\). The §5 decomposition discards less than \(0.78+0.005\) of the expected density. The author explicitly chooses the decompositions separately by the frequency case. The bounds concern two different sets of retained terms. Using one Fourier transform in (2) requires a single minorant. Splicing the two transforms by frequency has no established pointwise lower-bound property after inversion. [Harman (2016), Theorem 2, §§2, 4–5](https://pure.royalholloway.ac.uk/files/26615648/BeattyprimesinshortsMathematikav2.pdf)
* **Progression and raw-prime estimates.** The progression minorants of §3 cover the first line of (3) at these lengths. They have no uniform additive-phase conclusion on the complement. For raw \(\Lambda\), the 2026 Matomäki–Pandey–Pliego–Teräväinen–Wang preprint reaches \(3/5+\varepsilon\) on narrow arcs. Pliego–Wang Theorem 1.2 reaches \(29/50+\varepsilon\) with a larger exceptional width of order \(xL^{O(1)}/H^2\) for \(\|q\alpha\|\). Their Theorem 1.3 requires an extra short fourth-moment hypothesis. None closes the displayed lower-weight block. [MPPTW, Corollary 1.3](https://arxiv.org/pdf/2610.09567) · [Pliego–Wang, Theorems 1.2–1.3](https://arxiv.org/pdf/2610.11487)

**What the centered literature does prove.** For clarity, Baker–Harman's parameter is called \(M\) here. Their binary windows are \(I_M=[M/3-W,M/3]\), \(K_M=[2M/3-W,2M/3-W/2]\), \(W=M^{4/7}\). Apply Theorem 1.2 at any requested log power to the three coefficient pairs in their (1.4). Outside the union of the three exceptional sets, (1.5) and the strict constant margin (1.6) give a positive true-prime convolution. Their introduction only needs log power 2 for a later application, but Theorem 1.2 quantifies over the power. Alternatively apply Theorem 1.2 to \(b=A_0\), \(c=1_{\mathbb P}\) on \(I_M\). The latter belongs to \(\mathcal B_0\) by the raw-prime progression estimate of AB3 at this length, removal of powers and partial summation, with density parameter 1. Then (1) gives the same binary existence assertion. [Baker–Harman, (1.2)–(1.12), Theorem 1.2](https://doi.org/10.1098/rsta.1998.0184)

To cover \((X,X+H]\), cut it into pieces of length at most \(X^{4/7}/10\). At the midpoint of each piece solve \(2M/3-3M^{4/7}/4=\text{midpoint}\) over the reals and round \(M\) to a nearest odd integer. The function is increasing with bounded derivative for large \(M\). Rounding moves the midpoint by \(O(1)\). Each piece fits inside \(K_M\), since its half-length is smaller than \(W/4-O(1)\). Uniformly, \(M=(3/2+o(1))X\) for fixed \(\theta<1\). The sum of the exceptional bounds is \(O_A((1+H/X^{4/7})X^{4/7}L^{-A})\). A pair from \(I_M\) has distance \(|p-q|/2\le W/2 < \lfloor X^{4/7}\rfloor\) from its own midpoint. This proves the centered row including the endpoint \(4/7\). Coppola–Laporta's Theorem 2 concerns a dyadic output block. Their (1.2) describes Jia's individual-window \(7/12+\varepsilon\) predecessor. Jia's corresponding centered reference is *Three primes theorem in a short interval (VII)*. His separate exceptional-set papers concern a different support geometry. [Coppola–Laporta, pp. 246–247](https://www.giovannicoppola.name/files/articoli/8_giovanni_coppola_number_theory_seminar_politecnico_torino_245.pdf) · [Jia, VII](https://doi.org/10.1007/BF02582033)

## 3. A dyadic prime summand and a signed lower weight near \(X\)

**Theorem AC4.2.** Fix \(21/40<y<1\), \(\delta>0\), \(A>0\). Put \(Y=\lfloor X^y\rfloor\). Uniformly for integer lengths \(Y^{8/33+\delta}\le H\le Y\), all but \(O_{A,y,\delta}(H(\log X)^{-A})\) even \(N\in(X,X+H]\) have
\[
 \sum_{\substack{p+q=N\\Y<p\le2Y\\p,q\ {\rm prime}}}\log p\log q\ \gg_{y,\delta}Y.       \tag{4}
\]
In particular, for each fixed \(7/55<\theta<1\), a single choice of \(y\) works throughout every sufficiently large window of length \(\lfloor X^\theta\rfloor\). This is a lower bound with two genuine primes. The following proof specifies the progression theorem used at the large summand.

### 3.1. Minorant on the reflected interval

Take \(I=(Y,2Y]\), \(a=X-2Y\), \(b=X+H-Y\), \(J=[a,b]\), \(Z=b-a+1=Y+H+1\). Define \(f=\Lambda1_I\), \(g=\Lambda1_J\). The lattice count \(K(N)=(1_I*1_J)(N)=Y\) for every target. We use \(P=(\log Y)^B\) and \(\Delta=(\log Y)^{B'}/Y\).

Apply Alweiss–Luo Theorem 2.3 with its parameter \(x_*=3X/2\) and length \(Z\). For large \(X\), \(b\in[x_*/2,x_*)\), \(x_*^{21/40}\le Z\le x_*\), and \(P\le Zx_*^{-21/40+\epsilon_0}\) for their absolute \(\epsilon_0>0\). Let \(\lambda\) be their weight and \(z_0=x_*\exp[-3(\log x_*)^{1/3}]\). Properties (i), (ii) and their §5 construction give
\[
 \lambda\le1_{\mathbb P},\qquad
 \sum_{b-z_0<n\le b}\lambda(n)\gg z_0/L,\qquad
 |\lambda(n)|\ll d(n)^{b_0}
\]
on the required ranges for a fixed \(b_0\). Definition 1(2) makes every retained component vanish when \(P^-(n)<x_*^{2\delta_0-1}\), with \(\delta_0>0.524\). Thus the weight vanishes on all nonunits modulo \(q\le P\). The elementary upper-bound sieve for primes in an interval of length \(z_0\) gives \(\sum_{b-z_0<n\le b}\lambda(n)\le \pi(b)-\pi(b-z_0)\ll z_0/\log z_0\ll z_0/L\). Set
\[
 \rho(n)=(\log a)\lambda(n)1_J(n),\qquad
 c=\frac{\log a}{z_0}\sum_{b-z_0<n\le b}\lambda(n).
\]
Then \(\rho\le g\), including composite prime powers, and \(c\asymp1\) uniformly. [Alweiss–Luo, Theorem 2.3 and §5, Definition 1](https://arxiv.org/pdf/1707.05437)

Keep **the same right endpoint \(b\)** for every suffix of \(J\). Part (iii) bounds the sum over \(q\le P\) of the maxima over lengths \(h'\le Z\), endpoints and reduced classes. In particular, after absorbing \(\log a\) in the arbitrary log saving, for any integer \(0\le h'\le Z\) and \((s,q)=1\),
\[
 \sum_{\substack{b-h'<n\le b\\n\equiv s\bmod q}}\rho(n)
       =\frac{c h'}{\varphi(q)}+O_D(YL^{-D}).                            \tag{5}
\]
The same \(c\) works for every suffix, even the very short suffixes, because the error is absolute at scale \(Z\). For \((r,q)=1\), multiply by \(e(rs/q)\), sum over the units, and use \(\sum_{(s,q)=1}e(rs/q)=\mu(q)\). This introduces at most a factor \(q\) in the error. Partial summation over the suffixes introduces a factor \(O(1+Z|\beta|)\). At \(|\beta|\le\Delta\) both losses are fixed powers of \(L\). Increasing the saving in (5) therefore gives
\[
 G_-(r/q+\beta)=c\,\frac{\mu(q)}{\varphi(q)}V_J(\beta)+O_D(YL^{-D}),
 \qquad
 F(r/q+\beta)=\frac{\mu(q)}{\varphi(q)}V_I(\beta)+O_D(YL^{-D}),           \tag{6}
\]
where \(G_-=S_\rho,\ F=S_f\). For the second formula the classical long-interval Siegel–Walfisz theorem applies up to every log-power modulus on \((Y,2Y]\). Differences of its cumulative estimates control all suffixes. The nonunit prime powers have total weight \(O(L^2)\) for each such modulus, and the same partial summation applies. The first formula needs an asymptotic model for the **signed weight** on each class. The summation against a complex additive character uses the error bound in (5) with both signs. [Alweiss–Luo, (iii)](https://arxiv.org/pdf/1707.05437) · [MRT, proof of Proposition 3.3, §4](https://arxiv.org/pdf/1707.01315)

**Where the character estimates enter.** Baker–Harman–Pintz's 2001 prime-gap theorem gives a lower bound for ordinary primes. Their Lemma 2 uses Watt's twisted fourth moment of the Riemann zeta function. Kumchev's 0.53 result gives a signed weight in progressions. At 0.525 Alweiss–Luo replace the zeta mean value by the Dirichlet \(L\)-function result of Harman–Watt–Wong. In AL Lemma 5.2 the sum over primitive characters and \(q\sim Q'\) of \(\int_{U/2}^U |M(1/2+it,\chi)|^2|K(1/2+it,\chi)|^4dt\) is
\(\ll (UQ'^2)^{1+\varepsilon}M^\varepsilon(1+M^2(UQ')^{-1/2})\), for an \(L\)-factor of length \(K\le4Q'U\), \(M<x_*\), \(Q'\le\max(K,U)\). Their proof splits at \(K=(Q'U)^{1/2}\) and uses the character approximate functional equation on the upper range. Their §5 estimates supply the retained terms in Definition 1(3), with the rough support allowing passage from primitive characters to progressions. The discarded terms have density loss less than one by Definition 1(4) and §5.3. Theorem 2.3(iii) already includes small conductors and the principal-character subtraction. With \(q\le P\) we are inside its stated modulus range. No separate uniform twisted fourth-moment inference from a zero-free region is required. [Baker–Harman–Pintz, Theorem 1 and Lemma 2](https://doi.org/10.1112/plms/83.3.532) · [Kumchev, Theorem and §2](https://tigerweb.towson.edu/akumchev/a12.pdf) · [Harman–Watt–Wong](https://doi.org/10.1093/qmath/hah004) · [Alweiss–Luo, pp. 16–20 and §5.3](https://arxiv.org/pdf/1707.05437)

There is also a direct fixed-polylog formulation. On \((T-3Y,T-Y]\), \(Y=T^{21/40+\varepsilon}\), Grimmelt Lemma 5.1 gives \(Q\)-rough \(\omega\le1_{\mathbb P}\log n\), \(c_\omega>0.09\), divisor-bounded coefficients and the character estimate (29) for **every prefix**. In its proof he cites Harman Theorem 10.8, the construction in §§7.4–7.9 and the replacement of Lemma 7.7 by Lemma 10.31. This confirms the role of the character estimate at the particular scale used in that paper. Formula (5) here handles the full range of \(y\) and the different endpoints of \(J\). [Grimmelt, Lemma 5.1, (29) and its proof](https://arxiv.org/pdf/1910.05187) · [Harman, *Prime-Detecting Sieves*](https://www.jstor.org/stable/j.ctt1r2fpx)

### 3.2. The global second moment and the local minor-arc norm

**Short-interval divisor bound.** Suppose \(|\rho(n)|\ll Ld_k(n)\) on \(J\) for a fixed integer \(k\). For **each fixed \(0<y<1\)** and \(H\le Y\), Shiu's Theorem 1 with modulus one applies to the nonnegative multiplicative function \(d_k^2\). Its prime value is \(k^2\), its prime-power values satisfy \(d_k(p^r)^2\le k^{2r}\), and \(d_k(n)^2\ll_{k,\eta}n^\eta\) for each \(\eta>0\). Uniformly in this interval \(Z\gg X^{y/2}\), and Shiu gives
\[
 \sum_{a\le n\le b} d_k(n)^2
 \ll_{k,y} \frac{Z}{\log X}
        \exp\!\left(\sum_{p\le 2X}\frac{k^2}{p}\right)
 \ll_{k,y} Y L^{k^2-1}.
\]
Thus Parseval gives \(B_{G_-}=\int_{\mathbb T}|G_-|^2\ll_{k,y}YL^{k^2+1}\). For \(d(n)^{b_0}\) the same proof applies directly to \(d^{2b_0}\), using the prime value \(2^{2b_0}\). Denote either resulting exponent by \(C_0\). Similarly \(B_F\ll YL^2\). For the moment alone, one can even allow \(y\ge1\) after extending the coefficients by zero at nonpositive indices. Then \(b\le X\le Y\), so the ordinary divisor moment up to \(X\) gives the same upper bound (equivalently apply Shiu to dyadic blocks). The separate construction of the progression minorant still uses \(y>21/40\). [Shiu, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

Let \(\mathfrak m\) be the complement of the arcs of (6), and put
\[
 J_F=\sup_{\alpha\in\mathfrak m}
   \int_{\substack{\beta\in\mathfrak m\\\|\beta-\alpha\|\le1/(2H)}}|F(\beta)|^2\,d\beta .
\]
For any \(j>0\), MRT Proposition 3.4 gives \(J_F\ll_{j,\delta}YL^{-j}\) when \(H\ge Y^{8/33+\delta}\), with \(B\) sufficiently large in terms of \(j\), then \(B'\) sufficiently large in terms of \(j,B\). Indeed take Dirichlet's approximation \(\alpha=r/q+\lambda\), \(q\le P\), \(|\lambda|\le1/(qP)\). For \(|\lambda|\le Y^{-1/6-\varepsilon}\), the minor-arc part of the inner integral is outside the central \(\Delta\)-arc and inside a fixed multiple of \(Y^{-1/6-\varepsilon}\). Apply their (62). For larger \(|\lambda|\) apply (63) with \(\sigma=8/33\). Choose \(\varepsilon<\delta\) sufficiently small. The needed width is at most the width in (63). Both estimates are at scale \(Y\) for the actual weight \(\Lambda1_{(Y,2Y]}\). [MRT, Proposition 3.4(i)–(ii), (62)–(63)](https://arxiv.org/pdf/1707.01315)

For \(r_{\mathfrak m}(n)=\int_{\mathfrak m}FG_-e(-n\alpha)\,d\alpha\), the smoothing argument of AB3 (8) gives
\[
 \sum_{X<n\le X+H}|r_{\mathfrak m}(n)|^2
 \ll H\int_{\mathfrak m}|F G_-|(\alpha)
          \int_{\mathfrak m\cap\{\|\beta-\alpha\|\le 1/(2H)\}}
                        |F G_-|(\beta)\,d\beta\,d\alpha .
\]
For completeness, majorize the output window by \(\Phi((n-X)/H)\), where \(\Phi\) is nonnegative Schwartz, at least 1 on \([-1,1]\), and \(\widehat\Phi\) is supported on \([-1/2,1/2]\). For example square the inverse transform of a sufficiently narrow, even nonnegative bump, then scale by a constant. Expanding the square and applying Poisson to the \(n\)-sum gives a kernel bounded by \(O(H)\) with the stated support modulo one. Applying Cauchy–Schwarz first to the inner integral, then to the outer integral, proves
\[
 \sum_{X<n\le X+H}|r_{\mathfrak m}(n)|^2
 \ll H(B_F B_{G_-})^{1/2}(J_F B_{G_-})^{1/2}
 \ll H Y^2 L^{1+C_0-j/2}.                                               \tag{7}
\]
The local norm is taken only on \(F\). The sign of \(\rho\) places no extra restriction on (7). Choose \(j\) to dominate the fixed divisor loss and the desired precision. [AB3, (8)–(9)](../wave8_1plus1_guth_maynard_short/THEOREMS.md) · [MRT, Proposition 3.1](https://arxiv.org/pdf/1707.01315)


### 3.3. Major coefficients and the exceptional set

The same calculation works for (3) with \(U=H\), and for (6) with \(U=Y\). Both intervals have length \(O(U)\). Put \(P=(\log U)^B\), \(\Delta=(\log U)^{B'}/U\). Distinct arcs are disjoint for large \(X\), by rational spacing. In the dyadic case substituting (6) into the integral over the major arcs incurs pointwise error \(O_D(UL^{-D})\). Indeed each model is \(O(U)\), and the total arc length is \(O(P^2\Delta)\). Choose the saving in the individual models greater than \(D+2B+B'+2\). In the centered application the same argument uses (3) and the raw major model.

The model term is \(c\sum_{q\le P}\mu(q)^2c_q(N)/\varphi(q)^2\) times \(\int_{-\Delta}^{\Delta}V_IV_J e(-N\beta)d\beta\), where \(c_q(N)\) is the Ramanujan sum. The integral over \([-1/2,1/2]\) equals \(K(N)\) exactly. For both geometric sums, \(|V(\beta)|\ll\min(U,\|\beta\|^{-1})\), so extension costs \(O(\Delta^{-1})\) before the sum over \(q\). Since \(|c_q(N)|\le\varphi(q)\), the total extension error is \(\ll U(\log U)^{-B'}\log^2(2P)\). Here \(\varphi(q)\gg q/\log(2q)\) suffices. Increase \(B'\) to reach the chosen saving.

For clarity, the tail of the series is controlled on the actual short **output** window. For \(0<\eta<1/2\), use \(|c_q(N)|\le(q,N)\) and \(\varphi(q)^{-2}\ll_\eta q^{-2+\eta}\). Writing \((q,N)=\sum_{d\mid(q,N)}\varphi(d)\le\sum_{d\mid(q,N)}d\) bounds the absolute tail by a constant times
\[
 \sum_{d\mid N}d^{-1+\eta}\min\{1,(P/d)^{-1+\eta}\}.
\]
The divisors \(d>H^{1/4}\) contribute \(O_\eta(H^{-(1-\eta)/4}X^{o(1)})\) pointwise by the divisor bound. For \(d\le H^{1/4}\) each term is at most \(P^{-1+\eta}\). The squared count of these divisors has sum \(O(H\log^3(2H))\) over \(X<N\le X+H\). Indeed the number of multiples of each \([d,e]\) in the window is at most \(H/[d,e]+1\le2H/[d,e]\) for large \(H\). Writing \(d=gu,\ e=gv,\ (u,v)=1\) bounds the remaining sum of reciprocals by three harmonic sums. Since \(H\) has a fixed positive power lower bound in \(X\), the squared series-tail contribution, multiplied by \(K(N)^2\ll U^2\), is \(O_D(HU^2L^{-D})\) after choosing \(B\) large. This choice is compatible with the lower bounds for \(B,B'\) in MRT. For even \(N\), the completed series is
\[
 \mathfrak S(N)=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
                         \prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2}\gg1.
\]
This follows by multiplying the absolutely convergent local factors for each fixed \(N\). Thus if \(r_{\mathfrak M}\) is the major coefficient, then
\[
 \sum_{X<N\le X+H}|r_{\mathfrak M}(N)-cK(N)\mathfrak S(N)|^2
                  \ll_D HU^2L^{-D}.                                     \tag{8}
\]
For odd \(N\) the series vanishes at the factor 2. [AB3, §2, singular-series tail](../wave8_1plus1_guth_maynard_short/THEOREMS.md)

Now \(U=K(N)=Y\) in the dyadic application. By (7), (8) and Chebyshev, outside \(O_{A,y,\delta}(HL^{-A})\) even targets the real mixed coefficient exceeds \(c_1 Y\) for a fixed \(c_1>0\). Apply (1), then subtract the \(O(\sqrt X L^3)=o(Y)\) prime-power contamination from §1. This proves (4). Since each remaining term is \(O(L^2)\), it in fact gives \(\gg Y/L^2\) ordered pairs in the stated supports on every such target.

For \(0<\theta<1\) the scale choice is
\[
 \max(\theta,21/40)<y<\min(1,33\theta/8).
\]
This interval is nonempty precisely when \(\theta>(21/40)(8/33)=7/55\). Choose \(\delta>0\) with \(y(8/33+\delta)<\theta\). The strict margins absorb the floors of \(X^\theta\) and \(X^y\). At \(7/55\) the open interval collapses at its lower endpoint. In particular \(11/90\) would require \(y<(11/90)(33/8)=121/240<21/40\) in this parameter system. Section 4 gives a different proof of **unrestricted existence** at that exponent. For \(\theta\ge1\), put \(T=X+H\). Grimmelt's Theorem 1.1 applies to \([T-H,T]\) since \(H\asymp T\). It also implies the centered existence conclusion there, as \(N/2\le H\) and both prime summands are in \([2,N-2]\). [Grimmelt, Theorem 1.1](https://arxiv.org/pdf/1910.05187)

## 4. Comparison with the binary Goldbach literature

The exponents in the following table are for the **length of the target interval**, unless the row expressly gives a global estimate. In each short-window case the target is a sum of two primes. The dyadic support in (4) and the two centered supports in §2 impose different restrictions.

| Primary source | Hypothesis or exponent | Conclusion used here |
|---|---|---|
| [Perelli–Pintz (1993)](https://doi.org/10.1112/jlms/s2-47.1.41) | \(7/36=(7/12)(1/3)\) | The asymmetric summand scales give existence. BHP state these scales on the first page of their [Cardiff paper](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf). |
| [Hongze Li, *Science in China* 38 (1995), Theorem 1](https://files.sciengine.com/pdfs/0253-5831/HoevGhBwn2uHxsMyH.pdf) | \(7/81+\varepsilon\) | A log-power exceptional set in each short interval. |
| [Chao Hua Jia, *Acta Arithmetica* 77 (1996), theorem on p. 207](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7731.pdf) | \(7/108+2\varepsilon\) | A log-power exceptional set. Jia's introduction attributes \(7/78\) to his earlier work. The \(7/108\) statement is in this 1996 paper. |
| [Baker–Harman–Pintz, Cardiff, Theorem 1](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf) | \(\theta>11/160\) | Almost all even targets have a representation. The introduction gives the two different summand scales and a vector-sieve bound. |
| [Hongze Li, *QJM* 50 (1999)](https://doi.org/10.1093/qjmath/50.200.471) | \(E(x)\ll x^{0.921}\) | A **global** exceptional-set estimate. See also Li's own identification of this result as reference [6] in [his sequel, p. 71](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf). |
| [Harman (2007), Ch. 10](https://www.jstor.org/stable/j.ctt1r2fpx.14) | \(\theta>11/180\) | The vector sieve gives every log-power saving. [Grimmelt's statement of the chapter result](https://arxiv.org/pdf/1910.05187) specifies this exceptional-set convention. |
| [Matomäki, *Monatshefte für Mathematik* 155 (2008)](https://doi.org/10.1007/s00605-008-0561-1) | \(1/5<\theta\le1\) | A stronger **power saving** in the exceptional count, \(O_\theta(X^{\theta-\delta(\theta)})\), with \(\delta(\theta)>0\). This paper's threshold is \(1/5\). |
| [Grimmelt, Theorem 1.1 and Lemma 5.1](https://arxiv.org/pdf/1910.05187) | \(\theta>7/120=(21/40)(1/9)\) | Every fixed log-power saving for unrestricted existence. The proof uses a nonnegative model and two minorants. [Published article](https://doi.org/10.2422/2036-2145.202002_001) |

In particular \(7/120<11/180<7/108<11/160<11/90<7/55\). Grimmelt's result already covers every \(\theta>11/90\) and every \(\theta>7/55\). The gain of §3 concerns a specific modular argument for (4). It replaces the \(y>17/30\) raw-prime major asymptotic in AB3 by the \(y>21/40\) progression minorant, retaining MRT's raw dyadic prime factor. This lowers that argument's length threshold from \(68/495\) to \(7/55\). Its conclusion is a lower bound for the dyadic prime-pair count. A full asymptotic would also specify the leading constant. [Exact rational comparisons](results.json)

## 5. Exact tests and formal scope

The Python experiment uses \(w=\lfloor\sqrt{\max I}\rfloor<\min I\), the \(z\)-rough indicator \(\psi_z\), and the first lower Buchstab truncation
\[
 S_1(n)=\psi_z(n),\qquad S_2(n)=\sum_{\substack{p\mid n\\z\le p\le w}}\psi_z(n/p),\qquad
 \rho^-=1_I(S_1-S_2).
\]
Every nonrough \(n\) in the support has zero in both terms. For a rough composite, its least prime divisor is at most \(w\) and occurs in \(S_2\). A prime in the support has \(S_1=1,S_2=0\). Thus \(\rho^-\le1_{\mathbb P}1_I\). This also follows by using \(\psi_z(n/p)\) as an upper bound for the cofactor's least-prime condition in the first Buchstab identity. The lower weight can be negative on products of three primes. For example, at \(z=5\) in \([225,499]\) it is \(-1\) on \(245=5\cdot7^2\) and \(-2\) on \(385=5\cdot7\cdot11\).

With support \([380,388]\) the only prime is 383. At \(N=770\), the true-prime convolution and the mixed convolution both equal zero, while the lower weight squared contributes \(4\) from \(385+385\). These are support-restricted counts. Over the four test intervals, with right endpoints up to 50,000, the lab checks **102,154 interval/target pairs**, including all attainable sums from each support. It uses carry-free integer polynomial multiplication with exact sign corrections. Direct reflected-summand counts independently check the listed witnesses. On \([225,50000]\) the simple truncation has total mass \(-2063\), so this experiment supplies no positive analytic density constant. The certificates also record the six Type II subproducts and the positive cross-products for each exponent comparison. [Python lab](asymmetric_harman_lab.py) · [Exact results](results.json)

The Lean package proves sign transfer, the signed counterexample, Bessel for paired real and imaginary coordinates, Parseval for a finite orthonormal synthesis, both Cauchy inequalities, an explicit cost for proper prime powers, true-prime extraction, exceptional-set counting and the rational exponent choices. Each terminal conclusion quantifies over even integers at least four. The analytic fields in its block structure identify the major coefficient and the mixed convolution residual. The specialized theorems take the required arc estimates as explicit hypotheses. The paper proof above discharges the localized estimates with published analytic theorems. The proof assistant takes the external analytic estimates and the integration laws as hypotheses. For the centered \(17/30\) claim the minor-arc input in (3) remains unproved in this manuscript as well. [Lean package and audit commands](../../lean/AsymmetricHarmanShort1Plus1/README.md)

