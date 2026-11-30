# AM1 · Aquila's additive-energy argument for centered prime pairs and the even Li–Liu spectrum

Throughout, **GRH** means that every nontrivial zero of every primitive Dirichlet $L$-function, including the zeta function, has real part $1/2$. The arithmetic results below assume this statement. The spectral comparison and computer-assisted finite results are unconditional. The two summands in every Goldbach conclusion are ordinary primes.

## 1. Statements

For even $N>e^{10}$ let $S_N=2\prod_{p>2}(1-(p-1)^{-2})\prod_{2<p\mid N}(p-1)/(p-2)$. The telescoping product over all integers $j\ge2$ of $1-j^{-2}$ is $1/2$, so $S_N\ge1$. Write $J=(1/3,2/3)$, $w_n=\mathbf1_{(n(N-n),N)=1}\Lambda(n)\Lambda(N-n)$, and
$$
 c_N=\int_J\phi_N^2,\qquad G_N=\frac1N\sum_{n/N\in J}w_n\phi_N(n/N)^2 .
$$
Here $\phi_N$ is the positive even continuum ground profile of AL1, of maximum one. Let $G_N^{\rm pp}$ restrict this sum to two ordinary primes. Set $a_N=\lambda_1(A_N)=\Lambda_N^* S_N$, $t_N=\max(0,\sup\sigma(A_N-B_N))$, and $r_N=\langle (A_N-B_N)e_N,e_N\rangle=a_N(1-G_N/(c_NS_N))$, for the unit ground vector $e_N$. $B_N$ denotes AL1's positive arithmetic operator $B_d$.

**Theorem A (centered joint exceptional set).** Under GRH, fix any real β < 1/4. Outside a *single* set of $O_\beta(\sqrt Y\exp[-(\log Y)^\beta])$ even $Y<N\le2Y$, all three conclusions hold:
$$
 \begin{gathered}
   p+q=N,\quad p,q\text{ distinct primes},\quad N/3<p,q<2N/3,\\
   G_N^{\rm pp}\ge S_N/8192,\qquad
   t_N\le (1-1/17203200)\,a_N .
 \end{gathered}                                                     \tag{1}
$$
The result controls the union of the two failure sets. The factor $S_N$ in the lower bound for total prime mass gives a uniform spectral contraction even when the singular series grows.

**Theorem B (smooth deviations and second moments).** Write $L_Y=\log(2Y)$. Under GRH both
$$
 \sum_{Y<N\le2Y}^{*}|r_N|^2\ll\sqrt Y L_Y^3,\qquad
 \sum_{Y<N\le2Y}^{*}|r_N/a_N|^2\ll\sqrt Y L_Y^3                      \tag{2}
$$
hold, with $*$ denoting even integers. There is a stronger estimate for the part of either sum where $|r_N/a_N|>\exp(-L_Y^\sigma)$. For every $0<\sigma<1/4$ this part is $O_{\beta,\sigma}(\sqrt Y\exp[-L_Y^\beta])$ for every β < 1/4. The same exceptional count controls the relative discrepancy of $G_N^{\rm pp}$ from $c_NS_N$. The full bounds (2) have upper exponent three. Optimality of that power and a log-saving for the *full* moments remain unresolved here.

**Exponent dependence.** Using the published Konyagin containment estimate gives the quarter exponent as a supremum of exponents guaranteed by that argument. Using in addition Raghavan's preprint, Theorem 1.4, the exceptional bound in (1) improves to $O(\sqrt Y\exp[-c\sqrt{L_Y}/\log L_Y])$. In particular it gives every β < 1/2, including $1/3$. The additional theorem also gives the truncated moment bounds in Theorem B for every $0<\sigma<1/2$ and every β < 1/2. The improvement uses a stronger additive-combinatorial input. Neither the numerical fourth power in a doubling constant nor the loss of finitely many powers of $\log Y$ sets the quarter threshold. Section 4 specifies the barrier examples. [Raghavan, Theorem 1.4 (v2)](https://arxiv.org/pdf/2512.11217v2)

**Theorem C (all-mode comparison and finite certificates).** For any $K\ge1$, §6 gives an exact $K\times K$ Schur criterion and an optimal uniform majorant using just the head eigenvalues, the head arithmetic Gram matrix, the continuum tail top and the arithmetic tail norm. Uniformly, $\lambda_j(A_N)/S_N\asymp(2j-1)^{-2}$; a fourth-power upper bound in $K$ is false. Section 7 certifies the trace remainder and the first five eigenvalues at four targets. The signed top-to-ground ratios at 32768 and 33646 are in $[0.015917522,0.015920399]$ and $[0.071628437,0.071641544]$, respectively. In both comparisons the numerator includes the entire infinite-dimensional tail.

### Ground-state estimates used in the transfer

Here are the analytic normalizations. Let $W(Nu)=(Nu)^{-2/\log N}+(Nu)^{-1/4}$, $h=1/W(Nu)$, and let a bar on a coefficient average its values at $u,1-u$. On $[m,b]=[1/2,2/3]$ the mixed Neumann–Dirichlet energy is $E(y)=\int (p|y'|^2+V|y|^2)$, with $p=\overline{u^2h}$ and $V=\overline{3h/4+uh'/2}$. The full even profile norm squared is $Q=E/\pi$. The continuum eigenvalues are $2\pi S_N/\kappa_j$ where $-(py')'+Vy=\kappa_j y$. AL1 proves $W<0.277$, $0.035<\Lambda_N^*<0.064096$, $1/20<c_N\le1/3$, and
$$
 (a_N-t_N)/a_N\ \ge\ (G_N/(c_NS_N))/6300.                         \tag{3}
$$
Indeed the gap exceeds $0.0263S_N$, the arithmetic norm is $<163.49S_N$, and the two-dimensional PSD determinant bounds the relative loss below by the mass fraction times $g/(g+\|B_N\|)$. AK1's effective upper sieve gives $\sum w_n\le215NS_N$. [AL1, §§2–3](../wave18_1plus1_liliu_even_trace_class/THEOREMS.md) · [AK1, §2](../wave17_1plus1_liliu_subspace_projection/THEOREMS.md)

The elasticity $uh'/h$ is a weighted average of $2/\log N$ and $1/4$. In particular $0<V\le(7/8)e^2<7<\kappa_1$. Since the solution is positive, the flux derivative $(p\phi_N')'=(V-\kappa_1)\phi_N$ is negative in the right open half. The Neumann datum gives the maximum at $1/2$. The comparison of the squared norm with the constant-weight energy gives
$$
 \int_J |\phi_N'|^2\le8\pi(0.277)Q(\phi_N)
       =8\pi(0.277)c_N/\Lambda_N^*<68.
$$
Thus $|u-1/2|\le1/512$ implies $\phi_N(u)\ge1-\sqrt{68/512}>1/2$. The zero extension is uniformly $1/2$-Hölder on the real line. The ODE and the bounded coefficients and their first derivatives also give uniformly bounded interior first and second derivatives. Integrate the equation from $m$. Two integrations by parts, retaining the endpoint derivatives, give $\widehat\phi_N(\xi)\ll(1+|\xi|)^{-2}$. Mere membership in $H_0^1$ would not justify the second integration.

## 2. A local energy estimate with a variable deficit

We give the argument with a free frequency cutoff and a free deficit. This permits shrinking intervals and a signed test in §5. Aquila's PDF is **hexagon:2611.01316v1**, served with a version-2 change note. The stated arXiv identifier belongs to a different author and subject. Aquila uses a fixed asymmetric interval. Its unrestricted exception set need not contain centered failures. The table identifies the input that changes at each step. [Aquila, pp. 3–11](https://hexagonmath.org/pdf/2611.01316v1) · [Actual arXiv record](https://arxiv.org/abs/2611.01316)

| Step in Aquila's proof | Centered argument |
|---|---|
| Truncated Ramanujan model at a missing total, §2 | Equation (4) evaluates the signed error for every fixed bin in a common interior band. It retains the singular series of each individual total. |
| GRH increments in residue classes and their model, §3 | Equation (6) retains the contribution from moduli exceeding the variable cutoff. Proper powers and nonunits are charged before taking Fourier norms. |
| Fourth-moment pairing in Proposition 3, §4 | Equation (5) accepts any common signed deficit and records its fourth-power cost. No step needs the entire representation count to vanish. |
| Inverse theorem, long progression and second use of Proposition 3, §5 | Equations (7)–(10) apply to each fixed label. The centered prime window and uniform lower bound for the profile convert the result into (1). |
| Convex progression improvement and digit construction, §5 | Section 4 transfers the stronger hypothesis and computes the size and energy of the abstract obstruction. |

Fix a large ambient scale $X$, $L=\log X$, $R=\lfloor\sqrt X/D_0\rfloor$, with $L^4\le D_0=X^{o(1)}$. Take a fixed real smooth $W_0\in[0,1]$ supported on $[1/4,1]$ and equal to one on $[3/10,9/10]$. Put $\theta(p)=\log p$ on primes and zero otherwise, $e(s)=\exp(2\pi i s)$, and
$$
 F(n)=\sum_{d\le R}\frac{\mu(d)c_d(n)}{\varphi(d)},\quad
 f(n)=W_0(n/X)(\theta(n)-F(n)),\qquad
 g_I(n)=\theta(n)\mathbf1_I(n).
$$
Here $c_d(n)=\sum_{a\bmod d}^{*}e(an/d)$. Let $v\in[1023X/1024,X]$ be even. All intervals $I\subset[0.32X,0.68X]$ have $W_0((v-p)/X)=1$ on $p\in I$.

**Model test.** Uniformly over such $v,I$,
$$
 (f*g_I)(v)=R_I(v)-|I|S_v+
 O(XL^3/D_0+X^{1-c}),\qquad
 R_I(v)=\sum_{p\in I,\ v-p\ {
m prime}}\log p\log(v-p),                 \tag{4}
$$
for an absolute $c>0$ when $X$ is sufficiently large. Length means real length. Either convention at bin endpoints is allowed. Under GRH the prime number theorem modulo $d\le R$ has absolute endpoint error $O(\sqrt X L^2)$ for each reduced class. For example, truncate the explicit formula for each inducing character at height comparable to $X$, sum $1/|\rho|$ in unit height bins to obtain $O(L^2)$, and divide the character expansion by $\varphi(d)$. One can take half-integer endpoints in the same integer gaps. The truncation costs $O(L^2)$ there. Nonunits removed when inducing and the higher powers cost $O(L^2+\sqrt X L)$ per progression estimate, or apply the published GRH bound directly. [Ernvall-Hytönen and Palojärvi, Theorem 3](https://arxiv.org/abs/2003.01925)

For $p\in I$, $p>d$. The reduced-class average of $c_d(v-p)$ is $\mu(d)c_d(v)/\varphi(d)$. To charge the errors, $c_d(n)=\sum_{k\mid(d,n)}k\mu(d/k)$ shows that its average absolute value on reduced $p\bmod d$ is at most $\sum_{k\mid d}k/\varphi(k)$. Summing this last majorant over $d\le R$ costs $O(RL)$, since $\sum_{k\le R}1/\varphi(k)\ll L$, obtained by expanding $k/\varphi(k)=\sum_{s\mid k}\mu^2(s)/\varphi(s)$. For the remaining series use $|c_d(v)|\le(d,v)$ on squarefree $d$ and $\varphi(d)^{-2}\ll_\eta d^{-2+\eta}$. Summation over multiples of divisors of $v$ bounds the absolute tail by $O_\eta(R^{-1+\eta}\tau(v))$; for a divisor $s>R$ sum from its first multiple. Now $\tau(v)\ll_\eta X^\eta$ and $R=X^{1/2-o(1)}$. The Euler factors of the completed series are $1+c_p(v)/(p-1)^2$, whose product is $S_v$. This proves (4), including its normalization when $S_v$ grows.

**Progression lemma.** Suppose $q,H\ge1$, $qH\le X/1000$, $a\in\mathbb Z$ and $D\subset[-H,H]\cap\mathbb Z$. At each $v=a+qk, k\in D$, suppose $(f*g_I)(v)$ has a common sign and absolute value at least $d_0X$. With $\mathcal E(D)=\#\{i-j=k-l:i,j,k,l\in D\}$, one has
$$
 |D|^4\ \ll\ d_0^{-4}L^3(L^2+L D_0^2)\sqrt H\,\mathcal E(D).          \tag{5}
$$
When $2q\sqrt H\le R$ the parenthesis can be replaced by $L^2$. All constants are independent of the length and position of $I$ in the stated band.

**Short progression variance.** Normalize the counting squared norm in any interval of integer starts in $[X/5,2X]$ by $X^{-1}$. For $mJ\le X/20$, put $U_m(x)=m\mathbf1_{(x,m)=1}/\varphi(m)$. Then
$$
 \left\|\sum_{j=1}^J (\theta-F)(x+mj)\right\|^2
 \ll JL^2+J^2\big[L^2X^{-1/2}+\mathbf1_{m>R}\,mL/R^2\big].             \tag{6}
$$
For a primitive character $\chi$, write $\psi(y,\chi)=\sum_{n\le y}\chi(n)\Lambda(n)$. With $s=mJ$, the mean square on $y\asymp X$ of its $\psi$-increment minus the pole increment is $\ll sL^2$ in normalized measure. To see this, the GRH zeros have ordinates with $O(\log(2m(2+|t|)))$ entries in every unit bin; take real parts of the logarithmic derivative of the completed function at $2+it$. On a fixed compact interval of $u=\log(y/X)$, majorize the indicator by a smooth bump. Plancherel expansion against the bump bounds the squared norm of $\sum c_\gamma e^{i\gamma u}$ by a constant times the sum over unit bins of $(\sum_{\gamma\text{ in bin}}|c_\gamma|)^2$. Indeed the Fourier transform of the bump decays quadratically and the resulting discrete convolution is bounded on $\ell^2$. The estimate also holds on the translated $y$-ranges encountered below.

For $|\gamma|\le X/s$, write the zero increment as $\int_0^s(y+h)^{-1/2+i\gamma}dh$. The bin bound and Minkowski give normalized norm $\ll sX^{-1/2}(X/s)^{1/2}L$. For a higher shell $T<|\gamma|\le2T$, use the two endpoint terms separately, with coefficients $1/\rho$. Its norm is $O(\sqrt{X/T}\log(2mT))$. Sum these *norms* dyadically from $X/s$, for $O(\sqrt s L)$. The zero series defines the increment in local $L^2$: test against a compact smooth function of $y$, use the usual Mellin explicit formula from shifting the logarithmic derivative, and use the summable norm bounds to remove the truncation. Trivial zeros and endpoint constants in the difference are $O(1)$ for $y\asymp X$, including the logarithmic term for an even character at zero. Inducing to modulus $m$ costs $O(\omega(m)L)\ll\sqrt{s}L$, since $m\le s$. Finite character orthogonality over reduced classes gives the *sum* over classes of the normalized squared errors with the same upper bound $O(sL^2)$. This is the fixed-length estimate of Prachar in the normalization of Goldston–Yıldırım. [Goldston–Yıldırım, (1.1)–(1.4)](https://doi.org/10.4153/CJM-1998-031-9)

For starts $x\equiv b\bmod m$, integrate the same class on $x\le y<x+m$. The class members in $y<n\le y+s$ are exactly $x+m,\ldots,x+mJ$ almost everywhere. Such intervals are disjoint for fixed $b$; division by $m$ proves the $JL^2$ bound after subtraction of $JU_m$. On unit starts the cost of deleting proper powers in squared norm is $O(J^2L^2/\sqrt X)$ by Cauchy and counting $O(\sqrt X)$ proper powers up to $3X$. Nonunit starts have no primes in these slots since $x>m$.

For the model $F$, the fractions with denominator dividing $m$ sum without $j$-oscillation. Completing them gives $U_m$ by multiplication over prime divisors of $m$. Orthogonality over a full period shows the mean square of omitted such fractions is $\sum_{d\mid m,d>R}\mu(d)^2/\varphi(d)\ll\mathbf1_{m>R}mL/R^2$. Use $m/d<m/R$, $1/\varphi(d)\ll L/R$, and cover the starts by full periods with total length $O(X)$.

For other squarefree $d$, write $d=ev$, $e=(d,m),\,v>1$. The reduced numerators of $am/d$ give the units modulo $v$ with multiplicity $\varphi(e)$. Averaging the phase over $1\le j\le J$ has summed squared magnitude $O(v/J)$ over these units. For $v\ge J$ sum over all residues by orthogonality. For $v<J$ sum $O((v/J)^2/\min(a,v-a)^2)$ over $1\le a<v$. The squared Fourier coefficient sum for the averaged model is therefore
$$
 \ll J^{-1}\sum_{e\mid m,e\le R}1/\varphi(e)
           \sum_{v\le R}\mu^2(v)v/\varphi(v)^2\ll J^{-1}L^2.
$$
The second sum follows by expanding $(v/\varphi(v))^2$ into squarefree divisors with local increment $O(1/p)$ and summing harmonically. The reduced fractions of order $R$ have spacing at least $1/X$. A smooth majorant of the start interval has normalized Fourier transform $O((1+X\|t\|)^{-2})$ by two finite summations by parts. The absolute row sums of its Gram matrix on these fractions are bounded. This large-sieve argument proves (6) after multiplication by $J^2$. It also gives $\sum_{n\asymp X}|F(n)|^2\ll XL$, since the coefficient square sum is $\sum_{d\le R}\mu(d)^2/\varphi(d)$.

**From (6) to energy.** Put $T=4H$. For consecutive indices $1\le i\le T$ form normalized exponential sums $P_x=T^{-1}\sum_i f(x+qi)e(i\alpha)$, $Q_x=T^{-1}\sum_i g_I(a-x-qi)e(i\alpha)$, and $K_P=X^{-1}\sum_x |P_x|^2$, $K_Q=X^{-1}\sum_x|Q_x|^2$. We claim
$$
 \sup K_P\ll (L^2+\mathbf1_{q\sqrt T>R} L D_0^2)/\sqrt T .
$$
Approximate α by $b/r$ with $r\le\sqrt T, |\alpha-b/r|\le1/(r\sqrt T)$ on the circle by pigeonholing $0,\ldots,\lfloor\sqrt T\rfloor$ and reducing the fraction. Split the $T$ slots into balanced blocks of length $h\asymp r\sqrt T$. Within any block prefix the rational phase is constant on classes modulo $r$. Apply (6) to those progressions with $m=qr$. Their lengths $J_i$ have $\sum\sqrt{J_i}\le\sqrt{rh},\ \sum J_i\le h$, and $mJ_i\le2qT<X/20$. The starts that can contribute belong to $[X/4-qT,X]$; after the shifts needed to form the progressions they are in $[X/5,2X]$. The summation-by-parts multiplier from $W_0$ and the remaining phase is $O(1+h(q/X+|\alpha-b/r|))=O(1)$ per block, uniformly in the start. Minkowski over blocks, division by $T$, and squaring give $K_P\ll L^2/\sqrt T+L^2/\sqrt X+\mathbf1_{m>R}mL/R^2$. Use $m\le q\sqrt T\ll X/\sqrt T$ and $R\asymp\sqrt X/D_0$. This proves the claim.

Define $V(\alpha)=(T/X)\sum_x P_x\overline{Q_x}$. Counting $i-j=k$ gives its $k$-th coefficient exactly $(1-|k|/T)_+(f*g_I)(a+qk)/X$. Orthogonality and translation give $\int K_P,\int K_Q\ll L/T$ by the large sieve for $F$ and the ordinary prime bound $\sum\theta^2\ll XL$. Cauchy in $x$, then Hölder in α, give $\|V\|_1\ll L, \|V\|_2^2\ll TL\sup K_P, \|V\|_{4/3}^4\le\|V\|_1^2\|V\|_2^2$. On $D$ the taper is at least $3/4$. Pair $V$ with $\sum_{k\in D}e(k\alpha)$, taking the conjugate in the inner product. Its fourth integral is exactly $\mathcal E(D)$ by orthogonality. The resulting Hölder inequality proves (5). This proof uses the magnitude and common sign of the deficit; no total has to have zero representations.

## 3. Localization and the inverse argument

Choose $I=[510X/1024,511X/1024]$. For every target in the block of §2 and every prime $p\in I$,
$$
   1/2-1/512\le p/v<1/2,\qquad 1/2<(v-p)/v\le1/2+1/512.
$$
Thus a prime partner is distinct, both primes are units modulo $v$, and both ground weights exceed $1/4$ after squaring. With $D_0=L^4$, (4) shows that a failure of $R_I(v)\ge XS_v/2048$ gives $(f*g_I)(v)\le-XS_v/4096$ for all sufficiently large $X$. Conversely, passing that test gives $G_v^{\rm pp}\ge R_I(v)/(4v)\ge S_v/8192$, hence $G_v/(c_vS_v)\ge3/8192$. Equation (3) yields (1). This step also treats a missing centered total and a failed spectral contraction with the same sign and deficit in (5).

Here is the counting implication of (5), with its dependence on losses exposed. Denote its prefactor before $\sqrt H\,\mathcal E(D)$ by $C_E\ge2$, enlarged to include the absolute constant. Partition the block into $O(1)$ integer intervals of length $\le H_0=\lfloor X/2000\rfloor$. Let $A_0$ be an exceptional subset in one, all bearing the same interval label and sign. Suppose $z=|A_0|\ge\sqrt X e^{-u}$, $1\le u=o(L)$. At stride one, translation invariance and (5) give $\mathcal E(A_0)\ge z^3/K$, $K=\max(2,C_E\sqrt X/z)$. The quantitative BSG theorem gives a subset $B$ with $b=|B|\gg z/\sqrt K,\ |B-B|\le K'b,\ K'\ll K^4$, enlarging $K'\ge2$ as necessary. Plünnecke–Ruzsa with base $-B$ and summand $B$ gives $|jB-lB|\le(K')^{j+l}b$ for $j+l\ge2$. In particular, for $k=\log(2K')+\log(2L)$,
$$
    k\ll u+\log C_E+\log L,\qquad
    \log b\ge L/2-O(u+\log C_E+\log L).                              \tag{7}
$$
[Reiher–Schoen, Theorem 1.2](https://link.springer.com/article/10.1007/s00493-024-00092-5) · [Petridis, Plünnecke-type estimates](https://arxiv.org/abs/1101.3507)

The second use of (5) takes place on *each translate* of an ordinary progression $P$ of $T_0$ terms. Its intersection with the length-$H_0$ block is a consecutive segment. If the stride $q$ exceeds $H_0$ this has at most one term. Otherwise its length $H$ has $qH\le H_0+q\le X/1000$. Use indices relative to the first term. Every nonempty subset of the intersection with $B$ has $\mathcal E(D)\le |D|^3$, hence at most $C_E\sqrt{T_0}$ members. For every nonempty $V\subset B$,
$$
 \sqrt{T_0}\le C_E\,|V-P|/|V|.                                       \tag{8}
$$
Indeed the total incidence over translation parameters in $V-P$ is exactly $T_0|V|$. This is where uniformity in the origin and stride is used.

### Constructing a long progression

We specify the external combinatorial theorems at their full strength needed here. Write $s=\lceil k\rceil$. Bertrand's theorem gives a prime $\ell$ between $2|sB-sB|$ and $4|sB-sB|$. The order-$s$ modeling lemma applied to $B,\{0\}$ gives $B_0\subset B,\ |B_0|\ge b/(2s)$, and an order-$s$ Freiman isomorphism $B_0\to A\subset\mathbb Z/\ell$. Thus $\log\ell\ge\log b,\ \log(\ell/|A|)\ll sk,\ |A+A|/|A|\le2s(K')^2$. Apply Konyagin's iteration in Sanders' Proposition 8.5. It gives symmetric neighborhoods $S,T$ with
$$
 A-A\subset S\subset r(A-A),\quad |S+T|\le C|S|,\quad
 r\ll (\log(2k))^c,\quad \log(|S|/|T|)\ll k^3(\log(2k))^c              \tag{9}
$$
for absolute $c,C$. Here $S$ is a *set* in the finite group. $S_v$ remains the arithmetic singular series. [Croot–Łaba–Sisask, Proposition 5.1](https://arxiv.org/pdf/1103.6000) · [Sanders, Proposition 8.5](https://arxiv.org/pdf/1212.0458)

There exists a translate of $T$ meeting $S$ in a subset $U$ of size $\ge |T|/C$: average the representation counts on $S+T$ and use the symmetry of $T$. Then $U\subset S$ and $|S+U|\le C|S|$. In probability Haar normalization set $\mu_V=\ell\mathbf1_V/|V|$, $g=\mathbf1_{S+U}*\mu_{-S}$, $h=g*\mu_{-U}$. We have $g|_U=1,\ h(0)=1,\ \operatorname{supp}h\subset4S,\ \|\widehat g\|_1\le\sqrt C$ by Parseval and Cauchy. Take $\rho=1/(8\sqrt C)$. The spectrum $|\widehat\mu_U|\ge\rho$ lies in the signed span of $d\ll\log(2\ell/|U|)\ll k^3(\log(2k))^c$ frequencies.

For the last assertion, choose a maximal dissociated subset $\lambda_i$ of the spectrum (omit zero). Maximality gives signed generation, since a relation involving a newly added frequency must use it with coefficient $1$ or $-1$. For each selected character choose a phase so the average on $U$ of its real part $s_i$ is $\ge\rho$. For $0<t\le1/2$, the global mean of $\prod_i(1+t s_i)$ is exactly 1 by dissociation and orthogonality. Since $\log(1+v)\ge v-v^2$ on $[-1/2,1/2]$, Jensen on $U$ gives $\ell/|U|\ge\exp(d(t\rho-t^2))$. Take $t=\rho/2$. This proves the dimension bound directly.

Every $w$ with $\|\lambda_i w/\ell\|\le c_1/(d+1)$ has $|h(w)-1|\le\sqrt C(2\pi c_1+2\rho)<1$ for a sufficiently small absolute $c_1$. Use Fourier inversion and the signed span on the large spectrum, and the factor $\rho$ on its complement. Hence these $w$ belong to $4S$. Use $d\ge1$, permitting a dummy zero frequency. Partition the $d$-torus into $m^d$ boxes, $m=\lfloor(\ell-1)^{1/d}\rfloor$. A collision among the $\ell$ multiples of the frequency vector gives a nonzero $v$ with all distances $\le1/m$. The first $1+\lfloor c_1 m/(d+1)\rfloor$ multiples of $v$ are distinct and in $4S$. Their number satisfies $\log T_0\ge(\log\ell)/d-O(\log(2d))$ in the parameter range $d\log(2d)=o(L)$.

Let $h_0=4r$; for large $X$, $4h_0\le s$. The progression belongs to $h_0 A-h_0 A$. Its lift to $h_0 B_0-h_0 B_0$ is unambiguous and injective: compare two representations by an equality of $2h_0$-sums. Equality of consecutive differences lifts by an equality of $4h_0$-sums. Equalities of fewer than $s$ terms can be padded on both sides. The resulting integer progression has the same length. Use (8) with $V=B$ and $|B-P|/b\le(K')^{2h_0+1}$. Consequently
$$
 \log b\le\log\ell\ll
 d\big(rk+\log C_E+\log(2d)\big).                                    \tag{10}
$$
For the fixed central test $\log C_E=O(\log L)$. Under $u=L^\gamma,\ 0<\gamma<1/4$, (7)–(10) would imply $L\ll L^{4\gamma}(\log L)^{O(1)}$, a contradiction. The estimates on $d,s,r$ and $\log b$ used along the way hold in precisely this range. A dyadic block is covered by a bounded number of geometric blocks of ratio $1024/1023$, intersecting the last with its actual endpoints. Choose $\max(0,\beta)<\gamma<1/4$ to absorb fixed losses and to replace all local logarithms by $\log Y$ or $L_Y$. Bounded $Y$ is covered by increasing the implied constant. This proves Theorem A.

## 4. Which exponent can the argument distinguish?

**A proof-method barrier.** The powers in (10) consist of three from the dimension and one from the growth cost in (8). Replacing $K^4$ in BSG by *any* fixed positive power changes $\log K'$ by a constant factor. Replacing every fixed logarithmic prefactor in (5) by 1 still yields the same four powers. As a witness to this precise bookkeeping obstruction take $L=n^4,\ k=n,\ d=n^3,\ r=1,\ \log b=L/2,\ \log T_0=n$. The upper and lower size inequalities for the progression and (7)–(10) are compatible up to absolute constants, even with $C_E$ fixed. Thus those inequalities alone cannot prove a contradiction at $u=L^{1/4}$. This is a witness for the quantitative implications, not a family of Goldbach exceptions.

**Higher exponent with another structure theorem.** With the additional covering theorem stated in §1, write $f=Ck\log(2k)$. The integer set $B$ lies in at most $e^f$ translates of $M=\psi(Q\cap\mathcal L)$, where $Q=-Q$ is a convex body, $\mathcal L$ a lattice of rank $D\le f$, $\psi$ an additive map to the integers, and $|M|\le e^f b$. This applies at doubling $(K')^2$. The subgroup in a finite coset progression in the integers is trivial. Restrict to the span of the lattice points of $Q$; $Q$ then has positive volume in its dimension. Some $V\subset B$ in $x+M$ has $|V|\ge e^{-f}b$. Cover $aQ\cap\mathcal L$ by lattice translates of $tQ\cap\mathcal L$ using a maximal packing of translates of $(t/2)Q$ with disjoint interiors. The volume comparison gives at most $(1+2a/t)^D$ translates. Thus $|M+M|\le5^D|M|$. Also, when $(2n+1)^D<|M|$, some lattice point in $Q/n$ has nonzero image: otherwise the cover of $Q$ would have fewer images than $|M|$. The multiples with indices $-n,\ldots,n$ of that image form an ordinary progression in $M$.

If $u=\eta\sqrt L/\log L$, then $f\ll\eta\sqrt L$ for large $X$ at fixed $\eta>0$, with absolute implied constant. We have $\log|M|\ge L/2-o(L)$, so $D\ge1$ and $|M|^{1/D}\to\infty$. Choose $n=\lfloor |M|^{1/D}/4\rfloor$. Equation (8) gives $\log |M|/D\le O(1)+\log T_0\ll f+\log C_E$, since $|V-P|/|V|\le5^D e^{2f}$. This contradicts $\log|M|\ge L/2-o(L)$ for sufficiently small absolute $\eta$. The same finite block cover proves the asserted improvement. The preprint status is explicit; we do not infer this estimate from GRH smoothing. [Raghavan, Question 1.2, Theorem 1.4 and Definition 2.6](https://arxiv.org/pdf/2512.11217v2)

**Dimension in the convex-progression argument.** Its final inequality is $L\ll f(f+\log C_E)$ with $f\ll k\log(2k)$. The size data $L=n^2,\ k=n/\log n,\ f=D=n,\ \log|M|=n^2/2,\ \log T_0=n/2$ are compatible with the lower progression-length estimate and (8), for bounded $C_E$ and suitable absolute constants. Thus this implication by itself does not improve the order $\sqrt L/\log L$ in the saving exponent. The dimension in the geometric substep is genuinely needed. For $B>4m+1$ form the integer progression $M=\{\sum_{j=0}^{D-1}x_j B^j:\ |x_j|\le m\}$. Differences of two points have unique digit vectors in $[-2m,2m]^D$, by reduction modulo $B$ one digit at a time. Along an ordinary progression of distinct points in $M$, the consecutive difference vectors must therefore coincide. Some coordinate has a nonzero integer increment. Its range gives length at most $2m+1$, which one coordinate line attains. Here $T_{\max}=|M|^{1/D}$ exactly. This witness concerns extraction of a progression from $M$; the distribution of actual prime deficits is a separate input.

**A set-theoretic obstruction farther out.** Here is the strength of the digit example in Aquila's §5, with its scale checked. Take a prime $s\asymp L^{10}$, $n=\lfloor\log(X/4)/\log s\rfloor$ and $d=\lfloor(\sqrt s+1)/2\rfloor$. Use all integers with $n$ base-$s$ digits in $[0,d-1]$. Keep a largest parity class and translate it into the even integers in $[X/2,X]$. Its size is
$$
   \sqrt X\exp[-(\log 2/10+o(1))L/\log L].
$$
Indeed $n\log s=L+O(\log s)$ and $\log d=\tfrac12\log s-\log2+O(1/\sqrt s)$. In a stride-$q$ slice $a+qD$ of this set, $|j|\le H$ for $j\in D$, write $q=s^t q'$ with $s\nmid q'$. Every signed digit difference has absolute value $<d$. The first $t$ digits vanish successively modulo $s$. The next $m$ digits determine $q'(j-j')\bmod s^m$; take the least $m$ with $s^m>4H$. They determine $j-j'$ uniquely. Hence $|D-D|\le(2d-1)^m\le s^{m/2}\le2\sqrt{sH}$. Cauchy gives $|D|^4\le|D-D|\mathcal E(D)$, so even the stronger $O(L^5\sqrt H)$ energy constraint holds at *all* strides. This precludes savings with exponent $\omega(L/\log L)$ from those constraints alone. It leaves open every fixed power strictly between $1/2$ and $1$. Neither this example nor the bookkeeping witness proves a sharp exponent for actual primes. [Aquila, §5](https://hexagonmath.org/pdf/2611.01316v1)

## 5. Signed smooth deviations and the full variance

Let $\epsilon=\exp(-L_Y^\sigma)$, $0<\sigma<1/4$. For each geometric block take $D_0=L^4\epsilon^{-5}$. Before squaring, the normalized arithmetic measure of the prime pairs differs from the unit prime-power measure, against a weight bounded by one, by $O(X^{-1/2}L^3)$. Count bases and exponents for a proper power in either slot; the only nonunit prime-prime pair is the diagonal with mass at most $L^2/X$. This cost is $o(\epsilon S_v)$. In particular $G_v^{\rm pp}$ can be used throughout the deviation test.

Use $x=p/X$, and partition $[0.32,0.68]$ into $k\asymp\epsilon^{-2}$ equal half-open bins with the last endpoint included. Choose the implied mesh constant sufficiently small in the bin widths. The bins contain the entire profile support for every target of the block. The total prime mass on them divided by $X$ is $\le216 S_v$ for large $X$, by the unit sieve and the diagonal bound. Freeze $\phi_v(Xx/v)^2$ at the left endpoint of each bin. Its oscillation is $O(k^{-1/2})$ by §1, independently of $v$. The integral against the difference of arithmetic and model measures changes by at most $Ck^{-1/2}S_v$, which we take smaller than $\epsilon S_v/100$. The continuous measure is exactly $S_v\,dx$, since the physical weight integral in this coordinate is $(v/X)c_v$. Thus a relative discrepancy $>\epsilon$ forces some bin $I/X$ with
$$
   |R_I(v)-|I|S_v|\ \gg\ \epsilon S_v X/k .
$$
Use $c_v>1/20,\ v/X\ge1023/1024$, and take the power correction smaller than $\epsilon S_v/100$. The model error in (4) is $o(\epsilon^3 X)$. In the selected bin, (5) therefore applies with $d_0\gg\epsilon^3$ after splitting by sign. The bin coefficient can depend on the target. The test interval for each *label* is fixed throughout the progression argument.

Now $\log C_E=O(\log L+L_Y^\sigma)$. For $\max(0,\sigma,\beta)<\gamma<1/4$, the contradiction following (10) still holds for a set of $\sqrt X\exp(-L^\gamma)$ members in any one label. The $2k=\exp(O(L_Y^\sigma))$ labels and bounded cover cost less than the slack from $\gamma>\max(\sigma,\beta)$. This proves the exceptional count of Theorem B. On the exceptional set, $|r_N|\ll S_N,\ |r_N/a_N|\ll1$ by the full mass upper sieve. Also $S_N\ll(\log N)^2$: compare each odd local factor $(p-1)/(p-2)$ with $(1-1/p)^{-2}$, then expand $N/\varphi(N)$ as in §2. Absorbing this polynomial in $L_Y$ by a second choice of intermediate exponent proves the two *truncated* second moments.

With the additional covering theorem in §4 fix any $0<\sigma<1/2$. The same model cutoff remains $X^{o(1)}$. Both the logarithm of the number of labels and $\log C_E$ are $o(\sqrt L/\log L)$. Thus (7) still gives $k\ll\eta\sqrt L/\log L$ at $u=\eta\sqrt L/\log L$ for every fixed $\eta>0$ and sufficiently large $X$. The convex-progression contradiction of §4 applies in each label. Summing labels and bounding the mass on them costs $\exp(o(\sqrt L/\log L))$. Decreasing the absolute constant in the exponential gives $O_\sigma(\sqrt Y\exp[-c\sqrt{L_Y}/\log L_Y])$ for both truncated sums.

For the *full* moments, the even ground vector has unit norm in the physical energy space. Thus $|r_N|\le\|T_N^{\rm win}\|_{\rm HS}$ and $1/a_N<200/7$. AK1's dyadic squared Hilbert–Schmidt estimate gives (2) with no regularity assumption on the dependence of $e_N$ on $N$. Its GRH proof has a low-zero contribution with one local zero-count logarithm *before squaring*, giving $\sup_\alpha\|\text{residual}(\alpha)\|^2\ll X^{3/2}L^2$. The second prime factor costs $XL$ by Parseval. The latter logarithm persists for any nonzero fixed smooth prime weight: on a compact subinterval where $|w|>c>0$, the prime number theorem gives $\sum_{p\asymp X}(\log p)^2|w(p/X)|^2\gg_w X\log X$. A smoother endpoint controls the high-zero tail. It does not change these two estimates in the stationary or low-zero range. Languasco–Perelli's stronger uniform bounds there assume their additional cross-character pair-correlation hypothesis. A signed first moment in the target cannot replace a sum of squares. [AK1, §§4.2–4.4](../wave17_1plus1_liliu_subspace_projection/THEOREMS.md) · [Languasco–Perelli, Theorems 2–4](https://www.research.unipd.it/bitstream/11577/122141/1/%5B3%5D.pdf)

A smooth test also gives a direct obstruction to improving the low-zero estimate *from local zero counts alone*. Fix a nonzero nonnegative smooth Mellin amplitude $w$ of compact support, and write $W(t)=\int w(v)e^{itv}\,dv$, so $W(0)>0$. At $q\asymp\sqrt X$ put $\lfloor\log q\rfloor$ distinct, symmetrically paired ordinates in $[-1/(100\log X),1/(100\log X)]$, dropping one if necessary to make their count even. They satisfy the stated upper bound on every unit-bin count. For sufficiently large $X$ continuity at zero and the phase bound give $\Re(X^{it}W(t))\ge W(0)/2$ throughout that cluster. Their sum can therefore have size $\gg_w\log X$ even for this smooth test. The cluster is an admissible example for the counting inequality only. Further arithmetic information about actual zeros can exclude such behavior.

The GRH-only pair-correlation asymptotic of Kandhil, Languasco and Moree also has a range restriction. In their Theorem 3 the height must satisfy $T\ge x/\varphi(q)$. For the phase $e(\xi n)$ on a denominator-$q$ Farey arc with order $\asymp\sqrt X$, the stationary ordinates have size $O(1+X|\xi|)=O(1+\sqrt X/q)$, with Mellin scale $x\asymp X$. The theorem does not supply the missing cancellation in this range. [Kandhil–Languasco–Moree, Theorem 3](https://archive.mpim-bonn.mpg.de/id/eprint/5149/1/mpim-preprint_2024-34.pdf)

There is also a logical obstruction to upgrading (2) solely by the preceding large-deviation count. On each of $\asymp Y$ indices give an abstract normalized residual the value $Y^{-1/4}L_Y^{3/2}$. Eventually none exceed $\exp(-L_Y^\sigma)$ for any fixed $\sigma<1$. Nevertheless their squared sum is $\asymp\sqrt Y L_Y^3$. This demonstrates the missing control at small amplitudes. It is not a lower bound for the physical variance. In particular this manuscript establishes neither $O(\sqrt Y\log Y)$ nor $O(\sqrt Y)$ for the full moments.

## 6. The invariant-subspace Schur theorem and the continuum trace

Let $A,B\ge0$ be compact self-adjoint operators. Assume $A$ preserves $V_K$ spanned by its first $K$ eigenvectors. Work initially in unnormalized units. With respect to $V_K\oplus V_K^\perp$, write
$$
   A=D\oplus A_2,\qquad B=\begin{pmatrix} M&C^*\\ C&H\end{pmatrix},
   \qquad \tau=\lambda_{K+1}(A),\quad b_0=\|H\|.
$$
Here $D=\operatorname{diag}(\lambda_1,\ldots,\lambda_K)$, and $M$ is the actual arithmetic Gram matrix. For $z>\tau$, put $\delta=z-\tau>0,\ L_2=zI-A_2+H$. Then
$$
 \lambda_{\max}^+(A-B)\le z
 \quad\Longleftrightarrow\quad
 S_K(z):=zI-D+M-C^*L_2^{-1}C\succeq0 .                              \tag{11}
$$
In fact the negative index of the full pencil equals the negative index of $S_K(z)$. Completing the square leaves the nonnegative term $\|L_2^{1/2}(y+L_2^{-1}Cx)\|^2$, whose minimum is attained. This also proves the index assertion by the bounded invertible triangular change of coordinates. The positive-part convention causes no change since $z>0$.

A test requiring only $D,M,\tau,b_0$ is
$$
    zI-D+\frac{\delta}{\delta+b_0}M\succeq0
      \quad\Longrightarrow\quad \lambda_{\max}^+(A-B)\le z .           \tag{12}
$$
Indeed positivity of $B$ gives $|\langle Cx,y\rangle|^2\le\langle Mx,x\rangle\langle Hy,y\rangle$. For each fixed $x$, the functional on $H^{1/2}y$ therefore has norm at most $\langle Mx,x\rangle^{1/2}$. Extend to the closure of the range and apply Riesz. This factors $Cx=H^{1/2}v_x$ with $\|v_x\|^2\le\langle Mx,x\rangle$, including for singular $H$. Since $L_2\ge\delta I+H$, inverse monotonicity bounds the subtracted form by $\|H(\delta I+H)^{-1}\|\langle Mx,x\rangle\le b_0 M[x]/(\delta+b_0)$. The opposite variational bound is $t_+\ge\max(0,\lambda_{\max}(D-M))$. Increasing $\tau,b_0$ to certified upper bounds is legitimate as long as $z>\tau$.

Test (12) is **optimal from those four inputs**. For any $D,M,\tau,b_0$ satisfying the stated ordering and signs, take a tail of dimension $K$, $A_2=\tau I,\ H=b_0 I,\ C=\sqrt{b_0}M^{1/2}$. The block $B$ is positive by Gram factorization; (11) is exactly the matrix on the left of (12). This construction does not prescribe the full norm of $B$. AL1's one-mode test prescribes that additional datum. Equations (11) and (12) remain valid at degeneracies inside the head. If a threshold meets the continuum tail, the inverse in (11) requires a separate range analysis; our certificates test strictly above the tail.

### Eigenvalue rate and diagonal trace

Let $E_0=\int_J\{[(u-\tfrac12)^2+\tfrac14]|\phi'|^2+\tfrac34|\phi|^2\}$. Comparing the original square norm of AL1 against constant $W$ gives $E_0/(2\pi w_*)\le Q\le e^2 E_0/(2\pi)$, with $w_*<0.277$. The mixed half-interval frequencies are $3\pi(2j-1)$. The derivative coefficient of $E_0$ is between $1/4$ and $5/18$. Min–max therefore gives, with $\omega_j=3\pi(2j-1)$,
$$
 \frac{2\pi e^{-2}}{(5/18)\omega_j^2+3/4}
 \ \le\ \mu_j:=\frac{\lambda_j(A_N)}{S_N}
 \ \le\frac{2\pi w_*}{\omega_j^2/4+3/4}.
$$
In particular $1/[36(2j-1)^2]<\mu_j<(2/25)/(2j-1)^2$, uniformly in $N,j$. Use $e^{-2}>1/8,\ 3.14<\pi<22/7$. This disproves the proposed $O(K^{-4})$ even at a single fixed target. For $K\ge1$, summing $1/(2j-1)^2\le(1/(j-1)-1/j)/4$ over $j>K$ gives $\sum_{j>K}\mu_j<1/(50K)$.

For a target-specific trace, take the coordinate $t=2/3-u$ from the Dirichlet end to the Neumann end, $\ell=1/6$. In this coordinate solve $(p r')'=Vr,\ r(\ell)=1,\ r'(\ell)=0$. The solution is $\ge1$: propagation from the Neumann end has nonnegative coupled entries for $r$ and the outward flux. Set $R(t)=\int_0^t [p(s)r(s)^2]^{-1}ds$. Testing $y=r z$ and integrating by parts gives $E(y)=\int p r^2|z'|^2$; the boundary terms vanish. Thus the evaluation kernel for $E$ is $K(t,u)=r(t)r(u)R(\min(t,u))$. Define $a_n=w_n/(NS_N)$ at the *right-half* nodes $t_n=2/3-n/N,\ N/2<n<2N/3$. There is no midpoint unit atom. Both half measures have already absorbed reflection in the common factor $2\pi$. The exact traces are
$$
  \frac{\operatorname{Tr} A_N}{S_N}=2\pi\int_0^\ell r(t)^2R(t)\,dt,\qquad
  \frac{\operatorname{Tr} B_N}{S_N}=2\pi\sum_n a_n r(t_n)^2R(t_n).         \tag{13}
$$
These are positive Gram operators of the evaluation vectors. The trace of each rank-one evaluation is its squared norm, the kernel diagonal. Boundedness of the diagonal and finiteness of the two measures justify integration in trace norm. In particular
$$
 \frac{\lambda_{K+1}(A_N)}{S_N}\le\frac{\operatorname{Tr}A_N}{S_N}-\sum_{j\le K}\mu_j,
 \qquad \frac{\|H\|}{S_N}\le\frac{\operatorname{Tr} B_N}{S_N}-\sum_{j\le K}M_{jj}/S_N .
$$
The closed incomplete-beta formula for the full signed window trace in AL1 is a different trace. Formula (13) supplies the diagonal needed for this even projection. [AL1, §§1–4](../wave18_1plus1_liliu_even_trace_class/THEOREMS.md)

## 7. Interval certificates and actual Schur dimensions

Write $z$ now in units of $S_N$, and let $\eta=z/(2\pi)$. The signed threshold pencil on the half-window, after a positive rescaling, is
$$
 {\cal P}_z(y)=\eta E(y)-\int |y|^2+\sum_n a_n|y(t_n)|^2 .                \tag{14}
$$
Its continuum counterpart deletes the atom sum. The verifier inserts all arithmetic nodes in a mesh with 8192 uniform cells. It solves the continuum eigenvalue problems on a separate 8192-cell uniform mesh created without arithmetic data. The bounds apply to all $H^1$ functions with the Dirichlet trace. [Verifier](aquila_liliu_lab.py) · [Full certificate](results.json)

**Certified inertia.** On a cell of length $h$ write $y=u+v$, where $u$ interpolates the endpoint values and $v$ vanishes at both ends. The constant-coefficient derivative energies split exactly. Put $k=\eta p^-/h,\ c=1-\eta V^->0,\ d=c h^2/(\pi^2\eta p^-)$; the code checks $d<1$. Cell Poincaré gives $\|v\|_2^2\le d\,\eta p^-\|v'\|_2^2/c$. Completing the scalar square, or applying weighted Cauchy, gives
$$
 \eta p^-\|v'\|_2^2-c\|u+v\|_2^2\ge-\frac{c}{1-d}\|u\|_2^2 .
$$
Thus a full-space lower pencil on nodal values has local stiffness $k\begin{pmatrix}1&-1\\-1&1\end{pmatrix}$ and subtracts $ch/[6(1-d)]$ times $\begin{pmatrix}2&1\\1&2\end{pmatrix}$. Atom penalties are diagonal. For an upper comparison on the spline space take $p^+,V^+$ and omit the factor $1/(1-d)$. A negative subspace of the full pencil injects by interpolation into a negative subspace of the lower matrix (on bubbles alone the pencil is positive). A negative subspace of the spline upper matrix remains negative in the full space. These give the two inequalities for the count of $\mu_j>z$, or its signed counterpart.

The two local matrices in this construction are positive semidefinite before their scalar signs. Multiplying by $10^{12}$, rounding a stiffness down, a subtracted mass up and an atom down gives a lower integer matrix. Reverse all directions for an upper one. Remove the fixed endpoint. For diagonal entries $d_i$ and off-diagonals $c_i$, the inertia equals the number of negative pivots in $p_1=d_1,\ p_{i+1}=d_{i+1}-c_i^2/p_i$, by successive congruences. The verifier keeps rational lower and upper pivot bounds on a fixed dyadic grid. On a sign-definite interval the update is increasing, so rounding the endpoint divisions outward suffices. Every accepted threshold has all pivot intervals strictly on one side of zero. Bisection proposes ticks of $10^{-9}$; the script rechecks each reported endpoint. No eigenvalue of a truncated matrix is silently identified with a continuum eigenvalue.

**Invariant Gram matrix.** For the first three modes compute Neumann-normalized physical solutions $y_i$ and then normalize them in half-window $L^2$. With that latter normalization,
$$
 M_{ij}/S_N=\sqrt{\mu_i\mu_j}\sum_n a_n y_i(t_n)y_j(t_n).
$$
To exclude interval blow-up from successive rotations we use a residual certificate. From the Neumann end propagate in the outward coordinate, using state $Y=(y,py'/\omega)$, starting at $(1,0)$. The positive constant $\omega$ only balances the coordinates. The matrix of the ODE has zero diagonal and off-diagonals $a=\omega/p,\ b=(V-\kappa)/\omega$. Numerical sines and cosines propose a polygonal path with exact dyadic nodal values. On each cell enclose $a,b$, the values of the path and its exact slope. If $\rho_i$ bounds the Euclidean residual $|A(t)Y_{\rm path}-Y'_{\rm path}|$ and $g_i\ge|a+b|/2$, then
$$
  \sup_t|Y_{\rm true}(t)-Y_{\rm path}(t)|
        \le \exp\!\big(\textstyle\sum_i h_i g_i\big)\sum_i h_i\rho_i.
$$
Indeed the symmetric part of the ODE matrix has largest eigenvalue $|a+b|/2$; differentiate the error norm, or use its upper right derivative at zero and integrate. The enclosure uses the entire verified interval for $\kappa_i=2\pi/\mu_i$. Divide the nodal enclosures by the independently integrated $L^2$ norm bounds, then sum both signed cross terms and positive diagonals. The maximum certified errors in the original two-coordinate IVPs at 32768 are $0.00020846,0.00160583,0.00453144$; at 33646 they are $0.00020876,0.00160849,0.00453891$. The path is never assumed to satisfy the Dirichlet condition exactly; the enclosed *true* eigenvalue supplies that condition.

**Diagonal trace.** The outward system for the positive zero-energy solution in (13) has off-diagonals $1/p,V$. Its positive ordered-integral series is bounded componentwise by the two constant cell transfers using coefficient endpoints. For $z_0=h^2V/p<1$ the series for the diagonal and off-diagonal hyperbolic factors have respective first-order truncations $1+z_0/2,\ 1+z_0/6$, each with remainder in $[0,z_0^2]$. Directed products enclose the nodal values. Monotonicity of $r$ encloses each entire cell. Integrating $1/(pr^2)$ by endpoint interval sums encloses $R$ at every node; bound $r^2R$ on each cell and evaluate the atom trace directly. The script reuses AL1's directed elementary arithmetic, positive transfers, and coprime prime-power sieve. It reads no previous results JSON.

**Numerical results.** The head-only column uses (12), the computed $3\times3$ arithmetic Gram matrix, the fourth continuum eigenvalue, and the arithmetic tail trace. The fine signed interval uses (11): at its upper endpoint there are exactly the indicated $K$ negative directions for the pure pencil, while the signed lower matrix has none. Thus the exact Schur complement on those $K$ continuum modes is positive semidefinite, with the tail eliminated at its actual energy. At the lower endpoint a spline has strictly negative pencil. This full-pencil inertia evaluation of the exact Schur test is stronger than discarding the tail resolvent in (12). It does not reconstruct the exact entries of that resolvent.

| $N$ | $\operatorname{Tr}A/S_N$ | $\sum_{j>5}\mu_j$ | Three-mode (12), $t_N/a_N$ upper | Exact $K$ | Full $t_N/a_N$ enclosure |
|---:|---|---|---:|---:|---|
| 22028 | [0.079956890, 0.079986390] | [0.003384253, 0.003420162] | 0.300395478 | 2 | [0.087202092, 0.087217721] |
| 30030 | [0.077489442, 0.077517743] | [0.003279331, 0.003313831] | 0.276574683 | 4 | [0.018362337, 0.018366225] |
| 32768 | [0.076827922, 0.076856155] | [0.003251080, 0.003285457] | 0.227367511 | 4 | [0.015917522, 0.015920399] |
| 33646 | [0.076630254, 0.076658460] | [0.003242641, 0.003276973] | 0.308618408 | 2 | [0.071628437, 0.071641544] |

The mixed-frequency comparison gives $\lambda_6(A_N)/S_N<0.000647547$ in every row. Thus each omitted individual eigenvalue is below this number, while the trace-remainder column bounds their sum. The five separate mode intervals are in the certificate in integer units of $10^{-9}S_N$.

At 32768 the one-, two-, and three-mode upper ratios in (12) are $0.397021485,0.273410961,0.227367511$. At 33646 they are $0.460810376,0.349483879,0.308618408$. The additional coupling information needed for the much smaller exact upper ratios is supplied by (14), including the arithmetic nodes. AL1's respective fine upper ratios were $0.015930449$ and $0.071666221$. [AL1, benchmark table](../wave18_1plus1_liliu_even_trace_class/THEOREMS.md)

Each row passes a separate ordinary-prime budget. Since $G_N\ge c_NS_N(1-t_N/a_N)$, it suffices that $S_N(1-t_N/a_N)/20$ exceed the total normalized mass of ordered pairs with a proper power. At 32768 this lower bound exceeds 0.064965116 and the proper-power mass is below 0.012865840; at 33646 the corresponding bounds are 0.061290265 and 0.000623275. The two actual open-window witnesses are $16249+16519$ and $16763+16883$. Both primalities, both window constraints, and both sums are checked in the kernel. The JSON gives the other two budgets and witnesses.

The ground Rayleigh quotient can have either sign. At 32768 the enclosure of $r_N/a_N$ is $[-0.162070602,-0.159133605]$ and that of $r_N$ is $[-0.013175515,-0.012937808]$. At 33646 they are $[0.060010603,0.062427470]$ and $[0.004866308,0.005062718]$. These follow directly from the independently enclosed $M_{11}$, $a_N$, and $S_N$. They illustrate why the second moment in (2) uses the signed Rayleigh value before squaring.

## 8. Kernel checks and reproduction

The [Lean package](../../lean/AquilaAdditiveEnergyLiLiu1Plus1/AquilaAdditiveEnergyLiLiu1Plus1.lean) pins Lean 4.36.0. It defines ordinary natural primality by the divisor criterion and proves the square-root trial test sound. Its finite Fourier argument proves the nontrivial geometric character sum, the fourth moment as an ordered-difference count for an orthogonal character table, the histogram Cauchy inequality, signed generation by an independent family, uniqueness of the constant Riesz word, and the torus-box collision. At modulus 17 the example $\{0,1,3,7,8\}$ has energy 53. The unnormalized fourth moment is 901. The Python verifier also encloses every squared Fourier modulus by a cosine Taylor polynomial. At normalized threshold $1/2$ the spectrum is $\{0,2,15\}$, generated by $2$ with signed coefficients.

The kernel proves Schur elimination on rectangular rational matrices of arbitrary finite dimensions, the bound using a positive tail Gram form, the cell-square inequality, and domination of each finite partial trace remainder. It checks the three-mode diagonal-dominance tests and the five-mode interval subtraction on the supplied physical interval endpoints. The Green-kernel identification, Fourier integration, the Dirichlet explicit formula and the Hilbert-space estimates are proved in the manuscript or the cited inputs. Python supplies the physical coefficient enclosures using §7. A regression control uses $p=1,V=0$, zero atoms and 256 cells. All three calculated eigenvalue boxes contain the exact mixed-boundary values $2/[9\pi(2j-1)^2]$.

For **each upper ratio in the last column of §7**, the kernel also checks the two full-resolution integer matrices. The [packed rows](../../lean/AquilaAdditiveEnergyLiLiu1Plus1/AquilaAdditiveEnergyLiLiu1Plus1/FineData.lean) store each signed lower stencil and each continuum upper spline stencil. The signed sizes are 8245, 8474, 8275 and 8270 rows in target order. All four pure stencils have 8192 rows. At the signed upper threshold Lean checks that all rounded lower pivots are positive and proves the form nonnegative for arbitrary rational vectors. At the lower continuum ground threshold, Lean evaluates a supplied integer vector and proves that its form is strictly negative. These calculations independently check both signs needed for the ratio. The Python verifier reproduces every packed integer from the physical mesh. The [transfer theorem](../../lean/AquilaAdditiveEnergyLiLiu1Plus1/AquilaAdditiveEnergyLiLiu1Plus1/Fine.lean) takes the two physical comparison implications from §7 and returns the strict ratio cut together with an ordinary centered prime pair. The lower endpoints of the signed ratio intervals are certified by Python.

There is also a separate kernel calculation with its own mesh and prime data. In units of $1/(6N)$ use the $129$ ordered breakpoints $\lfloor Ni/128\rfloor$, $0\le i\le128$, adding nodes $4N-6p$ from candidate upper-half primes. The kernel checks both endpoints and every gap. It attaches a positive rational lower mass only after checking both primalities and the strict window. For integer $n\ge1$, let $j=\lfloor\log_2 n\rfloor$, $v=(n-2^j)/(n+2^j)$. The positive series for $2\operatorname{atanh}v$ gives the lower logarithm $0.693147j+2(v+v^3/3+v^5/5)$. The kernel checks the lower bound on $\log2$ with eight terms at $v=1/3$. The partial Euler product through 97, with all odd prime divisors of each $N$ checked, bounds $S_N$ above by $26/5$ at 30030 and $4/3$ elsewhere. These upper bounds enter only in denominators of the retained masses.

In (14) one may weaken $p$ to $9/10$, since $p\ge1/(4\cdot0.277)$, replace $V$ by zero, and use $2\pi<44/7,\ \pi^2>9$. Each resulting rational lower matrix has positive pivots even when the kernel rounds each intermediate lower pivot down to a billionth. The kernel proves the quadratic form nonnegative for every rational vector. Polynomial continuity gives the same inequality for real vectors, and §7 then gives a continuum cut. At these four targets $W(Nu)>e^{-2}+1/13>1/5$, as $2N/3<13^4$. Using this lower coefficient in the mixed-frequency bound of §6 gives $a_N/S_N>49/1000$. The resulting independent upper cuts are

| $N$ | $t_N/S_N$ upper | $t_N/a_N$ upper | Certified ordinary-prime pair |
|---:|---:|---:|---|
| 22028 | $1/90$ | $1/4$ | $10957+11071$ |
| 30030 | $1/320$ | $1/15$ | $15013+15017$ |
| 32768 | $1/600$ | $1/29$ | $16249+16519$ |
| 33646 | $1/150$ | $3/22$ | $16763+16883$ |

From the workspace root define the wrapper and run the numerical verifier. Change to the standalone package for the three Lean checks. Each invocation has the same 12 GiB scope. Python requires NumPy and the sibling AL1/AK1 arithmetic and interval modules. It reads those implementations and recomputes the physical data.

~~~sh
scope() {
  systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
scope python3 tracks/wave19_1plus1_aquila_energy_liliu/aquila_liliu_lab.py --verify
cd lean/AquilaAdditiveEnergyLiLiu1Plus1
scope lake build
scope lake env lean VerifyAxioms.lean
scope lake env leanchecker --fresh AquilaAdditiveEnergyLiLiu1Plus1
~~~

The numerical verification, package build, axiom audit and fresh kernel recheck above all passed. The [axiom audit](../../lean/AquilaAdditiveEnergyLiLiu1Plus1/VerifyAxioms.lean) checks declarations by their defining module. It covers compiler-generated declarations and private dependencies. The audit counted 485 declarations including 274 public and 18 private theorem declarations. The dependency set was exactly $\{\texttt{propext},\texttt{Classical.choice},\texttt{Quot.sound}\}$. The manifest contains no external packages.

## Appendix. Finite combinatorial inputs for the quarter exponent

Here are elementary proofs with the strengths required in (7) and (9). They explain the constants that can be relaxed without changing the exponent.

**Popular differences.** For a set of $n$ elements with energy at least $n^3/K$, join $x,y$ in two copies of the set when $x-y$ has at least $n/(2K)$ representations. The other differences contribute at most $n^3/(2K)$ to the energy. Since no difference has more than $n$ representations, the edge density $\alpha$ is at least $1/(2K)$. The set $P$ of popular differences has size at most $2Kn$. Choose a random right vertex, and write $U$ for its left neighbors. Call an ordered pair bad if it has fewer than $t=\alpha^2 n/40$ common neighbors. Then $\mathbb E|U|^2\ge\alpha^2 n^2$ and the expected number of bad pairs inside $U^2$ is at most $tn$. Choose $U$ with $|U|^2-10\,\#\mathrm{bad}_U\ge3\alpha^2n^2/4$. Discard vertices having more than $|U|/3$ bad partners in $U$. The remaining $B$ has size at least $7|U|/10$. Each pair $x,y\in B$ has at least $|U|t^2/3$ four-edge paths, by using an intermediate left vertex good to both. For fixed endpoints, the four signed edge differences recover the whole path. Paths for distinct endpoint differences have distinct difference tuples because their alternating sum is that difference. Choosing one pair of endpoints per difference gives $|B-B|\le3|P|^4/(|U|t^2)$. Hence $|B|\gg n/K$ and $|B-B|\ll K^{10}|B|$, which suffice for (7). The sharper published powers in §3 are optional.

**Repeated sums and the finite model.** Choose a nonempty $Z\subset -B$ minimizing $\rho=|Z+B|/|Z|\le K'$. For any set $C$, order its translates $c+Z$ and let $Z_c\subset Z$ index newly covered elements. The new contribution of $c+Z+B$ is at most $|Z+B|-|(Z\setminus Z_c)+B|\le\rho|Z_c|$, because the old points plus $B$ were covered earlier. Summation and iteration give $|Z+jB|\le\rho^j|Z|$. Choose representatives $d=u-v$, $u\in jB,v\in lB$. The injection $(d,z)\mapsto(u+z,v+z)$ yields $|jB-lB|\le(K')^{j+l}|B|$.

For the modeling step take $\ell>2|sB-sB|$ prime as in §3. For uniform $\alpha\in[0,1)$, any nonzero integer $d$ has $\|\alpha d\|\le1/\ell$ with probability $2/\ell$. Some $\alpha$ avoids this for all nonzero $d\in sB-sB$. Keep a subset $B_0$ of size at least $|B|/s$ on which the fractional part of $\ell\alpha b$ stays in one of $s$ half-open intervals of width $1/s$. Send $b$ to $\lfloor\ell\alpha b\rfloor\bmod\ell$. Differences of two sums of $s$ fractional parts have absolute value strictly below one. Hence equal integer sums give equal model sums. Conversely, equal model sums give $\|\alpha d\|<1/\ell$, which forces $d=0$. Padding proves injectivity and all lower-order equivalences.

**Almost periods by sampling.** Let $S=-S$ contain zero, $|S+S|\le K_s|S|$, and $|S+T|\le M|S|$. We show that for any integer $m\ge1$ there is a symmetric $X_1$ with $0\in X_1,\ mX_1\subset4S$ and
$$
   \log(|T|/|X_1|)\ll m^2\log(2K_s)\log(2M).
$$
Use counting measure, $p=\max(2,\log(2K_s))$, $F=\mathbf1_{S+S}$, and let $g$ average $F(\,\cdot-s)$ over $s\in S$. For $n$ independent uniform samples the empirical average $G$ satisfies
$$
  \mathbb E\|G-g\|_p^p\le (C\sqrt{p/n})^p\|F\|_p^p.
$$
Indeed Jensen first replaces $g$ by an independent sample average. The differences have independent symmetric signs. For fixed summands $a_i$, the signed moment is at most $(C\sqrt p)^p(\sum|a_i|^2)^{p/2}$, by integrating the Gaussian tail obtained from $\prod\cosh(t a_i)\le\exp(t^2\sum a_i^2/2)$. Apply the triangle inequality to the original and independent signed sums; pointwise convexity bounds the $p/2$ power by $n^{p/2-1}\sum|a_i|^p$. Now sum over the group.

Taking $n=\lceil C' p m^2\rceil$, at least half the tuples have error at most $\|F\|_p/(16m)$. Translate these tuples diagonally by $t\in T$ into $(S+T)^n$. Some tuple admits at least $|T|/(2M^n)$ good preimages with distinct translation parameters. All differences of these parameters form $X_1$. An $X_1$-translate of $g$ changes in $L^p$ by at most $\|F\|_p/(8m)$, by comparison with the common translated sample. On $mX_1$ the change is at most $\|F\|_p/8$. Since $g=1$ on $S$, pairing with $\mathbf1_S/|S|$ shows that each such translate has positive overlap with $S$, because the pairing error is at most $K_s^{1/p}/8<1$. The support of $g$ is in $3S$. This proves $mX_1\subset4S$ and the stated size bound.

**Iteration.** For $A$ in the cyclic model let $k_0=\max(2,\log(2|A+A|/|A|))$. The repeated-sum argument above, now with $Z\subset A$ and summand $A$, gives $|jA-lA|\le e^{(j+l)k_0}|A|$. Start with $S_0=T_0=A-A$. Inductively maintain $A-A\subset S_i\subset 5^i(A-A)$ and $\log(2|S_i+T_i|/|S_i|)\le C_0 k_0^{2^{-i}}$, with $C_0$ a sufficiently large fixed constant. Take $m_i=\lceil C_1 5^i k_0^{1-2^{-(i+1)}}\rceil$. Since $\log(|5S_i|/|S_i|)\le 10\cdot5^i k_0$, sampling gives $X_i$ with $m_iX_i\subset4S_i$. Among the $m_i$ consecutive growth ratios for $S_i+jX_i$, at least one is at most $(|5S_i|/|S_i|)^{1/m_i}$. Use that $j<m_i$ to set $S_{i+1}=S_i+jX_i,\ T_{i+1}=X_i$. This proves the induction with fixed constants, and the size cost is
$$
 \log(|T_i|/|T_{i+1}|)\ll m_i^2(5^i k_0) k_0^{2^{-i}}\ll 5^{3i}k_0^3 .
$$
Stop at the first $i$ with $k_0^{2^{-i}}\le2$. Then $5^i\ll(\log(2k_0))^c$, $|S_i+T_i|/|S_i|$ is bounded, and $\log(|S_i|/|T_i|)\ll k_0^3(\log(2k_0))^c$, using the growth bound on $S_i$ and $|T_0|\ge|A|$. Since $k_0\ll k$, this proves (9). The Fourier and lifting steps that turn (9) into (10) are proved in §3.
