# AB4. The binary rough Chowla–Goldbach identity

For an even integer $N$, let $R_{1,1}(N)$ count **ordered pairs of genuine primes** with sum $N$. The signed rough correlation has a positive leading coefficient $(1-I)^2$ for almost all targets. Its sum with the unsigned correlation counts twice the same-sign pairs. A separate, one-sided sieve estimate turns a sufficiently large same-sign count at an individual target into a prime representation of that target.

The finite identity is unconditional. The product upper sieve at limiting level $1/2$ and the dyadic almost-all asymptotics below are also unconditional. A uniform pointwise lower bound on the same-sign count with the stated margin remains open. The exponent $4/7$ in the phase diagram requires an additional distribution hypothesis. A power saving for exceptions to the two **asymptotic formulas** would have a consequence for Siegel zeros, proved below.

## AB4.1. The exact finite identity

Fix $N\ge8$, $z^3>N$, $z<N/2$. Put $J=[z,N-z]\cap\mathbb Z$. Write $r,a,b$ for the indicators, restricted to $J$, of the following three sets:

| Indicator | Members |
|---|---|
| $r$ | Integers divisible by no prime strictly below $z$ |
| $a$ | Primes |
| $b$ | Products $pq$ of primes $z\le p\le q$, including $p=q$ |

Extend each indicator by zero. Write $s(m)=\lambda(m)r(m)$, where $\Omega$ counts prime factors **with multiplicity** and $\lambda(m)=(-1)^{\Omega(m)}$ for $m\ge1$. Use $s(0)=0$. For $f,g$ use the fixed-target notation $fg=(f*g)(N)=\sum_{m=0}^{N} f(m)g(N-m)$; thus $ss$ denotes the signed correlation. Reflection proves $fg=gf$, and a midpoint counts once. For real $z$, the integer cutoff is exactly $\lceil z\rceil$, including at perfect powers.

**Theorem.** At each index $r=a+b$ and $s=-a+b$. The following equalities hold at each target:
$$
 aa+bb=\tfrac12(rr+ss),\qquad aa-bb=ar-rb,\qquad
 \boxed{4R^{J}_{1,1}(N)=4aa=2(ar-rb)+rr+ss.}                 \tag{1}
$$
Also $rr-ss=4ab$, $-rr\le ss\le rr$, and for $rr>0$,
$$
  -1\le\rho_\lambda(N;z):=ss/rr\le1.
$$

**Proof.** A rough member of $J$ exceeds 1. Three prime factors would give $m\ge z^3>N$. Unique factorization gives a prime with $\Omega=1$ or one sorted pair of primes with $\Omega=2$. Their Liouville values are $-1,+1$, respectively. Conversely both classes are rough and disjoint. Bilinearity gives
$$
 rr=aa+2ab+bb,\quad ss=aa-2ab+bb,\quad ar=aa+ab,\quad rb=ab+bb.
$$
Adding and subtracting gives (1) and the signed bounds by nonnegativity. In particular $(1+\rho_\lambda)/2$ is the fraction of the ordered rough pairs that have equal Liouville signs. The exact condition for $aa>0$ is $rr+ss>2(rb-ar)$. Positivity of this integer count supplies $p+q=N$ with both $p,q$ prime. The rough decomposition and the normalization below use the conventions of [AA4, §§1–3](../wave7_1plus1_buchstab_switching/THEOREMS.md).

## AB4.2. Sieve thresholds at one even target

Fix $1/3<\gamma<1/2$, keep it fixed as $N\to\infty$, and put $z=N^\gamma$, $L=\log N$. Define
$$
 I=I(\gamma)=\log\frac{1-\gamma}{\gamma},\quad
 W_N=\mathfrak S(N)\frac{N}{L^2},\qquad
 \mathfrak S(N)=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
                  \prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2}.
$$
All Euler products here are over primes. Thus $0<I<\log2<1$ and $W_N\gg N/L^2$. The unshifted masses of $a,b$ are respectively $(1+o(1))N/L$ and $(I+o(1))N/L$. For $b$, sum $\pi((N-z)/p)-\pi(p)+1$ over $z\le p\le\sqrt{N-z}$ and apply the prime number theorem and partial summation. The subtracted endpoints cost $O(N/L^2)$. Writing $p=N^\alpha$ gives the integral $\int_\gamma^{1/2}d\alpha/[\alpha(1-\alpha)]=I$.

The one-variable signed mass therefore has coefficient $I-1$. Local independence of the complementary arguments predicts $aa,ab,bb$ with coefficients $1,I,I^2$, all in units of $W_N$. It predicts
$$
  rr:(1+I)^2,\quad ss:(1-I)^2,\quad ar-rb:1-I^2,\quad
  \rho_\lambda:\left(\frac{1-I}{1+I}\right)^2 .
$$
The half-sum coefficient is $1+I^2$. Adding $1-I^2$ recovers $2$, exactly twice the prime-pair coefficient. Multiplication of one-variable densities alone is a heuristic at a prescribed $N$. AB4.3 proves these coefficients outside a small exceptional set.

### Distribution of the switched product sequence

Let $P(z)=\prod_{p<z}p$, and put $X_u=\sum_m u(m)$ for $u=a,b$. For $d\mid P(z)$ and $(d,N)=1$, the sifted progression for $N-m$ selects the reduced class $m\equiv N\bmod d$. The reduced mean is exactly $X_u/\varphi(d)$. For $(d,N)>1$ the progression is empty, with zero sieve density. A sufficient distribution estimate at level exponent $\vartheta$ is, for each $\vartheta'<\vartheta$ and every $A>0$,
$$
 \sum_{\substack{d\le N^{\vartheta'},\,d\mid P(z)\\ (d,N)=1}}
 \left|\sum_{m\equiv N\bmod d}u(m)-X_u/\varphi(d)\right|
 \ll_{\gamma,A,\vartheta'} N L^{-A}.                          \tag{2}
$$

**Unconditional product level $1/2$.** The usual Bombieri–Vinogradov theorem supplies the prime case. Motohashi's generalized Bombieri–Vinogradov theorem supplies the balanced **Dirichlet convolution** case at each fixed exponent below $1/2$, uniformly in the primitive residue. Here is the application to the actual sorted, truncated indicator $b$.

* Count ordered prime factors $p,q\ge z$ in the product range. Half the ordered multiplicity plus half the prime-square indicator counts each $b$ once. For the square discrepancy, each $p^2\le N-z$ occurs on at most $\tau(N-p^2)=N^{o(1)}$ divisibility moduli. Its mean costs $O(\log N)$ per square upon summing $1/\varphi(d)$. The total is $N^{1/2+o(1)}$.
* Discard $pq\le N/L^H$. Partition each remaining factor range into intervals of relative width $L^{-K}$, also splitting at the endpoints and dyadic boundaries. Keep rectangles wholly inside the product range. Boundary rectangles have products in intervals of total length $O(N L^{-K}+1)$ at the two hyperbolas. For a strip of length $h$, the ordered multiplicity is at most two at each integer. Its summed discrepancy is $O(hL+D)$, $D=N^{\vartheta'}$, by summing $h/d+1$ and the reduced means. This estimate also covers the discarded prefix. Choose $H,K$ for the requested log saving.
* Each retained rectangle is the convolution of two prime indicators in dyadic blocks of sizes $M_1,M_2$, with $x=M_1M_2\gg N/L^H$ and $x^\epsilon\ll M_i\ll x^{1-\epsilon}$. Both coefficients are bounded by one. For the required Siegel–Walfisz condition on one factor, subtract prime progression counts at the two endpoints for moduli up to any fixed log power. Extra coprimality with an integer $r_0$ removes at most $\omega(r_0)$ primes. For larger moduli $q$, the trivial bounds $O(M_i/q+1)$ and $O(M_i/\varphi(q))$ suffice by choosing that log power large. These errors meet the divisor-weighted allowance in Claim 2.6 below. Take an exponent between $\vartheta'$ and $1/2$, so $D$ fits the theorem at scale $x$. Its absolute sum over all moduli with the maximum over primitive residues dominates (2) on the sieve moduli. Increase its log saving to pay for $O(L^{2K+2})$ rectangles.

The same reduction works under generalized Elliott–Halberstam (GEH) at every fixed exponent below one. For the prime sequence the ordinary theorem also allows the moving residue $N\bmod d$. [Polymath, Theorem 2.3, Claim 2.6, Proposition 2.7 and Theorem 2.8](https://arxiv.org/pdf/1407.4897)

**Freezing one factor gives a different exponent.** For fixed $p\asymp N^\alpha$, the prime variable $q$ has upper scale $N/p$. Classical BV for $q\equiv N\bar p\bmod d$ gives the exponent $(1-\alpha)/2$ with slack. The maximal-cutoff version handles $q\ge p$; summing its errors costs at most a prime reciprocal sum. The smaller prime $p$ ranges up to $N^{1/2}$, so the common exponent from this argument is $1/4$. The value $(1-\gamma)/2$ applies at the bottom of the factor range. For example, using the common level and sifting to $D^{1/2}<z$ gives the weaker upper coefficient $8I$ for $rb$. Slicing $\alpha$ before applying the upper sieve gives $4\int_\gamma^{1/2}d\alpha/[\alpha(1-\alpha)^2]=4(I+2-1/(1-\gamma))$: use the *upper* endpoint of each fixed slice for its uniform level, then let the mesh tend to zero. Both coefficients tend to zero as $\gamma\uparrow1/2$. The coefficient $4I$ uses the convolution theorem above.

### The phase diagram and the exact quadratic root

Let $\vartheta_1,\vartheta_2$ be levels for $a,b$. The one-dimensional sieve on their complements has local density $0$ at $p\mid N$ and $1/(p-1)$ otherwise. Mertens' theorem yields $V_N(z)=(1+o(1))e^{-\gamma_E}\mathfrak S(N)/(\gamma L)$, uniformly in even $N$: division by the ordinary Mertens product supplies the displayed Euler factors; omitted divisors $p\mid N,\ p\ge z$ have total reciprocal mass $O(L/(z\log z))$. The dimension-one upper product condition is uniform because omitting divisors of $N$ only decreases the inverse product. On the branches here $s_i=\vartheta_i/\gamma\le3$, $sF(s)=2e^{\gamma_E}$ for $s\ge1$, $f(s)=0$ for $s\le2$, and $sf(s)=2e^{\gamma_E}\log(s-1)$ for $s\ge2$. Inserting the two masses into the lower and upper linear sieves gives
$$
 ar/W_N\ge L_1-o(1),\qquad rb/W_N\le U_2+o(1),\qquad
 L_1=\frac2{\vartheta_1}
 \begin{cases}0&\vartheta_1\le2\gamma,\\ \log(\vartheta_1/\gamma-1)&\vartheta_1>2\gamma,\end{cases}
 \qquad U_2=\frac{2I}{\vartheta_2}.
$$
The lower estimate $ar\ge0$ follows term by term. For limiting levels take a liminf or limsup at each fixed smaller exponent first, then pass to the endpoint by continuity. [Iwaniec, *Rosser's sieve*](https://doi.org/10.4064/aa-36-2-171-202) · [Bordignon–Johnston–Starichkova, Theorem 6 and §2](https://arxiv.org/pdf/2207.09452)

Put $T=rr+ss$, $k_N=rr/W_N$. Define $\Delta=U_2-L_1$. Equation (1) gives
$$
 \frac{aa}{W_N}\ \ge\ \frac{T/W_N-2\Delta-o(1)}4,\qquad
 T/W_N=k_N(1+\rho_\lambda)\quad(k_N>0).                      \tag{3}
$$
The following are the exact coefficients from this use of the two sieve estimates. For equal levels $\vartheta\in[1/2,1]$, the last column gives the ratio threshold at measured mass $k_N>0$. Strict positive **normalized** room in (3) must cover the sieve errors.

| Distribution input | $2\Delta$, threshold for $T/W_N$ | Threshold for $\rho_\lambda$ |
|---|---:|---:|
| Generalized BV, $\vartheta=1/2$, unconditional | $8I$ | $-1+8I/k_N$ |
| $\vartheta=4/7$, assuming suitable product distribution | $7I$ | $-1+7I/k_N$ |
| $\vartheta=3/4,\ \gamma\ge3/8$, conditional | $16I/3$ | $-1+16I/(3k_N)$ |
| $\vartheta=3/4,\ \gamma<3/8$, conditional | $(16/3)\log((1-\gamma)/(3/4-\gamma))$ | $-1+2\Delta/k_N$ |
| $\vartheta\le2\gamma$ | $4I/\vartheta$ | $-1+4I/(\vartheta k_N)$ |
| $2\gamma<\vartheta\le1$ | $(4/\vartheta)\log((1-\gamma)/(\vartheta-\gamma))$ | $-1+2\Delta/k_N$ |
| GEH limiting level $1$ | $0$ | $-1$ |

For instance $\liminf T/W_N>2\Delta$ suffices for all sufficiently large even $N$. If $rb\le4IW_N+e_N$ at a given $N$, the explicit BV test is $T>8IW_N+2e_N$. An arbitrarily small excess over $8IW_N$ need not cover $2e_N$. Given only $k_N\ge c_r>0$, substitute $c_r$ for $k_N$ as a sufficient test, with room uniform in $N$. In particular GEH gives $L_1=U_2=2I$ in the limit. If also $\rho_\lambda\ge-1+\delta$ and $k_N\ge c_r$, then $R_{1,1}(N)\ge aa\ge(\delta c_r/4-o(1))W_N>0$. The constant $\delta>0$ and the mass bound must both apply to the same targets. For a single fixed $\gamma$, $W_N\to\infty$.

The classical BFI $4/7$ theorem concerns a fixed integer residue for a prime sequence and well-factorable modulus weights. Maynard's extensions also have specified weight or modulus structure. Those statements do not supply (2) for these products and the moving target $N$. At $4/7$ the lower input is trivial, so an appropriately uniform **upper-sieve weighted** estimate on $b$ alone would suffice. [Maynard, *Primes in arithmetic progressions to large moduli II*, Theorem A and Theorem 1.1](https://arxiv.org/pdf/2006.07088)

**Comparing with the predicted mass and correlation.** Substituting $k_N=(1+I)^2$ and the model ratio in (3) gives $T/W_N=2(1+I^2)$. On the branch $\vartheta\le2\gamma$, strict room is equivalent to $I<\vartheta^{-1}-\sqrt{\vartheta^{-2}-1}$ for the present range $0<I<1$. At BV the calculation is
$$
 2(1+I^2)-8I=2(I^2-4I+1)=2(2-I-\sqrt3)(2-I+\sqrt3).
$$
The last factor is positive. Thus the exact lower root is $2-\sqrt3$, and strict room holds precisely for
$$
 \gamma>\frac1{1+\exp(2-\sqrt3)}=0.4334106344\ldots .
$$
The corresponding conditional $4/7$ root in $I$ is $(7-\sqrt{33})/4$, giving $\gamma>0.4221729988\ldots$. At BV, $8I<1$ for $\gamma>1/(1+e^{1/8})=0.4687906266\ldots$, and $8I<1/4$ for $\gamma>1/(1+e^{1/32})=0.4921881357\ldots$. At $3/4$, compare $1+I^2$ with $(8/3)\log((1-\gamma)/(3/4-\gamma))$ below $3/8$, and with $8I/3$ above it. This gives positive model room below $0.36133270\ldots$ and above $0.38902410\ldots$, with the unrounded roots excluded. On the first branch the left side decreases and the right side increases. On the second the smaller quadratic root decides the sign. In general, at fixed $\vartheta<1$, the deficit increases on the active-lower-sieve branch $\gamma<\vartheta/2$ and decreases on $\gamma>\vartheta/2$. Its infimum is zero at the upper endpoint. These are comparisons with model values; actual counts enter (3).

**How sharp is the ratio test?** The exact finite threshold in (1) uses the actual $ar-rb$. Formula (3) is the threshold delivered by replacing that difference with the sieve bound. If the two individual bounds and the mass $k_N$ are retained, there is a sharper scalar test. Writing $ab=(rr-ss)/4$ gives $aa=ar-ab=(3rr+ss)/4-rb$. Consequently the best lower bound from the two individual inequalities and nonnegativity at fixed $k_N,\rho_\lambda$ is
$$
 \frac{aa}{W_N}\ge
 \max\left\{0,\ L_1-\frac{k_N(1-\rho_\lambda)}4,\
                 \frac{k_N(3+\rho_\lambda)}4-U_2\right\}-o(1).
$$
Indeed $bb=(rr+ss)/2-aa$ and all other counts are then determined. The maximum is attainable in the nonnegative real count model whenever the given data are feasible. The arithmetic counts also obey integrality and primality constraints. At known $k_N>0$ the sharper ratio threshold, up to the normalized errors, is $\min(1-4L_1/k_N,\,4U_2/k_N-3)$. With both BV model values inserted, its second lower bound is $1-3I+I^2$, positive for $I<(3-\sqrt5)/2$. This refinement uses the unsigned rough mass separately. The root $2-\sqrt3$ is exact for the requested comparison of the sum $T/W_N$ with $8I$.

**Finite coverage.** Each tail bound here gives Goldbach for sufficiently large even integers. To conclude all even $N\ge4$, the first tail target must overlap a verified prefix. For a prefix through even $B$ it suffices that the tail starts by $B+2$. The published inclusive prefix has $B=4\cdot10^{18}$. The Lean bridge takes the finite coverage, the overlap, the product upper bound and the actual correlation margin as explicit inputs. [Oliveira e Silva–Herzog–Pardi](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

## AB4.3. Unconditional target-averaged asymptotics

**Theorem.** Fix $1/3<\gamma<1/2$. Put $\mathcal E_X=\{N\in[X,2X]:2\mid N\}$ and use the actual cutoff $z=N^\gamma$ at each target. For every fixed $A>0$, outside $O_{\gamma,A}(X(\log X)^{-A})$ members of $\mathcal E_X$, simultaneously
$$
 \begin{aligned}
 (aa,ab,bb)/W_N&=(1,I,I^2)+O_{\gamma,A}(\log\log X/\log X),\\
 (rr,ss)/W_N&=((1+I)^2,(1-I)^2)+O_{\gamma,A}(\log\log X/\log X).
 \end{aligned}                                                   \tag{4}
$$
The big-O in each row is componentwise. In particular both rough correlations have their stated relative asymptotics and $\rho_\lambda=((1-I)/(1+I))^2+o(1)$ there. The unconditional mean-square statement for **all** even targets is
$$
 \frac1{|\mathcal E_X|}\sum_{N\in\mathcal E_X}
 \left(\left|\frac{rr}{W_N}-(1+I)^2\right|^2+
       \left|\frac{ss}{W_N}-(1-I)^2\right|^2\right)
 \ll_\gamma \left(\frac{\log\log X}{\log X}\right)^2 .          \tag{5}
$$
The classical input on small moduli is Siegel–Walfisz, so the proof does not give an effective numerical start. The next argument proves (4) for the product and mixed correlations as well as the prime correlation.

### 1. Major arcs for primes and sorted products

In this proof write $L=\log X$. First freeze $Z=X^\gamma$ or $Z=(2X)^\gamma$. Take $a_Z$ to be the primes $Z\le n\le2X$, and $b_Z$ to be the integers $n=uv\le2X$ for primes $Z\le u\le v$. Both are indicators. The coefficient of their product of exponential sums at $N$ automatically restricts each summand to $[Z,N-Z]$. Put $e(t)=\exp(2\pi it)$ and $S_j(\alpha)=\sum_n j_Z(n)e(\alpha n)$ for $j=a,b$. The continuous densities on $[0,2X]$ are
$$
 g_a(t)=\frac1{\log t}\quad(t\ge Z),\qquad
 g_b(t)=\int_Z^{\sqrt t}\frac{du}{u\log u\,\log(t/u)}
       =\frac1{\log t}\log\frac{\log t-\log Z}{\log Z}
       \quad(t\ge Z^2),
$$
and zero outside their indicated supports. The second density comes from differentiating the integral over $u\le v,\ uv\le t$ with measure $du\,dv/(\log u\log v)$. The diagonal $u=v$ has zero continuous mass; an inclusive prime-square endpoint in the discrete calculation costs at most $O(\sqrt X)$.

Let $Q=L^B$, with $B$ a sufficiently large constant specified by the desired error. Take the mutually disjoint arcs $\alpha=h/d+\beta\pmod1$, $(h,d)=1$, $d\le Q$, $|\beta|\le Q/X$. For either $j$, every fixed $K$, and these $\alpha$,
$$
 S_j(\alpha)=\frac{\mu(d)}{\varphi(d)}\widehat g_j(\beta)+O_{B,K,\gamma}(XL^{-K}),
 \qquad \widehat g_j(\beta)=\int g_j(t)e(\beta t)\,dt.           \tag{6}
$$
For $a$, apply Siegel–Walfisz in each reduced class up to a variable endpoint $y\le2X$. For $b$, fix prime $u\in[Z,\sqrt y]$. For each reduced product residue $h'$, the second prime lies between $u$ and $y/u$ in the class $h'\bar u\bmod d$. Both variables exceed $Q$ for large $X$. Siegel–Walfisz replaces the count by $\varphi(d)^{-1}\int_u^{y/u}dv/\log v$, with error $O_C((y/u)L^{-C}+1)$, uniformly in the reduced class, endpoints, and $d\le Q$. Sum this error over $u$ using $\sum_{Z\le u\le\sqrt y}1/u\ll_\gamma1$ over primes. Replace the outer prime sum by its integral using partial summation and the ordinary prime number theorem with arbitrary log saving. For clarity, the outer weight $F(u)=\int_u^{y/u}dv/\log v$ has $|F'(u)|\ll_\gamma(y/u^2+1)/L$. The PNT error $O_C(uL^{-C})$ at its endpoints and under the integral costs $O_C(XL^{-C+1})$. This gives the claimed cumulative density uniformly up to $y$. Partial summation with $e(\beta t)$ costs $O(1+|\beta|X)$. Summing the reduced classes costs at most $Q$ in the error and gives the Ramanujan sum $c_d(h)=\mu(d)$ in the main term. Choose $C$ after $K,B$. The small-modulus theorem and the prime minor-arc estimate used below are given in [Tao, Notes 8 on the circle method](https://terrytao.wordpress.com/2015/03/30/254a-notes-8-the-hardy-littlewood-circle-method-and-vinogradovs-theorem/).

### 2. Minor arcs for the product with its actual factor boundaries

Dirichlet approximation on the complementary arcs gives $\alpha=h/d+\beta$ with $Q<d\ll X/Q$, $(h,d)=1$, $|\beta|\le d^{-2}$. For example, take the Dirichlet parameter $\lceil X/Q\rceil$. If $d\le Q$, this approximation would put $\alpha$ inside a major arc. The standard Vinogradov–Vaughan bound for $\sum_{n\le y}\Lambda(n)e(\alpha n)$ is
$$
 \ll (y/\sqrt d+y^{4/5}+\sqrt{yd})\log^{O(1)}(2X),\qquad y\le2X.
$$
Remove prime powers at cost $O(\sqrt X\log^2 X)$ and partially sum the prime weight. Hence $\sup_{\mathfrak m}|S_a|\ll_K XL^{-K}$ by taking $B$ large. [Tao, minor-arc estimate (1.3)](https://www.ams.org/mcom/2014-83-286/S0025-5718-2013-02733-0/S0025-5718-2013-02733-0.pdf)

For $S_b$, split the smaller and larger factors into dyadic blocks $m\asymp M,\ n\asymp D$, with $M,D\gg X^\gamma$, $MD\ll X$ on nonempty blocks. Write $V$ for a block sum of $\mathbf1_{\mathbb P}(m)\mathbf1_{\mathbb P}(n)e(\alpha mn)$, keeping $Z\le m\le n,\ mn\le2X$. Cauchy–Schwarz on $m$ removes its prime weight. In the expansion in $n,n'$, the remaining admissible $m$ form an interval for each pair. The geometric sum gives
$$
 |V|^2\ll M\left(MD+D\sum_{1\le t\le 2D}\min(M,\|\alpha t\|^{-1})\right)
 \ll M D\left[M+(D/d+1)(M+d\log(2d))\right].                 \tag{7}
$$
For the second inequality break the $t$'s into blocks of length at most $d/2$. The fractional parts are separated by $1/(2d)$, since any difference $0<|t-t'|\le d/2$ gives $\|h(t-t')/d\|\ge1/d$. This proves the bound by a harmonic sum. On expanding (7), its size is $\ll X^2 L^{O(1)}(X^{-\gamma}+1/d+d/X)$. Summing $O(L^2)$ blocks gives $\sup_{\mathfrak m}|S_b|\ll_K XL^{-K}$. The ordered restriction in the sum counts every prime square once. This Type II estimate does not require GEH or any distribution theorem above $1/2$.

For $u,v\in\{a,b\}$ let $E_{uv}(N)=\int_{\mathfrak m}S_u(\alpha)S_v(\alpha)e(-N\alpha)d\alpha$. Bessel on the target frequency and Parseval on the other factor give
$$
 \sum_N |E_{uv}(N)|^2
 \ \le\int_{\mathfrak m}|S_uS_v|^2
 \ \le\sup_{\mathfrak m}|S_u|^2\sum_{n\le2X} v_Z(n)^2
 \ \ll_K X^3 L^{-2K}.                                        \tag{8}
$$
This is where averaging the **target** $N$ enters. The estimate on one Fourier coefficient obtained by discarding the sum over $N$ is too large for (3).

### 3. Completing the main term and unfreezing the cutoff

Replacing both factors on the major arcs by (6) costs $O(XQ^3L^{-K})$ per target, after choosing the error exponent in (6). Both densities have supremum and total variation $O_\gamma(1/L)$, including their endpoint jumps. For $g_b$ this follows by differentiating its displayed formula on $[Z^2,2X]$, where $|g_b'(t)|\ll_\gamma 1/(tL^2)$. Therefore
$\widehat g_j(\beta)\ll_\gamma L^{-1}\min(X,|\beta|^{-1})$. Extending the $\beta$ integral to the real line costs $O_\gamma(X\log(2Q)/(QL^2))$ after summing $d\le Q$: use $|c_d(N)|\le\varphi(d)$ and $\sum_{d\le Q}1/\varphi(d)\ll\log(2Q)$. Fourier inversion gives the archimedean integral
$$
 J_{uv}(N;Z)=\int_{\mathbb R} g_u(t)g_v(N-t)\,dt.
$$
The arithmetic factor is $\mathfrak S_Q(N)=\sum_{d\le Q}\mu^2(d)c_d(-N)/\varphi(d)^2$.

Here the tail of the singular series also needs an estimate, because $N$ varies. For even $N$ the full series is the Euler product $\mathfrak S(N)$ above. For squarefree $d$, split $d=ht$, $h=(d,N)$. The absolute summand is $1/(\varphi(h)\varphi(t)^2)$. With $\sigma=1/2$, the mean absolute tail is bounded by
$$
 \sum_{X\le N\le2X}|\mathfrak S_\infty(N)-\mathfrak S_Q(N)|
 \ll XQ^{-\sigma}
       \sum_{h\ge1}\frac{h^\sigma}{h\varphi(h)}
       \sum_{t\ge1}\frac{t^\sigma}{\varphi(t)^2}
 \ll XQ^{-1/2}.
$$
Indeed $1_{ht>Q}\le(ht/Q)^\sigma$ and at most $2X/h$ positive integers up to $2X$ are divisible by $h$. Both sums converge, for instance by $\varphi(n)\gg_\epsilon n^{1-\epsilon}$. Use the Ramanujan series for $\mathfrak S_\infty$ on odd $N$ as well; it vanishes there. Markov bounds the number of targets with tail $>L^{-C}$ by $O(X L^C Q^{-1/2})$. Since $J_{uv}\ll X/L^2$, this suffices with $B$ large.

By (8) the number with $|E_{uv}(N)|>XL^{-C}$ is $O(X L^{2C-2K})$. Choose $C\ge4$, then $K$ and $B$ to obtain the requested $A$, and take the local approximation precision in (6) after $B$. This proves the fixed-$Z$ count is $\mathfrak S(N)J_{uv}(N;Z)+O(XL^{-C})$ off $O_{\gamma,A,C}(XL^{-A})$ targets. All log powers may be increased finitely in this order.

Put $\kappa_a=1,\ \kappa_b=I$. On $X/L^2\le t,N-t$, one has $\log t=\log N+O(\log L)$ for both arguments and $\log Z=\gamma\log N+O(1)$. Moreover $X/L^2>Z^2$ for large $X$ because $2\gamma<1$. Substitution in the density formulas yields $g_j(t)=(\kappa_j+O_\gamma(\log L/L))/\log N$ there. The two omitted end pieces have total length $O(X/L^2)$ and density product $O_\gamma(L^{-2})$. Thus
$$
 J_{uv}(N;Z)=\left(\kappa_u\kappa_v+O_\gamma(\log L/L)\right)N/\log^2 N .
$$
The nonnegative counts $aa,ab,bb$ each decrease when $Z$ increases. Squeeze each at $N^\gamma$ between the two frozen choices and take the union of the six exceptional sets. This proves the first line of (4). The signed count itself need not be monotone; expand it into these three counts **after** the squeeze. This proves the second line and the ratio assertion since $(1+I)^2>0$.

For (5), even at a bad target $|ss|\le rr\le N+1$, so the normalized squared errors are $O(L^4)$. Take $A>7$ in (4) and add the good and bad contributions. The usual unnormalized form is also valid:
$$
 \sum_{N\in\mathcal E_X}\bigl(|rr-(1+I)^2 W_N|^2+|ss-(1-I)^2 W_N|^2\bigr)
       \ll_\gamma (X^3/L^4)(\log L/L)^2 .
$$
For the good terms use $\sum_{N\in\mathcal E_X}\mathfrak S(N)^2\ll X$, obtained by expanding the product over $p\mid N$: each new local coefficient is $O(1/p)$ and the proportion of multiples is $O(1/p)$. On the bad terms $\mathfrak S(N)\ll L$ follows also from the absolute Ramanujan series and $\sum_{h\le2X}1/\varphi(h)\ll L$, so the raw squared error is $O(X^2)$. Arbitrary log savings in the exceptional-set size do not remove lower-order archimedean terms in the leading constants.

### 4. Logarithmic weights, short intervals and the pointwise obstruction

* With target weight $1/N$ on $[X,2X]$, (5) gives the same normalized mean-square rate after division by the total weight on even targets. Dyadic summation also gives convergence to zero of the logarithmic mean of those squared errors up to $X$, divided by the total even harmonic weight. The arithmetic and logarithmic target means of the bounded ratio tend to $((1-I)/(1+I))^2$, giving any bounded value to the ratio at $rr=0$. This follows directly from (4) and $|\rho_\lambda|\le1$.
* On any prescribed $[X,X+H]$ with $X/L^D\le H\le X$ and fixed $D$, (4) gives $O_{\gamma,A,D}(H L^{-A})$ bad targets by increasing the dyadic saving. For shorter windows $1\le H\le X$, a different quantifier follows for free: summing their bad-target counts over integer starts $Y\in[X,2X]$ costs at most $(H+1)\#\{\text{bad targets in }[X,3X]\}$. Hence for all but $O_{\gamma,A,D}(XL^{-A})$ starts the window $[Y,Y+H]$ contains $O(HL^{-D})$ bad targets. This leaves open what happens in a **specified** shorter window for these two rough correlations.
* Matomäki–Radziwiłł–Tao average over shifts of a fixed multiplicative function. Tao's logarithmic binary theorem concerns fixed positive leading coefficients and fixed nonproportional affine forms, with a $1/n$ weight on the summation variable. Tao–Teräväinen establish the odd-order logarithmic cases. Here reflection uses $m,N-m$, the constant $N$ moves, the cutoff changes with $N$, and $s$ has a one-variable bias on the $1/\log N$ scale. None of these Chowla theorems supplies a pointwise bound for this $ss$ or predicts zero for (4). [Matomäki–Radziwiłł–Tao](https://arxiv.org/abs/1503.05121) · [Tao](https://arxiv.org/abs/1509.05422) · [Tao–Teräväinen](https://arxiv.org/abs/1710.02112)
* There is also a genuine short-interval **Goldbach** theorem. Matomäki–Radziwiłł–Tao obtain the expected $\Lambda*\Lambda$ count, with $O_{A,\epsilon}(X L^{-A})$ error, outside $O_{A,\epsilon}(H L^{-A})$ targets in $[X,X+H]$ for $X^{8/33+\epsilon}\le H\le X^{1-\epsilon}$. Its stated inputs are the von Mangoldt functions. Applying its exponent to $ab$ or $bb$ would require suitable localized minor-arc estimates for the product weights. [Matomäki–Radziwiłł–Tao, Theorem 1.3(iv)](https://arxiv.org/pdf/1707.01315)

**Why a power saving for (4) is a different problem.** AA2 bounds the number of even integers having *zero* prime pairs. A positive count can differ substantially from its predicted value. There is a more specific obstruction for the proposed power saving in the present two asymptotics. The following implication uses an existing theorem on exceptional real zeros.

Suppose, just at $\gamma=9/20$, that the two leading rough asymptotics held off $O(X^{1-\delta})$ targets for some fixed $\delta>0$. Then $aa+bb=(1+I^2+o(1))W_N$ on the good targets. Since $0\le bb\le rb\le(4I+o(1))W_N$, we obtain
$$
 1+I^2-4I-o(1)\ \le\ aa/W_N\ \le\ 1+I^2+o(1).
$$
Here $I=\log(11/9)$ and the lower endpoint exceeds $0.23$. Removing the window adds at most $2\lceil N^\gamma\rceil$ ordered pairs. To pass to the von Mangoldt count $G(N)=\sum_m\Lambda(m)\Lambda(N-m)$, discard $m$ or $N-m$ below $N/\log^4 N$, costing $O(N/\log^2 N)$ in weighted units. On the rest both log weights equal $(1+o(1))\log N$. Higher prime powers cost $O(\sqrt N\log^3 N)$ in weighted units. Thus $G(N)/(\mathfrak S(N)N)\in[1/8,3/2]$ for every large good target.

If primitive quadratic characters of conductor $q\to\infty$ had zeros $1-1/(\eta\log q)$ with $\eta\to\infty$, choose fixed $V>\max(10,1/\delta)$ and $X=q^V$. There are $\gg X/q\gg X^{1-\delta}$ multiples of $2q$ in the dyadic interval, so some are good. On **every** such multiple the Matomäki–Merikoski formula gives $G(N)/(\mathfrak S(N)N)=1+\chi(-1)+o(1)$, which tends along either sign to 0 or 2. Indeed their exponent $\log N/\log q=V+o(1)$ stays bounded and $N/\varphi(N)\ll\mathfrak S(N)$ for even $N$. This contradicts the displayed compact interval. Thus the claimed power upgrade would exclude arbitrarily high-quality Siegel zeros. Neither the classical Goldbach positivity exceptional set nor (8) supplies this conclusion. [Matomäki–Merikoski, Theorem 1.4](https://arxiv.org/pdf/2112.11412) · [Montgomery–Vaughan, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

At an individual frequency $N$, (8) allows the minor arcs to concentrate. The prime and product Type II contributions enter (1) with their actual signs. Eliminating their exceptional set at a fixed positive margin in (3) would prove a quantitative two-prime theorem there. No appeal to unweighted or logarithmic Chowla eliminates that single-target estimate.

## Exact certificates and reproduction

The lab counts 9,969 even targets per exponent. It uses integer power comparisons for $\lceil N^\gamma\rceil$. Both methods include squares and count the midpoint once. The table gives means of the **individual target ratios**. All denominators are positive in this sample.

| $\gamma$ | Mean on $[64,20000]$ | Mean on $[10000,20000]$ | Asymptotic ratio | Smallest observed ratio (first target) |
|---|---:|---:|---:|---:|
| $7/20$ | 0.220364088 | 0.191469063 | 0.055366342 | $-1/5$ (68) |
| $2/5$ | 0.448359226 | 0.428041266 | 0.178942936 | $-1/27$ (398) |
| $9/20$ | 0.771723524 | 0.762972708 | 0.443203976 | $1/3$ (68) |

The negative examples show that the positive asymptotic coefficient is compatible with negative finite correlations. Each full-window mean exceeds its limiting coefficient over this finite range. The JSON also gives exact means, ratios of the pooled counts, integer sums, representative targets and a digest of every integer row.

1. Eratosthenes gives primes, enumerated sorted prime pairs give $b$, and deletion of small-prime multiples gives $r$. Counting divisibility by each prime power gives $\Omega$ independently of the sorted pair list. Bit masks check disjointness and both pointwise identities on every window. Reflected intersections count $aa,ab,bb,ar,rb,rr,ss$. The signed correlation uses the positive and negative sign masks.
2. Trial division independently gives the least factor and multiplicity of every integer. Encode the resulting sequences as polynomials evaluated at $2^{16}$. Integer multiplication, including the square of the **signed** polynomial, verifies all seven coefficients on all targets. Every convolution coefficient has absolute value at most $20001$. The lower-degree terms at digit $n$, divided by $2^{16n}$, have absolute value at most $20001/(2^{16}-1)<1/2$. Thus rounding to the nearest integer and extracting a balanced digit works even with negative coefficients. A second monotone power comparison checks all cutoffs.
3. Rational squaring proves $(2-267950/10^6)^2<3<(2-267949/10^6)^2$ with positive square bases. For $x=1-2\gamma$, the first 16 terms of $I=2\sum_{j\ge0}x^{2j+1}/(2j+1)$ have tail bounded by $2x^{33}/(33(1-x^2))$. These rational enclosures certify the curve roundings and bracket the critical $\gamma$ strictly between $0.4334106$ and $0.4334107$ by opposite signs of $I^2-4I+1$. No evaluation of an exponential or logarithm in floating point enters the certificates.

From the project root:

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G python3 tracks/wave8_1plus1_rough_chowla_duality/rough_chowla_lab.py --verify
cd lean/RoughChowlaGoldbach1Plus1
export LEAN_NUM_THREADS=1
systemd-run --user --scope -p MemoryMax=12G lake build
systemd-run --user --scope -p MemoryMax=12G lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G lake env leanchecker --fresh RoughChowlaGoldbach1Plus1
~~~

The Python option `--write` regenerates the certificate. Lean checks the finite arithmetic identities, extraction of prime witnesses, rational error-budget bridges, an exact ordered-ring quadratic-root theorem, and transfer of component mean-square estimates with nonnegative target weights. The distribution and circle-method arguments in this manuscript supply the analytic inputs. For real bounds with strict room, the measured finite bridge takes the actual integer test $2rb<T$ directly. To retain explicit BV parameters in the rational bridge, suppose $rb\le 4IW+e<T/2$ with $e\ge0$. Choose positive rationals $I',W'$ so close to $I,W$ that $4I'W'<T/2$. Choose rational $e'$ strictly between $\max(0,rb-4I'W')$ and $T/2-4I'W'$. These parameters give both formal bounds at the same target.
