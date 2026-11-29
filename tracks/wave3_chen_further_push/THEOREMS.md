# Track J · An explicit Chen threshold under Dirichlet GRH

**Theorem.** Assume GRH for Dirichlet $L$-functions, including RH. For every even integer $N$ with
$$
             \log N\ge 50000
$$
there is a prime $p<N$ such that $N-p$ is prime or a product of two primes. The two primes may coincide. The exact log-log threshold lies in
$$
    10.819778284410283 < \log 50000 < 10.819778284410284 .
$$
Thus both $10.82$ and $11.177135$ are sufficient decimal thresholds. The positive normalized margin at the exact threshold exceeds $0.000147184228$. The starting value attains the lower endpoint of the domain $L\ge50000$ in Track H. The argument gives no optimality result for smaller $L$.

The proof uses the explicit estimates in [Track H, H2, §§7–10](../wave2_explicit_grh_bounds/THEOREMS.md). We derive the changes to those estimates below. A second witness reaches $11.1$ by changing only the truncation budget and parameters. The published comparison is Bordignon–Starichkova's 2024 journal theorem. [Journal article](https://doi.org/10.1007/s11139-024-00866-x)

## 1. Pre-sieve and dimension constant

Write $L=\log N, z=N^a, y=N^b, u=e^\ell$. The sieve primes do not divide $N$. Put $g(p)=1/(p-1)$, extend multiplicatively to squarefree sieve moduli, and write $V(v)=\prod_{p<v,p\nmid N}(1-g(p))$. As $N$ is even, every sieve prime is at least 3.

For any finite list of independent local densities, let $e_m$ be its elementary symmetric polynomial and $T_k=\sum_{i=0}^k(-1)^ie_i$. For even $m\ge2$, the gap $T_m-T_{m-1}=e_m$ is at most $S^m/m!$ for $g_i\ge0, S=\sum g_i$. In the ordered expansion of $S^m$ each product of $m$ distinct factors occurs $m!$ times. For $0\le g_i\le1$, the product $V_s=\prod(1-g_i)$ lies between these two truncations. This follows by induction using $T_k(i::I)=T_k(I)-g_iT_{k-1}(I)$ and $0\le V_s\le1$. Applying the same result to zero-one event indicators and summing with nonnegative weights brackets the actual sifted mass. The restriction on the product is necessary. For four densities equal to 10 and $m=2$, $V_s=6561, T_2=561, S^2/2=800$.

For an initial model $M_0g(d)+r(d)$, let $d$ use only middle primes. Write $C_d^*$ for its observed mass after all small primes have been removed. Applying the brackets to both the intersections and the model gives
$$
 |C_d^*-M_0g(d)V_s|\le M_0g(d)\Delta + R_d,\qquad
 R_d=\sum_{h\mid P(u),\,\omega(h)\le m}|r(dh)|,\qquad \Delta=S^m/m!.
$$
Here $P(u)$ is the squarefree product of the small sieve primes. Each truncated signed error is at most the sum of its absolute summands. Every product $dh$ determines $d,h$ by its primes below and above $u$. Hence the sum of the $R_d$ over the middle moduli is at most the variation $E$ over squarefree original moduli below $D'u^m$, and $R_1\le E$.

For a middle linear-sieve main multiplier in $[0,5]$ including the middle Euler product, moving the centre $C_1^*$ costs at most $5(M_0\Delta+R_1)$. Individual middle discrepancies cost in total at most
$$
 2M_0\Delta\sum_dg(d)+\sum_dR_d+R_1\sum_dg(d).
$$
Use $\sum_dg(d)\le3L$ from Track H and $L\ge2$. For either sign a common transfer budget is $10L(M_0\Delta+E)$, Track H (13). This step sifts every small prime and charges moduli only up to $D'u^m$.

Schoenfeld's RH bound $|\vartheta(x)-x|\le\sqrt{x}\log^2x/(8\pi)$ and partial summation give $\left|\sum_{v\le p<w}1/p-\log(\log w/\log v)\right|\le A(\log v)$, with $A(v)=(4v+6)e^{-v/2}/24$. Both endpoint terms are covered, including left limits. It applies from $e^{14}>599$. Summing the correction between $1/p$ and $\log((p-1)/(p-2))$ gives at most $3/(e^\ell-2)$. Consequently the BJS product condition for both variable endpoints holds with any strictly larger constant than
$$
 \epsilon_\ell=\exp(A(\ell)+3/(e^\ell-2))-1.
$$
Removing primes dividing $N$ can only decrease this inverse product. The small-prime mass satisfies $S\le S_\ell=\log\ell+0.27+1/(2\ell^2)$ by Rosser–Schoenfeld (3.18). The correction $1/(p-1)-1/p$ sums to at most $1/2$ over $p\ge3$, cancelled by dropping $p=2$. The explicit Meissel–Mertens constant bound follows from (3.17) at $10000$. [Schoenfeld](https://doi.org/10.1090/S0025-5718-1976-0457374-X) · [Rosser–Schoenfeld](https://doi.org/10.1215/ijm/1255631807)

The verifier compares $\epsilon_\ell$ with BJS Table 1 using outward interval endpoints. The strongest applicable rows are as follows. [BJS Theorem 6 and Table 1](https://arxiv.org/pdf/2207.09452v6#page=5)

| $\ell$ | reciprocal in Table 1 | $C_1,C_2$ |
|---|---:|---:|
| 14 | 400 | 125, 126 |
| 15 | 600 | 118, 119 |
| 16–17 | 1000 | 113, 114 |
| 18–21 | 2000 | 109, 110 |
| 22–24 | 10000 | 106, 108 |

We use $\ell=22, S_{22}<s_*=3363/1000$. Here $0.000065417971<\epsilon_{22}<0.000065417972$. Set $\bar\epsilon=6545/10^8$, so the strict product hypothesis holds and the $1/10000$ row applies by the monotonicity in Theorem 6. With $G=2e^{\gamma_E}>7/2$ we have
$$
 108\bar\epsilon/G < d=101/50000.
$$
For the normalization, $\gamma_E=\sum_{i\ge1}(1/i-\log(1+1/i))$. The summands lie in $[0,1/i-1/(i+1)]$. Keeping the first 32, bounding their logarithms from above and using the positive exponential Taylor series gives $\gamma_E>14/25, e^{14/25}>7/4$. The rational bounds for these operations are proved in the Lean package.

## 2. The level and the order on every block

Use $a=93/1000, b=1/3, K=9, \theta=2411/5000, \rho=1/2$. For $X_j=50000\,2^j\le L<2X_j$, take $m_j=36+2j$. Equivalently, the growth coefficient of this shifted, even-order rule is $\kappa=2/\log2$. For the standard unshifted ceiling convention an admissible value is $\kappa=16/5$, as shown below.

For every block,
$$
 (2X_j)^9\big(s_*^{m_j}/m_j!\big)^2<1,\qquad
 \Delta<L^{-9/2}.
$$
At $j=0$ the left side is below $0.608$. The ratio in the induction step is
$2^9s_*^4/[(m_j+1)(m_j+2)]^2<0.034$. This retains the factorial at the finite starting order and gives $P=9/2$ uniformly. The integer $m_j$ is fixed only within its own block.

Set $D=N^\theta, H=\sqrt N/L^9$. For the pre-sieve level it suffices that
$$
             22m_j+9\log L\le(1/2-\theta)L .
$$
At $L=50000$, the available exponent lies between $0.482212439908$ and $0.482212439909$, above $0.4822$. Within a block the slack is increasing because $1/2-\theta>9/50000$. At consecutive left endpoints the left side increases by $44+9\log2$, less than $(1/2-\theta)X_j$. Thus $Du^{m_j}\le H$ everywhere, including new block endpoints. For the medium prime $q$ use the level $D/q$, so recombining the modulus with $q$ still gives at most $H$.

The original convention $m=2\lceil(16/5)\log L/2\rceil$ gives the same threshold. Direct interval evaluation gives $34<(16/5)\log50000<(16/5)\log55000<36$, and $(16/5)\log2>2$. Thus $m\ge m_j$ on block $j$, and $s_*^m/m!$ decreases for $m\ge36$. Up to $L=55000$ the order is 36. Beyond $55000$ use $m\le(16/5)\log L+2$. The function $(1/2-\theta)L-(9+22\cdot16/5)\log L-44$ is positive at $55000$ and its derivative stays positive. This supplies the explicit tuple $(P,\kappa,K,\ell,a,b)=(9/2,16/5,9,22,93/1000,1/3)$ in the unshifted convention. The crude $(eS/m)^m$ bound in Track H (12) would give only $4.262297909760<P_{\rm crude}<4.262297909761$ for this tuple. The exponent $9/2$ uses the sharper factorial argument above. The Lean proof uses the simpler block order.

## 3. Weights, distribution, and normalized error

Use $\mathcal A=\{N-p:p<N,\ p\text{ prime},\ p\nmid N\}$, $M=\pi(N)$, and normalize by $T=GMV(z)>0$. On a squarefree rough member, subtract $1/2$ per medium factor $z\le q<y$, and another $1/2$ for a triple with exactly one medium factor. The product of any three factors at least $y$ is at least $y^3=N$, whereas every row is smaller than $N$. Thus a row with at least three factors has nonpositive weight. A prime or semiprime contributes at most one. Charge the unit and repeated factors separately. This gives the lower, medium and switched sums in Track H (9). The Lean inequality is pointwise before summation and uses the divisor definition of a prime.

For completeness, the estimates used to pass from these sums to normalized main terms are the following. They do not use $P\ge5$.

- Ordinary moduli $d\le H$, coprime to $N$, have $|r(d)|\le3\sqrt N L$ by the explicit GRH prime count in reduced residue classes and deletion of the prime divisors of $N$. Multiplying a medium modulus back by $q$ counts it at most once because its other primes are below $z$. Together the ordinary sums have raw variation at most $6H\sqrt N L$; their total model masses are at most $M+2M$. [Explicit GRH prime counts](https://doi.org/10.1090/mcom/3691) · [Bordignon–Starichkova, Lemma 3](https://arxiv.org/pdf/2211.08844)
- Use Track H's rectangles $Z\le p<Y\le(1+10^{-5})Z, n=q_2q_3\le N/Z, y\le q_2\le q_3$. Sift $N-pn$ at $y$; actual complementary primes below $y$ cost at most $y$ rows. All rectangles together have mass at most $2N$ by unique integer factorization. For one rectangle, the principal-character correction is at most $6NL^2/z$. Split nonprincipal conductors at $R_0=N^{a/8}$. Below $R_0$ the GRH prime estimate gives $24NL^2 N^{-a/4}$; above $R_0$, Cauchy–Schwarz and the multiplicative large sieve on dyadic conductor intervals give $48NL^2(N^{-a/8}+L^{-K})$. In each interval $R\le r<2R$, with $M'=N/Z$, the relevant bound before summing the imprimitive cofactor $s$ is $(M'Y/R+2M'\sqrt Y+2Y\sqrt{M'}+4R\sqrt{M'Y})/\varphi(s)$. Use $M'Y\le2N, \sum_{s\le H}1/\varphi(s)\le3L$ and fewer than $L$ intervals. With at most $2\cdot10^5 L$ rectangles the total raw variation is bounded by $2\cdot10^7 NL^3(e^{-aL/8}+L^{-K})$. [Track H, $14$](../wave2_explicit_grh_bounds/THEOREMS.md) · [Large sieve](https://doi.org/10.1112/S0025579300004708)
- In (13), all truncation charges together are at most $30LN\Delta$, since $M\le2N/L$. Using $M\ge N/L, V(z)>1/(4L)$, the normalized losses are at most $120L^3\Delta, 240L^{4-K}, 8\cdot10^8L^6(e^{-aL/8}+L^{-K})$, respectively. The unit, repeated-factor and small-complementary-prime loss has unnormalized size at most $1+N/(z-1)+y\le4Ne^{-aL}$; its normalized cost is below $200/L^2$. All these comparisons are in the same units $T$.

Accordingly a convenient outward budget is
$$
 R_J(L)=120 L^{-3/2}+200/L^2+10^9 L^6(e^{-aL/8}+L^{-9})+10^{-24}.
$$
The first term replaces the use of $P\ge5$. The second is retained as a separate reserve. Each variable term decreases on $L\ge50000$, since $aL/8>6$. At the start $R_J<0.00001881312630$. The constant covers the prime-measure approximation in the medium integral.

## 4. Sharpened sieve functions and the two integrals

Use the BJS linear-sieve functions normalized by $G$. Lower the base level to $s=9/2\le\theta/a$. The differential system gives $f(s)/G\ge\log(s-1)/s$: for $s\ge2$, integrate $(s f(s))'=F(s-1)$ using $F(v)\ge G/v$. The BJS error multiplier at $s=9/2$ is $e^2h(s)=(2/3)e^{-5/2}<1/16$. The normalized lower main term is at least
$$
                 H_c=\log(7/2)/(9/2)-d/16 .
$$

For medium factors put $s=(\theta-t)/a, a\le t\le b$. Here $1\le s<5$. On $[1,3]$, $F(s)/G=1/s$; on $[3,5]$, its numerator increases from 1 by
$\int_0^{s-3}\log(1+x)/(2+x)\,dx$, because $f(v)/G=\log(v-1)/v$ for $2\le v\le4$. For $x\ge0$,
$$
 2x/(2+x)\le\log(1+x)\le x(2+x)/(2(1+x)).
$$
The rational Taylor form of both bounds is also proved by `log_reciprocal_bounds`. These are the midpoint and trapezoid inequalities for the convex reciprocal on $[1,1+x]$. Hence the integral up to $r=s-3$ is at most $(r-\log(1+r))/2\le r^2/(2(2+r))$. This proves the upper envelope
$$
 U(s)=1/s\quad(1\le s\le3),\qquad
 U(s)=\tfrac12-\frac7{2s}+\frac2{s-1}\quad(3\le s\le5).
$$
The kernel proof also controls this integration on every positive mesh: with $A(x)=x/2-1+2/(2+x)=x^2/(2(2+x))$, its secant from $x$ to $y>x$ is $1/2-2/[(2+x)(2+y)]\ge x/[2(1+x)]$. Summing the local inequalities telescopes. This applies to every log Taylor prefix used in each left Riemann sum and persists in the limit.

For $s\ge3$ use $e^2 h(s)\le e^{-1}<3/8$; elsewhere use 1. This avoids a uniform penalty across all medium primes. The actual BJS density, or each smooth piece of the displayed majorant, has bounded variation on the fixed compact interval. The single jump in the penalty contributes at most $d$. Track H (10) on intervals starting at $z\ge e^{4500}$, partial summation, and replacement of $1/(q-1)$ by $1/q$ cost less than $10^{-24}$. For example $U$ is monotone on at most two pieces above 3 with derivative $7/(2s^2)-2/(s-1)^2$, and $0<U\le1$; a total variation bound of 4 suffices.

Set $v=\theta-3a, p_0=7a/(2\theta), q_0=2a/(\theta-a)$. Integration of the partial fractions gives the normalized medium cost upper expression
$$
\begin{split}
 2M_c={}& (1/2-p_0+q_0+3d/8)\log(v/a)
  -p_0\log((\theta-a)/(\theta-v))\\
 &+q_0\log((\theta-2a)/(\theta-a-v))
 +(a/\theta+d)\log(b/v)+(a/\theta)\log((\theta-v)/(\theta-b)).
\end{split}
$$
In particular the logarithm with negative coefficient uses a lower endpoint in the Lean upper certificate. `medium_log_enclosure` proves that this mixed-endpoint expression bounds every sufficiently deep joint Taylor approximation.

For the switched sequence $1\le\theta/b\le2$, so the normalized upper multiplier is at most $b/\theta+d$. Bounding the last prime by its explicit counting function and applying $10$ twice gives Track H (18):
$$
 \frac{\sum M_j}M\frac{V(y)}{V(z)}
 \le1.0012\,(a/b)(c+10^{-8}),\qquad
 c=\int_a^{1-2b}\frac{\log((1-t-b)/b)}{t(1-t)}\,dt.
$$
For the local product use $\log(1-g(p))\le-1/p$ and delete at most $1/a$ prime divisors of $N$ in $[z,y)$. This gives $V(y)/V(z)\le(a/b)\exp(A(aL)+1/(az))$. In a switching rectangle write $t=\log q_1/L,\ v'=\log q_2/L,\ \sigma=\log(1+10^{-5})/L$. The last prime is at most $(1+10^{-5})N/(q_1q_2)$; if the interval is nonempty that endpoint is at least $y$. Its count is at most $1.001(1+10^{-5})N/[Lq_1q_2(1-t-v')]$. The inner reciprocal-prime integral runs from $b$ to $(1+\sigma-t)/2$. Its primitive is $\log(v'/(1-t-v'))/(1-t)$. Returning the upper endpoint to $(1-t)/2$ costs at most $7\sigma$ per outer reciprocal weight. The outer sum has weight less than 2. On its positive support the remaining main integrand before applying $dt/t$ is $\log((1-t-b)/b)/(1-t)$, nonnegative and decreasing. Both prime-measure errors are below $10^{-28}$ after bounded-variation partial summation. This gives the displayed $c$ and its endpoint allowance.

The rounded factor includes the prime-count factor $1.001$, rectangle enlargement $1+10^{-5}$, and the local-product factor $1+10^{-28}$. The endpoint shift is at most $14\log(1+10^{-5})/50000<3\cdot10^{-9}$. Therefore $B_c=(1.0012/2)a(1/\theta+d/b)(c+10^{-8})$ is an upper cost.

Here $1-2b=b$. To close the switching integral entirely in rationals, integrate the following density in $y\in[0,1]$ and $t\in[a,b]$:
$$
 f_y(t)=\frac{b-t}{b+y(b-t)}\left(\frac1t+\frac1{1-t}\right).
$$
Integrating the first factor in $y$ gives the logarithm in $c$, also at the endpoint by continuity. The $y$-dependence is convex, so eight equal trapezoids give an upper bound at each $t$. In $t$ use 64 midpoint cells.

The uniform second-derivative bound 5000 holds even before integrating in $y$. One way to check it is to keep bounds $(V,F,E)$ for absolute value, first divided difference, and the coefficient of the quadratic Taylor remainder. An affine denominator with inverse bounded by $v$ and slope bounded by $d'$ has inverse bounds $(v,d'v^2,(d')^2v^3)$. A product of functions with triples $(v,d',e),(w,h,k)$ has bounds $(vw,d'w+vh,ew+d'h+vk)$. Apply these rules to $b-t$, to the inverse of $b+y(b-t)$, and to the sum of reciprocals of $t,1-t$. Their triples can be taken as $(1/4,1,0),(3,9,27),(13,125,1339)$; twice the resulting quadratic coefficient is less than 5000. This proves the central second-difference inequality uniformly for the actual rational density.

For a midpoint cell of width $w$, bisecting it changes its weighted sum by at most $Mw^3/32$. Subsequent refinements cost a geometric series with ratio $1/4$. The total local error is at most $Mw^3/24$. Summing over $n$ cells of total width $h$ gives $Mh^3/(24n^2)$. Positivity of quadrature weights preserves all inequalities. The Lean theorem `switch_refinement` also gives an explicit geometric convergence rate in both integration variables. The exact rational trapezoid/midpoint upper expression for $c$ lies in $[0.535041762005,0.535041762006]$. An independent 1024-cell log-midpoint interval gives $[0.534110865320,0.534116381405]$.

## 5. Closing the bound

| Term | Certified one-sided bound at $L=50000$ |
|---|---:|
| Lower sieve $H_c$ | $>0.278265520776$ |
| Medium cost $M_c$ | $<0.226290966838$ |
| Switching cost using the rational volume cap | $<0.051808556585$ |
| Full remainder $R_J$ | $<0.00001881312630$ |
| $H_c-M_c-B_c-R_J$, computed before rounding | $>0.000147184228$ |

This proves positivity for every even $N$ in the stated range. As a separate check of the original slack observation, keep **both** Wave-2 sieve envelopes, its constant table penalty, its 384-cell switch quadrature, and its original level formula. Take $\lambda=11.1, \ell=25, \kappa=13/4, K=9, a=1/10, b=1/3$. Then $P=\kappa\log(\kappa\lambda/(eS_{25}))\in(4.341321593755,4.341321593756)$. Keeping $120L^{3-P}$ in addition to all of old (15) gives $R<0.000044528259$ and margin $>0.000190981756$. This witness improves on $11.177135$ without the sharper envelopes or a change in order convention.

## 6. Lean statement and external inputs

The package imports Lean core and Std. It works with rational approximations to analytic quantities. The full analytical statements of GRH, the large sieve and the BJS theorem are external. The formal theorem takes the **componentwise consequences** specified by `ExplicitGRHSieveInputs`. Its sole field supplies `AnalyticEstimates N j` when the number is even, the block condition holds and the independently proved numerical gates hold. These data have the following contents.

| Fields of `AnalyticEstimates` | Mathematical source |
|---|---|
| `family`, `lower_counts`, `medium_counts`, `triple_counts` | Actual finite weighted rows of $\mathcal A,\mathcal A_q,\mathcal B_j$; divisibility and rectangle covering from §3, with the missed complementary primes charged separately. |
| `base_valid`, `upper_valid` | Nonnegative weights, $g(1)=1$, dimension and small-mass bounds from §1, and $\sum_dg(d)\le3L$. A common rational bound parameter may be taken as the maximum of 2 and the finitely many sums $\sum_dg(d)/3$, so it is at most the true $\log N$. |
| `bjs_lower`, `bjs_upper` | BJS Theorem 6 on the fully pre-sieved sequences. The observed centre is the actual pre-sieved mass. The residual is the sum of distances of actual middle-modulus counts from that centre. |
| `base_model`, `medium_model`, `switch_model` | The three **main terms alone**, from the BJS functions, partial summation, the antiderivative, and the rectangle prime-volume estimate of §4. `switch_model` accepts any rational upper bound on every refinement of the double Riemann sum. |
| `trunc_mass` | The model-mass total $10L\sum M_0/T\le120L^3\le120(2X_j)^3$. |
| `raw_variation` | The **original intersection** variations from §3, with their $10L$ multiplier. For the exponential tail, for $L\ge50000$ one has $L^6 e^{-aL/8}\le50000^6/[(a50000/8)^{48}/48!]$ by the single positive Taylor term of degree 48. |
| `elementary_losses` | The unit, repeated factors, and missed small complementary primes from §3. |

Normalization by $T$ in real arithmetic is sufficient. For the rational interface, choose a rational positive scale just above $T$. This weakens the upper model-mass and distribution bounds. Rational BJS multipliers can be chosen just below the exact lower multiplier and just above the upper multipliers, within $[0,5]$. There are finitely many runs for each $N$. The aggregate main-term change and the change from the common scale can therefore be made less than $10^{-23}$ in each normalized term. Four separate slacks of that size are included in the kernel's final arithmetic. The strictly smaller $10^{-24}$ prime-measure error fits into that allowance. In the paper interval budget it is already included in $R_J$.

`SieveRun.apply_transfer` derives the pre-sieved discrepancies from raw weighted intersections by `presieve_center`, then applies `truncated_presieve_transfer`. The original raw error at every index is **defined** as an absolute discrepancy, not supplied as a bound on a pre-sieved count. The finite Chen weight is proved for the concrete `chenCount N`, using existence of a prime factorization and a bound of two on the number of large factors. No input assumes positivity of this count or of the final bracket.

For $\exp$, every finite Taylor tail is bounded by a geometric majorant once its successive ratio is at most $1/2$. For $\log x$, use $z=(x-1)/(x+1)$ and $2\sum_{i\ge0}z^{2i+1}/(2i+1)$. `log_taylor` proves the bound for every finite suffix when $Cz^2\le C-1$. `gamma_enclosure` proves two-sided bounds for every refinement of both the harmonic sum and the log series. `midpoint_error` proves the general $n$-cell estimate. `switch_midpoint_upper` applies it in its dyadic form to the stated density; it proves a bound on every refinement. `ExpLE x N` requires every Taylor prefix at $x$ to be at most $N$; for $x\ge0$ this means $e^x\le N$. `AboveLogLog` expresses the iterated exponential by lower rational comparisons. No irrational quantity is rounded to an equality.

The kernel uses $s_*^{m_j}/m_j!$ directly in the final cost rather than discarding the unused part of its $P=9/2$ allowance. Its separate certificate gives `scale * $14/100000$ < chenCount N`. The top-level decimal theorem uses lower Taylor prefixes at each of the exact rational decimals. Thus neither threshold depends on an enumeration of integers or primes up to $e^{50000}$.

## Reproduction

From the project root run

~~~sh
python3 -B tracks/wave3_chen_further_push/push_chen.py --check
(cd lean/ChenBonferroniGRH && PATH="$HOME/.elan/bin:$PATH" lake build)
(cd lean/ChenBonferroniGRH && PATH="$HOME/.elan/bin:$PATH" lake env lean ChenBonferroniGRH/VerifyAxioms.lean)
~~~

Omit `--check` to regenerate the JSON. `--search` screens $a,b,\ell,K$, the block growth factor, and the starting truncation order using floating point. None of its output enters the certificate. Python also needs NumPy to import the shared Track H module. The interval calculation reuses Track H's 42-digit, outward-expanded Decimal operations; the volume cap and both factorial gates use exact rational arithmetic. Lean checks its own arithmetic independently of Python. Kernel axiom reports for all main theorems contain only `propext`, `Classical.choice`, and `Quot.sound`.
