# AA4. Two-step Buchstab switching for strong binary Goldbach

For even $N$, write $R_{1,1}(N)$ for the number of **ordered** representations $N=p+p'$ by two primes. On the symmetric interval $[z,N-z]$, two finite switching identities express this count in terms of rough integers and products of two primes. At every fixed $1/3<\gamma<1/2$, the lower and upper one-dimensional sieve coefficients for the first two switched terms have the same level-one limit. Either of two additional correlation estimates would therefore give positive true-prime counts. Both correlation estimates remain hypotheses in this track. The exact coefficient cancellation, by itself, gives no positive lower bound.

## AA4.1. Rough integers above the cube root

Let $N\ge8$, $z^3>N$ and $z<N/2$. A positive integer is **$z$-rough** if every prime divisor is at least $z$. Put $J=[z,N-z]\cap\mathbb Z$ and define

$$
 \mathcal R=\{m\in J:m\text{ is }z\text{-rough}\},\qquad
 \mathcal P=\{m\in J:m\text{ is prime}\},\qquad
 \mathcal B=\{p q\in J:z\le p\le q,\ p,q\text{ prime}\}.
$$

**Theorem.** $\mathcal R=\mathcal P\sqcup\mathcal B$. The representation of each member of $\mathcal B$ by its sorted factors is unique. For every integer $q\in[z,N/z]$, primality is equivalent to $z$-roughness.

**Proof.** Every $m\in J$ exceeds 1. List its prime factors with multiplicity. If $m$ is rough, three entries would give $m\ge z^3>N$. Thus $\Omega(m)=1$ or $2$. A single entry gives a prime. Two entries give a composite with both factors at least $z$. Conversely both classes consist of rough integers, by unique factorization. Sorting gives one factorization per product, including each square once.

If $q\in[z,N/z]$ were both rough and composite, its two smallest prime factors, with repetitions, would give $q\ge z^2>N/z$. A prime $q\ge z$ is rough by definition. In a product $m=pq\le N$ with both factors at least $z$, each factor is at most $N/z$. Consequently one can also define $\mathcal B$ by enumerating sorted **rough** factors. This observation makes the second identity below computable solely from divisibility by primes below $z$.

The finite Lean statement uses an integer cutoff and proves the dichotomy throughout $z\le m\le N<z^3$. For real $z$, replacing the sifting cutoff and the lower interval endpoint by $\lceil z\rceil$ gives exactly the same sets of integers. For the real factor window use $q\le N/z<z^2\le\lceil z\rceil^2$.

## AA4.2. Two exact switching identities

Extend $a=\mathbf1_{\mathcal P}$, $b=\mathbf1_{\mathcal B}$, and $r=\mathbf1_{\mathcal R}$ by zero. Use the notation $fg=(f*g)(N)=\sum_{m=0}^N f(m)g(N-m)$ for an ordered convolution at this fixed $N$. Reflection gives $fg=gf$. A midpoint contributes once. Let $R_J=aa$.

**Theorem.** For every $N,z$ as in AA4.1,

$$
 \boxed{R_J=ar-rb+bb},\qquad
 \boxed{R_J=rr-2rb+bb\ \ge rr-2rb}.
$$

**Proof.** Since $r=a+b$, we have $ar=aa+ab$, $rb=ab+bb$, and $rr=aa+2ab+bb$. Substitution gives both equalities. Each summand in $bb$ is nonnegative.

For a finite sequence $\mathcal U$, let $S(\mathcal U,\mathbb P,z)$ count terms divisible by no prime below $z$. With $\mathcal A_N=(N-p)_{p\in\mathcal P}$ and $\mathcal C_N=(N-pq)_{pq\in\mathcal B}$, the three switched counts have the following interpretations.

| Count | Exact interpretation |
|---|---|
| $ar$ | $S(\mathcal A_N,\mathbb P,z)$, a rough complement of a prime. |
| $rb$ | $S(\mathcal C_N,\mathbb P,z)$, a rough complement of a sorted prime product. |
| $bb=\mathcal Q_{2,2}(N;z)$ | $N=pq+uv$, with $z\le p\le q,\ z\le u\le v$, all four factors prime. The two products are ordered. |

The interval is reflection invariant, so these interpretations carry no endpoint error. In particular $R_{1,1}(N)\ge R_J$. The three strict inequalities $R_J>0$, $bb>rb-ar$, and $rr+bb>2rb$ are equivalent.

## AA4.3. Limiting sieve coefficients at every fixed exponent

Take even $N\to\infty$ and $z=N^\gamma$ for one fixed $1/3<\gamma<1/2$. All logarithms are natural. Write $L=\log N$, and define the ordered Goldbach scale and semiprime coefficient by

$$
 W_N=\mathfrak S(N)\frac N{L^2},\qquad
 \mathfrak S(N)=2C_2\prod_{\substack{\ell\mid N\\\ell>2}}\frac{\ell-1}{\ell-2},
 \qquad C_2=\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right),
 \qquad I=\int_\gamma^{1/2}\frac{d\alpha}{\alpha(1-\alpha)}
       =\log\frac{1-\gamma}{\gamma}.
$$

Here and below $\ell$ in Euler products is prime. Partial fractions give the last equality and $0<I<\log2<1$. The scale $W_N$ tends to infinity since $\mathfrak S(N)\ge2C_2>0$.

### Masses before sifting

The prime number theorem gives $X_a=|\mathcal P|=(1+o(1))N/L$. Put $Y=\lfloor N-z\rfloor$. The sorted-factor convention $p\le q$ gives the exact one-variable count

$$
 X_b=|\mathcal B|=\sum_{z\le p\le\sqrt Y}
             \big(\pi(Y/p)-\pi(p)+1\big)
      =(I+o(1))\,N/L .
$$

Indeed the total of the subtracted lower endpoints is $O(\pi(\sqrt Y)^2)=O(N/L^2)$. Uniformly in the sum, $\log(Y/p)\ge(\tfrac12+o(1))L$, so the prime number theorem replaces $\pi(Y/p)$ by $Y/[p\log(Y/p)]$ with relative error $o(1)$. For $\gamma\le u\le v\le1/2$, the prime reciprocal sum on $[N^u,N^v]$ equals $\log(v/u)+o(1)$, uniformly, by Mertens' formula. Partial summation against the smooth function $1/(1-\alpha)$ now gives $I$. Replacing $Y$ by $N$ here changes the normalized result by $o(1)$. Strict or weak endpoints change at most the boundary terms already accounted for.

### Local density and the singular series

In either sequence every unswitched term $t=p$ or $pq$ is rough. For squarefree $d\mid P(z)=\prod_{\ell<z}\ell$, this implies $(t,d)=1$. Thus $d\mid N-t$ is impossible if $(d,N)>1$. For $(d,N)=1$ it selects the single reduced class $N\bmod d$. The multiplicative sieve density is

$$
 g_N(\ell)=
 \begin{cases}0&\ell\mid N,\\1/(\ell-1)&\ell\nmid N,\end{cases}
 \qquad
 V_N(z)=\prod_{\ell<z}(1-g_N(\ell)).
$$

Dividing each factor by $1-1/\ell$ gives 2 at $\ell=2$. For an odd prime not dividing $N$ the ratio is $1-1/(\ell-1)^2$. For an odd prime dividing $N$ it is that same factor times $(\ell-1)/(\ell-2)$. The first product has logarithmic tail $O(1/z)$. The omitted divisors $\ell\mid N,\ell\ge z$ contribute $O(\log N/(z\log z))$ to the log of the correction product, since there are at most $L/\log z$ of them. Mertens' product theorem therefore gives, uniformly over the even integers at this fixed exponent,

$$
 V_N(z)=(1+o(1))\,\frac{e^{-\gamma_E}\mathfrak S(N)}{\log z}.
$$

Here $\gamma_E$ is Euler's constant. For the dimension-one upper condition on $[w,y)$, omitting the odd prime divisors of $N$ can only decrease $\prod(1-g_N(\ell))^{-1}$. Including all odd primes gives at most $(\log y/\log w)(1+O(1/\log w))$ for $2\le w\le y$, by the quantitative Mertens product and the convergent quadratic-factor tail. Both the factor 2 in $\mathfrak S(N)$ and the independence of this dimension bound from $N$ matter here. [Bordignon, Johnston and Starichkova, Lemma 38](https://arxiv.org/pdf/2207.09452)

### Distribution hypotheses and their scope

For $u=a,b$, interpret $u(t)$ as the unshifted indicator of the corresponding set in $J$, with mass $X_u$. One sufficient level hypothesis at $D$ is

$$
 \sum_{\substack{d\le D,\ d\mid P(z)\\ \gcd(d,N)=1}}
 \left|\sum_{t\equiv N\bmod d}u(t)-\frac{X_u}{\varphi(d)}\right|
   \ll_A N L^{-A}\quad\text{for every fixed }A.
 \tag{1}
$$

It is enough for the absolute remainder to be $o(W_N)$ with the bounded linear-sieve weights. On these moduli roughness makes the reduced-class average exactly $X_u/\varphi(d)$. If a small prime divides $d$ and $N$, both the shifted count and its sieve main term are zero. A level exponent $\vartheta$ means availability up to every fixed smaller exponent, or directly (1) for $D=N^\vartheta$ if explicitly assumed. All coefficient inequalities below also follow at an available supremum by continuity.

For the prime sequence, the usual Elliott–Halberstam estimate with exponent slack gives (1) by partial summation. One may restrict to $N/L^H<t\le N-z$ for arbitrarily large fixed $H$. For the discarded prefix of length $h$, the sum of the absolute errors for a bounded multiplicity sequence is $O(h\log N+D)$, by counting the progression and using $\sum_{d\le D}1/\varphi(d)\ll\log(2D)$. Partial summation on the retained range uses $\log t\asymp L$. For the fixed residue $N$, removing prime powers from the von Mangoldt weight costs $N^{1/2+o(1)}$ after summing over moduli. Each power $t<N$ occurs at most $\tau(N-t)=N^{o(1)}$ times, with logarithmic weight. The reduced-class mean has the same negligible bound. Dyadic partial sums on the retained range use exponent slack to absorb logarithmic changes in the length parameter.

For the product sequence one needs distribution of a **Dirichlet convolution**. Here is the reduction under the usual GEH at every fixed exponent below one. Count all ordered pairs of primes $p,q\ge z$ with $N/L^H<pq\le Y$. Divide this multiplicity by two and add half of the square indicator to obtain $b$ on that range. The square correction in (1) costs $N^{1/2+o(1)}$ by the same divisor bound. Split each factor range into half-open intervals of ratio $1+L^{-K}$, truncating at the factor endpoints. On each rectangle fully contained in the product range the sequence is the Dirichlet convolution of two prime indicators on intervals in dyadic blocks. Both factors have sizes bounded away from $x^0,x^1$ by fixed powers for $x\asymp pq$. Each satisfies the divisor-boundedness hypothesis. The second factor satisfies the requisite Siegel–Walfisz condition by subtraction of prime counts at its endpoints. An extra restriction $(q,r)=1$ on the prime variable removes only primes dividing $r$, within the allowed divisor factor. For moduli larger than any chosen log power, use the bounds $O(M/d+1)$ for a progression in a dyadic block of length $M$ and $O(M/\varphi(d))$ for its reduced-class average. Taking the log power sufficiently large gives the required saving. Claim 2.6 of Polymath therefore applies to each rectangle. The number of rectangles is $O(L^{2K+2})$, absorbed by increasing the saving exponent. For target $D=N^\vartheta$, $\vartheta<1$, take a GEH exponent strictly between $\vartheta$ and 1 to cover $x\ge N/O(L^H)$. [Polymath, Claim 2.6 and Proposition 2.7](https://arxiv.org/pdf/1407.4897)

The unsummed pieces of boundary rectangles have products in two intervals of total length $O(NL^{-K}+1)$. Each integer there has multiplicity at most two. The prefix and boundary progression estimates above give $O((NL^{-H}+NL^{-K})L+D)$ for their summed errors, for each of the two intervals and the prefix together up to an absolute constant. Choosing $H,K$ large proves (1) for $b$. This argument uses distribution in residue classes on the multiplicative product. An additive two-point correlation estimate for $t$ and $N-t$ would be an additional hypothesis.

### Linear-sieve bounds and exact cancellation

At fixed available exponents use $s_i=\vartheta_i/\gamma$. The lower and upper dimension-one linear sieves give $ar\ge X_a V_N(z)(f(s_1)-o(1))-o(W_N)$ and $rb\le X_b V_N(z)(F(s_2)+o(1))+o(W_N)$. In the ranges used here $sF(s)=2e^{\gamma_E}$ for $1\le s\le3$, $f(s)=0$ for $s\le2$, and $sf(s)=2e^{\gamma_E}\log(s-1)$ for $2\le s\le3$. These evaluations follow from the initial upper branch and $(sf(s))'=F(s-1)$ with $2f(2)=0$. [Iwaniec, *Rosser's sieve*](https://doi.org/10.4064/aa-36-2-171-202) · [Bordignon, Johnston and Starichkova, Theorem 6 and formulas (60), (62)](https://arxiv.org/pdf/2207.09452)

**Theorem.** For $2\le\vartheta_1/\gamma\le3$ and $1\le\vartheta_2/\gamma\le3$, at the respective levels of distribution,

$$
 \frac{ar}{W_N}\ge L_1-o(1),\qquad
 L_1=\frac{e^{-\gamma_E}}{\gamma}f(\vartheta_1/\gamma)
     =\frac{2}{\vartheta_1}\log(\vartheta_1/\gamma-1),
$$

$$
 \frac{rb}{W_N}\le U_2+o(1),\qquad
 U_2=\frac{e^{-\gamma_E}}{\gamma}F(\vartheta_2/\gamma)I
     =\frac{2I}{\vartheta_2}.
$$

This follows on inserting the masses and local product derived above. At the lower-sieve boundary $s_1=2$, nonnegativity gives $L_1=0$. At the upper-sieve boundary $\vartheta_2=\gamma$, if only smaller exponents are available, choose $D=N^{\vartheta'}$ with $\vartheta'<\gamma$ and sieve the same product sequence up to $y=D^{1/2}<z$. This majorizes $rb$. Inserting $F(2)$ and $V_N(y)$ gives $2I/\vartheta'$, which tends to $2I/\gamma$. In particular the entire range $2\gamma<\vartheta_i<1$ lies on these branches. For $1/3<\gamma<1/2$, $2<1/\gamma<3$ and $\log(1/\gamma-1)=I$. Hence

$$
 \boxed{L_1(\gamma,1)=2I=U_2(\gamma,1)},\qquad
 L_1(\gamma,1)-U_2(\gamma,1)=0 .
$$

The level-one notation denotes **limits of coefficients**. Under GEH at every fixed exponent below one, take $\liminf_{N\to\infty}$ or $\limsup_{N\to\infty}$ at each fixed exponent, then let the exponent tend to one. This proves $\liminf ar/W_N\ge2I$ and $\limsup rb/W_N\le2I$, hence $ar-rb\ge-o(W_N)$. No rate uniform in a moving $\vartheta(N)$, equality for either actual count, or distribution theorem at $D=N$ is required.

### Which parity losses add to one?

For comparison, the independent local-density heuristic assigns coefficients $1,I,I^2$ to $aa,ab,bb$. The one-variable densities $1,I$ come from the prime number theorem calculations above. Multiplying densities for complementary summands is the heuristic step. It predicts $ar\sim(1+I)W_N$, $rb\sim(I+I^2)W_N$, $bb\sim I^2W_N$, and $rr\sim(1+I)^2W_N$.

If the positive correction $bb$ is discarded, the net switched cost $rb-bb=ab$, of heuristic size $I W_N$, is bounded above by $rb$. The loss relative to this net cost is $2I-I=I$. The corresponding lower-bound loss on $ar$ is $1+I-2I=1-I$. Their sum is exactly 1. If each **raw** convolution is compared directly with its heuristic, the upper-bound loss on $rb$ is $2I-(I+I^2)=I-I^2$. The same accounting then reads

$$
     (1-I)+(I-I^2)+I^2=1,
$$

where the last $I^2$ is the discarded positive correction. These are identities of coefficients. The inequalities for the arithmetic counts are the one-sided theorems above.

## AA4.4. Two sufficient conditions for two true primes

Fix $1/3<\gamma<1/2$. In each statement the extra lower bound must hold for **every sufficiently large even** $N$, with a positive constant independent of $N$.

1. **Semiprime-sum bridge.** Assume the two level-one limiting estimates of AA4.3, supplied for example by GEH. If $bb=\mathcal Q_{2,2}(N;N^\gamma)\ge c_0 W_N$ for some $c_0>0$, then $R_{1,1}(N)\ge R_J\ge(c_0-o(1))W_N>0$.
2. **Rough-pair bridge.** Assume only the upper limiting estimate for $\mathcal C_N$, supplied for example by its GEH distribution. If $rr\ge(4I+\eta)W_N$ for some $\eta>0$, then $R_{1,1}(N)\ge R_J\ge(\eta-o(1))W_N>0$.

**Proof.** In the first identity choose one-sided errors $e_1,e_2=o(W_N)$ so that $ar\ge 2I W_N-e_1$ and $rb\le2I W_N+e_2$. Then $aa\ge c_0 W_N-e_1-e_2$. For the second identity use $bb\ge0$ and $aa\ge rr-2rb\ge\eta W_N-2e_2$. In either case a positive sum of the $0$-$1$ products $a(m)a(N-m)$ gives two actual primes.

The Lean implications use rational absolute error budgets. To pass from real bounds at a fixed $N$ with strict room, set the formal scale to 1 and approximate the common real main term $2IW_N$ by a rational $T$ within $\delta$. Use $I'=T/2$. Increase each error allowance by at most $2\delta$ using rational upper approximations that cover the change in main term. Round $c_0W_N$ down by at most $\delta$ for the first bridge. For the second, take a rational lower approximation to $\eta W_N-2\delta$ within $\delta$, which covers the change from $4IW_N$ to $2T$. Taking $8\delta$ smaller than the original strict room preserves the corresponding rational inequality.

For the rough-pair heuristic the surplus over $4I$ is

$$
     (1+I)^2-4I=(1-I)^2\ge(1-\log2)^2>0 .
$$

This numerical inequality includes $\gamma=1/3$ by continuity, with equality in the lower bound at that endpoint. It gives the amount of downward error the heuristic can tolerate. Proving that the arithmetic count stays above $4I W_N$ by any fixed positive multiple of $W_N$ is the missing estimate.

A rational certificate uses $x=1/3$ and the first 12 terms of the series obtained by integrating $2/(1-x^2)$. This gives

$$
 s=2\sum_{j=0}^{11}\frac{x^{2j+1}}{2j+1},\qquad
 s<\log2=s+2\sum_{j=12}^\infty\frac{x^{2j+1}}{2j+1}
      <s+\frac{2x^{25}}{25(1-x^2)}=s+t .
$$

Here $s=346617686907988864/500063617986634845$ and $t=1/9414317882700$. Exact rational comparison gives $0.693147180<s<s+t<0.693147181$. Squaring the positive complements reverses the ordering of the original endpoints and proves

$$
     0.09415865 < (1-\log2)^2 < 0.09415866 .
$$

The lab records the tighter pair $(1-s-t)^2,(1-s)^2$ as exact fractions. Lean verifies the rational series calculation, the enclosure transfer, and positivity for every rational $I\ne1$.

### What the two-dimensional lower sieve gives

To count $rr$ directly, sieve $m(N-m)$ for $m\in J$. Modulo $\ell$, the two forbidden classes $0,N$ coincide exactly when $\ell\mid N$. Thus the local density is $\nu_N(\ell)/\ell$, with $\nu_N(\ell)=2$ or $1$ respectively. The ordinary interval count on each squarefree modulus has remainder $O(\prod_{\ell\mid d}\nu_N(\ell))$, by the Chinese remainder theorem. This gives level $D=N^{1-o(1)}$ for the standard dimension-two sieve, for example by taking $D=N/L^B$ with $B$ sufficiently large and using $\sum_{d\le D}2^{\omega(d)}\ll D\log(2D)$. The dimension-two Diamond–Halberstam–Richert lower function is zero for $s\le\beta_2$, with $\beta_2=4.2664\ldots$. Here $s=\log D/\log z\to1/\gamma<3$. Its lower main term therefore vanishes. The value zero is a lower sieve coefficient. The size of the arithmetic rough-pair count remains undetermined by that lower bound. [Franze, Table 1](https://arxiv.org/pdf/1012.3809) · [*Almost-prime polynomials at prime arguments*, dimension-two parameters](https://doi.org/10.1016/j.jnt.2017.08.011)

### Exact sparse antipodal model and the midpoint

Let $T=\mathcal R\cap(N-\mathcal R)$. The involution $m\mapsto N-m$ splits $T$ into two-element orbits and possibly the fixed point $N/2$. Select any $k$ of the two-element orbits. Give the smaller member of each orbit colour $a'$ and the larger member colour $b'$. Let $r'=a'+b'$ be the indicator of the selected support. Summing the contributions from those orbits gives the exact integer counts

$$
       a'a'=b'b'=0,\qquad a'r'=r'b'=k,\qquad r'r'=2k.
$$

Indeed reflection swaps colours, and there are exactly two ordered pairs per orbit. One can keep all nonfixed orbits. If $T$ has no fixed point and all orbits are kept, the colouring extends arbitrarily to $\mathcal R\setminus T$. Those extra points have no rough partner and change none of the convolutions. In this case the full arithmetic $r$ is the union of the two colours. If $N/2\in T$, every two-colouring of the *entire* $T$ puts its midpoint in one colour and gives that colour a positive self-convolution. At $N=10,\ z=3$, the arithmetic intersection is $\{3,5,7\}$, and 5 exhibits the obstruction. Omitting the midpoint removes one ordered pair from $rr$.

For any real $I>0$, take $N=8,\ z=3$, whose entire arithmetic intersection is $\{3,5\}$. In fact $\lceil 8^\gamma\rceil=3$ throughout the open exponent range. Give 3 and 5 opposite colours. The raw mixed counts are 1 and the rough-pair count is 2. Give each ordered pair common mass $2I$, equivalently divide the counts by a model scale $1/(2I)$. The normalized convolutions are **exactly**

$$
       a'a'=b'b'=0,\qquad a'r'=r'b'=2I,\qquad r'r'=4I .
$$

Lean proves that the support in this example equals the actual rough indicator $r$ at every index. It certifies the identities for every rational $I$, as well as the unweighted result for every selection on every arithmetic carrier. For a prescribed scale $W$, exact unweighted realization on selected orbits requires $k=2IW$ to be an available integer orbit count. For the full arithmetic $r$ the necessary and sufficient conditions are absence of a fixed point and $|T|=4IW$. For example, at $N=8$ the arithmetic $W_8$ and $|T|=2$ stay constant while $I(\gamma)$ varies. Equality with that prescribed scale throughout the continuum is impossible. If enough orbits exist, taking $k=\lfloor2IW\rfloor$ incurs less than $1/W$ in each normalized mixed count and less than $2/W$ in the normalized pair count.

These examples prove sharpness for the displayed **scalar bounds and switching algebra**. At lower exponents on the indicated branches, $U_2\ge2I$ and $L_1\le2I$. For the latter, differentiating $2\log(s-1)/s$ gives a derivative with the sign of $s/(s-1)-\log(s-1)>0$ on $2\le s\le3$. Thus the normalized witness remains consistent with those weaker inequalities as well. The colours in the example are artificial. At $N=8$, both 3 and 5 are genuinely prime, giving the arithmetic $aa=2$. Prescribing the actual arithmetic normalizer $W_N$, the actual size of $T$, true primality of the colours, or all progression discrepancies would add constraints. The construction does not establish a countermodel to GEH or to the full arithmetic sieve hypotheses.

### From eventual to all even integers

Let $B=4\cdot10^{18}$. The computation of Oliveira e Silva, Herzog and Pardi covers **all even $4\le N\le B$, inclusively**. If one of the two bridges holds for all even $N\ge N_0$ and $N_0\le B+2$, the two ranges cover every even $N\ge4$. Without an upper bound on $N_0$, the bridge yields only the sufficiently-large-even conclusion. Alternatively, any intervening evens must be verified separately. Lean takes both the finite result and the threshold coverage as hypotheses. [Oliveira e Silva, Herzog and Pardi, *Mathematics of Computation* 83 (2014)](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

## Exact computation and reproduction

The Python lab uses integer-root comparisons for $\lfloor N^{1/3}\rfloor+1$ and $\lfloor N^{2/5}\rfloor+1$. The added 1 applies also at exact powers. It constructs primes by Eratosthenes, rough integers by deleting small-prime multiples, and semiprimes by enumerating sorted prime pairs. It checks disjointness, equality of the resulting sets inside $J$, and the factor-window criterion. Each of the five ordered convolutions is counted independently by a bit intersection with a reflected mask. The smaller cases and selected larger cases are also counted term by term.

The verification also recomputes all rows by ordinary polynomial multiplication. Trial division gives the least prime factor and $\Omega(m)$ independently of the three sieves above. Put a digit 1 at exponent $m$ for each member of a set with $m\ge z$. Multiplication in base $2^{16}$ gives the five convolution coefficients at $N$ without carries, since even the largest coefficient is at most $20001$. Requiring both summands to be at least $z$ enforces both upper endpoints automatically. A monotone power comparison computes the cutoffs independently of binary root search. Both methods must reproduce the SHA-256 digest of every integer row in order.

Both thresholds pass for each of the 9,969 even $N\in[64,20000]$, giving 19,938 cases. The table shows the arithmetic mean of each **per-$N$** normalized count and the asymptotic heuristic, rounded to four decimals. The target exponent of the cutoff is held fixed in each row. The first row uses the strict cube-root cutoff for the finite identities and the boundary value $I=\log 2$ for the comparison.

| $\gamma$ | Coefficients | $ar/W_N$ | $rb/W_N$ | $bb/W_N$ | $rr/W_N$ |
|---|---|---:|---:|---:|---:|
| $1/3$ | Sample mean | 1.7608 | 0.6954 | 0.1840 | 2.4562 |
| $1/3$ | Heuristic | 1.6931 | 1.1736 | 0.4805 | 2.8667 |
| $2/5$ | Sample mean | 1.4815 | 0.2740 | 0.0309 | 1.7555 |
| $2/5$ | Heuristic | 1.4055 | 0.5699 | 0.1644 | 1.9753 |

The positive correction $bb$ vanishes for 161 inputs at the first cutoff and 1,521 at the second. Even on $[10000,20000]$ it vanishes for 54 inputs at the second cutoff. These are finite observations. Lower bounds in AA4.4 require a constant across the entire asymptotic tail.

Only descriptive ratios use floating point. The lab truncates $C_2$ at primes $p\le P=10^6$. Its partial product $C_{2,P}$ satisfies $0\le1-C_2/C_{2,P}\le\sum_{m>P}(m-1)^{-2}\le1/(P-1)$. All set checks, convolutions, digests of integer rows and series enclosures use exact arithmetic. `results.json` includes exact count sums, a second window, per-$N$ samples and the distinction between a mean of ratios and a ratio of sums.

From the project root run

```sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G python3 tracks/wave7_1plus1_buchstab_switching/buchstab_switching_lab.py --verify
cd lean/BuchstabSwitching1Plus1
export LEAN_NUM_THREADS=1
systemd-run --user --scope -p MemoryMax=12G lake build
systemd-run --user --scope -p MemoryMax=12G lake env leanchecker --fresh BuchstabSwitching1Plus1
```

The Python `--write` option regenerates the compact JSON. The `--verify` option recomputes all rows and compares the result with that file. The standalone Lean 4.36.0 package uses the standard library. `Factorization.lean` proves the rough-factor criterion, dichotomy, disjointness and uniqueness. `Switching.lean` proves the exact identities on `Fin (N+1)` and extracts genuine prime witnesses. `Antipodal.lean` proves the sparse model and the fixed-point obstruction. `Bridges.lean` proves the rational estimates and both finite-overlap implications. `VerifyAxioms.lean` checks the transitive dependencies of every public package declaration against the three allowed kernel axioms. The manuscript supplies the asymptotic analysis. The formal bridges take explicit bounds on the actual convolutions.
