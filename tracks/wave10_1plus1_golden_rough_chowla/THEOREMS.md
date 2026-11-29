# AD3. An all-order rough identity and two-prime extraction

For every cutoff, an exact identity expresses four times the number of ordered prime pairs through the unsigned and signed rough correlations and four composite pair counts. Above the cube root only one composite count survives. Its unconditional upper sieve gives the following pointwise implication for fixed $1/3<\gamma<1/2$, fixed $\eta>0$, and every sufficiently large even $N$:
$$
  3rr+ss\ \ge (16I_2(\gamma)+\eta)W_N
  \quad\Longrightarrow\quad N=p+q,\qquad p,q\ \text{prime}.
$$
The model has positive room exactly when $\gamma>0.4056528067066802\ldots$. The antecedent at **every** large target is open. The same distinction applies to the fourth-root phase diagram below. Distribution up to limiting exponent $1/2$ is unconditional. Every use of a larger exponent specifies an additional distribution input.

## AD3.1. A finite identity at every cutoff

Fix $N\ge8,\ 2\le z<N/2$, and $J=[z,N-z]\cap\mathbb Z$. All indicators vanish outside $J$. Write $fg=\sum_{m=0}^N f(m)g(N-m)$. This counts ordered summands, with one contribution from the midpoint. A rough integer has no prime divisor strictly less than $z$. Write $r$ for its indicator in $J$, $a$ for the prime indicator in $J$, and $b_k$ for the indicator of rough integers with exactly $k$ prime factors counted with multiplicity. Define
$$
 E=B_{\rm even}=\sum_{j\ge1}b_{2j},\qquad O=B_{\rm odd}=\sum_{j\ge1}b_{2j+1},
 \qquad s(m)=(-1)^{\Omega(m)}r(m).
$$
Here $O$ counts odd-order **composites**. Every member of $J$ is at least 2. Its prime factors give $\Omega=1$ exactly for primes. Thus $a=b_1$, the three supports are disjoint, $r=a+E+O$, and $s=-a+E-O$. A real $z$ corresponds exactly to the integer cutoff $\lceil z\rceil$, including both window endpoints.

**Theorem 1.** At every such target,
$$
 \boxed{4R^J_{1,1}(N)=4aa=3rr+ss-4rE-8rO+8EO+4OO.}                 \tag{1}
$$
In particular $4aa\ge3rr+ss-4rE-8rO$. The slack is exactly $8EO+4OO$.

**Proof.** Reflection gives $fg=gf$. Put $A=a+O$, so that $r=A+E,\ s=E-A$. Bilinearity gives $(3rr+ss)/4=AA+AE+EE$ and $rE=AE+EE$. Therefore $(3rr+ss)/4-rE=aa+2aO+OO$. Subtract $2rO=2aO+2EO+2OO$ and restore $2EO+OO$. Every discarded term is a sum of products of indicators.

A rough $m$ satisfies $m\ge z^{\Omega(m)}$. If $N\le z^3$, then $m\le N-z<z^3$, so $E=b_2,\ O=0$, and
$$
                       4aa=3rr+ss-4rb_2.                             \tag{2}
$$
If $N\le z^4$, then $E=b_2,\ O=b_3$. These endpoint statements include equality in the power comparison. Below the fourth root the even and odd aggregates in (1) still include *all* orders. In every regime $aa>0$ supplies $p,q\in J$ with $p+q=N,\ p,q$ prime and hence $p,q\ge2$.

## AD3.2. Sharp cone bound and the golden-ratio root

### Feasible measurements and witnesses

In the cube-root case set $x=aa,\ y=ab_2,\ v=b_2b_2$. Write
$$
    H=(rr-ss)/4,\qquad K=(rr+ss)/2,\qquad L\le ar,\quad rb_2\le U.
$$
Here $L,U$ are in count units and include any errors. The model-independent minimum of $x$ over the nonnegative symmetric pair cone is
$$
   T=\max\{0,\ L-H,\ K+H-U\},\qquad K+H=(3rr+ss)/4.                 \tag{3}
$$
Indeed $y=H,\ x+v=K,\ ar=x+H,\ rb_2=H+K-x$. The feasible set is exactly $H\ge0,\ T\le x\le K$. Whenever nonempty it contains $(x,y,v)=(T,H,K-T)$. This gives a primal witness for the maximum of the three dual bounds. If $ar,rb_2$ themselves are known, both nontrivial rows in (3), with these exact measurements, equal $aa$.

For integer pairs, $H,K$ must be integers. The minimum is $\lceil T\rceil$ when $\lceil T\rceil\le K$ and $H\ge0$. Replace $L,U$ by $\lceil L\rceil,\lfloor U\rfloor$ in the same construction. For example $H=0,K=1,L=1/2,U=1$ has real minimum $1/2$ and integer minimum 1. Cone witnesses describe abstract pair counts. Arithmetic realization of arbitrary witnesses by a single target would impose more constraints than this LP.

### Unconditional sieve coefficient and logical scope

Put $z=N^\gamma,\ L_N=\log N$ with $\gamma$ fixed, and take the even targets to infinity. Use the ordered Goldbach normalization
$$
 W_N=\mathfrak S(N)\frac{N}{L_N^2},\qquad
 \mathfrak S(N)=2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right)
                  \prod_{\substack{\ell\mid N\\\ell>2}}\frac{\ell-1}{\ell-2}
$$
with prime products. The semiprime mass coefficient is $I=I_2(\gamma)=\log((1-\gamma)/\gamma)$. The distribution and sieve proof in AD3.3 gives $rb_2\le(4I+o(1))W_N$ unconditionally. Equation (2) gives
$$
    aa/W_N\ \ge\ (3rr+ss)/(4W_N)-4I-o(1).
$$
Fix $\eta>0$. For all sufficiently large even $N$, the relative error in the upper bound for $rb_2$ is less than $\eta/4$. Thus the opening implication follows at **each target satisfying its premise**. For a given finite $N$, an upper error $e_N$ in count units requires $3rr+ss>16IW_N+4e_N$. Pair extraction then uses the exact integer inequality $3rr+ss>4rb_2$. To obtain strong Goldbach for all even $N\ge4$ from a tail, the pointwise premise must cover that tail, and its start must overlap the verified finite prefix. The ineffective asymptotic here supplies no such overlap.

At the model values $rr/W_N=(1+I)^2,\ ss/W_N=(1-I)^2$, the normalized fourfold surplus is
$$
  3(1+I)^2+(1-I)^2-16I=4(I^2-3I+1).
$$
The relevant range $0<I<\log 2<1$ excludes the larger root. For $\phi=(1+\sqrt5)/2$ the strict condition becomes
$$
    I<i_\phi=(3-\sqrt5)/2=\phi^{-2}
    \quad\Longleftrightarrow\quad \gamma>\gamma_\phi=(1+\exp i_\phi)^{-1}.
$$
Rigorous enclosures are
$$
  0.3819660112501051<i_\phi<0.3819660112501052,\qquad
  0.4056528067066802<\gamma_\phi<0.4056528067066803.
$$
The decimal $0.40565279077$ in the brief lies outside this interval. The AB4 sum-only test has $I<2-\sqrt3$, or $\gamma>0.4334106344106746\ldots$. Indeed $2-\sqrt3<3/10<(3-\sqrt5)/2$, as follows by squaring the positive quantities. AB4 already identified the stronger two-measurement quadratic in its sharpness discussion. Equation (3) establishes attainment and distinguishes the two tests. [AB4, §AB4.2](../wave8_1plus1_rough_chowla_duality/THEOREMS.md)

### General distribution levels in the cube-root strip

Use a common limiting level $1/2\le\vartheta\le1$. Above $1/2$, the product row requires distribution of semiprimes on the moving reduced class. Using a positive prime lower coefficient at that level also requires the corresponding prime input. On $1/3<\gamma<1/2$ the upper coefficient is $U/W_N=2I/\vartheta+o(1)$. The lower coefficient is
$$
 \ell=\frac2\vartheta\max\{0,\log(\vartheta/\gamma-1)\}.
$$
The two nontrivial LP rows at model values, in units of $W_N$, are
$$
  1+I+I^2-2I/\vartheta,\qquad \ell-I.                               \tag{4}
$$
The sharp overall condition is $\vartheta>2I/(1+I+I^2)$. When the upper row fails, $\vartheta\le2/3<2\gamma$ and the lower row is nonpositive. The critical level is strictly increasing with $I$ on this strip. For
$$
  d=2/\vartheta-1,\qquad
  \vartheta_{\rm all}=\frac{2\log2}{1+\log2+(\log2)^2}
                      =0.6377871904141607\ldots ,
$$
the partial-coverage range $1/2\le\vartheta<\vartheta_{\rm all}$ has $I<(d-\sqrt{d^2-4})/2$. All $\vartheta\ge\vartheta_{\rm all}$ cover the open strip. At $\gamma=1/3,\vartheta=\vartheta_{\rm all}$, the model has zero margin.

| Limiting level | Strict model criterion in the open cube-root strip | Prime lower row |
|---|---|---|
| $1/2$ | $\gamma>\gamma_\phi$ | Inactive |
| $4/7$ | $I<1/2$, or $\gamma>0.3775406687981454\ldots$ | Inactive |
| $3/4$ | Entire strip. The upper polynomial is $I^2-(5/3)I+1>0$ | $\ell>0$ below $3/8$, but $\ell-I<0$ there |
| $4/5$ | Entire strip | $\ell-I>0$ for $\gamma<0.3511138690269479\ldots$ |
| $9/10$ | Entire strip | $\ell-I>0$ for $\gamma<0.4155234708914108\ldots$ |
| $1$ | Entire strip | $\ell-I=I>0$ |

For $2\gamma<\vartheta$ the lower row changes sign at
$2\log(\vartheta/\gamma-1)=\vartheta I$. The left side minus the right side has derivative $-2\vartheta/[\gamma(\vartheta-\gamma)]+\vartheta/[\gamma(1-\gamma)]<0$ in $\gamma$. For $\vartheta<1$ it is negative at $\gamma=\vartheta/2$. A lower-row root inside the strip exists exactly when $2\log(3\vartheta-1)>\vartheta\log2$. The endpoint equation has one solution on $[2/3,1]$, at $0.7683748262362642\ldots$, by strict increase in $\vartheta$. This distinguishes a positive sieve coefficient from a positive lower row in (4).

## AD3.3. Product distribution and the fourth-root phase diagram

### Unshifted masses and a bilinear BV proof including triple primes

Write $u=1/\gamma$ and $P(z)=\prod_{p<z}p$. Use $I_k(\gamma)=0$ for $k\ge2$ with $k\gamma\ge1$. For $k\gamma<1$ put $\alpha_k=1-\alpha_1-\cdots-\alpha_{k-1}$ and
$$
 I_k(\gamma)=
   \int_{\gamma\le\alpha_1\le\cdots\le\alpha_{k-1}\le\alpha_k}
         \frac{d\alpha_1\cdots d\alpha_{k-1}}{\alpha_1\cdots\alpha_k},
 \qquad I_1=1.
$$
For each fixed eligible $k$, the unshifted mass $X_k=\sum_m b_k(m)$ is $(I_k(\gamma)+o(1))N/L_N$. Here is a derivation with the sorting normalization. In the continuous prime product measure $\prod dp_i/\log p_i$, use the product $t=\prod p_i$ as the last coordinate. Set $p_i=t^{\alpha_i}$ in the remaining integrals at fixed $t$. The density on $z^k\le t\le N-z$ becomes $I_k(\log z/\log t)/\log t$. For $N/L_N^H\le t\le N-z$ this is $(I_k(\gamma)+o(1))/L_N$ uniformly, by continuity. The shorter prefix contributes $o(N/L_N)$ for fixed $H>2$. To justify the continuous measure, partition all factors into intervals of relative width $L_N^{-K}$, splitting at $z$ and the relevant endpoints. PNT with arbitrary fixed log saving replaces the prime count of each full interval by its logarithmic integral with relative error $o(1)$ for ordinary mesh intervals because every factor has polynomial size. Equivalently, for very short endpoint intervals use the **absolute** local error $O_A(P L_N^{-A})$ at scale $P$. Telescoping the $k$ factors in each box costs $O_{k,A}(N L_N^{-A})$ there, with the log exponent chosen after the number of boxes. Boxes meeting a product endpoint occupy an integer strip of length $O_k(N L_N^{-K}+1)$, with at most $k!$ factorizations per integer. Their continuous measure satisfies the same negligible bound up to log powers by integration in the last variable. Equal factors contribute $O(N/z)$ as shown below. This proves the mass assertion also for $k=2,3$.

**Distribution lemma.** Fix $k\ge2,\gamma>0,\ \vartheta'<1/2$ and any $A>0$. For the actual target and cutoff, with $D=N^{\vartheta'}$,
$$
 \sum_{\substack{d\le D,\ d\mid P(z)\$d,N)=1}}
 \left|\sum_{m\equiv N\pmod d} b_k(m)-X_k/\varphi(d)\right|
           \ll_{k,\gamma,\vartheta',A}N L_N^{-A}.                    \tag{5}
$$
The ordinary BV theorem gives the prime case. Motohashi's generalized theorem gives (5) for the balanced convolutions used below. Its formulation has the maximum over reduced residues *inside* the sum. We need only the displayed residue after restoring the cutoff and diagonals. [Motohashi, 1976](https://doi.org/10.3792/pja/1195518296) · [Polymath8b, Theorems 2.3, 2.8 and Claim 2.6](https://arxiv.org/pdf/1407.4897#page=7)

**Proof for $k=3$.** Discard the prefix of products $m\le N/L_N^H$. Use relative-mesh boxes as above, sorted by nondecreasing interval indices. Split the mesh also at $N^{1/3}$. For products in $J$ the smallest prime belongs to $[N^\gamma,N^{1/3}]$. In particular, throughout the fourth-root strip it belongs to $[N^{1/4},N^{1/3}]$. In a box group the first factor as a single prime and the remaining two as their Dirichlet convolution. The first factor belongs to the smallest bin. In tied bins exchanging the primes in that bin has no effect on the product. Divide each box's ordered multiplicity by the product of the factorials of its bin occupancies. This counts every product with distinct primes exactly once and preserves separability. Endpoints can be made half-open with singletons where necessary. At $\gamma=1/3$ the triple sequence is empty.

* Every integer containing a repeated prime $p\ge z$ is among $O(N\sum_{d\ge \lceil z\rceil}d^{-2})=O(N/z)$ integers. This includes $p_1=p_2,\ p_2=p_3$, and prime cubes. Each such $m\le N-z$ contributes to the selected residue for at most $\tau(N-m)\ll_\epsilon N^\epsilon$ moduli, and to its means with total weight $O(\sum_{d\le D}1/\varphi(d))=O(\log N)$. Multiplicity is bounded in terms of $k$. With $\epsilon<\gamma$ this costs $o(N L_N^{-A})$ for every fixed $A$.
* The prefix, and all the boxes crossing either product boundary together, have total summed discrepancy $O_k((N L_N^{-H}+N L_N^{-K}+1)\log N+D)$. Indeed on a strip of length $h$ the progression count is bounded by $k!(h/d+1)$, and the mass for the mean by $O_k(h+1)$. Only a bounded number of strips is involved. Choose $H,K$ for the requested saving. The change at $N-z$ is thus covered with the true endpoint.
* On a retained box let $M$ be the single-prime scale and $Q$ the two-factor scale. Each support fits one dyadic interval (the relative mesh may be refined); $x=MQ\gg N/L_N^H$, and $x^\epsilon\ll M,Q\ll x^{1-\epsilon}$ for a suitable fixed $\epsilon>0$. The two-prime coefficient is divisor bounded. Put the **single prime** in the Siegel–Walfisz slot of Claim 2.6. For small log-power moduli its discrepancy is the difference of the usual endpoint estimates for primes. A further coprimality condition with $r_0$ removes at most $\omega(r_0)$ primes, allowed by the divisor weight in that claim. For moduli above a sufficiently large log power, use $M/d+1$ for the residue and $M/\varphi(d)$ for the mean. These bounds give the required arbitrary log saving at polynomial scale. Apply Theorem 2.8 with exponent strictly between $\vartheta'$ and $1/2$. Its bound at scale $x$ permits $D$; its reduced mean equals the ordinary box mass divided by $\varphi(d)$ on $d\mid P(z)$, because every factor is coprime to $d$. Increase the log saving to pay for all $O_{k,K}(L_N^{k(K+1)})$ boxes.

This proves (5). For $k=2$, split off one prime from the ordered pair. For any fixed $k>3$, keep one prime in the same slot and group the remaining $k-1$ prime factors in the other coefficient. Refining relative widths to make that support dyadic costs only a fixed factor for fixed $k$. The multiplicity bound, collision estimate, power-sized scales, and log-power count of boxes remain valid. Consequently every finite sum of the relevant $b_k$ at fixed $\gamma$ has this limiting level. Stronger levels in the diagrams require the corresponding version of (5) for these sequences and the prime input when its lower bound is used.

### Linear sieve and its range

For $b_k$ sift its complement $N-m$. At a prime $p<z$ the sieve density is zero if $p\mid N$, and $1/(p-1)$ otherwise. For even $N$ the prime 2 belongs to the first case. Comparison with Mertens' product yields
$$
 V_N(z)=(1+o(1))e^{-\gamma_E}\mathfrak S(N)/\log z .
$$
The missing Euler factors at $p\ge z$ contribute $1+o(1)$ uniformly: the ordinary twin-factor tail is $O(1/z)$, and the omitted primes dividing $N$ have reciprocal sum $O(L_N/(z\log z))$. The dimension-one product bound on subintervals is uniform since omitting primes dividing $N$ decreases the inverse product. Use the upper and lower linear sieves with (5); pre-sieving up to a fixed parameter first makes the product-condition error arbitrarily small, with only a fixed multiplier in the distribution level. Then let that parameter tend to infinity after taking $N\to\infty$. At a limiting level take each slightly smaller fixed exponent before using continuity. [Iwaniec, *Rosser's sieve*](https://doi.org/10.4064/aa-36-2-171-202) · [Bordignon–Johnston–Starichkova, Theorem 6 and §2.1](https://arxiv.org/pdf/2207.09452#page=5)

With $s_0=\vartheta/\gamma$, write $c=e^{-\gamma_E}F(s_0)/\gamma$, $\ell=e^{-\gamma_E}f(s_0)/\gamma$ for the dimension-one upper and lower multipliers. In units of $W_N$,
$$
      rb_k/W_N\le cI_k+o(1),\qquad ar/W_N\ge\ell-o(1).              \tag{6}
$$
In $1\le s_0\le3$, $c=2/\vartheta$. The lower multiplier vanishes for $s_0\le2$, and equals $(2/\vartheta)\log(s_0-1)$ for $2\le s_0\le4$. In particular on $1/4\le\gamma\le1/3$ at limiting BV, $c=4$ and
$$
  rb_3\le(4I_3+o(1))W_N,\qquad rb_2\le(4I_2+o(1))W_N.
$$
Thus $3rr+ss\ge(16I_2+32I_3+\eta)W_N$ gives two primes at each sufficiently large even target satisfying the inequality. The constants are upper-sieve consequences of (5). The distribution theorem alone does not estimate $rr$ or $ss$ pointwise.

### The exact three-class cone

This projection also applies below the fourth root. Write the symmetric pair table as
$$
 \begin{array}{c|ccc}
       &a&E&O\\\hline
 a&x&y&t\\ E&y&v&j\\ O&t&j&w
 \end{array}
$$
with nonnegative entries. Then $H=y+j$, $K=x+v+2t+w$. Given $ar\ge L,\ rE\le U,\ rO\le V$, the least possible $aa$ over *real* feasible tables is
$$
 \boxed{X_0=\max\{0,\ K+H-U-2V,\ L-H-V,\ 2L-2H-K\}.}              \tag{7}
$$
In particular the prime lower row loses one odd-composite budget $V$. Transplanting $aa\ge L-H$ from the cube-root regime would miss this cost.

**Proof.** A feasible table can be replaced at the same $x$ by $j=w=0,\ y=H,\ t'=t+w/2,\ v'=v$. This keeps $H,K,rE$ fixed, increases $ar$, and decreases $rO$. For given $x$ the feasible interval for the new $t$ is
$$
 \max\{0,(K-x-U+H)/2,L-H-x\}
        \ \le t\le\ \min\{V,(K-x)/2\}.
$$
Comparing every lower and upper endpoint gives $H\ge0,\ U\ge H,\ V\ge0,\ X_0\le x\le K$. Conversely choose $x=X_0$, take $t$ at the **left** endpoint, and put $v=K-x-2t$. This realizes all constraints and supplies the minimizing table. Formula (7) concerns only these measurements. Retaining other measured pair terms can give stronger results.

### Fourth-root strip, including both endpoint limits

Here $1/4\le\gamma\le1/3$. Write $I=I_2,\ J_3=I_3$, $C=1+J_3$, and $e=I$. Integration over the sorted middle exponent gives
$$
 I=\log((1-\gamma)/\gamma),\qquad
 J_3=\int_\gamma^{1/3}\frac{\log((1-2a)/a)}{a(1-a)}\,da
     =\int_1^{1/\gamma-2}\frac{\log h}{1+h}\,dh .
$$
For $h_0=1/\gamma-2$, the last integral is
$\log h_0\log(1+h_0)+\operatorname{Li}_2(-h_0)+\pi^2/12$.
Its derivative in $h_0$ and its value at 1 verify the expression. Both functions decrease with $\gamma$, with $J_3(1/3)=0$. Evaluating the exact endpoint formulas therefore also gives enclosures on every subinterval.

In the rough model
$$
 rr/W_N=(C+e)^2,\quad ss/W_N=(C-e)^2,\quad H/W_N=Ce,\quad K/W_N=C^2+e^2.
$$
The upper-only inequality from the question,
$$
 3(1+I+J_3)^2+(1-I+J_3)^2>\frac8\vartheta(I+2J_3),
$$
holds exactly when
$$
  \vartheta>\vartheta_*(\gamma)=\frac{2(I+2J_3)}{C^2+Ce+e^2}.       \tag{8}
$$
On the *entire* closed strip, $1/2<\vartheta_*<3\gamma$. Thus the zero of the upper row lies inside its simple $s_0<3$ branch. For $\vartheta>3\gamma$, $s_0F(s_0)$ is no longer constant. Any such level permits an intermediate level strictly between $\vartheta_*$ and $3\gamma$, preserving strictly positive model room. One must use (6) for the numerical margin at the larger level itself.

**Coupled critical level.** Let $B=\vartheta_*(\gamma)$ and
$$
   D(\gamma)=\log(B/\gamma-1)-J_3-\tfrac12 BCe .
$$
There is one zero $\gamma_s\in(0.2817128520128204,0.2817128520128205)$. The strict condition from the full LP is $\vartheta>\vartheta_{\rm LP}(\gamma)$, where

* for $1/4\le\gamma<\gamma_s$, $\vartheta_{\rm LP}$ is the unique $\vartheta\in(2\gamma,B)$ with $\log(\vartheta/\gamma-1)=J_3+\vartheta Ce/2$;
* for $\gamma_s\le\gamma\le1/3$, $\vartheta_{\rm LP}=B$. Both rows reach zero at the switch.

To prove this, on $s_0\le3$ substitute $U=2e/\vartheta,\ V=2J_3/\vartheta,\ L=\ell$ in (7), using normalized units. The third nontrivial row $2\ell-(C+e)^2$ is nonpositive throughout, as proved below. While $\vartheta\le2\gamma$ the prime lower row is nonpositive as well. Above activation it has sign $\log(\vartheta/\gamma-1)-J_3-\vartheta Ce/2$. This expression increases strictly up to $B$, since $1/(\vartheta-\gamma)>Ce/2$ there (already $Ce<1.27,\ \vartheta-\gamma<1$). Its value at $2\gamma$ is negative. For $B\le2\gamma$, $D<0$ directly. Thus the sign of $D$ decides which row reaches zero first.

The lab proves the assertions on the continuum with 768 closed rational boxes. On each box it encloses $I,J_3$ by endpoint monotonicity and evaluates (8) by Arb ball arithmetic. The tests certify $1/2<B<3\gamma$ everywhere, $D>0$ on $[1/4,0.27]$, $D'<0$ on $[0.27,0.29]$, and $D<0$ on $[0.29,1/3]$. The derivative uses $I'=-1/[\gamma(1-\gamma)]$, $J_3'=I'\log((1-2\gamma)/\gamma)$ and the quotient rule in (8). Strict sign bisection isolates the zero. The table rounds representative values to nine decimal places. The JSON gives outward endpoints.

| $\gamma$ | $I_2$ | $I_3$ | $\vartheta_*$, upper row | $\vartheta_{\rm LP}$, both bounds |
|---|---:|---:|---:|---:|
| $1/4$ | 1.098612289 | 0.147220677 | 0.736400131 | 0.700349909 |
| $0.26$ | 1.045968555 | 0.112828075 | 0.727386760 | 0.696545920 |
| $0.27$ | 0.994622575 | 0.083399217 | 0.716793533 | 0.697317081 |
| $0.28$ | 0.944461609 | 0.058689860 | 0.704904513 | 0.701698603 |
| $0.29$ | 0.895384047 | 0.038499317 | 0.692075214 | 0.692075214 |
| $0.30$ | 0.847297860 | 0.022666152 | 0.678738447 | 0.678738447 |
| $0.32$ | 0.753771802 | 0.003604282 | 0.652674823 | 0.652674823 |
| $1/3$ | 0.693147181 | 0 | 0.637787190 | 0.637787190 |

In particular limiting BV alone gives no strictly positive *model LP margin* anywhere in the fourth-root strip. There is still an unconditional sufficient test at an actual target via (1) and (6).

### Below the fourth root, with all orders and the full sieve functions

For $u=1/\gamma\ge1$, define $I_k^\#(u)=I_k(1/u)$,
$$
 C(u)=1+I_3^\#(u)+I_5^\#(u)+\cdots,\qquad
 e(u)=I_2^\#(u)+I_4^\#(u)+\cdots,\qquad k(u)=C(u)+e(u).
$$
Only finitely many terms occur at each $u$. In the following model $H=Ce,\ K=C^2+e^2,\ rr=k^2$ in units of $W_N$. The odd-composite coefficient is $C-1$.

Differentiating the sorted simplex at its smallest factor gives
$$
 (I_j^\#)'(u)=I_{j-1}^\#(u-1)/(u-1),\qquad u>j,\quad j\ge2 .
$$
Indeed, fixing $\alpha_1=\gamma$ rescales the other exponents by $1-\gamma$ with lower cutoff $\gamma/(1-\gamma)$; the boundary density supplies $1/[\gamma(1-\gamma)]$, and $d\gamma/du=-1/u^2$. Thus $C=1,\ e=0$ on $[1,2]$; for $u>2$, $C'=e(u-1)/(u-1),\ e'=C(u-1)/(u-1)$. By the sieve differential equations and uniqueness by consecutive unit intervals,
$$
 C(s_0)=\frac{s_0F(s_0)}{2e^{\gamma_E}},\qquad
 e(s_0)=\frac{s_0f(s_0)}{2e^{\gamma_E}},\qquad
 c=\frac{2C(\vartheta u)}{\vartheta},\quad \ell=\frac{2e(\vartheta u)}{\vartheta}.   \tag{9}
$$
In particular the correct upper costs are $U=c\,e(u)$, $V=c(C(u)-1)$. Extending $U=2I_2/\vartheta,\ V=2I_3/\vartheta$ past the fourth root would lose higher orders, and extending $c=2/\vartheta$ past $\vartheta u=3$ would lose the sieve correction.

The exact real model LP test for *any* $u>2,\ 1/2\le\vartheta\le1$ is $\max(X,Y)>0$, where
$$
   X=C^2+Ce+e^2-c[e+2(C-1)],\qquad
   Y=\ell-Ce-c(C-1).                                                \tag{10}
$$
To see feasibility as well as sharpness, $D_0=C-e$ is positive. In fact $d(v)=D_0(v+1)$ equals 1 on $[0,1]$ and satisfies $v d'(v)=-d(v-1)$ for $v>1$. Integration gives $v d(v)=\int_{v-1}^v d(t)\,dt$ there. A first zero is impossible, so also $D_0$ is nonincreasing. The standard linear sieve has $F$ decreasing, $f$ increasing (strictly on the active branches); this follows also from the nonnegative decreasing integral summands for $F-1,1-f$. Thus for $\vartheta\le1$, $c\ge2C(u)\ge k$ and $\ell\le2e(u)\le k$. The model table $(x,y,t,v,j,w)=(1,e,C-1,e^2,e(C-1),(C-1)^2)$ is feasible. Also $2\ell-k^2\le4e-(1+e)^2\le0$, which removes the last row of (7). This proves (10) and the fourth-strip use of that reduction. [Linear-sieve equations and integral representation, §2, equations (8), (13)–(17)](https://arxiv.org/pdf/2207.09452#page=6)

Individual upper budgets for every product order give the same real cone minimum with these measurements. Split an even-composite row among its orders in proportion to their mass coefficients, and do the same for odd composites. Split both indices independently to retain symmetry. Each new marginal respects its individual upper budget, while all measured aggregate totals and the prime-pair count stay fixed. Omit any group of zero mass, whose budget is zero.

**Full lower-cutoff diagram.** Let $u_0$ solve
$$
  e(u)(2-C(u))-2C(u)(C(u)-1)=0,\qquad 4<u<19/4.
$$
Then $u_0=4.726809193588112\ldots$, or $1/u_0=0.2115592060192516\ldots$.

| Cutoff | Exact positive-margin phase at common level $1/2\le\vartheta\le1$ |
|---|---|
| $0<\gamma\le1/u_0$ | Neither row has strict room, even at limiting level one. |
| $1/u_0<\gamma<1/4$ | Strict room exactly above the unique solution of $Y(1/\gamma,\vartheta)=0$ in $(1/2,1)$, using (9). |
| $\gamma=1/4$ | Use the continuous endpoint above, $\vartheta_{\rm LP}=0.7003499086364092\ldots$. |

**Proof.** At $\vartheta=1$, $Y_1=e(2-C)-2C(C-1)$, and $Y_1-X_1=(C-e)(k-2)>0$ for $u\ge4$. Both $X,Y$ are nondecreasing in $\vartheta$ by the sieve functions, and $Y$ is strictly increasing on its active branch. For $u\ge4$, $Y_1'=e'(2-C)-C'(e+4C-2)<0$. Indeed $e'/C'=C(u-1)/e(u-1)\le1/\log2<2$, since $C-e$ decreases and $e$ increases from $u-1=3$ onwards. Also $C\ge1,\ e\ge\log3>1$. Ball arithmetic gives $Y_1(4)>0>Y_1(19/4)$ and brackets the unique zero. This proves impossibility *in the stated model LP* for every $u\ge u_0$, including $u$ where arbitrarily many product orders must be counted.

At unconditional $\vartheta=1/2$, the prime lower coefficient **is positive for every $u>4$**. For $4\le u\le19/4$, $c=4,\ \ell=4\log(u/2-1)$. Bounding the positive terms of $X$ at $19/4$ and its subtracted masses at 4 gives $X<-0.2377$. Bounding the first term of $Y$ at $19/4$ and its subtracted terms at 4 gives $Y<-0.5754$. Beyond $19/4$ the level-one exclusion applies. Thus the active prime lower sieve alone leaves the minimum $aa=0$ feasible throughout this range at BV.

Finally, to identify the winning row for *every* $4\le u\le19/4$, the lab covers that interval with 90 closed dyadic subintervals (successive bisections of $[4,19/4]$). It bounds both increasing masses at the endpoints. On 11 cells $X(1)<0$ uniformly. On each of the other 79 cells one rational level $t$ satisfies $X(t)<0<Y(t)$ uniformly. Monotonicity in the level proves that $X$ cannot turn positive first. On $[4,19/4]$, $C=1+I_3^\#,\ e=\log(u-1)+I_4^\#$. The repeated integral for the fourth-order term reduces to
$$
 I_4^\#(u)=\int_0^{u-4}\frac{\log(1+t)}{2+t}\log\frac{u-1}{3+t}\,dt .
$$
Swapping the two integrals in $\int_4^u I_3^\#(v-1)\,dv/(v-1)$ gives this formula. Arb integrates it with analytic branch checks. These bounds and continuity prove the phase table. For example, the critical levels at $\gamma=0.24,0.23,0.22,0.2125$ are respectively $0.7103420642,\ 0.7308417273,\ 0.7793601407,\ 0.9173906136$ to ten decimal places. Values above $1/2$ carry the additional distribution hypothesis. Zero model margin says nothing about the nonexistence of true prime pairs.

## AD3.4. Reproduction and scope of verification

The exact-count lab uses an Eratosthenes least-prime table and the recursion $\Omega(n)=1+\Omega(n/\operatorname{lpf}(n))$. A bit mask for each support and its reversed mask count ordered reflected intersections. The signed convolution is counted independently from the positive and negative sign masks. There are 53,747 exact identity tests for even and odd $8\le N\le4096$. The counts by successive cutoff bands, from smallest to largest, are 11,960; 7,948; 19,080; and 14,759. At $z=2$ a tested window contains order 11. The integer LP tests exhaust the feasible interval on 22,032 rational-bound instances, of which 20,808 require rounding.

For each of five exponents the lab additionally counts every even $8\le N\le200000$, with 99,997 targets per profile. Integer power comparisons give the exact ceiling cutoff. A separate divisibility-by-prime-powers sieve and a direct sum over $m,N-m$ recompute all nine counts at five targets per exponent; one target per profile is 200,000. The ratio requested is $Q=(3rr+ss)/(4aa+4rb_2+8rb_3)$. All sample denominators are positive.

| $\gamma$ | Minimum $Q$ (first target) | Maximum $Q$ (first target) | Ratio of pooled counts |
|---|---|---|---|
| $1/5$ | $8/11$ (24) | $32/31$ (86) | $246170309/279233648$ |
| $1/4$ | $3/4$ (12) | 1 (8) | $475709916/493119707$ |
| $3/10$ | $13/15$ (36) | 1 (8) | $362077001/363453047$ |
| $1/3,\ 2/5$ | 1 (8) | 1 (8) | 1 |

On the fourth-root strip $Q=1-(8EO+4OO)/(4aa+4rb_2+8rb_3)$ at positive denominators. On the cubic strip it equals 1 identically. At $1/5$, $b_4$ is missing from this particular denominator, explaining why values above one are possible. The JSON also contains exact rational brackets for the means of individual ratios, row digests, and the 160-bit Arb certificates. All interval endpoints in the analytic JSON are rounded outwards. The computation regenerates the continuum sign proofs as well as the sample rows.

From the project root, with Python and python-flint 0.8.0, run:

~~~sh
export LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
systemd-run --user --scope -p MemoryMax=12G python3 tracks/wave10_1plus1_golden_rough_chowla/golden_rough_chowla_lab.py --verify
cd lean/GoldenRoughChowla1Plus1
systemd-run --user --scope -p MemoryMax=12G lake build
systemd-run --user --scope -p MemoryMax=12G lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G lake env leanchecker --fresh GoldenRoughChowla1Plus1
~~~

The lab's write mode regenerates the JSON. Its script metadata also pins the dependency for an isolated Python runtime. Lean 4.36.0 checks the actual factor-count partition, the exact finite correlations, the attaining LP witnesses, the algebraic separation and the exponential cut determining $\gamma_\phi$. The finite and eventual Goldbach implications extract two primes from the actual target data. The generalized BV and linear-sieve deductions are mathematical proofs in this manuscript. The Lean eventual bridge states the distribution estimate as a hypothesis; the measured finite bridge uses only the integer strict inequality, so irrational analytic parameters need no rounding there. The root, LP and empirical certificates give no all-target lower bound on $3rr+ss$. [Lean declarations and audit](../../lean/GoldenRoughChowla1Plus1/README.md) · [Verification lab](golden_rough_chowla_lab.py) · [Numerical certificates](results.json)
