# AO3 · Two Buchstab steps in moving-residue rough–Chowla duality

## 1. Bounds and prime-pair conclusion

Let $N$ tend to infinity through even integers. Fix $1/3\le g<1/2$ and put $z=\lceil N^g\rceil$. On $[z,N-z]$, let $a$ indicate primes, $r$ indicate integers with least prime factor at least $z$, and $s(n)=(-1)^{\Omega(n)}r(n)$. Let $b$ indicate the part of $r$ with exactly two prime factors counted with multiplicity. Extend all four functions by zero. Juxtaposition denotes ordered additive convolution at $N$. Use the normalization
$$
 W_N=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
 \prod_{p\mid N,\ p>2}\frac{p-1}{p-2}\frac{N}{\log^2N},\qquad
 I(g)=\log\frac{1-g}{g},\qquad K(g)=1+I(g)+I(g)^2.
$$

**Theorems 1A and 1B.** For the explicit upper coefficients $C$ in §§2–6,
$$
 rb\le (U_C(g)+o(1))W_N,\qquad
 U_C(g)=\int_g^{1/2}\frac{C(\alpha)}{\alpha(1-\alpha)}\,d\alpha .
 \tag{1}
$$
The error is uniform over even targets for each fixed $g$. The function $M_C=K-U_C$ has exactly one zero on the cubic strip. The root intervals below are open and have rational width exactly $10^{-13}$. They enclose zeros of specified rounded profiles.

| Distribution input | Root | Benchmark | Certified lower bound for the margin |
|---|---|---:|---:|
| 1A · published inputs | $(0.3741244892013,\ 0.3741244892014)$ | $3/8$ | $0.00539046209368379$ |
| Published inputs, uniform row alone | $(0.3749423346495,\ 0.3749423346496)$ | $3/8$ | $0.00035574547088304$ |
| 1B · including Lichtman v1 | $(0.3695484720516,\ 0.3695484720517)$ | $37/100$ | $0.00261367122654544$ |

The uniform row already crosses $3/8$ using AM3's short-input lemma exactly in its stated range. The stronger first row also uses the direct two-slot deduction in §2. “Published inputs” refers to the external analytic theorems. The combinations of those theorems in AM3 and here are deductions.

**Theorem 2 (individual target).** At $g=3/8$ take $e=10^{-4}$. At $g=37/100$ take $e=10^{-3}$. Every sufficiently large even target with
$$
                 3rr+ss\ \ge\ 4(K(g)-e)W_N                         \tag{2}
$$
has primes $p,q\ge z$ satisfying $p+q=N$. The first case uses the published profile and the second uses v1. Indeed $N\le z^3$, and all nonzero summands have arguments strictly below $N$. Therefore $r=a+b$, $s=-a+b$, and $4aa=3rr+ss-4rb$. In both rows $M_C(g)>2e$. Apply (1) with remainder at most $eW_N$. The arithmetic condition (2) concerns the **same** $N,z$ as the upper bound. Establishing (2) for every sufficiently large even $N$ remains open.

The semiprimes in $rb$ occur only in the subtracted term. The prime-extraction theorems conclude $\exists p\,q:\mathbb N,\ \mathrm{Nat.Prime}(p)\land\mathrm{Nat.Prime}(q)\land p+q=N$. [Finite kernel proof](../../lean/Sub38PubSub370RoughChowla1Plus1/Sub38PubSub370RoughChowla1Plus1/Conclusion.lean)

## 2. Which distribution levels apply

Write $m=p_1p_2\asymp x$, $p_1\le p_2$, $\alpha=\log p_1/\log m$. AM3 §§1,3–4 supply prime-product box localization, coprime Siegel–Walfisz input, the even moving shift $N\ll x\log^H x$, and the ordinary dimension-one sieve. In a primitive class its local density is $1/(p-1)$ for sieving primes away from $N$. Removing primes dividing $N$ from polynomial-size slots costs $o(1)$ in reciprocal mass. The small preliminary sieve restores the factor of $W_N$. Diagonal input squares and nonprimitive inputs cost $o(W_N)$. The ordered smaller input prime gives the measure $d\alpha/[\alpha(1-\alpha)]$. All levels below are limiting exponents with strict reservations before taking $x\to\infty$. [AM3, §§1–4](../wave19_1plus1_sub370_rough_chowla/THEOREMS.md)

Put $k=7/32$, $v=2t-1$. For an input of short exponent $n\le1/3$ obtained by AM3's decomposition, use the three modulus capacities $(n,b,t-n-b)$. The allowed upper endpoint for the middle exponent is
$$
 u_P(t)=\min\left(2-3t,\frac{2-(2+2k)t}{3+k}\right),\qquad
 u_V(t)=\min\left(\frac{2-k-2t}{3},\frac{2-(2+2k)t}{3-4k}\right).
 \tag{3}
$$
The test is $v\le b\le u$, with nonnegative remaining capacities. In AM3 (3), the published spectral term at these exponents is $k(2t+b)+2t+3b$. The diagonal and the other spectral comparison give $2t-b\le1$ and $3t+b\le2$. The v1 test is the specialization of Proposition 5.2 to a moving residue of size $x^{1+o(1)}$. [Assing–Blomer–Li, Theorem 2.3](https://arxiv.org/pdf/2005.13915#page=4) · [Lichtman v1, Propositions 5.2 and 6.5](https://arxiv.org/pdf/2309.08522v1#page=20)

The published base is $t_P=27/49$. Here $v=5/49, u_P=10/49$, and the spectral arm implies $2(2t-1)\le u_P(t)\Longrightarrow t\le27/49$. For the v1 base use $t_V=249/448$, as in AM3. For either base, a decreasing square-prefix sieve vector up to cutoff $1/5$ packs by freezing its largest entry when that entry reaches $v$. Otherwise use the initial middle bin $v$. At its first overflow after the first bin also fails, freeze the new contents in $[v,2v]$ and use the square-prefix inequality to finish in two bins. A prescribed largest pin up to $1/5$ obeys the first square test, and the quotient supplies all subsequent tests. We start the actual first sieve at $b_0=0.086$ for both profiles. An improved base alone does not transfer the entire difference of $2/t$ to the final budget, since the one-pin subtraction also depends on $t$.

**Audit of direct published rows.** The dense-divisibility Type I/II rows in AM3 §2 have ceilings at most $17/32$. The Maynard III convenient-divisor interval implies $t\le9/17$. Both ceilings lie below $27/49$. Setting the middle slot to zero in AM3 (3) also forces $t\le1/2$, since $v_1\le n$ and $2n+2v_3\le1$. Substituting the original prime $n=\alpha$ into the *statement* of Lemma 3.1 would violate its short-input range at our benchmarks. The useful direct assignment instead sets the **last** slot to zero and requires a separate length check.

For the latter check, take $Y=x^\alpha$ occupied by the original smaller prime, $M\asymp x/Y$, $Q=x^{\alpha-\eta}$, $S=x^{t-\alpha+\eta}$, $R=1$. We claim the direct ordinary two-factorable level up to
$$
 B_P(\alpha)=\min\left(1-\alpha,\ \frac{2+(3+k)\alpha}{5+3k},
                         \ \frac{2+\alpha}{4}\right)
 \tag{4}
$$
on the part used here, $1/3\le\alpha\le1/2,\ 27/49\le t\le3/5$. To see this, take strict room in (4) first. The short factor is already a prime block, hence is rough and satisfies coprime Siegel–Walfisz. No Heath–Brown decomposition is needed for this direct application. In the moving-shift reduction of AM3 §3, the small smooth part has length $d=x^{o(1)}$. The divisor truncation, removal of the finitely many input indices dividing the shift, and the reciprocity phase estimates use $Y M\asymp x$, $Y\gg x^c$ and $N\ll x\log^H x$. They have the same bounds for this prime block.

Here are the size conditions at the steps where the short-input cutoff could matter. In Maynard II Proposition 6.8, $Y/(Qd)\gg x^{\eta/2}$ and $M\gg x^{1/2-o(1)}$. Its first frequency length is $O(x^{t+\alpha-1+o(1)})<1$. In Maynard I Lemma 14.5 the product $QdR'\le x^{t+o(1)}<x^{2/3}$, and $Qd(R')^2\le x^{2t-\alpha+O(\eta)+o(1)}<Mx^{1-\epsilon}$, where $R'\le S$ is the rough product before unfolding. The reciprocity phase has size at most a fixed power of $\log x$, exactly as in AM3. In the opened square of Maynard II Lemma 8.1 the lengths are $H_0\ll x^{o(1)}QS^2/M, F_0\ll Y/Q, B\ll Y, C\ll YS, Z\asymp S^2, U_0\ll x^{o(1)}YS^3/M$. The diagonal condition $Y^2S<x^{1-\epsilon}$ follows from $t+\alpha<1$. It gives $H_0<S$ and $U_0\ll S^2$. Also $C\ll BZ$ at the full lengths. Thus the same coefficient-norm and ABL estimates of AM3 §3 apply at actual dyadic lengths, with the residue outside the coefficient index. Cancelling as in that proof gives its two spectral tests. At $v_1=\alpha,v_2=t-\alpha,v_3=0$ these read
$$
   k(3t-\alpha)+5t-3\alpha\le2,\qquad 4t-\alpha\le2 .
$$
Here $3t-\alpha>1$. These and the diagonal give (4). All changes in the forms on replacing $v_1$ by $\alpha-\eta$ are $O(\eta)$, absorbed by the preceding strict room. This proves the direct row by the published estimates with the large-residue argument. The directly gained interval is exactly $17/49<\alpha<22/49$. The highest level in (4) is $167/284$, attained in the closure at $\alpha=117/284$. [Maynard II, Proposition 6.8 and proof of Lemma 8.1](https://arxiv.org/pdf/2006.07088#page=10) · [Maynard I, Lemma 14.5](https://arxiv.org/pdf/2006.06572#page=52) · [AM3, Lemma 3.1, including the uniform-in-shift reduction and spectral comparison](../wave19_1plus1_sub370_rough_chowla/THEOREMS.md)

For v1 the direct base is $B_V(\alpha)=\min(1-\alpha,(2-k+3\alpha)/5)$. On any direct row, a pin up to $1/5$ fits the first bin. Split its quotient in the two remaining capacities. Two pins $q\ge r$ can be placed successively if $2q\le t, q+2r\le t$. These are statements about exponent capacities. In the rest of the paper $q,r$ in integrals denote the **exponents** of the two prescribed primes. The counting functions in §1 retain their original notation. [Lichtman v1, Proposition 5.2](https://arxiv.org/pdf/2309.08522v1#page=20)

## 3. The two exact Buchstab comparisons

Write $F_0=e^{-\gamma_E}F, f_0=e^{-\gamma_E}f$ for the dimension-one upper and lower functions. A total level $t$ with prescribed exponents of sum $a$ gives coefficients $F_0((t-a)/y)/y$ and $f_0((t-a)/y)/y$ at cutoff $x^y$. The reciprocal weight of a pin is $dq/q$. Let $\theta(q)$ be the largest level satisfying (3) with $b=q$ in the indicated profile. Equivalently, use the minimum of the three linear arms
$$
 \theta_P(q)=\min((1+q)/2,(2-(3+k)q)/(2+2k),(2-q)/3),
\quad
 \theta_V(q)=\min((1+q)/2,(2-k-3q)/2,(2-(3-4k)q)/(2+2k)).
$$
On the active one-pin ranges the last arm is redundant by linear interpolation between the endpoints and the joint of the first two arms. Put $\tau=\max(t,\theta(q))$, using the middle assignment only when it improves the base. All targets in the cubic strip have a cutoff above $x^{1/5}$, so sifting the complement to $x^{1/5}$ gives an upper bound. For $t\le3/5$ the upper coefficient at that cutoff is $5F_0(5t)=2/t$. The first Buchstab subtraction, cancelling its common-level term by the delay equation, gives the AM3 coefficient $2/t-A$. Here
$$
 A=\int_L^{1/5}\! [f_0(\tau/q-1)-f_0(t/q-1)]\,dq/q^2 .
$$
Use $L=1/9$ for published rows and $L=b_0$ for v1. The omitted published difference below $1/9$ is nonnegative. The cancellation of the baseline starts at $b_0$ in both cases. In particular, postponing the integral for $A$ does not postpone the small-pin improvement below.

For $0.086\le q\le0.164$ take $c=\min(q,0.092)$ for the published row or $c=\min(q,0.096)$ for v1. Lower the first quotient cutoff from $q$ to $c$ and subtract the double upper coefficients over $c\le r<q$. The reference lower level is $\tau-q$. Its upper descendant at $r$ has residual level $\tau-q-r$. If $\theta(q)$ is used, put $q$ in the middle and $r$ in the larger peripheral bin. Here $2r\le\tau-q$. At a direct row $q+2r\le t$. At a uniform row the ordered prepended pins pass their square tests. Thus *all* terms admit the reference before any positive credit is taken. Since $\tau\ge3q$ here, the identity
$$
 \frac{f_0((\tau-q)/c)}{c}
 -\int_c^q\frac{F_0((\tau-q-r)/r)}{r}\frac{dr}{r}
 =\frac{f_0((\tau-q)/q)}{q}
 \tag{5}
$$
holds. For $c=q$ the inner integral vanishes. Improve the first lower at cutoff $c$ to a tested level $T_1>\tau$ where available. Independently improve each subtracted double upper by selecting a tested total level $T_2$ and a cutoff $y\le r$. The gain on the second term of (5) is
$$
 \left[\frac{F_0((\tau-q-r)/r)}r-
       \frac{F_0((T_2-q-r)/y)}y\right]_+\frac{dr}{r}\frac{dq}{q}.       \tag{6}
$$
Sifting to a smaller $y$ gives an upper bound on the double population. This choice admits a stronger total level on many cells. Formula (6) charges its actual upper function at $y$, including the loss whenever the argument exceeds 3.

For the rest of the proposed v1 one-pin interval, $.164\le q\le.190$, (3) gives $\theta_V(q)=(1+q)/2$. For example the level $\min(.585,(1+l)/2)$ is valid throughout each $[l,l+.002]$ with $l=.164,.166,\ldots,.188$ at the same subcutoff. Freeze $q$ in the middle and split its quotient. The first subtraction already uses at least this level. In particular from $q=.170$ onward even the highest proposed one-pin level $.585$ adds zero over the reference on this interval.

The proof applies the sieve estimates separately on fixed logarithmic boxes in the two pins and the unpinned vector. The capacity assignments can depend on these boxes and the short-input length. Bin endpoints can be inflated after reserving a strict power gap. More explicitly, scale the nominal support level, exponents, and bin capacities by $1-O(\epsilon)$ together, use first capacity $Yx^{-\eta}$, and let $\eta$ and the bin inflation be small relative to $\epsilon$. The projected inequalities with right side 1 or 2 acquire strict room because the fixed spectral shift contribution is at most $k$. Equivalently contract all pin and cutoff ranges by the same factor, first taking the exponent limits from inside. Continuity and dominated convergence recover the displayed integrals. For this rescaling the decomposed-input bound $n\le1/3+O(\rho)$ needs a little room in the tested peripheral range. The cover in §4 reaches $334/1000>1/3$, which supplies it for all sufficiently small reservations. For a direct branch take a slightly smaller level at an interior input exponent. Boundary exponents of the finitely many direct rows have zero measure. The original prime boxes, squared-prime errors, small preliminary factor, and the successive large-$x$, sieve-accuracy and mesh limits are as in AM3 §§1,3–5.

## 4. Finite proof of support on the small-pin boxes

The certificate uses **ordinary** Iwaniec upper and lower vectors. In decreasing order their exponent prefixes satisfy $s_{j-1}+2p_j\le D$ at every index, where $D=T-\sum \mathrm{pins}$ is the residual exponent and $s_{j-1}$ is the preceding free sum. The stronger $s_{j-1}+3p_j\le D$ holds at odd free indices for an upper weight and at even free indices for a lower weight. The parity index starts after the prescribed pins. In the lower weights used for positive gain the first free exponent is at most $D/2$. Its square test holds even for a singleton lower vector. Each subsequent square test outside a cube index also follows from the preceding cube test and the decreasing order. These are the ordinary Rosser support restrictions on size-bin witnesses. Passing from a witness to upper bin endpoints costs the usual arbitrarily small inflation. The common small-modulus factor goes in the reserved slack. [Lichtman, ANT 19 (2025), ordinary support (3-5), the bin construction in §5 and Lemma 5.3](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=21) · [Iwaniec, *A new form of the error term in the linear sieve*](https://doi.org/10.4064/aa-37-1-307-320)

Use thousandths as integer units for this paragraph. Individual exponents are real inside the closed boxes. For a candidate $T$ let $V=2T-1000$, $U=\lfloor1000u(T/1000)\rfloor$, $w=U-V$. Take any first capacity $A\in[0,1000/3]$. Begin with the one or two prescribed pin boxes in the prefix. The following recursion proves support for **every** allowed decreasing continuation.

1. Pick an arbitrary subset of the prefix for the middle, with lower/upper sums $b_l,b_h$. If $V\le b_l\le b_h\le U$, freeze the actual sum. Divide the remaining prefix between the peripheries. If the sums of their upper endpoints are $l,h$, this assignment works on $l\le A\le T-b_h-h$. Taking the union over assignments permits different assignments for different $A$. Another sufficient test places the other prefix entries by their square inequalities at capacity sum $T-b_h$, provided $T-b_h\ge1000/3$. If these tests cover all $A$, the future square-prefix inequalities pack the entire tail into the two actual remaining capacities.
2. Test the case in which all later primes are at most $w$. In addition to the frozen assignments, permit $b_h\le V$ and start at middle capacity $V$. Use the same peripheral tests with $b_h$ replaced by $V$. For a future prime $p\le w$, try the first and the middle bin. If both fail, freeze the middle contents plus $p$. Its sum is in $(V,U]$. The first-bin failure and the current square-prefix test leave sufficient third-bin capacity. The subsequent tail splits in two. This argument includes an empty continuation. An uncovered first capacity rejects the candidate.
3. For the remaining case the next free prime exceeds $w$. Bound its exponent by the minimum of its ordering/cutoff bound and $(T-\sum\text{prefix lower endpoints})/k_j$, with $k_j=2$ or $3$ as above. Round this upper endpoint **up**, subdivide from $w$ in cells of width at most 4, and recurse on every nonempty cell. A depth limit of seven total prefix entries rejects unresolved candidates. Acceptance requires every branch to succeed. The earlier small-tail test covers the common boundary at $w$.

All interval endpoints used for the peripheral coverage are integers, so covering $1000/3$ from zero covers 334 as well. The independent Lean check uses one bit for each full closed interval $[i,i+1]$, $0\le i<334$. The extraction and the kernel numerical bounds are insensitive to the choice among multiple valid assignments.

There is also a direct candidate with *both* pins frozen in the middle. On a fine rectangle take
$$
 T=\min\{\theta(q_l+r_l),\theta(q_h+r_h)\},\qquad y=r .
$$
Concavity gives the middle inequalities on the whole rectangle. Require $T-q_h-r_h\ge1/3$ and an available base-or-higher $T$. Its interior has $T-q-r>1/3$. A compact interior subrectangle retains room for the small input-exponent reservations, and the discarded area tends to zero. Split the ordinary quotient vector in the two peripheries. The product of two ordered distinct primes has a unique factorization with those roles. In particular the composite middle weight is bounded, and is rough. When another slot contains a prescribed pin, grouping binned primes can cost a bounded multiplicity at fixed sieve accuracy. Cross-slot coincidences cost $O(x^{1-c+o(1)}+x^{3/5+o(1)})$ for a fixed polynomial pin cutoff $x^c$, by summing $x/d+1$ on square-divisible moduli. Bound the same-bin diagonal strip before shrinking the localization mesh. This supplies actual sums of product weights.

## 5. High pins and the obstruction above $1/5$

The joint and one-pin zero on the descending arm are respectively
$$
 (j_P,Q_P)=((2-2k)/(8+4k),\ 2/(9+7k)),\qquad
 (j_V,Q_V)=((1-k)/4,\ 19/96).
$$
On $j\le q\le Q$ the reference satisfies $\tau\ge3q$. Start the second comparison at $c=0.160$. For $r<q$ interchange the roles of the pins if $2q\le\theta(r)-r$ and $\theta(r)>\tau$. Put $r$ in the middle, $q$ in a peripheral bin, and split the quotient. On the credited rectangles both upper arguments are at most 3 and the saving in (6) is the difference of two reciprocals $2/(\tau-q-r)-2/(\theta(r)-q-r)$. The reference is available on the entire interval, including the discarded rectangles. These outer $q$ ranges are disjoint from §4.

For v1 there is also positive credit on $Q_V\le q\le h=Q_V+10^{-5}$, when the base row is at most $0.59$. Fix $c=0.190, t_q=\theta_V(q)$. Here $2<(t_q-q)/c<4$. The first lower at $c$ minus the integral of the reciprocal reference through $q$ is exactly
$$
 L_0=\frac{2}{t_q-q}\log\frac{t_q-2q}{q}.
$$
This continued expression is nonpositive. To bound its loss, set $s=3h-\theta_V(h),\ f=s/Q_V$. Use $-L_0\le2f/[(\theta_V(h)-h)(1-f)]$. Up to $r=(t_q-q)/2$ one can still place $q$ in the middle. Beyond that point use bilinear Bombieri–Vinogradov on the two-prime input at total level $1/2$. Its upper is at most 20, and the reference is at least 10, since $1/2-2h>1/10$ and the reference denominator there is at most $(\theta_V(Q_V)-Q_V)/2<1/5$. The extra loss is at most $10s/(2c)$. As usual one can reduce the inner sifting cutoff to the residual level if its argument would be below 1.

For the saving use seven strips $[i/1000,(i+1)/1000]$, $190\le i\le196$. Write their endpoints $l,r$ and $m=\min(\theta_V(l),\theta_V(r))$. Each satisfies $2h\le m-r$ and $r\le(\theta_V(h)-h)/2$. Both reciprocal denominators are at most $153/256-Q_V-l$. The saving is at least
$$
 \sum_i \frac{2(m-\theta_V(Q_V))(r-l)}{(153/256-Q_V-l)^2r}.
$$
Subtracting both losses gives an inner surplus $>0.00140$. The outer credit, rounded down, is $3561343129849/(5\cdot10^{19})$. The claimed saving uses the signs in (5) and charges the cost of the entire sliver.

**Exact upper envelope for the proposed tail.** The raw v1 exponent constraints imply $T\le L=153/256$ for every slot assignment. For example set $T=a+b+c$ with $a\le n$. The diagonal yields $2T-b\le1$. The first spectral test gives $k+2T+3b\le2$. Eliminating $b$ gives $8T\le5-k$. If $q\ge L/3=51/256$, then $q\ge (L-q)/2$. Even granting every first lower and double upper the common level $L$, (5) cancels the first lower upon reaching $r=(L-q)/2$. The remaining double upper is nonnegative. Starting at a later cutoff gives first lower zero already. Smaller lower levels, smaller upper levels, or reducing the second upper's cutoff cannot improve this optimistic comparison. Thus the stated ordinary two-step method has zero positive lower credit for $51/256\le q\le1/4$, including all of $[1/5,0.220]$. This bound concerns these sieve functions and the stated distribution polytope. The useful macroscopic two-dimensional gain comes mainly from smaller pins.

## 6. Rational quadrature and roots

For the one-pin integral put $u=1/q$ as in AM3 §7. On its active interval, the two arms and the reference give affine arguments $mu+c$ in $f_0$, all at most 4. Integrate using endpoint differences of $G(mu+c)/m$, where
$$
 G(s)=\int_2^{\max(2,s)}\frac{2\log(w-1)}{w}\,dw .
$$
Use the zero extension below 2. For $2<s\le4, v=(s-2)/s$, put $h_i=\sum_{j\le i,\ j\text{ odd}}1/j$. Substitution gives density $4\operatorname{atanh}(v)/(1-v)$. The 40-term sum $4\sum_{i=1}^{40}h_i v^{i+1}/(i+1)$ is a lower bound and adding $4v^{42}/(1-v)$ gives an upper bound. The lab rounds endpoints outwards at $10^{-20}$. For logarithms it uses 32 odd terms in $2\operatorname{atanh}(v)$ with upper error $2v^{65}/(65(1-v^2))$.

For a seed cell $[l,h]$ of width $1/2000$, take the certified $T_1$ of its containing width-$0.004$ pin box. Put $S=\lceil25(T_1-l)/\min(l,c_0)\rceil/25$, where $c_0=0.092$ or $0.096$. Use $(F_0(S-1)-f_0(S))/S$ as a lower derivative on the active argument interval in $[3,S]\subseteq[3,6]$. The delay equation and monotonicity justify this expression. We bound $F_0(S-1)$ below by $(2+G_{\rm lo}(S-2))/(S-1)$, and $f_0(S)$ above by $9/16>F_0(5)$. At $S\le5$ the upper bound can be decreased to $(2\log(S-1)+(S-4)_+^3/18)/S$, using the integrated delay equation. This avoids extrapolating the elementary formula for $f_0$ past 4. Round the nonnegative derivative bound down in $10^{-7}$ units, multiply by $(h-l)[T_1-\max(t_{\rm cap},\theta(h))]_+/(h\min(h,c_0)^2)$, and sum. [AM3, §7, delay bounds](../wave19_1plus1_sub370_rough_chowla/THEOREMS.md)

For the small double credit use full rectangles of widths $1/2000$ below the diagonal. Omit the diagonal triangles. Bound $\tau$ above by $t_* = \max(t_{\rm cap},\theta(q_h))$ on these increasing-arm cells. With $a_l=q_l+r_l, a_h=q_h+r_h$, a candidate has $T\ge t_*$, and cutoff at least $y_l=\min(r_l,d)$. For the merged candidate $y_l=r_l$. In (6) compare with the reference at $t_*$, which only decreases the available saving. The following rational lower bound is used whenever its positive part contributes:
$$
 \frac{2+G_{\rm lo}((t_*-a_h)/r_h-1)}{t_*-a_l}
 -\frac{2}{T-a_l}
 -\frac{G_{\rm hi}((T-a_l)/y_l-1)}{T-a_h}.                         \tag{7}
$$
Indeed $F_0(D/y)/y=(2+G(D/y-1))/D$ on $0<D/y\le5$ with the usual reciprocal upper for $D/y<1$. The reciprocal difference $2/(t_*-a)-2/(T-a)$ increases with $a$ because $T\ge t_*$. This is why the same lower corner occurs in both reciprocal terms. The other two terms use ordinary interval monotonicity. The two $G$ arguments are rounded outward to a $0.001$ mesh. Candidates with an upper argument for $G$ above 4 are discarded. Select the least candidate cost in the last two terms, discard it if its level is too small, and otherwise multiply the positive part of (7) by the rectangle area divided by $q_h r_h$. Each contribution is rounded down at $10^{-20}$. The high-pin mesh has width $1/4000$ on each axis and uses the reciprocal difference directly. All discarded cells contribute zero to the certified improvements.

The following rectangles show both uses of (7). The last column bounds the saving before multiplication by the reciprocal measure $dr\,dq/(rq)$. All decimals in the table are rational endpoints.

| Input and assignment | $q$ interval | $r$ interval | $T_2$ | Upper cutoff $y$ | Lower bound in (7) |
|---|---|---|---:|---:|---:|
| Published, reduced cutoff | $[.112,.1125]$ | $[.1115,.112]$ | $.568$ | $.106$ | $.12714$ |
| Published, both pins in the middle | $[.0945,.095]$ | $[.094,.0945]$ | $88963/156000$ | $r$ | $.02633$ |
| v1, reduced cutoff | $[.1335,.134]$ | $[.133,.1335]$ | $.584$ | $.102$ | $.33760$ |
| v1, both pins in the middle | $[.1035,.104]$ | $[.103,.1035]$ | $927/1600$ | $r$ | $.14939$ |

At the first cap, freezing both primes together supplies at least $0.00001421$ across 25 published rectangles and $0.00066512$ across 241 v1 rectangles. These amounts are included in the double credit. The kernel also checks 81 published and 142 v1 nonmerged choices of box, level and cutoff that contribute positive credit at some cap. [Packing witnesses](../../lean/Sub38PubSub370RoughChowla1Plus1/Sub38PubSub370RoughChowla1Plus1/PinBoxes.lean)

The uniform published row has base one-pin credit $0.15433838740084947867$, seed credit $0.00114015$, double credit $0.00419708$, and swapped high-pin credit $0.00220962$. Its rounded charge is $3.4677444$. The ten direct published rows are $t=i/1000$, even $570\le i\le588$. They take only their one-pin credit. The v1 grid consists of its uniform base and $i/1000$ for $556\le i\le597$. For the v1 seed and double calculations use the next cap in the explicit table, bounding $\tau$ from above. This only decreases the credited gain. Each charge is $2/t$ less the certified credits, rounded **up** in units of $10^{-7}$. Drop any direct row whose charge does not decrease the previously retained charge. The direct input windows from (4) and $B_V$ are nested, so the currently best retained row can be selected at each $\alpha$. This leaves 11 published rows and 26 v1 rows, including their respective bases. [All candidate charges, credit caps, seed staircases and endpoints](results.json)

On a constant piece $[a,b]$, its contribution to $U_C$ is $C[I(a)-I(b)]$. All coefficients satisfy $3\le C\le4$. Thus, away from row endpoints, $M'_C=(C-1-2I)/(g(1-g))>0$ since $I\le\log 2$. The integrated profile is continuous there and across row endpoints. The certified upper margin at each left endpoint and lower margin at each right endpoint, respectively, are

| Profile | Left upper bound | Right lower bound |
|---|---:|---:|
| Published staircase | $-0.0000000000004280097$ | $0.0000000000001863751$ |
| Published uniform | $-0.0000000000004130308$ | $0.0000000000002037968$ |
| v1 staircase | $-0.0000000000004519278$ | $0.0000000000001262340$ |

This proves the claimed root enclosures by strict monotonicity and the intermediate value theorem. [Rational generator and verifier](sub38pub_rough_chowla_lab.py)

## 7. Verification and scope

The lab computes the credits and both endpoint signs with rational arithmetic. Its verification mode rebuilds the expected data and compares every field with the saved result. The Lean package has an empty package list and uses Lean 4.36.0. Its kernel checks the prefix certificates, 1,301 interval samples of $G$, the 65 derivative bounds, the two-dimensional integer sums, the rounding of the retained charges, both benchmark gaps and all three root cuts. The root cuts use convergent rational polynomial approximations. The endpoint signs are also checked using bounds for rational tagged integrals. [Certificate ledger](../../lean/Sub38PubSub370RoughChowla1Plus1/Sub38PubSub370RoughChowla1Plus1/Ledger.lean) · [Root cuts and prime extraction](../../lean/Sub38PubSub370RoughChowla1Plus1/Sub38PubSub370RoughChowla1Plus1/Conclusion.lean)

Sections 2–5 give the analytic passage from the cited estimates to (1). The Lean prime-extraction statements accept a finite upper bound from (1), the score lower bound for that target, and a positive rational normalization. Both conclusions return two natural numbers satisfying the divisor definition of primality and adding to the target. The independent uniform-row theorem gives the same extraction at $3/8$. For every admissible tagged sample the kernel also proves benchmark margins above $0.005390462093683$ and $0.002613671226545$. [Divisor definition and equivalence](../../lean/Sub38PubSub370RoughChowla1Plus1/Sub38PubSub370RoughChowla1Plus1/Goldbach.lean) · [Axiom audit](../../lean/Sub38PubSub370RoughChowla1Plus1/VerifyAxioms.lean)

To transfer a real estimate to the rational statement, first arrange $rb\le(U+e/2)W_N$ in (1). Use arbitrarily fine rational tagged sums to approximate the finitely many logarithms, giving $U',K'$. Choose a positive rational $W'$ between $rb/(U'+e)$ and $(K-e)W_N/(K'-e)$. As the approximations improve, the lower endpoint stays strictly below $W_N$ and the upper endpoint tends to $W_N$. This supplies both finite hypotheses, even at equality in (2).

Run the first command in this track and the remaining three in the Lean package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B sub38pub_rough_chowla_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub38PubSub370RoughChowla1Plus1
~~~

All four commands passed. Lake completed 46 build jobs. The audit examined 1,457 declarations by their defining modules, including private and generated names, with the allowed dependencies `propext`, `Classical.choice` and `Quot.sound`. The fresh kernel replay exited with status 0.
