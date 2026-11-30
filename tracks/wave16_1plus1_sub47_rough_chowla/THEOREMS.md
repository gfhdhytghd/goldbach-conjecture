# AJ4. Moving-residue upper sieves for the ordered binary Goldbach correlations

For a product of two primes, sieve the complementary integer in the residue class of the even target. The following intervals isolate the zero of the rough–Chowla model margin for two explicit upper bounds. Each interval has width $10^{-13}$. The second bound uses a lower sieve after Buchstab's identity. The extracted representation in both cases has two genuine primes.

| Distribution input | AG2 model zero | AJ4 model zero, open interval |
|---|---:|---:|
| Published results alone | $(0.3995915010887,0.3995915010888)$ | **$(0.3965963733398,0.3965963733399)$** |
| Including Lichtman's moving-residue preprint, v1 | $(0.3784387898592,0.3784387898593)$ | **$(0.3712663518709,0.3712663518710)$** |

The second interval lies below $3/8$ and the unrestricted-$4/7$ comparison value $0.3775406687981\ldots$. The published bound improves on AG2 but gives a negative margin at $0.390$ and at $7/18$. Both distribution bounds are unconditional in the usual analytic sense. The lower bound for the measured correlation score at an individual target is a separate hypothesis. Its validity at every large even integer remains open. [AG2, original budgets and normalization](../wave13_1plus1_subgolden_rough_chowla/THEOREMS.md)

## 1. The statement at a target

Let $N$ be even, $z=\lceil N^\gamma\rceil$, and $J=[z,N-z]\cap\mathbb Z$. On $J$ let $a$ indicate primes, let $r$ indicate integers whose least prime factor is at least $z$, and put $s(m)=(-1)^{\Omega(m)}r(m)$. All three functions vanish outside $J$. Write $b_j$ for the indicators of the rough integers in $J$ with exactly $j$ prime factors, counted with multiplicity. Juxtaposition denotes ordered additive convolution at $N$. Set

$$
 W_N=2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right)
 \prod_{\substack{\ell\mid N\\\ell>2}}\frac{\ell-1}{\ell-2}
 \frac{N}{(\log N)^2},\qquad
 I=I(\gamma)=\log\frac{1-\gamma}{\gamma}.
$$

Products indexed by $\ell$ run over primes. When $N\le z^3$, every rough integer in $J$ has at most two factors, including at the endpoint $N=z^3$. Thus $r=a+b_2$, $s=-a+b_2$, and bilinearity gives

$$
 4aa=3rr+ss-4rb_2.                                                   \tag{1}
$$

Write $H=(rr-ss)/4$ and $K=(rr+ss)/2$. Then $(3rr+ss)/4=H+K$. The cubic model assigns $H/W_N=I$, $K/W_N=1+I^2$.

**Theorem 1.** Let $C$ be either of the explicit coefficients in §§2 and 5. For fixed $1/3\le\gamma<1/2$, uniformly over the even targets tending to infinity,

$$
 rb_2\le [U_C(\gamma)+o(1)]W_N,\quad
 U_C(\gamma)=\int_\gamma^{1/2}\frac{C(\alpha)}{\alpha(1-\alpha)}\,d\alpha .
                                                                    \tag{2}
$$

For each fixed $\eta>0$, every sufficiently large even $N$ satisfying $3rr+ss\ge(4U_C+\eta)W_N$ has primes $p,q$ with $p+q=N$. The unique zero of $M_C=1+I+I^2-U_C$ in the cubic strip lies in the corresponding interval in the table. In particular, at $\gamma=13/35$ the second budget gives $U_C<1.8020$ and $1+I+I^2>1.8028$. This leaves room for an upper-budget error and a lower-score error of $1/4000$ each. Equation (1) proves the extraction once (2) and the measured inequality are available.

Here is the normalization used in proving (2). Discard $m\le N/\log^H N$ at a cost at most $N/\log^H N$ in the count, with $H>3$. Write $m=p_1p_2$, $p_1\le p_2$, $m\asymp x$, $\alpha=\log p_1/\log m$ on the remaining dyadic boxes. In a product box let $X_0$ be its unshifted mass. At a squarefree modulus $d$ supported on primes below the input primes, with $(d,N)=1$, the reduced mean is $X_0/\varphi(d)$. An input prime dividing $N$ costs $O(N^{1-\gamma+o(1)})$ overall. Away from these inputs the complementary integer is coprime to every prime dividing $N$. We may omit those primes from all the sieve weights. For even $N$ the local density is $g_N(\ell)=1/(\ell-1)$ for $\ell\nmid N$ and zero otherwise. At a fixed power cutoff $y$, Mertens' formula gives

$$
 V_N(y)=\prod_{\ell<y}(1-g_N(\ell))=(1+o(1))\frac{e^{-\gamma_E}}{\log y}
 \frac{W_N(\log N)^2}{N}.
$$

The missing factors for $\ell\mid N,\ell\ge y$ have total reciprocal mass $O((\log N)/y)$. Partial summation using the prime number theorem on the original boxes gives $d\alpha/[\alpha(1-\alpha)\log m]$ at fixed product. Counting unordered factors of each semiprime gives one copy of $I$. Repeated prime inputs have total cost $O(N^{1-\gamma+o(1)})$. Relative-width subdivisions or boundary strips, as specified in §4, allow the original interval cuts and the replacement of $\log m$ by $\log N$. Take the limit in $N$ with fixed exponent mesh and strict power gaps before letting the mesh, gaps and sieve errors tend to zero.

## 2. Published profile from densely divisible moduli

Let a two-factorable sieve coefficient have nominal level $D=x^t$. Every $d$ in its support factors as $d=jk$ with $j\le R,\ k\le D/R$ for each $1\le R\le D$. Thus $dR/D\le j\le R$. More generally, if $D/d\le y$, then for $D<R\le yd$ take $j=d$. This proves that $d$ is $y$-densely divisible in Polymath's Definition 2.1, with the useful choice $y=D/d$. Iwaniec's weights give a bounded sum of such coefficients for each fixed accuracy. Equivalently the squarefree large-prime vectors obey $p_1\cdots p_{j-1}p_j^2\le D$ in decreasing order, which yields every two-bin split by inserting successive primes. The small-divisor factor and bin inflation cost $x^{O(\xi)}$ at sieve accuracy $\xi$. An absolute discrepancy theorem permits multiplying the discrepancy by the bounded weights. Divisor-bounded multiplicities are removable by divisor moments, as detailed in §4. [Iwaniec, *A new form of the error term in the linear sieve*](https://doi.org/10.4064/aa-37-1-307-320) · [Lichtman, ANT 19, Theorem 2.10 and (5-17)–(5-18)](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=26)

For $d$ in a narrow size interval around $x^h$ take $2\varpi=h-1/2+O(\epsilon)$ and $\delta=t-h+O(\epsilon)$. Enlarge both limits slightly to cover the entire interval. The relevant theorem sums absolute discrepancies over **squarefree, singly** $x^\delta$-densely divisible moduli composed of primes from any bounded set. Choose the primes below the cutoff coprime to $N$ and the primitive class $N$ modulo their product. This supplies the required uniformity in the target. Use the smaller input prime, of exponent $\alpha$, for the Siegel–Walfisz coefficient. Interval restrictions follow by subtraction and partial summation. In Polymath's notation $\sigma=1/2-\alpha+O(\epsilon)$. Type I, valid on the smaller-variable side $\alpha<1-h-c$, requires

$$
 27(h-1/2)+15(t-h)+5(1/2-\alpha)<1.
$$

Type II, valid for $\alpha\ge 1-h-c$ with sufficiently small fixed $c>0$, requires $34(h-1/2)+14(t-h)<1$. The left sides increase with $h$ and reach their maxima at $t$. Consequently Type I alone covers $t<\min(T_I,1-\alpha)$. Combining both estimates covers $t<\min(T_I,9/17)$, where $T_I=(12+5\alpha)/27$. The thin size bin touching $1/2$ can use a small positive $\varpi$ and a correspondingly enlarged $\delta$. Below it bilinear Bombieri–Vinogradov applies. The strict power gaps absorb the perturbations. At $\alpha=1/2$ use Type II on the balanced boxes. [D. H. J. Polymath, Definitions 2.1, 2.5–2.6 and Theorems 2.8(i),(iv), 2.9, 5.1](https://msp.org/ant/2014/8-9/ant-v8-n9-p03-p.pdf#page=13)

Taking the upper sieve at $y=D^{1/3}\le z$, so $F(3)V_N(y)$ has coefficient $2/t$, proves (2) with

$$
 C_P(\alpha)=2/T_P(\alpha),\qquad
 T_P(\alpha)=
 \begin{cases}
 (12+5\alpha)/27 & 1/3\le\alpha\le15/32,\\
 1-\alpha & 15/32\le\alpha\le8/17,\\
 9/17 & 8/17\le\alpha\le1/2 .
 \end{cases}                                                       \tag{3}
$$

This covers the entire former $[1/3,2/5]$ plateau. To check the alternative assignment in Maynard III, set $t=1/2+\Delta$ in Proposition 5.3. Its splitting interval requires $(2+12\Delta)/5<v<\min(\nu-2\Delta,1-\nu)$. Choosing $\nu=\alpha$ gives $\Delta<\min((5\alpha-2)/22,(3-5\alpha)/12)$. The larger-prime assignment gives $\Delta<\min((5\alpha-2)/12,(3-5\alpha)/22)$, at least as large for $\alpha\le1/2$. Both fail below $2/5$. The old branch at $8/17$ is a switch between two positive gains. Maynard's smooth-variable estimates require the specified free variables after decomposition. The published rough-integer theorem of Fouvry–Iwaniec in *Mathematika* 27 (1980) has the $11/21$ level for its complete rough sequence and a small sifting cutoff. Its signed discrepancy does not isolate a prescribed semiprime box. Equation (3) uses the bilinear published theorem directly. [Maynard, *Primes in arithmetic progressions to large moduli III*](https://ora.ox.ac.uk/objects/uuid%3Ada3b7279-d413-4ab1-962e-afa5d67507c2) · [Fouvry and Iwaniec, *On a theorem of Bombieri–Vinogradov type*, theorem and corollary](https://people.math.ethz.ch/~kowalski/fouvry-iwaniec-on-a-theorem.pdf#page=2)

For completeness, Maynard III Proposition 5.1 requires $6\Delta<\log_x R<1/10-3\Delta$ and $1/2+3\Delta-\log_x R<\nu<1/2-3\Delta$. Hence $\Delta<1/90$ and $\nu>2/5+6\Delta$. Proposition 5.2 reaches slightly below $\nu=2/5$ for specified *three*-factor boxes, including the asymmetric example after its statement. It supplies no arbitrary split of an upper linear sieve vector into those boxes. Proposition 5.4 requires three smooth convolution variables. In Maynard II Proposition 5.2 the two divisor-function variables must be unweighted interval variables. The main prime results of I and II concern a fixed residue. A threefold Heath–Brown expansion can produce the stipulated free variables in some terms and leaves Möbius coefficients in others. This does not supply an all-box uniform floor from those prime theorems. The prime minorant of III Theorem 1.3 gives the lower inequality for prime counts, whereas (2) needs an upper one. Equation (3) bypasses these restrictions on the original product of two prime coefficients. [Maynard I, hypotheses](https://arxiv.org/pdf/2006.06572) · [Maynard II, §5](https://arxiv.org/pdf/2006.07088#page=6) · [Maynard III, Propositions 5.1–5.4](https://arxiv.org/pdf/2006.08250#page=9)

The same published level is available after prescribing a Buchstab prime $q=x^\beta$ for $3/25\le\beta\le1/5$. For any two capacities of product $D$, the larger is at least $\sqrt D>q$. Put $q$ there and split the ordinary lower weight on the quotient between the two residual capacities. The squarefree product has the dense divisibility proved above. Each modulus has $O(1/\beta)$ possible prescribed prime divisors. The absolute theorem therefore applies after summing over $q$. Using this lower level at the same $t$ exactly cancels the cost of starting the upper sieve earlier, by the differential identity in §5. No additional saving from this particular published subtraction is included in (3).

## 3. Which three modulus factors are available?

Write $\kappa=7/32$ and let $\nu$ be the exponent of the input in the Siegel–Walfisz slot. In Lichtman's v1 Proposition 5.2 the three $v_i$ are exponents of **modulus** factors. For $0<|A_0|\le x^{1+o(1)}$ the closed necessary power inequalities for the application, before reserving strict margins, are

$$
 v_1\le\nu,\quad 2\nu+v_2+2v_3\le1,\quad
 \kappa+\nu+v_1+5v_2+2v_3\le2,\quad
 2\kappa(\nu+v_3-v_2)+\nu+v_1+5v_2+2v_3\le2.                   \tag{4}
$$

All $v_i$ are nonnegative. At fixed $\nu=\alpha,\ t=\sum v_i\ge1/2$, transfer capacity to $v_1$ until $v_1=\alpha$. The other three left sides weakly decrease. With $\beta=v_2$, the remaining inequalities become

$$
 2t-1\le\beta\le\min\left(t-\alpha,\frac{2-\kappa-2t}{3},
                               \frac{2-(2+2\kappa)t}{3-4\kappa}\right).
$$

Hence the sharp raw LP ceiling on $[1/3,1/2]$ is $\min(1-\alpha,153/256)$, attained in the closure at $(\alpha,2t-1,1-t-\alpha)$. Equation (4) tests a convolution of three independent weights. The support of an upper linear sieve need not factor into a prescribed triple. At $\alpha=0.380$ the strictly feasible triple $(.379,.192,.023)$ has $t=.594$. A vector of two distinct sieve primes of exponents in $(.193,.196)$ belongs to $D^+$ at $y=x^{t/3}$ since $3(.196)<.594$. Both primes must go in the first slot and overflow it. For Proposition 6.5 there can also be three prime exponents close to $.105$ at $t=.594$. The singles lie below $v=2t-1$, each pair lies above $u=\min((2-\kappa-2t)/3,[2-(2+2\kappa)t]/(3-4\kappa))$, and the third exceeds $u-v$. The sufficient alternatives of that proposition do not supply a split for this example. These tests explain why simply integrating the raw ceiling would fail. [Lichtman v1, Proposition 5.2, Lemma 6.3 and Proposition 6.5](https://arxiv.org/pdf/2309.08522v1#page=21) · [Lichtman, published Remark 2.8 on factorability](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=7)

For the direct two-slot upper weight use $(\alpha-\rho,t-\alpha+\rho,0)$, which covers all strict levels below

$$
 B(\alpha)=\min(1-\alpha,(2-\kappa+3\alpha)/5).                    \tag{5}
$$

Here and below the chosen levels are approached from below. Now prescribe the least sieving prime $q$ in a lower Buchstab term. Write $\beta=\log q/\log x\in[3/25,1/5]$. Give **slot 2** to $q$. The ordinary lower weight on the quotient has level $x^{t-\beta}$, so its two-way factorization supplies slots 1 and 3. For an input exponent $\nu\le1/3$ the capacities, before arbitrarily small power losses, are

$$
 (v_1,v_2,v_3)=(\nu,\beta,t-\beta-\nu),\qquad
 \theta(\beta)=\min\big((1+\beta)/2,(2-\kappa-3\beta)/2\big).       \tag{6}
$$

In (4) the three upper conditions reduce to $2t-\beta\le1$, $\kappa+2t+3\beta\le2$ and $(2+2\kappa)t+(3-4\kappa)\beta\le2$. The third ceiling is redundant on the indicated closed interval, by checking its two ends and the switch $\beta=25/128$. Near $\theta$, $v_3>0$ since $t>.54>1/3+1/5$. Use first capacity $\nu-\rho$ and a slightly smaller total level, then take the proposition's epsilon smaller than the residual gaps. For small $\nu$ obtained by decomposition see §4. The interval $2t-1\le\beta\le u(t)$ is precisely the interval singled out by Lemma 6.3. The Buchstab prime gives the required middle factor throughout the family. When $\alpha+\beta<\theta(\beta)$ one can use the smaller input prime itself as $\nu=\alpha$. For instance at $\alpha=.38,\ \beta=25/128$ the capacities $(.379,25/128,.596-.379-25/128)$ satisfy all three strict upper inequalities and the quotient has an ordinary two-factorable lower weight. This example has total level $.596>4/7$. For a direct base level $t<B(\alpha)$ an alternative split puts $q$ in the first slot of (5) and splits the residual level at $\alpha-\rho-\beta$ and $t-\alpha+\rho$. Thus one can use the better of (6) and the baseline. The construction works also where a direct balanced prime is too large for the first plus third capacities.

## 4. Uniform base, moving residue and the modified upper weight

Start the upper sieve at $y_0=x^{b_0}$, $b_0=3/25$. Set $t_0=249/448$ and take a nominal $t<t_0$ close to $t_0$. With $v=2t-1$ and $u$ as in §3, $2v<u$, $b_0<u$ and $2v<1-t$. The tight first inequality is $2(2t-1)<(2-\kappa-2t)/3$. These inequalities give a base for all relevant input exponents, including the balanced endpoint.

**Base factorization.** Let $D=x^{t-2\rho}$ and take a decreasing vector of sieve primes at most $y_0$ satisfying all prefix-square inequalities at $D$. Choose the input length $Y$ as below and $A=Yx^{-\rho}$, in $[x^\rho,x^{1/3-\rho/2}]$. If the largest sieve prime is at least $x^v$, freeze it as $b$. It is at most $x^u$, and $Ab\le D$ for a single prime $b\le y_0$. Insert the other primes in two bins of capacities $A,D/(Ab)$. At each step the square of the next prime is at most the product of the two remaining capacities. Otherwise begin with capacities $A,x^v,D/(Ax^v)$ and insert where possible. If no insertion fails, their limiting exponents obey (4) by $v=2t-1\le u$ and the margin in $D$. If $p$ first fails with current products $a,b,c$, then $b'=bp\in(x^v,x^{2v}]$. From $ap>A$ and $abc p^2\le D$ follows $c<D/(Ab')$. Freeze $b'$ and insert the remaining primes in the first and third bins by the same prefix-square argument. In all cases apply Lemma 6.3 or the power inequalities for the original three capacities. The $x^{-2\rho}$ reserve allows $Y=Ax^\rho$ in the input slot. For example the first upper exponent loses $2\rho$ of its $4\rho$ reserve when $A$ is replaced by $Y$. This includes vectors of length zero, one and two. [Lichtman v1, (6.3)–(6.6) and Proposition 6.5(i),(iv)](https://arxiv.org/pdf/2309.08522v1#page=25)

Use the actual modified upper sieve with $\eta=1/204$. Put $D=X^{7/12+\eta}=X^{10/17}$, using an auxiliary $X$ to define its exceptional prefix polytopes. The distribution scales in (4) still use $x$. The support $D^*\subset D^+\subset D^{\rm well}$ satisfies the preceding argument, and admits the two-way split (5) wherever the latter is used. At fixed sieve accuracy $\xi$, the construction is a bounded sum over prime-size bins, with ordered prime slots and a common small-divisor weight of length $D^\xi$. A support witness for a bin admits the split above. Partition its indices into the corresponding groups and expand their convolution as in Lemma 5.3. Common-bin permutation factors are retained. Inflating to the upper bin endpoints and including the extra small-divisor weight costs $x^{O(\xi)}$, absorbed after first reserving the power gaps. Cross-slot duplicates of a prime $\ell>D^{c(\xi)}$ contribute at most $x^{o(1)}\sum_{d\le D^{1+O(\xi)},\,\exists\,\ell>D^{c(\xi)}:\,\ell^2\mid d}(x/d+1)\ll x^{1+o(1)}D^{-c(\xi)}+D^{1+O(\xi)+o(1)}$. Fix $\xi$ small enough that the second term saves a power. Small-divisor prime support is disjoint from the large slots. Ordinary lower weights on the quotient are the analogous two-slot construction. [Lichtman, ANT 19, (3-5), Theorems 2.10, 2.12 and §5, especially Lemma 5.3](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=22)

**The analytic inputs on prime-product boxes.** Here are the details needed when $\nu=\alpha$ is too large in (6), or a base vector requires a prescribed first capacity. The argument works for $k=1,2,3$ input primes of exponent at least $1/4-o(1)$. Replace their indicators by logarithmically unweighted von Mangoldt weights by partial summation. Higher powers in an original interval of length scale $P\gg x^c$ cost $x^{1-c/2+o(1)}$ in summed remainders by counting $O(P^{1/2+o(1)})$ powers, the other inputs, and the divisors of $|N-m|$. The reduced mean costs a log factor. If endpoints have been extended to $m=N$, that value costs $D^{1+O(\xi)}x^{o(1)}$ separately. Expand **each** original block by the threefold Heath–Brown identity. Retain the restriction $P^-\ge z_0=x^{1/(\log\log x)^3}$ on each block, hence on all its factors. The prime values satisfy it identically. There are at most $6k$ variables and each Möbius variable is at most $O(x^{1/3})$.

Localize each dyadic variable to relative-width $\log^{-K}x$ cells, including individual interval boundaries. A cell meeting a block-product boundary forces $u\asymp P$ into a strip of width $O(P\log^{-K}x+1)$. The number of possible pairs $(u,v)$ with $uv\asymp x$ is $O(x\log^{-K}x+x/P)$. Use $P\asymp x$ at a total-product endpoint. The multiplicity of the original tuples and of the modulus divisors of $|N-uv|$ is bounded by fixed divisor powers away from $uv=N$. Divisor moments and Cauchy–Schwarz give second moment $O(x\log^{C_k+O(H)}x)$ over these pairs (sum first over the total product). Increasing $K$ supplies any requested log saving on the strips. This also justifies truncating divisor-bounded input and modulus coefficients at $\log^L x$ by using a higher fixed divisor moment and take $L$ large. The number of retained cells is a fixed power of the logarithm. In a candidate box $x\gg N/\log^H N$, so $0<N<x^{1+\epsilon}$ holds for the uniform residue theorem. No sign depending jointly on the three modulus factors is inserted.

If an individual factor has length $Y\in[x^{3\rho},x^{1/3+\rho/4}]$, put it in the Siegel–Walfisz slot. The rough-restricted $1,\mu,\log$ have this property as in the proof of the preprint's Theorem 1.7. For instance the restricted $\mu$ equals $\mu*1_{P^+<z_0}$, and restricted $1$ equals $1*(\mu\,1_{P^+<z_0})$. Rankin's bound with shift $1/\log z_0$ gives reciprocal mass $O_A(\log^{-A}x)$ above $Y^{1/2}$ for the smooth variable. Below it, use ordinary Siegel–Walfisz with the coprimality restriction. Partial summation handles subintervals and logarithms. Choose $v_1=\log_xY-\rho$. All the capacity inequalities established with a strict gap survive the $O(\rho)$ perturbations, including the possible excess $\rho/4$ above $1/3$ in (6). Group the other variables into the bounded coefficient after the truncation just described.

If there is no such factor, there are at most two free integer variables above $x^{1/3+\rho/4}$. All other lengths are at most $x^{3\rho}$ and their product is $x^{O_k(\rho)}$. There is at least one free large variable if $\rho$ is small enough. In the one-variable case apply the rough-integer progression count of Lemma 3.4 at length $x^{1-O_k(\rho)}$. In the reduced mean, primes dividing the modulus can remove at most $O(\omega(d)(Y/z_0+1))$ rough values before division by $\varphi(d)$. In the two-variable case use the absolute estimate of Proposition 3.2, with residual product $M=x^{O_k(\rho)}$ and $Q\le(x/M)^{2/3-3\epsilon}$. This contains every total level used here. Difference prefixes to impose independent subintervals, decompose prefixes dyadically and retain the dyadic total-product restriction. Only free lengths comparable up to constants to the original lengths can contribute after the residual product is fixed dyadically. Partial summation removes any logarithms. This proves the required summed discrepancies in each case. [Lichtman v1, Proposition 3.1 and its proof, Proposition 3.2, Lemmas 3.4 and 4.2](https://arxiv.org/pdf/2309.08522v1#page=9) · [AG2 §3, prime-product localization and truncation](../wave13_1plus1_subgolden_rough_chowla/THEOREMS.md)

**Cost of the modified support.** Put $s_0=t/b_0>3$. The normalized surcharge used here is

$$
 0\le s_0(F^*(s_0)-F(s_0))\le 2e^{\gamma_E}\frac{81}{10^6}.       \tag{7}
$$

Indeed the sums (4-8)–(4-10) of the published paper have the cutoff $p_1< D^{1/s_0}$. To obtain $s_0(F^*-F)$, multiply the difference of the two unnormalized sieve sums by $s_0/V(D^{1/s_0})$. This factor is asymptotic to a constant times $\log D$, independent of $s_0$. Equation (4-12) therefore bounds the result by its two exceptional-prefix integrals with the displayed cutoff. The integrands are nonnegative because the ordinary upper function decreases with level. At $s=3$ all possible upper prefix vectors satisfy $p_1\le D^{1/3}$. Thus the surcharge for $s_0\ge3$ is bounded by the full integral at $3$, which Proposition 4.4 bounds by $2e^{\gamma_E}(81/10^6)$. One must retain the ordinary $F(s_0)$ in addition to this surcharge. [Lichtman, ANT 19, (4-8)–(4-16), Proposition 4.4](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=18)

It remains to justify using this combinatorial calculation when $g_N$ omits divisors of a moving $N$. For a reference density use $g_0(2)=0$ and $g_0(\ell)=1/(\ell-1)$ at every odd prime. Fix sieve accuracy $\xi$ and first pre-sieve at $u_0=D^{\xi^2}$ with the small-prime upper/lower weights of length $D^\xi$ in the construction (5-1)–(5-11). Their main terms are $V_N(u_0)(1+O(e^{-1/\xi}))$ by the fundamental lemma with the uniform one-sided dimension bound obtained by deleting primes. The same estimate holds for $g_0$. In every large-slot sum all primes are now at least $u_0$. Deleting those dividing $N$ costs $O_\xi((\log N)/u_0)$ in reciprocal mass. Single out one exceptional slot and bound the remaining slots by independent reciprocal sums over a fixed power interval. For the small-weight errors it suffices to bound the **total** absolute large-slot mass by $\prod_{u_0\le\ell<y_0}(1+g_0(\ell))\ll(\log y_0/\log u_0)^{O(1)}$ with the permutation factors for ordered slots. The bin version has the same bound by (5-5)–(5-13), up to the vanishing bin error and cross-slot duplicates. Consequently the normalized error from the small weights is $O(\xi^{-O(1)}e^{-1/\xi})$. The factor $V_N(u_0)/V_0(u_0)$ restores the small primes, and $V_N(y)/V_N(u_0)=(1+o_\xi(1))V_0(y)/V_0(u_0)$ at polynomial cutoffs $y\ge u_0$. Taking $x\to\infty$ and then $\xi\downarrow0$ proves (7) in the required normalization. This also handles the ordinary lower weights with a frozen quotient cutoff. It avoids assuming that the two-sided estimate (2-3) has an absolute uniform error at all small primes for the moving target. [Lichtman, ANT 19, Remark 2.9 and §5, equations (5-1)–(5-15)](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=21)

## 5. The lower Buchstab sum and the upper coefficient

For $n=N-m$, partition the integers counted at $y_0$ but excluded at $z$ by their least sieving prime $q$. The summand for $q$ is $1_{q\mid n}1_{P^-(n/q)\ge q}$, with prohibited primes dividing $N$ already handled. This identity includes $q^2\mid n$. Keep only $x^{b_0}\le q<x^{1/5}$ in the subtraction, which preserves an upper bound since $1/5<\gamma$. Partition the $\beta$ interval into fixed bins. For a lower estimate one may use the upper bin endpoint for the quotient sifting cutoff and the infimum of the available residual levels in the bin. This makes its coefficients independent of $q$. If the frozen cutoff includes $q$, ignore occurrences of $q^2\mid n$ at negligible cost. Summing the trivial estimates for moduli containing the square of some $q\ge x^{b_0}$ costs $x^{1-b_0+o(1)}+x^{t+o(1)}$ after divisor factors. One can equivalently remove $q$ from the quotient sifting set. The denominator for the reduced mean is $(q-1)\varphi(d)$ for coprime factors $q,d$. All the sieving primes are below the input primes. Summing $1/(q-1)$ gives $d\beta/\beta$, while $V_N(x^\beta)$ supplies a further $e^{-\gamma_E}/\beta$ in the normalized coefficient. Let the bin mesh tend to zero. The lower contribution is therefore

$$
 \int_{b_0}^{1/5}\bar f\big(\tau(\beta)/\beta-1\big)\frac{d\beta}{\beta^2},
 \qquad \bar f=e^{-\gamma_E}f ,
$$

where $\tau$ is any available total level for the pinned-prime weights. For the base $t_0$, (6) gives $\theta(\beta)>t_0$ everywhere on this interval. At any other admissible base $t$ take $\tau=\max(t,\theta)$ as justified in §3. All equality-level expressions are limiting coefficients after taking the strict power savings in the remainders.

Set $u_t(b)=e^{-\gamma_E}F(t/b)/b$. The ordinary linear sieve equations give $u'_t(b)=-\bar f(t/b-1)/b^2$ and $u_t(1/5)=2/t$ since $1\le5t<3$. The upper estimate at $y_0$, (7), and the lower integral now give the following valid multiplier:

$$
 \frac2t\left(1+\frac{81}{10^6}\right)
 -\int_{3/25}^{1/5}
   \max\{0,\bar f(\theta(\beta)/\beta-1)-\bar f(t/\beta-1)\}
   \frac{d\beta}{\beta^2}.                                        \tag{8}
$$

The credit in (8) comes from factoring the lower weight with a prescribed prime, and the modified upper sieve incurs the indicated positive surcharge. Independently, the ordinary upper weight has the same required prefix-square factorizations and yields (8) with zero surcharge. The table conservatively includes the full charge for the actual modified weight. The published twin-prime coefficient $3.29956$ and the preprint's twin-prime and Goldbach upper coefficients concern different input sequences. None was substituted in (8). Also $3.503>2/(4/7)=3.5$. [Lichtman, ANT 19, Theorem 1.2 and (2-5)](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf) · [Lichtman v1, Theorems 1.1–1.3](https://arxiv.org/pdf/2309.08522v1)

All arguments of $\bar f$ in (8) lie in $(0,4]$. There $\bar f(s)=0$ for $s\le2$ and $\bar f(s)=2\log(s-1)/s$ for $2\le s\le4$. It increases because $s/(s-1)\ge4/3>\log 3$. Both $\theta(\beta)/\beta-1$ and $t/\beta-1$ decrease in $\beta$. Divide the interval into 256 closed cells $[l,h]$ of width $1/3200$. Put $s_m=\theta(h)/h-1,\ s_b=t/l-1$ and $v=\max(0,(s-2)/s)$. For $L=\log\max(1,s-1)$ use

$$
  L_-(s)=2(v+v^3/3+v^5/5),\qquad
  L_-(s)\le L\le L_+(s)=L_-(s)+\frac{2v^7}{7(1-v^2)} .
$$

These follow by integrating the geometric series for $2/(1-v^2)$. Round **down** each cell contribution in $10^{-9}$ units using

$$
 \left\lfloor 10^9\frac{h-l}{h^2}
       \max\{0,2L_-(s_m)/s_m-2L_+(s_b)/s_b\}\right\rfloor .
$$

For an independent formal monotonicity check, write $\bar f=2(1-v)\sum_{j\ge0}v^{2j+1}/(2j+1)$. On $[0,1/2]$ the function $(1-v)v$ increases, and each additional even power of $v$ is nonnegative and increasing. This proves monotonicity termwise, uniformly through all Taylor truncations. The kernel proves the cell bounds for all truncations of at least three terms and every tagged refinement of the 256 cells. The following are exact integer sums. The last column bounds (8) from above, rounded up to $10^{-4}$.

| Base $t$ | Lower integral saving, in $10^{-9}$ units | Upper $c(t)$ |
|---:|---:|---:|
| $249/448$ | 151678664 | 3.4471 |
| $57/100$ | 73831982 | 3.4353 |
| $29/50$ | 32638887 | 3.4160 |
| $117/200$ | 17548810 | 3.4016 |
| $59/100$ | 6599538 | 3.3836 |
| $74/125$ | 3461319 | 3.3752 |

Define $C_L(\alpha)$ by selecting the highest available table row. The first row is available everywhere by §4. Each other row is available for $(5t-2+\kappa)/3\le\alpha\le1-t$ by (5). In the innermost row take also the smaller of $c(74/125)$ and $2/B(\alpha)$, using the ordinary upper sieve at $D^{1/3}$ for the latter. Endpoints common to two rows have no effect on (2). This gives the fourteen explicit pieces in the certificate. The table supplies a uniform bound $3.4471$ also for the shifted product of three rough input primes in the fourth-root strip. Equations (3) and (8), together with the box normalization in §1, prove the two upper estimates.

## 6. Integral certificates and strict root isolation

Write $w=1-2\gamma$, $L(w)=-\log(1-w)$, and

$$
 J_h(w)=\frac{L(w)+(h-1)L(w^2)/2-hL(hw)}{1-h^2}.
$$

Differentiation and the initial condition give $J_h(w)=\int_0^w[(1-v^2)(1-hv)]^{-1}dv$. Then $I=2J_0(w)$. Under this change of variables use the following primitives, subtracting the upper-$\gamma$ endpoint value from the lower one on each piece.

| Coefficient | Primitive in $w$ |
|---|---|
| $c$ constant | $2cJ_0(w)$ |
| $2/((12+5\alpha)/27)$ | $(216/29)J_{5/29}(w)$ |
| $2/((2-\kappa+3\alpha)/5)$ | $(640/105)J_{48/105}(w)$ |
| $2/(1-\alpha)$ | $4J_0(w)+4w/(1+w)$ |

Throughout the cubic strip $C\ge10/3$ and $I\le\log 2$, so $M_C'=(C-1-2I)/[\gamma(1-\gamma)]>0$ on each open piece. Integrating over a bounded piecewise continuous function makes the margin continuous at every junction. Its strict opposite endpoint signs below therefore prove existence and uniqueness of each zero. The last column is the strict margin at $3/8$.

| Profile | Upper bound on $M$ at left root endpoint | Lower bound on $M$ at right root endpoint | $M(3/8)$, outward interval |
|---|---:|---:|---:|
| Published | $-0.0000000000001969319$ | $0.0000000000006482154$ | $[-0.1774292616941697,-0.1774292616941696]$ |
| Including v1 | $-0.0000000000000814998$ | $0.0000000000005104281$ | $[0.0221386199973465,0.0221386199973466]$ |

The rational lab uses $\sum_{j=1}^{34}w^j/j$ for $L(w)$ with remainder in $[0,2w^{35}]$ for $0\le w\le1/2$, and outward rounding at $10^{-22}$. All arithmetic, including comparison during bisection, uses exact fractions. At $13/35$ the certified v1 margin is $[0.0009606202898247,0.0009606202898248]$. At $1/3$ it is $[-0.2033844633523857,-0.2033844633523852]$.

There are two independent kernel arguments at the zeros. One bounds arbitrary tagged sums for $1/(1-w)$ by monomial integrals plus a mesh error. The mesh error telescopes even for nonuniform refinements, and a uniform tagged partition exists for every input. The other expands the positive integrand of $J_h$ as $(1+hw)\sum_{j\ge0} b_j w^{2j}$ with $b_0=1,\ b_{j+1}=1+h^2b_j$. The rational finite margins are strictly increasing in $\gamma$ with a uniform lower slope. The tail after 22 pairs is bounded by $10^{-16}$ throughout this strip. The rounded lower cut of the zero consists of rationals $q$ for which some $r>q$ has all sufficiently long partial margins strictly below a fixed negative number. Uniform convergence and strict monotonicity identify it with the lower cut of the unique classical zero. The formal witnesses lie strictly inside each reported open interval.

## 7. Fourth-root strip and the all-order parity test

For rough composites of even and odd factor count write $E$ and $O$. At every cutoff take $r=a+E+O,\ s=-a+E-O$. Expansion gives the exact all-order identity

$$
 4aa=3rr+ss-4rE-8rO+8EO+4OO.                                      \tag{9}
$$

For $N\le z^4$ one has $E=b_2,\ O=b_3$. In the model at $1/4\le\gamma\le1/3$ put $i=I(\gamma)$ and

$$
 j=I_3=\int_\gamma^{1/3}\log((1-2a)/a)\frac{da}{a(1-a)}
      =\int_1^{1/\gamma-2}\frac{\log h}{1+h}\,dh .
$$

These are the single-side semiprime and triprime masses. With all correlations in units of $W_N$, the parity constraints are $H=(1+j)i$ and $K=(1+j)^2+i^2$. A genuine direct lower sieve at prime level $t_-=57/112$ is available by the same support proof since $t_-/2\le u(t_-)$ and $2v(t_-)<u(t_-)$. All lower sieve vectors have largest prime at most $D^{1/2}$. It is active when $\gamma<t_-/2$. For the semiprime row, direct two-way dispersion or bilinear BV supports a lower sieve at its own level, with multiplier $(2/t)\log\max(1,t/\gamma-1)$. The cutoff of the quotient in §5 belongs to a different lower sieve. Equation (8) already credits its gain to the upper estimate for $rE$.

To test all these rows together, strengthen them in favor of prime-pair extraction. Every upper multiplier used for $rE$ and $rO$ is at least $10/3$. Thus impose the optimistic upper budgets $U=(10/3)i$, $V=(10/3)j$. Give the prime, semiprime and triprime direct lower sieves the common total level $3/5$, larger than every available level used here. Their optimistic lower budgets are $\lambda,\lambda i,\lambda j$ where $\lambda=(10/3)\log\max(1,(3/5)/\gamma-1)$. On this strip the active lower multiplier is increasing in the total level because its derivative has sign $t/(t-\gamma)-\log(t/\gamma-1)>0$ for $2\le t/\gamma\le12/5$. This comparison includes the positive active lower rows.

Set the symmetric table of pair masses to $aa=0,\ aE=H,\ aO=d,\ EE=K-2d,\ EO=OO=0$. Then $ar=H+d,\ rE=H+K-2d,\ rO=d$. An admissible $d$ exists precisely when

$$
 \max(0,(H+K-U)/2,\lambda-H,\lambda j)
 \ \le\ \min(K/2,(H+K-\lambda i)/2,V).                            \tag{10}
$$

Check all twelve comparisons on 96 closed rational cells of width $1/1152$. Two follow from $j\ge0$ and $\lambda\le10/3$, including $j=0$ at $1/3$. For the other ten the largest certified upper bound on left minus right is $-0.06375321$. To reproduce the enclosure, use monotonicity of $i,j,\lambda$ and their endpoint intervals. For $j$ substitute $v=(h-1)/(h+1)$ and integrate $2\operatorname{atanh}(v)/(1-v)$ up to $x=(1-3\gamma)/(1-\gamma)\le1/3$. The coefficient of $v^k$ is $\sum_{1\le l\le k,\ l\ {\rm odd}}2/l\le2k$. After degrees $0,\ldots,26$ the integral tail is at most $2x^{28}/(1-x)$. The certificate stores each separate maximum.

The published and preprint Chen-style role reversal of AG2 §5 also gives a bound on $EE$. Ordering the two smaller prime factors yields an upper budget at least $8\log((1/2)/\gamma)$, because its residual level is at most $2(1/2-\beta)$ and $1/[\alpha(1-\alpha)]\ge4$. This exceeds $1+\log^2 2$ between $1/3$ and $2/5$. Throughout the fourth-root strip it exceeds $8\log(3/2)>K$, using $i\le\log3<1.10$ and $1+j<1.15$ from the same endpoint bounds. Since the witness has $EE\le K$, this extra row preserves it. Thus (9) with the stated upper and lower budgets cannot force a positive model prime-pair count on this strip. This feasibility result concerns only the stated inequalities. [AG2 §5, switched two-semiprime integral, and §6](../wave13_1plus1_subgolden_rough_chowla/THEOREMS.md) · [AD3, all-order rough–Chowla identity](../wave10_1plus1_golden_rough_chowla/THEOREMS.md)

## 8. Formal scope and reproduction

The standalone Lean package targets Lean 4.36.0 and imports only Init, Std and the Lean audit API. No external Lake packages are present. The kernel proves the finite prime factor-count identities, the prime-pair extraction, the published-piece and three-slot exponent inequalities, the six rational Buchstab sums and their termwise area bounds, the tagged Taylor enclosures, and strict root cut isolation. The final theorem at $13/35$ uses the integer ceiling condition $(z-1)^{35}<N^{13}\le z^{35}$ and outputs exactly $\exists p\,q:\mathbb N,\ \mathrm{Nat.Prime}(p)\land\mathrm{Nat.Prime}(q)\land p+q=N$. The package defines primality by $p\ge2$ and the condition that every divisor equals $1$ or $p$, and proves equivalence to its factorization-based prime predicate. Its normalization $W$ is positive rational. For the asymptotic statement use $W=\lceil W_N\rceil$ since $W_N\gg N/\log^2 N$. The analytic dispersion theorems, their application to the sieve remainders, and the real-integral interpretations are proved or cited in the manuscript. The kernel checks the 96 rational fourth-root cells and constructs a zero-pair witness for every rational triple of masses and lower multiplier in the certified bands. Section 7 identifies the real model inputs in each band. The independent lab computes the individual outward slack bounds. The axiom audit checked 832 declarations. It visits every declaration of each package module, including private and generated declarations, and accepts only the standard dependencies propext, Classical.choice and Quot.sound.

Run these commands from the Lean package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub47RoughChowlaGoldbach1Plus1
~~~

Run this command from the track directory.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub47_rough_chowla_lab.py --verify
~~~

The verifier regenerates every field in the JSON, including both brackets, the six upper budgets, all 96 continuum cells and 1,260 finite pair tables. The finite tests compare (9) and the applicable cubic identity to ordered prime-pair counts by independent trial division. [Exact certificate](results.json) · [Rational lab](sub47_rough_chowla_lab.py) · [Lean package](../../lean/Sub47RoughChowlaGoldbach1Plus1/Sub47RoughChowlaGoldbach1Plus1.lean)
