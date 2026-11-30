# Moving-residue upper sieves and conditional two-prime extraction

## 1. The two bounds

Let $N$ tend to infinity through the even integers. For fixed $1/3\le\gamma<1/2$, put $z=\lceil N^\gamma\rceil$. On $[z,N-z]$ let $a$ indicate the primes, $r$ the integers with all prime divisors at least $z$, and $s(n)=(-1)^{\Omega(n)}r(n)$. Extend these functions by zero. Write $b$ for the part of $r$ having two prime factors counted with multiplicity. All products of indicators below denote ordered **additive** convolution evaluated at $N$. Define
$$
 W_N=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
 \prod_{p\mid N,\ p>2}\frac{p-1}{p-2}\frac{N}{\log^2 N},\qquad
 I(g)=\log\frac{1-g}{g},\qquad K(g)=1+I(g)+I(g)^2 .
$$

**Theorem 1.** For either coefficient $C$ specified below,
$$
 rb\le (U_C(\gamma)+o(1))W_N,\qquad
 U_C(g)=\int_g^{1/2}\frac{C(\alpha)}{\alpha(1-\alpha)}\,d\alpha .
 \tag{1}
$$
The error is uniform in the even target at fixed cutoff exponent. The zero of $M_C=K-U_C$ on the cubic strip lies in the indicated **open** interval. The last column gives a lower bound for the margin at the stated benchmark.

| Inputs to (1) | Zero of the specified profile | Benchmark | Strict margin |
|---|---|---:|---:|
| Published theorems, including Assing–Blomer–Li | $(0.3757550591979,0.3757550591980)$ | $7/18$ | $>0.08443422049130316$ |
| Including Lichtman, arXiv:2309.08522v1 | $(0.3703129627031,0.3703129627032)$ | $10/27$ | $>0.00033338395867873$ |

The first profile uses a new deduction from published exponential-sum estimates $§3$. The second uses 106 ordinary linear-sieve levels and the two-step lower estimate in §5. Both roots refer to the specified rounded upper coefficients. At $37/100$ the second margin lies between $-0.00181662934865641$ and $-0.00181662934865639$. The second profile also includes the two-step saving at the lower-sieve parity threshold proved in §6.

**Theorem 2 (individual target).** At the first benchmark take $e=1/25$, and at the second take $e=1/10000$. Every sufficiently large even target satisfying
$$
 3rr+ss\ \ge\ 4(K(\gamma)-e)W_N
 \tag{2}
$$
has two primes $p,q\ge z$ with $p+q=N$. More generally the score bound $3rr+ss\ge(4U_C+\epsilon)W_N$, for fixed $\epsilon>0$, suffices. Indeed $N\le z^3$ and each integer counted by $r$ is strictly less than $N$. Hence $r=a+b, s=-a+b$, and bilinearity gives $4aa=3rr+ss-4rb$. Both displayed benchmark margins exceed $2e$. This proves the assertion from (1) and (2). A lower bound such as (2) for every large even target remains open.

To normalize (1), write $m=p_1p_2$, $p_1\le p_2$, $m\asymp x$, $\alpha=\log p_1/\log m$. Discard $m\le N/\log^H N$ for fixed $H>4$. In the remaining boxes $N\ll x\log^H x$. The diagonal and inputs with a prime divisor of $N$ cost $O(N^{1-\gamma+o(1)}+N^{1/2+o(1)})$. On each box of mass $X_0$ the expected mass of the primitive class $N\bmod d$ is $X_0/\varphi(d)$ for squarefree sieve moduli whose primes lie below the input primes and do not divide $N$. Thus $g_N(p)=1/(p-1)$ for $p\nmid N$ and zero otherwise. For $y$ a fixed positive power of $x$, Mertens' formula gives $V_N(y)=\prod_{p<y}(1-g_N(p))\sim e^{-\gamma_E}W_N\log^2 N/(N\log y)$, uniformly since $\sum_{p\mid N,\ p\ge y}1/p\ll(\log N)/y$. The prime number theorem, integrating over $m$ and the smaller factor, supplies $dm\,d\alpha/[\log m\,\alpha(1-\alpha)]$. This counts each off-diagonal input product once. Replacing $\log m$ by $\log N$ costs a relative $o(1)$. We take $x\to\infty$ with exponent gaps, bins and sieve accuracy fixed before sending those parameters to zero. [AJ4, §§1,4–5](../wave16_1plus1_sub47_rough_chowla/THEOREMS.md) · [AG2, §§2–3](../wave13_1plus1_subgolden_rough_chowla/THEOREMS.md)

## 2. The dense-divisibility audit

In the notation of D. H. J. Polymath put $h=1/2+g$, $g=2\varpi$. For the Type I theorem the Siegel–Walfisz variable has exponent between $1/2-\sigma$ and $1/2-g-c$. For the original smaller prime one may take $\sigma=1/2-\alpha+o(1)$. In particular $\sigma\ge g$ in the closure of the range. Here are the published strict inequalities.

| Part of Theorem 2.8 | Multiplicity in Definition 2.1 | Conditions |
|---|---:|---|
| (i), Type I | 1 | $27g+15\delta+5\sigma<1$ |
| (ii), Type I | 2 | $28g+16\delta+4\sigma<1$ |
| (iii), Type I | **4** | $80g/3+16\delta+34\sigma/9<1$ and $32g+18\delta+2\sigma<1$ |
| (iv), Type II | 1 | $34g+14\delta<1$ |

The permissible prime set in Definition 2.6 is bounded and may depend on $x$. Choose the sieving primes coprime to $N$ and the single primitive class $N$ modulo their product. This gives simultaneous compatible classes for all supported squarefree moduli. At level $1/2$ Theorem 2.9 also permits the supremum separately for every modulus. For $i=1,2$ Type I gives $h\le17/32$ even at $\delta=0$. The second inequality for $i=4$ and Type II give $h\le9/17$. Theorem 2.8(v) uses three smooth convolution variables as in Definition 2.6(iii). A two-prime box or a prescribed divisor of its modulus does not supply those variables. For Maynard III Proposition 5.3 the necessary interval is $(2+12g)/5<v<\min(\nu-2g,1-\nu)$. Adding the two upper inequalities again gives $h<9/17$, including on $\alpha\ge2/5$. Prescribing a Buchstab prime can supply a divisor inside this interval but does not widen it. [Polymath, Definitions 2.1, 2.5–2.6 and Theorems 2.8, 2.9, 5.1](https://msp.org/ant/2014/8-9/ant-v8-n9-p03-p.pdf#page=13) · [Maynard III, Proposition 5.3](https://ora.ox.ac.uk/objects/uuid%3Ada3b7279-d413-4ab1-962e-afa5d67507c2/files/s6w924c97m)

Polymath Lemma 2.10(iii) gives every multiplicity if all prime factors are at most the dense-divisibility parameter. In these applications the sharp parameter is $y=D/d$. The independent upper cutoff on sieve primes can greatly exceed $y$. Here are support obstructions to the proposed higher multiplicity. Use exponents relative to the nominal sieve level $D=X^{10/17}$, and take $\eta=1/204$ in the published modified support. A decreasing vector with four primes near exponent $0.195$ and 52 near $0.004$ has total near $0.988$. At the large odd prefixes the largest cube test is $5(0.195)=0.975<1$. At the small prefixes every cube test is at most $0.988+2(0.004)=0.996<1$. The fourth-prefix exception requires $p_2p_4>D^{0.4}$, and the sixth-prefix exceptions require $p_1p_2<D^{0.3}$ or $p_2p_3<D^{0.3}$. All fail. Choose disjoint prime intervals narrow enough to preserve these strict inequalities and to give $D^{0.987}<d<D^{0.989}$. The prime number theorem gives distinct primes in them, and small primes may be excluded. This support fits even a cutoff above $D^{0.196}$.

Set $y=D/d<D^{0.014}$. If $d$ were twice $y$-densely divisible, take outer scale $D^{0.66}$ and require its selected divisor to be singly dense. Split that divisor at scale $D^{0.33}$. The three resulting factors have exponents at most $0.33,0.344,0.343$, respectively. Each can hold at most one of the four primes exceeding $D^{0.194}$, a contradiction. For a pin in the range used for subtraction one may also take two primes near $D^{0.32}$ and 87 near $D^{0.004}$. Now $3(0.32)<1$, all small cube tests have exponent at most $0.996$, and the first prime already exceeds the exceptional cutoff $D^{0.3}$. At outer and inner scales $D^{0.59},D^{0.30}$ the first two bins have exponents below $0.305$, and the third below $0.414$. The two large primes cannot both fit there. The largest prime can be frozen in either example. Removing it turns the odd-prefix cube tests into the even-prefix cube tests for a lower weight of nominal level $D/q$. At level $x^{0.53}$ the second pin has exponent near $0.1696$. These examples concern support with the sharp singly dense parameter. Enlarging $y$ changes the exponent inequalities in the table. [Lichtman, ANT 19, (3-5), (3-6), Theorems 2.10, 2.12 and Proposition 4.4](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=11)

Even granting every such ordinary upper and lower weight the common level $T=17/32$, a constant-level one-step subtraction on the positive lower range telescopes to $2/T$. At two steps granting the same level to both children returns the parent lower function on the positive range and gives a nonpositive continuation across its zero. Indeed $(s\bar F)'=\bar f(s-1)$, $(s\bar f)'=\bar F(s-1)$ on the active ranges. Decreasing a child lower level or increasing its upper cost only weakens this comparison. At $7/18$, $2/T=64/17>K(7/18)/I(7/18)$. This identifies the limitation of this common-level use of these Type I/II theorems. The published improvement below uses a different spectral estimate.

## 3. A published-input estimate with an even shift

We use the theorem on quintilinear Kloosterman sums of Assing, Blomer and Li (ABL) in the dispersion argument of Maynard II. This section gives the changes needed for a shift of order the product of the input lengths. The paper identifiers and proposition numbers for Maynard refer to the author's accepted manuscripts. [ABL, *Advances in Mathematics* 393 (2021), 108076](https://doi.org/10.1016/j.aim.2021.108076) · [ABL, Theorem 2.3 and its normalization of the spectral exponent](https://arxiv.org/pdf/2005.13915#page=4) · [Maynard II, §§6–8](https://ora.ox.ac.uk/objects/uuid%3Ad75350eb-1358-474a-b070-0b4b5ad720b2/files/s9c67wn95k) · [Maynard I, §§13–14](https://ora.ox.ac.uk/objects/uuid%3A39a52f47-3770-4ddd-b7a2-b2a4f7300931/files/srj4305733)

**Lemma 3.1.** Write $YM\asymp x,\ Y=x^\nu$, $Q=x^{v_1},\ S=x^{v_2},\ R=x^{v_3}$, $\kappa=2(7/64)=7/32$. The middle modulus factor is $S$. Let $a_0$ be a positive even shift $\ll x\log^H x$, let $x^c\le Y\le x^{1/3+\rho}$ and $QRS\le x^{3/5}$, with $c>0$ fixed and $\rho<1/30$. The input at $Y$ is 1-bounded, satisfies the coprime Siegel–Walfisz condition of Maynard II (4.1), and is supported on integers with least prime divisor at least $z_0=x^{1/(\log\log x)^3}$. The other input and the three independent modulus weights are 1-bounded. The latter are supported on integers coprime to $a_0$. For any fixed $A$ the product-weighted sum of discrepancies of the input convolution in the classes $a_0\bmod qsr$ is $O_A(x\log^{-A}x)$ under the strict power conditions
$$
\begin{split}
 v_1&<\nu,\qquad 2\nu+2v_3+v_2<1,\\
 \kappa[1+\max(0,2\nu+2v_3+3v_2-1)]+\nu+v_1+2v_3+5v_2&<2,\\
 2\nu+v_1+3v_3+4v_2&<2 .
\end{split} \tag{3}
$$
All assertions at closed exponents in the following sections mean limiting main terms after strict reservations in (3).

**Proof.** Remove input indices $n\mid a_0$ in the short variable. For each such $n$, an admissible modulus $k$ yields at most $O(M/k+1)$ actual terms and $O(M/\varphi(k)+1)$ in the mean. The total exceeds neither $x^{o(1)}(M+QRS)$ times an absolute constant nor any prescribed $x/\log^A x$ for large $x$. Here we used $\tau(a_0)=x^{o(1)}$ and bounded modulus-factor multiplicity. Removing these indices preserves Siegel–Walfisz since $Y\ge x^c$.

Factor the $z_0$-smooth parts out of $s,r$ as in Maynard II Proposition 8.2. Their product $d$ can be restricted to $x^{o(1)}$ by the uniform small-smooth-part estimate (Maynard III, Lemma 10.11). To handle divisor-bounded multiplicities one can truncate at $\log^L x$ first. On the complementary set, summing over divisors of $m n-a_0$ and applying Cauchy–Schwarz and ordinary divisor moments costs $O(x\log^{-A}x)$ for sufficiently large $L$. In the balanced second moment use $\sum_{u\ll x,\,u\ne a_0}\tau(u)^j\tau(|u-a_0|)^k\ll_{H,j,k}x\log^{O_{H,j,k}(1)}x$, by Cauchy–Schwarz and the global divisor moments up to $O(x\log^H x)$. The removal of $n\mid a_0$ guarantees that neither shift in a square expansion can be zero. Averaging the second primitive class in the uniform estimate gives the reduced mean. [Maynard III, Lemmas 10.10–10.11](https://ora.ox.ac.uk/objects/uuid%3Ada3b7279-d413-4ab1-962e-afa5d67507c2/files/s6w924c97m)

Use Maynard I Proposition 14.4 with $E=1$, as in Maynard II Proposition 6.8. Here $Y\gg Qd\log^Lx$. In Lemmas 14.1–14.3 the zero modes and the Siegel–Walfisz subtraction use primitive classes and CRT. Before truncation, the moments involving $mn_i-a_0$ are bounded by the preceding shift-uniform moment (collect $mn_i=u$ and bound its multiplicity by $\tau(u)$). After truncation the exceptional common-divisor and near-diagonal counts use only a unit congruence, the roughness divisors $>z_0$, and $\#\{n'\asymp Y:n'\equiv n\bmod k\}\ll Y/k+1$. Where a prime divisor divides $mn_i-a_0$, the coprimality of the modulus with $a_0$ in the corresponding progression is retained. The extra fixed logarithmic powers before truncation are absorbed by its exponent. The Poisson formulas hold uniformly in the primitive class. The first nonzero-frequency sum $E_1$ is empty since $H_1\ll QRS\log^5x/M<1$.

In the second sum put $r_i'\asymp R'$ for the products of the two rough modulus factors, $R'\ll RS$. In Lemma 14.5 modular reciprocity produces the extra factor
$$
 e\!\left(\frac{a_0h}{qd r'_1r'_2 n_1}\right),
 \qquad |h|\ll Qd(R')^2\log^5x/M .
$$
Keep this factor. Its phase on every box is $O_H(\log^{H+5}x)$. Each mixed derivative in the logarithmic coordinates of $h,q,r'_1,r'_2,n_1$ up to one derivative per variable costs a fixed log power. Multidimensional partial summation therefore removes it with log loss and rectangular upper endpoints; the extra endpoint in $n_1$ is a bounded coefficient. The other smooth factors and the coprimality partition are exactly those in Lemma 14.5. Its size requirements $QdR'\ll x^{2/3}$ and $Qd(R')^2\ll Mx^{1-\epsilon}$ hold with power room in the stated range. We may now follow Maynard II Lemma 8.1 through the opening of the final square, retaining $a_0$ in the exponential.

For clarity the lengths at this last step are
$$
 H_0\ll x^{o(1)}QR^2S^2/M,\quad F_0\ll Y/Q,\quad
 B\ll YR,\quad C\ll YRS,\quad Z\asymp S^2,\quad U\ll U_0=x^{o(1)}YR^2S^3/M .
$$
We use upper lengths for $R,S$ here and in the subsequent bounds; removing the smooth factors only reduces them (before that replacement $Z\asymp (S')^2$). If a frequency range is empty its contribution vanishes. The variable $f=(n_1-n_2)/(dq)$ is nonzero. Collect $z'=s_1s_2,\ u=f(h_1s_2-h_2s_1)$, with $a_0$ outside $u$. The desired bound for the opened square is $o(Y^2R^2S^3)$ with a power saving, using the actual rough-factor lengths as in (8.4). The diagonal is $O(x^{o(1)}H_0SBF_0C)$, sufficient by $Y^2R^2S<x^{1-\epsilon}$. For $u\ne0$, factorization of $u,z'$ and the equation $(h_1-h'_1)s_2=(h_2-h'_2)s_1$ give, for the collected coefficients $b_{u,z'}$,
$$
 \|b\|_2^2\ll x^{o(1)}F_0(H_0^2S^2+H_0^3S)
 \ll x^{o(1)}YQR^4S^6/M^2.
$$
Indeed the zero difference gives $H_0^2S^2$ choices. A nonzero common product has $O(H_0S)$ possible values, $x^{o(1)}$ divisor choices, and $O(H_0^2)$ translations. The diagonal inequality and $Q<Yx^{-\epsilon}$ imply $H_0<S$.

At this point use ABL Theorem 2.3. Its two smooth variables have lengths $C,B$, its coefficient indices have lengths $U,Z,O(1)$, and its auxiliary congruence modulus is 1. One can apply its literal dyadic endpoint convention as follows. Before smoothing the nonnegative squared sum, retain $b'=n_2r_1$ odd, since both factors are $z_0$-rough. The factors $s_1,s_2$ are odd as well. Use the singleton last variable 2 in $(1,2]$, and use the positive frequency multiplier $2a_0$. Then $(z'b',2c')=1$ imposes precisely oddness of $b'$ together with the original coprimality condition. Reduction of inverses modulo $c'$ gives $e(2a_0u\overline{z'b'}/(2c'))=e(a_0u\overline{z'b'}/c')$. Complex conjugation handles the other sign of $u$. Apply fixed smooth partitions to fit the support convention in the two smooth variables. The regular contribution to the **square** of the bound, up to $x^\epsilon$ and absolute constants, is
$$
 (2a_0)^\kappa\sum_{\substack{\ell\mid (2a_0)^\infty\\\ell\le 2U}}
 \ell^\kappa\{C(Z+U/\ell)(C+BZ)+2a_0UZ\}\|\widetilde b(\ell)\|^2 .
$$
Here $\widetilde b_{u,z'}=b_{\ell u,z'}$, so its norm is at most $\|b\|_2$. For $\ell\le x^{O(1)}$ the number of displayed divisors is $x^{o(1)}$ uniformly: for each fixed $0<\eta<1$ Rankin's bound costs $x^{O(\eta)}\prod_{p\mid 2a_0}(1-p^{-\eta})^{-1}$. The logarithm of the product is $O_\eta((\log x)^{1-\eta})$, by $p_j\ge j+1$. Then let $\eta\downarrow0$. The second ABL contribution is at most $O((C^2B\sqrt{Z(Z+U)}+B^2UZ)\|b\|_2^2)$.

All the majorants increase in the length bounds. At full lengths $U_0\ll S^2,\ C\le BZ$ up to constant or $x^{o(1)}$ factors, and $a_0 U_0 Z\ll x^{o(1)}Y^2R^2S^5$ by $YM\asymp x$. Thus the regular bracket including the spectral penalty costs at most
$$
 x^{o(1)}(x\max(1,U_0))^\kappa Y^2R^2S^5 ,
$$
and the second bracket costs $x^{o(1)}(Y^3R^3S^4+Y^2R^2S^5)$. Multiply by the norm bound and compare to $(Y^2R^2S^3)^2$. Cancelling before passing to exponent upper bounds gives exactly the last two conditions of (3). Apply this comparison at the actual dyadic lengths of the rough factors; the resulting conditions are monotone in those lengths. Every fixed epsilon or log loss fits into the initial strict gaps. This proves the lemma.

**Closing prime-product boxes.** Use partial summation on the original prime intervals and expand the von Mangoldt function on **each** by the order-three Heath–Brown identity. A prime power in an original block of size $P\gg x^c$ costs $O(x^{1-c/2+o(1)})$ in the summed discrepancies by counting powers, the other inputs and the divisors of $|N-m|$; treat $m=N$ separately at $O(x^{3/5+o(1)})$. Restrict each original block to $P^-\ge z_0$, which preserves the primes and restricts all resulting factors. Localize the at most twelve factors in relative-width $\log^{-L}x$ boxes. A box touching an original block boundary contributes to a strip $O(P\log^{-L}x+1)$ wide with $O(x\log^{-L}x+x/P)$ input pairs. Cauchy–Schwarz and the preceding divisor moments preserve any desired log saving by increasing $L$. Make the same separation at total-product endpoints.

Each Möbius factor is $O(x^{1/3})$. If any length falls in $[x^{3\rho},x^{1/3+\rho/4}]$, put that factor in the short Siegel–Walfisz slot and group the others. The rough restrictions on $1,\mu,\log$ preserve coprime Siegel–Walfisz: for the first use $1*(\mu 1_{P^+<z_0})$, for the second $\mu*1_{P^+<z_0}$, and for a log use partial summation on the first. The smooth convolution factor above $Y^{1/2}$ has reciprocal mass $O_A(\log^{-A}x)$, by Rankin with exponent $1/\log z_0$. Below it apply the usual coprime Siegel–Walfisz estimate. Grouped divisor-bounded coefficients can be truncated with the preceding log-moment argument; for a rough Siegel–Walfisz coefficient the divisor truncation is also Maynard II Lemma 6.5. Reserve $x^\rho$ between the first capacity and the input length.

If there is no such factor, all but one or two factors have total length $x^{O(\rho)}$. The long factors are free rough integers, possibly with one logarithm. For two of them use Maynard II Lemma 6.11 twice as in the proof of Proposition 5.2, then its Lemma 7.1. The latter is pointwise in the modulus and uniform in primitive classes, with range $q\le(x/M_{\rm small})^{2/3}x^{-2\epsilon}$, which contains $x^{3/5}$. The fundamental-lemma approximation in 6.11 is uniform here: at length $Y'\gg x^c$, truncate the $z_0$-sieve at $x^{o(1)}$ with inverse-log-power error, bounding its positive error on the contributing congruences by the same two-free-variable estimate after absorbing the small divisors in $M_{\rm small}$. Equivalently, sandwich both free indicators by upper and lower fundamental-lemma weights of length $x^{1/\log\log x}$, apply the smooth estimate to each resulting term after grouping both small divisor variables with $M_{\rm small}$, and evaluate the main-term sandwich difference using the fundamental lemma. Applied to absolute input weights for the sandwich error, this costs $O_A(x/\log^A x)$ after the modulus sum. For one long free variable the same sandwich and counting in a primitive class gives progression error $O(x^{o(1)})$ per small tuple and modulus, and the main-term relative error is smaller than any inverse log power. Coprimality restrictions in the reduced mean are kept. All free smooth cutoffs permit partial summation and differences of prefixes. This closes the boxes using published results alone. [Maynard II, Lemmas 6.5, 6.11, 7.1, proof of Proposition 5.2](https://ora.ox.ac.uk/objects/uuid%3Ad75350eb-1358-474a-b070-0b4b5ad720b2/files/s9c67wn95k#page=13)

## 4. Sieve support and total levels

Use the ordinary dimension-one upper and lower weights. At fixed accuracy their sieve remainders can be written as sums of products of independent weights after partitioning the decreasing prime vectors into size bins. The ordinary supports satisfy the prefix-square inequalities
$$
 p_1\cdots p_{i-1}p_i^2\le D \qquad(i\ge1).
$$
In particular they split between any pair of capacities with product $D$. For each bin take a support witness, group its slot indices according to the split and expand the independent prime sums, retaining permutation factors for equal size bins. Inflating endpoints and adding the common small weight of length $D^\xi$ costs $x^{O(\xi)}$, absorbed after reserving strict power gaps. This provides actual factorable coefficients in (3). A pointwise assignment depending on an unbinned modulus would not suffice. A cross-slot repeated prime larger than $D^{c(\xi)}$ costs at most $O(x^{1+o(1)}D^{-c(\xi)}+D^{1+O(\xi)+o(1)})$, by summing $x/d+1$ over the square-divisible moduli. The same argument handles pin coincidences. [Iwaniec, *A new form of the error term in the linear sieve*](https://doi.org/10.4064/aa-37-1-307-320) · [Lichtman, ANT 19, Theorems 2.10, 2.12, Lemma 5.3 and §5](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=21)

For the main terms pre-sieve at $u_0=D^{\xi^2}$ with weights of length $D^\xi$. The one-sided dimension bound for $g_N$ follows by deleting primes from $g_0$, with $g_0(2)=0,\ g_0(p)=1/(p-1)$ otherwise. The fundamental lemma gives $V_N(u_0)(1+O(e^{-1/\xi}))$. On the remaining polynomial slots deleting primes of $N$ changes reciprocal sums by $O_\xi((\log N)/u_0)$. Their total absolute mass is $\ll\prod_{u_0\le p<y}(1+g_0(p))\ll \xi^{-O(1)}$. Thus the small-weight error tends to zero after normalization as $\xi\downarrow0$. This also works for both levels of a Buchstab expansion with prescribed large primes. All such primes in the retained estimates lie below the two input primes. The factor for a prescribed prime is $1/(q-1)$; summation supplies $d\beta/\beta$ for $\beta=\log_x q$.

**Published levels.** Take $t=11/20,\ b_0=3/25$. With $v_1=\nu,\ v_2=b,\ v_3=t-\nu-b$, (3) reduces to
$$
 2t-b\le1,\qquad \kappa(2t+b)+2t+3b\le2,\qquad 3t+b\le2 .
$$
They hold for $1/10\le b\le1/5,\ 0\le\nu\le1/3$. In this paragraph and below reserve $A=Yx^{-\rho}$ in the first slot, use a slightly smaller total level, and take the exponent of the sieve support slightly smaller still. The power gaps absorb the possible $O(\rho)$ excess in the input exponent. For example a reduction in total level by $K\rho$, $K$ a sufficiently large fixed constant, absorbs the $O(\rho)$ changes in every displayed linear form with positive coefficient of $t$.

For the base upper sieve, if the largest prime has exponent at least $v=2t-1=1/10$, freeze it in the middle. Split the remaining primes between the peripheral bins of capacities $A,D/(Ax^b)$. At each step the square of the next prime is at most the product of the two unused capacities. When all primes are smaller than $x^v$, fill three bins of capacities $A,x^v,D/(Ax^v)$ greedily. On first failure at $p$ with current products $a',b',c'$, freeze $b'p$. Its exponent lies between $v$ and $2v$; $a'p>A$ and $a'b'c'p^2\le D$ imply $c'<D/(Ab'p)$. Pack the remaining tail into the peripheral bins. A frozen Buchstab prime up to $x^{1/5}$ can be prepended to an ordinary quotient lower vector for this base because $q^2\le D$ and the quotient level is $D/q$. If $b=\beta\in[3/25,1/5]$ is put directly in the middle, the quotient is two-factorable at any total level approaching
$$
 \theta_P(\beta)=\min\!\left(\frac{1+\beta}{2},\frac{2-(3+\kappa)\beta}{2+2\kappa}\right).
 \tag{4}
$$
Indeed $3\theta_P+\beta\le2$ by testing the endpoints and the intersection of its arms. Both peripheral capacities are nonnegative and the third is positive before taking the limit. This proves the published levels using Lemma 3.1 and the prime-box reduction.

**Levels using v1.** Apply Proposition 5.2 of the specified version with moving primitive class of size $x^{1+o(1)}$. Its last two spectral conditions on a triple $(A_1,A_2,A_3)$ in exponent coordinates are
$$
 \kappa+\nu+A_1+5A_2+2A_3\le2,\qquad
 2\kappa(\nu+A_3-A_2)+\nu+A_1+5A_2+2A_3\le2 .
$$
It also requires $A_1\le\nu,\ 2\nu+A_2+2A_3\le1$. With the original prime $\nu=\alpha$, two capacities $(\alpha,t-\alpha,0)$ give the ordinary two-factorable sieve at levels up to
$$
 B(\alpha)=\min(1-\alpha,(2-\kappa+3\alpha)/5).
$$
With a decomposed input $\nu\le1/3+O(\rho)$ and middle exponent $b$, the permissible middle interval is
$$
 v=2t-1\le b\le u(t)=\min\!\left((2-\kappa-2t)/3,\ (2-(2+2\kappa)t)/(3-4\kappa)\right),
 \quad b\le t-\nu .
$$
At $t_0=249/448$ one has $2v\le u(t_0)$, with strict room on lowering $t$. Taking $b_0=43/500=0.086$ gives $b_0<u(t_0)$. The same greedy proof gives the uniform upper at $b_0$ and the lower with one pin up to $1/5$, since $1/5<u(t_0)$. On the direct branch a pin of exponent at most $1/5$ fits the first capacity. All these are ordinary weights: the surcharge $81/10^6$ bounds the increment for the modified upper weight in published Proposition 4.4. No exceptional prefixes are deleted from the weights used here. [Lichtman v1, Propositions 5.2, 6.5, Lemma 6.3](https://arxiv.org/pdf/2309.08522v1#page=21) · [Lichtman, published Proposition 4.4](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=18)

For one prescribed prime the better middle-slot level is
$$
 \theta(\beta)=\min((1+\beta)/2,(2-\kappa-3\beta)/2).
 \tag{5}
$$
Use it where $\theta(\beta)>t$, $t\ge t_0$. Then $25/224=2t_0-1\le\beta\le1/5$. Substitution of the two arms in the spectral inequalities, splitting at $25/128$, verifies their closure on this full interval. The final peripheral exponent is positive for $\nu\le1/3$. For smaller $\beta$ the base is available. In particular $\theta(\beta)<t_0$ for $\beta<25/224$. A smaller starting cutoff by itself gives no one-step saving on this part.

**A higher one-pin lower sieve at a smaller cutoff.** Put $T=57/100,\ d=267/2500,\ v=2T-1=7/50,\ u=u(T)=0.21375,\ w=u-v=0.07375$. For $0.086\le\beta\le0.141$, take $y=\min(d,\beta)$ in exponent units. In the lower sieve for multiples of $q$, the unfrozen primes have exponent at most $y$ and obey the prefix-square inequalities at level $T-\beta$.

If two or more unfrozen primes exceed $w$, freeze the first two in the middle. Their combined exponent $b$ satisfies $v\le2w<b\le2d\le u$. Place $q$ in either peripheral bin that holds it; the larger has capacity exponent at least $(T-b)/2>0.178$. The remaining tail packs by the prefix-square inequalities. If there is at most one unfrozen prime exceeding $w$, place it, when present, in the middle bin of exponent $v$. Place $q$ in a peripheral bin; $2\beta<T-v$. Continue with the remaining primes, all of exponents $\le w$, using three bins. At a first failure the middle product times the failing prime now has exponent in $(v,v+w]$. The first-bin failure and the prefix-square inequality leave the third bin small enough for the two-bin continuation, exactly as above. If no failure occurs use the original three capacities. This gives the level $T$ for the one-pin lower sieve at cutoff $x^y$ for the entire stated interval. The argument applies to zero and one unfrozen prime as well.

## 5. Buchstab subtraction and the staircase

Write $\bar F=e^{-\gamma_E}F,\ \bar f=e^{-\gamma_E}f$ for the usual dimension-one sieve functions. The scaled upper coefficient at cutoff $x^b$ is $\bar F(t/b)/b$. Its derivative in $b$ is $-\bar f(t/b-1)/b^2$; the value at $b=1/5$ is $2/t$. Partition the integers excluded as the cutoff increases by their least sieving prime. On the first step the quotient has lower coefficient $\bar f(\tau(\beta)/\beta-1)/\beta$, where $\tau=\max(t,\theta)$ or $\max(t,\theta_P)$. Endpoints and quotient cutoffs can be frozen in bins by monotonicity; repeated prime divisors cost the square-divisor error of §4. Summing $1/(q-1)$ over bins and letting their width tend to zero, the ordinary cost is at most
$$
 \frac2t-A(t),\qquad
 A(t)=\int_{b_0}^{1/5}
 \left[\bar f(\tau(\beta)/\beta-1)-\bar f(t/\beta-1)\right]\frac{d\beta}{\beta^2}.
 \tag{6}
$$
The delay identity cancels the full baseline, including the part with $t/b_0>5$.

For the extra level $T$, set $y=\min(\beta,d)$. If $\beta>y$, apply Buchstab once more to the first quotient. Before applying the stronger lower at $x^y$, the reference lower at $x^y$ has level $\tau-\beta$. For $\beta\in[0.086,0.141]$ the corresponding double upper can use total level $\tau$ for every second pin $r=x^\delta,\ y\le\delta\le\beta$. On the mixed branch place $q$ in the middle and $r$ in the larger peripheral bin: $2\delta\le\tau-\beta$. Split the quotient upper between the two residual peripheral capacities. At the uniform base the ordered vector including $q,r$ obeys the prefix-square inequalities since $2\beta\le t_0,\ \beta+2\delta\le t_0$. At the direct level put both pins in the first of the two branches since $\beta+\delta\le0.282<1/3$. The stronger lower at $x^y$ and these upper estimates therefore give the additional credit
$$
 J(t)=\int_{0.086}^{0.141}
 \frac{\left[\bar f((T-\beta)/y)-\bar f((\tau-\beta)/y)\right]_+}{\beta y}\,d\beta .
 \tag{7}
$$
For $\beta\le d$ the integral over second pins is empty. Otherwise the identity $(s\bar f(s))'=\bar F(s-1)$ shows that the reference lower at $y$ minus the reference double upper is precisely the original lower at $\beta$, since $(\tau-\beta)/\beta>2$ throughout. The double upper bounds the term with the positive sign in the final upper sieve. The stronger first lower reduces that final upper.

**Certified coefficients.** For the published profile take the constant $C_P=17388199/5000000=3.4776398$. The lower bound on $A(11/20)$ is $7936193662377553287/(5\cdot10^{19})$. For the second profile use $t_0$ and every $i/2500,\ 1390\le i\le1494$; the latter lie between $t_0$ and $153/256$. At $\alpha$ select the highest available row. The base is always available; a direct row is available when $(5t-2+\kappa)/3\le\alpha\le1-t$. For each row take $2/t$ less the rational **lower** bounds for (6) and (7), rounded **up** in units $10^{-7}$. Subtract a further $4\cdot10^{-9}$ for levels $t\le0.59$ by §6. The 106 costs strictly decrease. The base costs $3.434807696$ and the highest row costs $3.3467198$. The certificate lists the intermediate costs, their one-pin and small-pin credits, and the common high-pin credit. This completes (1) once the enclosures below have been justified. [All 106 rational rows](results.json)

## 6. A positive second step past $19/96$, and the direction of switching

Put $q_*=19/96,\ q^*=q_*+10^{-6}$. In this section $q,r$ denote **prime exponents**, with the actual primes $x^q,x^r$. For $q\in[q_*,q^*]$, $t_q=\theta(q)$ satisfies $t_q-3q=-(9/2)(q-q_*)$. The one-step lower at cutoff $q$ therefore vanishes. Lower the first cutoff to $c=0.190$, use total level $t_q$ for its lower, and estimate the subtracted double upper for $c\le r\le q$.

As reference use the reciprocal upper $2/(t_q-q-r)$ throughout. Here every residual sieve argument is at most 3. When it is below 1, sifting only to the residual level gives the same reciprocal bound. The first lower is $2\log((t_q-q)/c-1)/(t_q-q)$, since its argument exceeds 2 and is below 4. Subtracting the integral of the reference upper against $dr/r$ gives, by partial fractions,
$$
 L_0=\frac{2}{t_q-q}\log\frac{t_q-2q}{q}.
$$
On the whole interval $-L_0\le64800000/564046112581$. Indeed use $\log(1-u)\ge-u/(1-u)$ with $u\le(3q^*-\theta(q^*))/q_*$. As long as $r\le(t_q-q)/2$, put $q$ in the middle and $r$ in the larger peripheral bin to attain the reference. Above that point the missing interval has width at most $(3q^*-\theta(q^*))/2$. Use the bilinear Bombieri–Vinogradov theorem at limiting total level $1/2$ on that interval. The upper coefficient is at most $20$, since $1/2-2q^*>1/10$. Replacing the reference there loses at most $9/38000$.

On $0.193\le r\le0.195$, instead put $r$ in the middle and $q$ in a peripheral bin. There $2q\le\theta(r)-r$ and $\theta(r)\ge0.5965>t_q$. Both residual denominators are positive and at most $0.21$. The saving relative to the reference is at least
$$
 \frac{2(0.5965-19/32)}{0.21^2}\,\frac{0.195-0.193}{0.195}
 =\frac{22}{17199}.
$$
Consequently the normalized first lower exceeds $8/10000$ throughout this interval, before its outer $dq/q$ integration. This yields a further credit of at least $4\cdot10^{-9}$ whenever the base level is $\le0.59$. We subtract this rational credit after rounding the corresponding rows in §5. Its support is disjoint from the active one-step integrand and from the small-pin lift in (7). No extrapolation of this small interval to all $q\ge1/5$ is needed.

For the role-reversed test, a rough multiple of a pinned prime $\ell\ge N^{1/3}$ in the complement is either $\ell$ or $\ell\ell'$ with $\ell'$ prime. For $N^{1/4}\le\ell<N^{1/3}$ it may also have exactly three factors, counted with multiplicity. The singleton contributes $O(N^\gamma)$ up to the final cutoff. These conclusions use $n<N$. Upper-sifting the other prime variable after this switch gives an **upper** estimate for the positive population being subtracted, whereas a gain from that population requires a lower estimate. For the positive-sign inner double upper one can compare the two estimates directly. With exponent $r\in[0.193,0.195]$ the remaining rough variable has parameter $u=(1-q-r)/r>2$. In the AG2 switched count its Buchstab density is $\omega(u)/r$. Here $\omega(u)\ge1/2$, since $\omega(u)=1/u$ up to 2 and the delay relation preserves that lower bound afterwards. In units of $dq\,dr\,d\alpha/[qr\alpha(1-\alpha)]$, upper-sifting the other prime with total level $t'\le3/5$ costs at least
$$
 \frac{2(1-\alpha)\omega(u)}{r(t'-\alpha)}
 \ \ge\ \frac{1-\alpha}{0.195(0.6-\alpha)}
 \ \ge\ \frac{1-1/3}{0.195(0.6-1/3)}>12.8 .
$$
The direct reciprocal on this rectangle is $<10.1$. This particular switched upper does not improve the estimate there. Neither comparison excludes other switching arguments. [AG2, §5, change of variables and switched upper sieve](../wave13_1plus1_subgolden_rough_chowla/THEOREMS.md)

## 7. Rational enclosure of the integrals and the roots

In (6) substitute $u=1/\beta$ and write the two arms as $(1+\beta)/2,(H-B\beta)/A$, with $H,B,A$ read from (4) or (5). Put $\beta_j=(2H-A)/(A+2B)$. The active interval in $u$ has lower endpoint $\max(5,B/(H-At))$ and upper endpoint $1/(2t-1)$, capped also at $25/3$ in (4). An empty interval gives zero. The arms meet at $1/\beta_j$ on every nonempty interval used here. Their arguments in $\bar f$ are $(u-1)/2$ and $Hu/A-1-B/A$; that of the baseline is $tu-1$. On these intervals all three arguments are at most 4. For an affine argument $mu+c$ use $[G(mu+c)]/m$, where
$$
 G(s)=\int_2^{\max(2,s)}\frac{2\log(w-1)}{w}\,dw.
$$
For $s>2$ put $v=(s-2)/s$. Changing variables gives integrand $4\operatorname{atanh}(v)/(1-v)$. With $h_j=\sum_{1\le i\le j,\ i\ {\rm odd}}1/i$,
$$
 0\le G(s)-4\sum_{j=1}^{40}\frac{h_jv^{j+1}}{j+1}
 \le\frac{4v^{42}}{1-v},\qquad 0\le v\le1/2 .
$$
The tail follows from $h_j\le j$. Compute interval differences using the **lower** upper-limit value minus the **upper** lower-limit value for positive terms, and reverse them for the subtracted baseline. Round integral endpoints outwards in units $10^{-20}$.

For (7) divide $[0.086,0.141]$ into 80 equal closed cells $[l,h]$. Write $y_l=\min(l,d),y_h=\min(h,d),\ S=\lceil 25(T-l)/y_l\rceil/25$. On the active part, the lower-sieve arguments $s$ between $(\tau-\beta)/y$ and $(T-\beta)/y$ lie in $[3,S]$, with $S\le6$. The delay equation gives
$$
 \bar f'(s)=\frac{\bar F(s-1)-\bar f(s)}s,\quad
 \bar F(S-1)=\frac{2+G(S-2)}{S-1}.
$$
The dimension-one functions satisfy $\bar F$ decreasing, $\bar f$ increasing and $\bar f\le e^{-\gamma_E}\le\bar F$. Thus $\bar f(S)\le\bar F(5)<9/16$, the last inequality following from the upper bound for $G(4)$. For $S\le5$ one can also use
$$
 \bar f(S)\le \{2\log(S-1)+(S-4)_+^3/18\}/S.
$$
For $4\le s\le5$ the extra term of $s\bar f(s)$ integrates $G(s-2)/(s-1)$. Bound $2\log(w-1)/w\le w-2$ and $s-1\ge3$ to get the cubic remainder. For $3\le s\le4$, $\bar f(s)=2\log(s-1)/s$ exactly. These formulas also show why continuing that logarithm past 4 without an error term would invalidate the credit.

Use the smaller valid upper value $f_{\rm hi}$ and the lower value $F_{\rm lo}$ above. Round $d_S=\max(0,(F_{\rm lo}-f_{\rm hi})/S)$ **down** in units $10^{-7}$. Since (5) is increasing on these cells, their total guaranteed contribution is the sum of
$$
 (h-l)\,\frac{[T-\max(t,\theta(h))]_+\,d_S}{h y_h^2}.
$$
This expression bounds the integral from below even if only a subinterval has a positive level gain; a crossing cell with nonpositive infimum receives zero. The smallest and largest occupied slope indices $25S$ can be checked from the 80 cell endpoints. All logarithms for these bounds and for $I$ use $2\sum_{j=0}^{31}v^{2j+1}/(2j+1)$ for $\log((1+v)/(1-v))$, with error between zero and $2v^{65}/(65(1-v^2))$.

For a constant row $c$ on $[a,b]$ its contribution to $U_C$ is exactly $c[I(a)-I(b)]$. Outward evaluation and rational bisection give the following bounds.

| Profile | Upper bound for $M$ at the left endpoint | Lower bound for $M$ at the right endpoint | $U_C$ at the benchmark |
|---|---:|---:|---:|
| Published | $-0.0000000000003555804$ | $0.0000000000002678886$ | $[1.57184145533678082,1.57184145533678083]$ |
| Including v1 | $-0.0000000000002614214$ | $0.0000000000003192117$ | $[1.81186120792878937,1.81186120792878939]$ |

All rows have $C\ge3$, while $I\le\log2$. Hence on each open piece $M'_C=(C-1-2I)/[\gamma(1-\gamma)]>0$. The integrated profile is continuous across its finitely many jumps. The endpoint signs prove existence and uniqueness. The independent Lean proof isolates the rounded rational lower cut of this same zero using strictly interior witnesses, monotonicity of the primitive series, and a uniform bound of $10^{-16}$ on the margin tail after 22 pairs. It also checks both endpoint signs for **every** tagged rational logarithm sample of its specified mesh.

## 8. Proof artifacts

The standalone Lean package defines natural primality by $p\ge2$ and the usual condition that every divisor is 1 or $p$; it proves equivalence with the prime predicate in the finite factorization proof. Its final theorems $\texttt{two_primes_published}$ and $\texttt{two_primes_preprint}$ conclude exactly $\exists p\,q:\mathbb N,\ \mathrm{Nat.Prime}(p)\land\mathrm{Nat.Prime}(q)\land p+q=N$. Their hypotheses are the integer ceiling cut, a positive normalization, a tagged logarithm sample, an upper bound on $rb$ and the measured score lower bound for that same target. Such tagged samples exist. Taking $W=\lceil W_N\rceil$ changes asymptotic coefficients by $o(1)$.

The kernel checks the finite convolution identity and extraction, the exponent inequalities, the two-bin tail and the full three-bin packing for every decreasing seed vector, the rational dense-divisibility obstructions, the sieve monotonicity and derivative comparisons used in the quadrature, the Taylor tails, the 106 budget checks, both open root enclosures and the independent high-pin rectangle. The use of the published dispersion and sieve theorems, the passage to real delay functions and their integrals, and the estimates of the actual prime-box remainders are analytic arguments in §§1–7. The Lean proofs make no assumption that all even numbers satisfy the score inequality. [Rational certificate](results.json) · [Fraction generator and verifier](sub370_rough_chowla_lab.py) · [Lean package](../../lean/Sub370RoughChowla1Plus1/Sub370RoughChowla1Plus1.lean) · [Prime-pair theorems](../../lean/Sub370RoughChowla1Plus1/Sub370RoughChowla1Plus1/Conclusion.lean)

From the track directory, run the first command. Run the remaining three from the Lean package directory. The toolchain is Lean 4.36.0 with an empty Lake dependency list. The audit covered 1,015 declarations defined in the package modules and permits only the standard dependencies $\texttt{propext}$, $\texttt{Classical.choice}$ and $\texttt{Quot.sound}$.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub370_rough_chowla_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub370RoughChowla1Plus1
~~~
