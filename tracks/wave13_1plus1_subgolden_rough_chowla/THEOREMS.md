# AG2. Moving-residue sieve bounds for the rough Goldbach correlations

For the ordered binary Goldbach problem, the rough-correlation model margin has a unique zero between **0.3995915010887 and 0.3995915010888** for the sieve profile derived from Maynard’s published dispersion estimate. A second calculation, using Lichtman's moving-residue preprint, places the threshold between **0.3784387898592 and 0.3784387898593**. Both intervals describe zeros of specified sieve bounds. The distribution estimates used in both calculations are unconditional. Obtaining prime pairs for *every* large even integer still requires a pointwise lower bound for the two rough correlations.

Let $N$ be even, $z=\lceil N^\gamma\rceil$, and $J=[z,N-z]\cap\mathbb Z$. Write $fg=\sum_{m=0}^N f(m)g(N-m)$ for ordered counts. All indicators vanish outside $J$. Let $a$ indicate primes, $r$ integers with no prime factor below $z$, $b_j$ the rough integers with $\Omega=j$ counting multiplicity, and $s=(-1)^\Omega r$. Set
$$
 W_N={\mathfrak S(N)N\over\log^2 N},\qquad
 \mathfrak S(N)=2\prod_{\ell>2}\left(1-{1\over(\ell-1)^2}\right)
              \prod_{\substack{\ell\mid N\\\ell>2}}{\ell-1\over\ell-2}.
$$
The products run over primes. All logarithms are natural.

**Theorem 1 (pointwise test).** Fix $1/3<\gamma<1/2$ and $\eta>0$. For each profile $T$ in the first three rows below, define
$$
 I=\log{1-\gamma\over\gamma},\qquad
 U_T(\gamma)=\int_\gamma^{1/2}{2\,d\alpha\over T(\alpha)\alpha(1-\alpha)}.
$$
For all sufficiently large even $N$, $rb_2\le(U_T+o(1))W_N$, uniformly in the target. In particular,
$$
 3rr+ss\ \ge\ (4U_T+\eta)W_N
 \quad\Longrightarrow\quad \exists\,p,q\ge2\text{ prime},\quad p+q=N,\quad p,q\in J.
 \tag{1}
$$
Here a limiting sieve level $t$ means that every sufficiently close fixed exponent **below** $t$ is available. With $\kappa=7/32$, put
$$
 \begin{split}
 P(\alpha)&=\tfrac12+\max\{0,\min((5\alpha-2)/12,(3-5\alpha)/22)\},\\
 B(\alpha)&=\max\{\tfrac12,\min(1-\alpha,(2-\kappa+3\alpha)/5)\},\\
 T(\alpha)&=\max\{5/9,B(\alpha)\}.
 \end{split} \tag{2}
$$

| Dispersion input for the sieve | Effective level | Strict model threshold, outward interval |
|---|---|---|
| Published, Maynard III, Proposition 5.3 (arXiv numbering) and convolution BV | $P$ | $(0.3995915010887,0.3995915010888)$ |
| Preprint, Lichtman, Proposition 5.2 with a unit third factor, and BV | $B$ | $(0.3854165758129,0.3854165758130)$ |
| Same preprint, also using prime decomposition and the factorization of the upper sieve support | $T$ | $(0.3784387898592,0.3784387898593)$ |
| Classical square-root comparison | $1/2$ | $(0.4056528067066,0.4056528067067)$ |
| Hypothetical unrestricted $4/7$ on every semiprime slice | $4/7$ | $(0.3775406687981,0.3775406687982)$ |

The first two profiles give estimates for the well-factorable remainder at the indicated levels. The $5/9$ term in the third is an **upper-sieve** level for specially supported weights. Its proof uses a smaller sifting cutoff with the same leading coefficient. In particular (2) gives no assertion of $5/9$ for arbitrary two-factorable weights at the balanced endpoint. Here and below the thresholds are exact for the displayed models and bounds. Global optimality among dispersion methods is open. [Maynard, *Primes in arithmetic progressions to large moduli III*](https://ora.ox.ac.uk/objects/uuid%3Ada3b7279-d413-4ab1-962e-afa5d67507c2) · [Maynard, statement of Proposition 5.3](https://arxiv.org/pdf/2006.08250#page=9) · [Lichtman, arXiv:2309.08522v1, Proposition 5.2](https://arxiv.org/pdf/2309.08522v1#page=21)

## 1. The finite counts and the measurement at a target

Above the cube root $r=a+b_2,\ s=-a+b_2$. A product of three allowed factors is at least $z^3>N-z$, including the endpoint $N=z^3$. Write $H=(rr-ss)/4,\ K=(rr+ss)/2$. Bilinearity and reflection give
$$
 ab_2=H,\quad aa+b_2b_2=K,\quad aa=K-b_2b_2=K+H-rb_2,\quad aa=ar-H. \tag{3}
$$
Thus $4aa=3rr+ss-4rb_2$. Given $ar\ge L,\ rb_2\le U,\ b_2b_2\le V$ in count units, the real pair-table minimum, when feasible, is
$\max(0,L-H,K+H-U,K-V)$. Indeed the three entries of the symmetric table are $x,H,K-x$, and each inequality is precisely a lower bound on $x$ in $[0,K]$. Every convex combination of these lower bounds is bounded above by their maximum.

For $z\le t\le\sqrt N$ split $b_2=b_{<t}+b_{\ge t}$ according to the *smaller* prime factor. Put $R_t=1_J1_{P^-(m)\ge t}$ and $a_{<t}=a1_{m<t}$. The exact identity, using the same window throughout, is
$$
 r=R_t+a_{<t}+b_{<t},\qquad rb_2=R_tb_2+a_{<t}b_2+b_{<t}b_2. \tag{4}
$$
A prime between $z$ and $t$ is divisible by itself. At $N=54,z=4,t=7$, the representation $5+7^2=54$ contributes one unit to the middle term. The respective counts on the right are 2, 1 and 0. In the asymptotic calculation this boundary costs at most $t=o(W_N)$. Raising the cutoff in the first term preserves the upper coefficient $2/T$ on the branch $sF(s)=2e^{\gamma_E}$. Adding the nonnegative second and third terms to that same sieve budget gives no saving over the original budget. Chen's more elaborate signed, weighted inequalities concern particular sequences and have their own remainder terms.

In the model $rr/W_N=(1+I)^2,\ ss/W_N=(1-I)^2$, so $K/W_N=1+I^2,\ H/W_N=I$. Positive room in the direct upper row means
$$
 M_T=1+I+I^2-U_T>0. \tag{5}
$$
The prime lower sieve contributes zero on this strip for all the levels used here. Section 5 checks the additional $b_2b_2$ row. Equation (1) follows from the **actual** identity (3) and the asymptotic upper bound once its relative error is below $\eta/4$. The model lower bound on an actual target is a separate arithmetic input.

## 2. Which residues and which sequences the sources cover

In a dispersion box let $x$ denote its product scale, $n\asymp x^\nu$ the selected input factor, and $A_0=N$ the residue. The sieve uses $(d,A_0)=1$. A bound with an implied constant depending arbitrarily on $A_0$ cannot be specialized uniformly to this family.

| Source | Quantifiers and applicability |
|---|---|
| Pan–Ding (1979), stated in Wu (2004), Lemma 2.3 | The maximum over reduced residues is inside the modulus sum. The range is $\sqrt{x}/(\log x)^C$. It covers the moving class for prime-times-coefficient sums. The 1992 reference is the Pan–Pan book cited by Wu for the formulation. [Wu, Lemmas 2.2–2.3 and bibliography](https://arxiv.org/pdf/0705.1652#page=6) |
| Fouvry–Iwaniec (1980, 1983) and Fouvry (1984) | The 1980 theorem treats the indicator of integers free of primes below $z\le x^{1/883}$, for $1\le \lvert a\rvert\le x$, with $q<x^{11/21}$. This sequence includes many factor orders. The 1983 prime theorem at $9/17-\epsilon$ allows dependence on $a$. Fouvry's 1984 bilinear Theorem 1 gives polylogarithmic uniformity in $a$. [1980 paper, printed p. 136](https://people.math.ethz.ch/~kowalski/fouvry-iwaniec-on-a-theorem.pdf#page=2) · [1983 paper, p. 199](https://matwbn.icm.edu.pl/ksiazki/aa/aa42/aa4226.pdf#page=3) · [1984 paper, Theorem 1](https://people.math.ethz.ch/~kowalski/fouvry-bombieri-vinogradov.pdf#page=3) |
| Fouvry (1987), Corollary 2(i), and Wu (2004), Lemmas 2.5–2.9 | Fouvry covers $\lvert a\rvert\le x$ at $5(1-\nu)/9-\epsilon$ for $\epsilon\le\nu\le1/10$. Neither input prime in the cubic strip has that length. Wu's different Lemma 2.5 restricts $\lvert a\rvert\le(\log x)^A$. Its relevant branch below $1/2$ has level $1-\nu$. His Lemmas 2.8–2.9 have $a$-dependent constants. The special $11/20$ case in 2.8(C.3) also requires its prime modulus factor to have size at most $x^{1/3-\epsilon}$. [Fouvry, pp. 620–621](https://www.numdam.org/article/ASENS_1987_4_20_4_617_0.pdf#page=5) · [Wu, §§2–3](https://doi.org/10.4064/aa114-3-2) |
| Bombieri–Friedlander–Iwaniec (1986), Theorem 10 | $4/7-\epsilon$ for primes with well-factorable weights and a constant depending on $a$. A modulus $q_1d$ with a prescribed large prime $q_1$ need not even admit the factorization of the two supports at their geometric mean. [BFI, p. 209](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf#page=7) |
| Cai (2002, 2008) and Wu, *Chen's double sieve*, part II | Cai's 2002 result counts $p+2=P_2$. His 2008 Goldbach result and Wu's sequel count prime plus at most two primes. Wu's Lemmas 2.1–2.2 are weighted **combinatorial inequalities**. The sequel uses $Q=N^{1/2-\delta}$ in its original double sieve. The 2004 paper is arXiv:0705.1652. The identifier arXiv:0709.3764 refers to the sequel, published in 2008. [Cai 2002](https://doi.org/10.4064/aa102-4-5) · [Cai 2008](https://doi.org/10.1016/j.jnt.2007.04.010) · [Wu, part II](https://doi.org/10.4064/aa131-4-5) |
| Maynard III (published 2025), Proposition 5.3 | The allowable residues share a residue class modulo the first modulus factor. A single, varying Goldbach target satisfies that compatibility exactly. Either prime can occupy the Siegel–Walfisz slot. Section 3 derives $P$. [Published paper](https://ora.ox.ac.uk/objects/uuid%3Ada3b7279-d413-4ab1-962e-afa5d67507c2) · [Proposition 5.3](https://arxiv.org/pdf/2006.08250#page=9) |
| Lichtman (published 2025), Theorem 2.10, Lemma 5.3, Proposition 5.5 and Corollary 5.6 | Supplies Iwaniec's usual sieve and the passage from a factorization of a support vector to factorizations of its **coefficients**. The prime-tuple distribution statement in this paper fixes the residue. We reuse its combinatorial construction and the product decomposition. [*Algebra & Number Theory* 19, §§2, 5](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf) |
| Lichtman, verified arXiv:2309.08522v1 | Theorem 1.7 gives $153/256-\epsilon$ for **primes** with triply well-factorable weights and $0<\lvert a\rvert<x^{1+\epsilon}$. $66/107-\epsilon$ has the smaller residue range. Proposition 3.1 has a selected factor at most $x^{1/3+\epsilon}$. Proposition 5.2 gives the more flexible explicit inequalities used below. Section 6 treats the anatomy of ordinary sieve support. [Theorem 1.7](https://arxiv.org/pdf/2309.08522v1#page=4) · [Propositions 3.1–3.2](https://arxiv.org/pdf/2309.08522v1#page=9) · [Proposition 5.2 and §6](https://arxiv.org/pdf/2309.08522v1#page=21) |
| Li (published 2026), Lemmas 2.1–2.2 | The paper states weighted, anatomy-dependent claims for primes and prime products in the class $N$, citing Lichtman's preprint. Lemma 2.2 places the product-box endpoints at exponents summing to one relative to $N$. Its displayed mean uses coprimality with $N$. Our proof below establishes the reduced mean with the actual modulus on all needed product scales, directly from the moving-residue inputs. [*Mathematical Reports* 28, pp. 39–61](https://imar.ro/journals/Mathematical_Reports/Pdfs/2026/1_2/3.pdf#page=4) |

## 3. Distribution and the sieve coefficient

For a prime-product box with weights $c_m,e_n$, write the discrepancy
$$
 \Delta(d)=\sum_{m,n}c_m e_n
 \left(1_{mn\equiv A_0\bmod d}-{1_{(mn,d)=1}\over\varphi(d)}\right).
$$
A usable box estimate is $O_{C,\epsilon}(x\log^{-C}x)$ for every $C$ in the signed sum with the stated remainder weights. Fixed logarithmic factors can be paid by increasing $C$.

**Published profile.** Put $Q_1=x^v,\ Q_2=x^{1/2+\delta-v}$. Select the *larger* prime in the Siegel–Walfisz slot $n$, so $\nu=1-\alpha$. Up to strict power margins, Maynard III, Proposition 5.3, requires
$$
 7v+12(1/2+\delta-v)<4,\qquad 2\delta+v<\nu,\qquad \nu<1-v .
$$
The admissible interval for $v$ is
$( (2+12\delta)/5,\min(\nu-2\delta,1-\nu))$.
It is nonempty for $0<\delta<\min((5\alpha-2)/12,(3-5\alpha)/22)$. In the iterated supremum take $b=A_0\bmod q_1$, and then $a=A_0\bmod q_1q_2$, omitting nonreduced moduli. The result bounds the sum of absolute discrepancies on the factor rectangle. Each modified Iwaniec coefficient splits at $Q_1Q_2$. Dyadic subrectangles satisfy the same inequalities because, in unmixed form, the upper constraints involve $Q_1^7Q_2^{12}$, $Q_1^3Q_2^2/x$, and $Q_1n$, all nondecreasing in the support sizes. Primes restricted to a subinterval satisfy the Siegel–Walfisz estimate by subtracting endpoint estimates. In the remaining range use convolution BV. This proves the first profile, including its switch at $8/17$. [Maynard, Proposition 5.3 and definition (4.1)](https://arxiv.org/pdf/2006.08250#page=9) · [Motohashi, induction principle (1976)](https://www.jstage.jst.go.jp/article/pjab1945/52/6/52_6_273/_article) · [Convolution BV, BFI (1.5)](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf#page=4)

**Direct preprint profile.** Now $n$ is the *smaller* prime, of length $x^\alpha$. With $Q_i=x^{v_i}$ and $A_0\le x^{1+o(1)}$, the four exponent conditions in Lichtman's Proposition 5.2, before subtracting a fixed power margin, are
$$
 v_1<\alpha,\quad 2\alpha+v_2+2v_3<1,\quad
 \kappa+\alpha+v_1+5v_2+2v_3<2,\quad
 2\kappa(\alpha+v_3-v_2)+\alpha+v_1+5v_2+2v_3<2. \tag{6}
$$
Choose $v_3=0$ (unit coefficient at 1), $v_1=\alpha-\rho$, and $v_2=t-v_1$. For $t\ge1/2$, the last spectral penalty is at most $\kappa+O(\rho)$, since $\alpha-v_2\le1/2$. The middle inequalities therefore hold if $t<1-\alpha$ and $5t<2-\kappa+3\alpha$. First reserve a strict gap, then choose $\rho>0$ and the proposition's $\epsilon$ successively small relative to it. The powers of each $Q_i$ on expanding (6) are nonnegative, so dyadic subdivision is permitted. This argument uses only a **two**-factorable weight. Convolution BV at the endpoints gives $B$. The direct estimate also treats one prime against the product of two when the chosen prime is at most $x^{1/2}$. The other coefficient for two primes is bounded by a fixed multiplicity. [Lichtman, Proposition 5.2 and its dyadic application](https://arxiv.org/pdf/2309.08522v1#page=21)

**A uniform $5/9$ upper-sieve coefficient for prime products.** For a fixed number $k=1,2,3$ of prime inputs of polynomial sizes, the complement of their product can be upper-sieved with effective level $t_0=5/9$, provided its roughness cutoff is at least $x^{t_0/3}$ up to a fixed power margin. The under-sifting here is essential. The result concerns the main coefficient $2/t_0$ and the weights implementing it.

1. Choose a nominal level $t$ arbitrarily close to $5/9$ from below. Use a slightly smaller working $D=x^{t-O(\rho)}$ and sift at $y=D^{1/3}$. Retaining roughness at $y$ majorizes the required count. Here $s=3$. For the support factorization in Lichtman §6 put
$$
 v=2t-1,\quad
 u=\min\!\left({1-(1+\kappa)t\over 3/2-2\kappa},{2-2t-\kappa\over3}\right).
$$
At $5/9$, $v=1/9$, and $u=193/864>2/9$. Also $t/3<u,\ 2v<1-t$. These inequalities persist with strict margins. In the actual residue factor one can replace $\kappa$ by $(1+o(1))\kappa$.
2. Consider a decreasing vector of prime sizes in $D^{\rm well}$ (all prefix constraints $p_1\cdots p_{j-1}p_j^2\le D$). Every prime in the vector is at most $y$. If $p_1\ge x^v$, choose $b=p_1\in[x^v,x^u]$, as in Proposition 6.5(i). Otherwise $p_3\le p_1<x^v<x^{u-v}$, $p_2^2<x^{1-t}$, and Proposition 6.5(iv) applies. The following construction includes vectors of length zero, one or two and records the power margins. Write $D=x^{t-2\rho}$, let $A$ be the desired first capacity, and take the other initial capacities to be $x^v,D/(A x^v)$. All three are at least one in the stated range of $A$. In the case $p_1<x^v$, greedily insert each successive prime where it fits. If every prime fits, use these three capacities in (6.3). The three left sides have respective exponents at most $1-4\rho,\ \kappa+2(t-2\rho)+3v+o(1),\ (2+2\kappa)(t-2\rho)+(3-4\kappa)v$. The last two are strictly below 2 at $t=5/9$ and at the lower level used below. If a prime $p$ fails to fit, let $a,b,c$ be the products inserted so far. Then $b'=bp$ lies between $x^v$ and $x^{2v}<x^u$. As $ap>A$ and $abc p^2\le D$, we have $c<D/(A b')$. Keep $b'$ fixed. For each remaining prime $q$, the prefix-square constraint gives $q^2\le(A/a)(D/(Ab'c))$ with the current products $a,c$, so it fits in one of these two capacities. This yields (6.5), and Lemma 6.3 gives (6.3). In the case $p_1\ge x^v$, start instead with $b'=p_1\le x^u$ and apply the same prefix-square argument from the second prime onwards. [Lichtman, Lemmas 6.3–6.4 and Proposition 6.5](https://arxiv.org/pdf/2309.08522v1#page=25)
3. To pass from vector support to **weights**, use Iwaniec's modified ordinary linear sieve. Its bounded sum of boxes (for each fixed sieve accuracy) consists of prime factors in fixed size bins, with a separate small-divisor weight of length $D^\xi$. Partition the bin indices into the three groups just found. Formulae (5-14)–(5-17) and the proof of Lemma 5.3 give the three convolution factors. The small-divisor weight can be included in the last group. The upper ends of the bin sizes inflate the capacities by $D^{O(\xi)}$, including this extra weight, absorbed by choosing the sieve accuracy sufficiently small **after** reserving the power gap. The ordering/multiplicity coefficients in the box construction are retained. In more detail, the bins give a bounded number of ordered prime slots at fixed accuracy. Slots in equal bins carry the corresponding permutation factor. A nonempty bin crossing the imposed cutoff has lower endpoint at most $y$, and any support witness for this vector has largest prime at most $yD^{O(\xi)}$. The strict gap to $x^u$ absorbs this inflation. A duplicate prime across two large-prime slots in an expanded convolution has a uniform negligible cost because its modulus has a squared prime $\ell>D^{c(\xi)}$ dividing it. Majorize the discrepancy for each modulus by $O_k((x/d+1)d^{o(1)})$ for the original prime-product sequence, allowing an additional $d^{o(1)}$ for the reduced mean, and sum over these squares. The total is $O(x^{1+o(1)}D^{-c(\xi)}+D^{1+o(1)})$. The small-divisor factor is already squarefree and has disjoint prime support. Restricting the sieving primes to the desired prime set is performed inside these factors. This step uses the ordinary weights $\widetilde\lambda^\pm$. The deliberately altered sieve function $F^*$ in the twin-prime application is unnecessary. [Lichtman, published Theorem 2.10 and §5, in particular (5-17)](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=25)
4. For completeness, the data to which the factorization is applied can be products of primes, including balanced ones. In a box expand **each** prime's von Mangoldt weight by the threefold Heath–Brown identity. Use partial summation for its logarithm. Retain $P^-\ge z_0=x^{1/(\log\log x)^3}$ on each original argument, hence on all new factors. Prime powers of exponent at least two in an original interval of size $P\gg x^c$ cost $O(x^{1-c/2+o(1)})$ in the summed discrepancy, by counting powers, the remaining products and the divisors of $A_0-m$. The single value $m=A_0$ costs $O(Dx^{o(1)})$. There are at most $6k$ variables. Separate the original interval/product cuts by the box lemma (Lichtman Lemma 4.2). Units may be omitted. This lemma permits a fixed number of monomial inequalities, including cuts on each original block. Here is also a direct localization retaining the signed modulus weights. Cut each variable in a dyadic range into relative $(\log x)^{-K}$ cells. A cell crossing an original block endpoint forces its integer block product $u\asymp P$ into an interval of length $O_k(P\log^{-K}x+1)$. The number of possible unweighted pairs $(u,v)$ there, with $uv\asymp x$, is $O_k(x\log^{-K}x+x/P)$. The same bound applies at a total-product endpoint by using $u\asymp x$. Here $P$ is a fixed power of $x$ or larger. Individual-variable cuts are included as exact endpoints. Except at $uv=N$, the sum of absolute congruence and reduced-mean contributions per pair is bounded by a fixed divisor power of $uv$ times a fixed divisor power of $|N-uv|$ plus an additional fixed log power after bounding the mean. Its second moment over all pairs is $O(x\log^{C_k+O(H)}x)$ by Cauchy–Schwarz, the elementary fixed divisor moments and $N\ll x\log^H x$. Cauchy–Schwarz on the boundary pairs saves any requested log power by increasing $K$. $uv=N$ costs $O(Dx^{o(1)})$. The remaining complete cells impose only separate interval indicators. Pay for their polylogarithmic number using the arbitrary saving in the dispersion estimate. This argument does not introduce an arbitrary sign on the product modulus. On dyadic boxes any Möbius variable is at most $O(x^{1/3})$.
5. If a variable has length $Y\in[x^{3\rho},x^{1/3+\rho/4}]$, put it in the Siegel–Walfisz slot and group the rest. The rough-restricted $1,\log,\mu$ in this slot have that property, as in the proof of Theorem 1.7. For example the rough-restricted $\mu$ is $\mu*1_{P^+<z_0}$, by Euler factors. The reciprocal mass of the smooth convolution variable above $Y^{1/2}$ is $O_C(\log^{-C}x)$ by Rankin with shift $1/\log z_0$. Below $Y^{1/2}$ apply Siegel–Walfisz to $\mu$, retaining coprimality. For rough-restricted $1$, inclusion–exclusion gives the same argument. Partial summation handles logarithms and subintervals. Truncate the divisor-bounded grouped coefficient where its divisor function exceeds $\log^L x$. This indicator is at most $\tau(m)/\log^L x$. After moving the absolute modulus sum inside, the divisors of $|mn-N|$ and those of $mn$ contribute fixed powers to the global moments in step 4. The exceptional $mn=N$ again costs $O(Dx^{o(1)})$. Taking $L$ large gives any required log saving, and the surviving log bounds are absorbed by Proposition 5.2. The same truncation applies to divisor-bounded modulus weights in the absolute estimate below. This is the log truncation used in the proof of Proposition 3.1. In the vector factorization take $A=Yx^{-\rho}$. It lies in $[x^\rho,x^{1/3-\rho/2}]$. The $3\rho,3\rho,2\rho$ margins in (6.3) permit replacement of $A$ by $Y$ in Proposition 5.2 with losses of $2\rho,\rho,(1+2\kappa)\rho$, respectively. Take the proposition's own epsilon and bin inflation smaller than the residual margins. This yields the required moving-class discrepancy.
6. Otherwise every Möbius variable and every nonlarge variable has length below $x^{3\rho}$. At most two of the remaining free integer variables exceed $x^{1/3+\rho/4}$. There is at least one for small enough $\rho$. With one, its length is $x^{1-O_k(\rho)}$. Sum it by the rough-integer progression estimate, Lemma 3.4. In the long variable of length $Y$, imposing coprimality in its mean discards at most $O(\omega(q)(Y/z_0+1))$ terms before division by $\varphi(q)$, since shared primes must be at least $z_0$. This lies within the stated progression error. With two, group everything else into length $M=x^{O_k(\rho)}$, and use Proposition 3.2 at $Q\le(x/M)^{2/3-3\epsilon}$, which contains $x^{5/9}$. This estimate is uniform in nonzero residues. It allows absolute values over moduli. Divisor weights, if present, are truncated as above. Logarithms on either free variable are removed by partial summation. To impose individual subintervals on these two free variables, difference upper cutoffs, decompose prefixes into dyadic intervals and retain the total product in a dyadic interval $[x,2x]$. Only lengths comparable to the original two lengths can then contribute, up to constants. These are precisely the two smooth-variable cases in Lichtman's proof of Theorem 1.7. The additional prime blocks only increase their fixed number of small variables. [Lichtman, §3, Lemma 4.2, and proof of Proposition 3.1](https://arxiv.org/pdf/2309.08522v1#page=9) · [Published product version of the decomposition, Proposition 5.5](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=28)

This proves the $5/9$ assertion without applying a prime distribution theorem directly to a balanced semiprime. For $\gamma\ge1/4$, the requested $z$ exceeds $D^{1/3}$. Choose the better of the direct and special-weight bounds separately on each exponent slice to obtain $T$.

**From boxes to the coefficient.** Work first on $N/\log^H N<m\le N-z$. A discarded prefix of length $N/\log^H N$ costs at most that many in the **count**, and $H>3$ suffices. Products in retained boxes have $x\gg N/\log^H N$, hence $N<x^{1+\epsilon}$. Use a fixed partition of the exponent interval and a strictly smaller level than the infimum of the selected branch on each cell. There are polylogarithmically many dyadic or relative-width $\log^{-K}N$ prime boxes. At equal-bin boundaries count a symmetric box with its sorting factorial. Squares or repeated factors cost $O(N^{1-\gamma+o(1)})$ in the summed errors, plus $O(DN^{o(1)})$ at $m=N$ if one extends the window. Thin strips at product endpoints have negligible **count** $O(N\log^{-K}N)$. Equivalently retain endpoints using the localization lemma. Add their length bounds to the upper estimate when discarding them. The unshifted mass follows by PNT and partial summation, replacing each $dp$ by $dp/\log p$. At fixed product $m$ the two-factor density is $d\alpha/[\alpha(1-\alpha)\log m]$, with $\alpha$ the smaller logarithmic factor relative to $m$. Replacing $\log m$ by $\log N$ costs $o(1)$ in the normalized coefficient. This gives one copy of $I$, with no extra $2!$.

For $d$ in the upper sieve all its prime factors are below the original prime cut, so the reduced mean is the box mass divided by $\varphi(d)$. The local complement density is $1/(\ell-1)$ if $\ell\nmid N$, zero if $\ell\mid N$. The latter primes can be omitted. Mertens' formula gives $V(y)=(1+o(1))e^{-\gamma_E}\mathfrak S(N)/\log y$ uniformly for fixed power cutoffs. The omitted large divisors of $N$ change the product by $1+O(\log N/(y\log y))$. The usual **one-sided** dimension bound is uniform, since deleting primes decreases the inverse product. One may first pre-sieve to a fixed threshold to make its error arbitrarily small, with only a fixed factor of level lost (or absorb the fixed divisors into the margin). For either direct upper bound take $y=D^{1/3}\le z$ as well. The product $V(y)F(3)$ then gives exactly the limiting multiplier $2/t$. Take $N\to\infty$ first with fixed mesh, gap and sieve accuracy, then shrink these constants. Continuity on each closed cell and at the finitely many junctions gives the stated integral $U_T$. This argument uses signed errors with the actual upper weights throughout. [Iwaniec, *A new form of the error term in the linear sieve*](https://doi.org/10.4064/aa-37-1-307-320) · [Wu, §2, including the one-sided dimension condition](https://arxiv.org/pdf/0705.1652#page=5)

**The prime lower row.** The triply well-factorable moving-prime level from Theorem 1.7 is $153/256$, and the linear sieve weights require the support argument. On $1/3<\gamma<1/2$ even using that whole level would give $s<2$, hence $f(s)=0$. On the fourth-root strip a concrete genuine lower-sieve level is $t_-=57/112$. If $t_-/\gamma\le2$ take the trivial lower bound. Otherwise use the actual cutoff $z$ and lower weights at a level just below $t_-$. Their largest prime is bounded by $D^{1/2}$ on the support vectors. At $t_-$ one has $t_-/2=(2-2t_- -\kappa)/3$, $t_-/2\le [1-(1+\kappa)t_-]/(3/2-2\kappa)$, and $u>2v$. Thus steps 2–6 above also work for the lower weights with $k=1$, taking a strict margin. The resulting lower coefficient is $(2/t_-)\log(t_-/\gamma-1)$ when active. For the prime row, small primes outside the window cost $O(z)$. This distinction between a prime progression level and an available lower sieve matters when comparing the two LP rows.

For the lower estimate a prime input equal to a prime divisor of $N$ accounts for at most $\omega(N)$ exceptions if primes dividing $N$ are removed from the sifting set. For large prime inputs all other omitted divisors are automatically coprime to the complement.

## 4. Integrating the levels and certifying the zeros

On an affine piece $\theta(\alpha)=A+B\alpha$, bounded away from zero, the contribution from $[l,h]$ is
$$
 \frac2A\log\frac hl+\frac2{A+B}\log\frac{1-l}{1-h}
 -\frac{2B}{A(A+B)}\log\frac{A+Bh}{A+Bl}. \tag{7}
$$
For $A+B=0$ it is
$$
 \frac2A\left(\log\frac hl+\log\frac{1-l}{1-h}+
                        \frac1{1-h}-\frac1{1-l}\right).
$$
Differentiation in $h$ and the zero initial value at $h=l$ verify both formulae. In increasing order the pieces of $P$ switch at $2/5,8/17$. Those of $B$ on the cubic strip switch at $103/256$, where the level reaches $153/256$. For $T$ the breakpoints on the extended strip are $287/864,103/256,4/9$. The two nonconstant lines are $57/160+3\alpha/5$ and $1-\alpha$. In particular $T\ge5/9$ gives $U_T\le(18/5)I<4I$ for $\gamma<1/2$. Also $U_P,U_B<4I$ throughout the open cubic strip, since both profiles exceed $1/2$ on a nonempty open subinterval of every interval of integration.

At the junctions the profiles are continuous. Differentiating (5) gives
$$
 M_\theta'(\gamma)=
 \frac{2/\theta(\gamma)-1-2I}{\gamma(1-\gamma)}>0
 \qquad(1/3\le\gamma\le1/2).
$$
Indeed $\theta\le3/5,\ I\le\log2<7/10$. Consequently each pair of opposite endpoint signs in the opening table isolates the unique root for that profile. For a constant $1/2$ the equation becomes $I^2-3I+1=0$, yielding $I=(3-\sqrt5)/2$ on this interval. For constant $4/7$ it is $I^2-5I/2+1=0$, giving $I=1/2$. The latter level is a comparison assumption for this family.

| Profile and rational cutoff | $I$ | $U$ | $1+I+I^2-U$ |
|---|---:|---:|---:|
| $P,\ \gamma=2/5$ | 0.405465108108 | 1.566143355600 | 0.003723706401 |
| $B,\ \gamma=193/500$ | 0.464157558682 | 1.675974066045 | 0.003625731919 |
| $T,\ \gamma=11/29$ | 0.492476485098 | 1.729682003770 | 0.005327569702 |

Entries in this small table are rounded to nearest. The opening brackets and the enclosures in the certificate use outward rounding. Here are the two independent numerical arguments.

* For every rational logarithm argument, invert if necessary and divide by powers of two to put it in $[1,2]$. With $v=(x-1)/(x+1)$, sum $2\sum_{j=0}^{27}v^{2j+1}/(2j+1)$. The omitted tail lies between zero and $2v^{57}/[57(1-v^2)]$. Apply this also to $\log2$. Rational interval evaluation of (7) and bisection give the thirteen-place endpoint enclosures. The certificate stores separate strict surplus bounds at both endpoints.
* On a rational cell $[l,h]\subset(0,1/2]$, $m(x)=1/[x(1-x)]$ lies in $[m(h),m(l)]$. For each increasing line $u$, decreasing line $v$ and constant floor $c$, the profile $\max(c,\min(u,v))$ lies between $\max(c,\min(u(l),v(h)))$ and $\max(c,\min(u(h),v(l)))$. Multiply the bounds for $m$ and the reciprocal level by the cell width and by 2 for the cost. Summing these Darboux enclosures also works on cells crossing a breakpoint. The Python calculation uses 96 cells per affine piece at the three witnesses. The Lean kernel checks the polynomial surplus bounds on arbitrary tagged refinements of a dyadic grid, with endpoints rounded outwards at each leaf. Continuous integrands on this compact interval are Riemann integrable. The same closed enclosures apply to the integrals by taking refinements of vanishing mesh. A reserved rational gap preserves strictness in the limit.

The kernel brackets are $(399/1000,2/5)$, $(383/1000,387/1000)$, and $(378/1000,379/1000)$, respectively. The finer table uses the rational Taylor certificate. At $11/29$ even the coarser kernel boxes leave more than $2/1000$ between the cost upper endpoint and the lower model score, and between the cost upper endpoint and $4I$. The upper bound at a fixed cutoff holds eventually with any prescribed positive error. For example it allows a tolerance $1/1000$ at $11/29$. A measured score within another $1/1000$ of the certified lower model score then suffices for (1).

## 5. Sifting semiprime plus semiprime

Fix the smaller prime $q$ on the side $qQ=N-pP$, with $q\le Q,\ p\le P$, and use $\beta=\log q/\log N,\ \alpha=\log p/\log N$. For a prime $Q\ge q$ one can sieve its primality at $y=D_2^{1/2}<q$, provided the residual level $D_2$ is a positive power. The sieve parameter is 2 and the leading cost is $2/\log D_2$. For a rectangular box the remainder is the discrepancy for $pP=N\bmod qd$. Each $d$ is a quotient-sieve modulus. The extra prime in the modulus consumes exponent $\beta$.

**What a constant total level would give.** Suppose one actually had the required averaged estimates for the mixed modulus $qd$ uniformly up to $N^{\tau-\epsilon}$, with $\tau>1/2$ and $y<q,p$. Summing $1/(q-1)$ over $q$, then summing the $pP$ mass, would give $b_2b_2/W_N\le I J(\gamma;\tau)+o(1)$, where
$$
 J(\gamma;\tau)=\int_\gamma^{1/2}\frac{2\,d\beta}{\beta(\tau-\beta)}
  =\frac2\tau\log\frac{\tau-\gamma}{\gamma(2\tau-1)}. \tag{8}
$$
The integral diverges at the upper endpoint if $\tau=1/2$. For the proposed $4/7$, at $\gamma=2/5$ the numbers are $J=3.84514301034,\ IJ=1.55907132638$, while $K/W_N=1.16440195389$ in the model. At $1/3$ they are $5.63303269352,\ 3.90452072951,\ 1.48045301392$, respectively. Even the hypothesized mixed progression bound does not give a positive same-parity row at these cutoffs.

**An unconditional finite integral.** Order the two sides so $q\le p$, then multiply the upper estimate by 2 to cover the other order. The diagonal may be counted twice in this upper bound. Let $\beta<\alpha<1/2$ and write $D_2=N^{d-\epsilon}$. For the published bound take the larger of the first two candidates below. Including the preprint gives the full expression
$$
 d(\alpha,\beta)=\max\left\{
 \tfrac12-\beta,\quad
 \min\left(\frac{4-7\beta}{12},\frac{2-\alpha-3\beta}{2}\right),\quad
 \min\left(1-2\alpha,\frac{2-\kappa-\alpha-\beta}{5}\right)\right\}. \tag{9}
$$
Convolution BV gives the first term since the number of possible prime factors of a given modulus $q\ge N^\gamma$ is bounded in terms of $\gamma$. For the second use Maynard III with $Q_1$ the $q$-range, $Q_2$ the $d$-range and $Y=x^{1-\alpha}$ in the Siegel–Walfisz slot. The conditions are $7\beta+12d<4,\ 2(\beta+d)-1+\beta<1-\alpha<1-\beta$. The fixed target supplies compatible residues. For the third use (6) with $v_1=\beta,\ v_2=d,\ v_3=0$ and $Y=x^\alpha$. Then $\beta<\alpha,\ 2\alpha+d<1,\ \kappa+\alpha+\beta+5d<2$. $2(\alpha-d)\le1$ pays for the other spectral constraint. Here $x$ is the retained product scale as in §3. The factors for $q,d$ have precisely the shapes in these statements. The quotient-sieve weight is common on each rectangle and bounded with constant depending only on accuracy. No factorization of a weight supported on a prescribed large prime is needed.

At this upper-bound stage we may drop $q^2\le N-pP$, having restricted the original positive summands $qQ$ by that inequality and sieved at $y<q$. The positive upper majorant counts all sifted quotients. Primes $q\mid N$ can be discarded at cost $O(N^{1-\gamma+o(1)})$, since then $p$ or $P$ divides $N$. For $q\nmid N$ the reduced mean of the box for $qd$ factors as $X_q/[(q-1)\varphi(d)]$, with $X_q$ the mass of inputs coprime to $q$. In fact $y<q,p,P$, so every input is coprime to $d$ and $(q,d)=1$. Apply the sieve main-term estimate before bounding the resulting nonnegative $X_q$ by the whole box mass. Hence the prime sum for $q$ supplies $d\beta/\beta$. Omitting $q\mid N$ from this positive main expression can only decrease it. We obtain the effective bound
$$
 \frac{b_2b_2}{W_N}\le V_\triangle(\gamma)+o(1),\qquad
 V_\triangle=4\int_\gamma^{1/2}\frac{d\beta}{\beta}
 \int_\beta^{1/2}\frac{d\alpha}{\alpha(1-\alpha)d(\alpha,\beta)} . \tag{10}
$$
To justify boundary limits, first omit the corner $\beta\ge1/2-h$. Both smaller primes there are at least $N^{1/2-h}$. The count is bounded by $rb_2$ restricted to this latter small-prime interval, $O((h+o(1))W_N)$ by the direct square-root sieve. Away from the corner BV has a power margin and controls a diagonal strip of width $h'$ at a cost $O_h(h'W_N)+o(W_N)$. Choose successively the box mesh, its power margins, $h'$ and $h$ in the corresponding limiting order. This also covers equal smaller factors. The factor $4$ in (10) is twice the one-dimensional sieve coefficient because the two sides were ordered. [Maynard, Proposition 5.3](https://arxiv.org/pdf/2006.08250#page=9) · [Lichtman, Proposition 5.2](https://arxiv.org/pdf/2309.08522v1#page=21)

For reproducible integration write $w=1/2-\beta,\ \alpha=\beta+w s,\ 0\le s\le1$. In (10) $d=w e$, where
$$
 e=\max\left(1,\min\left(\frac7{12}+\frac1{24w},\frac{4-s}{2}\right),
                  \min\left(2(1-s),\frac{2-s}{5}+\frac{1-\kappa}{5w}\right)\right).
$$
Omit the last term for the published version. At $w=0$ use the continuous limits of the minima. The Jacobian cancels $w$. The function $e$ increases weakly with $\beta$ and decreases weakly with $s$, so opposite corners give rational bounds on each factor of the integrand. At $2/5$, a $64$ by $64$ mesh gives $2.64701550\le V_\triangle^{\rm pub}\le2.68551320$ and $2.45107062\le V_\triangle\le2.49194511$. At $19/50$, the latter enclosure is $[3.15004636,3.20662133]$. The finiteness already follows with the BV term alone. Since $d\le2w$ and $1/[\alpha(1-\alpha)]\ge4$, (10) has coefficient at least $8\log((1/2)/\gamma)$. For $1/3\le\gamma\le2/5$ this exceeds $1+\log^2 2\ge K/W_N$ in the model. Thus neither the extra row nor a convex combination improves any of the first three threshold brackets in the opening table. This comparison is between the specific upper budgets. It places no lower bound on the actual $b_2b_2$.

## 6. The fourth-root strip

For $N\le z^4$, put $E=b_2,\ O=b_3$. Then $r=a+E+O,\ s=-a+E-O$. Expanding the two convolutions, with reflection to interchange factors, gives
$$
 4aa=3rr+ss-4rE-8rO+8EO+4OO,\qquad 8EO+4OO\ge0. \tag{11}
$$
Given $ar\ge L,\ rE\le U,\ rO\le V$, the minimum of $aa$ over the feasible symmetric nonnegative real pair tables is
$$
 \max(0,K+H-U-2V,\ L-H-V,\ 2L-2H-K). \tag{12}
$$
To see sharpness write the upper triangular entries, in order, as $x,y,t,v,j,w$, on the basis $a,E,O$. Then $H=y+j,\ K=x+v+2t+w$. At fixed $x$, put $j=w=0,\ y=H,\ t'=t+w/2$ and preserve $v$. This preserves $H,K,rE$, increases $ar$, and decreases $rO$. The remaining variable $t'$ lies between $\max(0,(K-x-U+H)/2,L-H-x)$ and $\min(V,(K-x)/2)$. Comparing these endpoints gives (12), $H\ge0,\ U\ge H,\ V\ge0,\ x\le K$, and conversely the left endpoint gives a feasible table whenever these hold.

For $1/4\le\gamma\le1/3$ we have the same semiprime mass $I$. The triprime density is obtained by sorting exponents $a\le b\le1-a-b$ and integrating $db/[a b(1-a-b)]$ from $a$ to $(1-a)/2$. Thus
$$
 I_3=\int_\gamma^{1/3}\frac{\log((1-2a)/a)}{a(1-a)}\,da
   =\int_1^{1/\gamma-2}\frac{\log h}{1+h}\,dh,\quad
 U_3=\int_\gamma^{1/3}\frac{2}{T(a)}\frac{\log((1-2a)/a)}{a(1-a)}\,da. \tag{13}
$$
The first equality for $I_3$ uses genuine primes in each input slot, with repeated primes removed at negligible cost as in §3. The substitution is $h=1/a-2$. Apply the direct single-prime versus two-prime convolution with the smallest prime in the selected slot. The $5/9$ floor for three prime inputs was proved in §3. Consequently $rE/W_N\le U_T+o(1),\ rO/W_N\le U_3+o(1)$ even when $I_3$ is nonzero. For example at $\gamma=3/10$ the enclosures are $2.9889687384325<U_T<2.9889687384326$, $0.0815981087<U_3<0.0815981088$, and $0.0226661524709<I_3<0.0226661524710$. At $1/3$, $I_3=U_3=0$ exactly.

**The upper sieve function beyond 3.** Here $T(a)/\gamma\le (153/256)/(1/4)=153/64<3$ throughout. If a stronger hypothetical level gave $3<s\le5$, the delay equations give
$$
 sF(s)=2e^{\gamma_E}\left(1+\int_3^s\frac{\log(t-2)}{t-1}\,dt\right).
$$
In particular $F(s)>2e^{\gamma_E}/s$ for $s>3$. More generally $(sF(s))'=f(s-1)>0$. The decay of $F$ itself thus does not improve the coefficient predicted by extending the reciprocal branch. If $s>3$ at the requested $z$, replacing it by $D^{1/3}>z$ would discard admissible rough integers. The under-sieving used in §3 applies where $D^{1/3}\le z$. [Lichtman, published equation (2-5)](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf#page=9)

**Uniform sign of (12).** Put $C=1+I_3,\ e=I$, so that the model has $H/W_N=Ce,\ K/W_N=C^2+e^2$. Even the optimistic common level $t=3/5$ gives $U\ge(10/3)e,\ V\ge(10/3)I_3$ for the coefficients of our upper budgets. The available prime lower budget is at most $\ell=(10/3)\log\max(1,t/\gamma-1)$. Indeed the lower multiplier $(2/t)\log(t/\gamma-1)$ on the active branch increases with $t$ in this range, by differentiation (its derivative has the sign of $t/(t-\gamma)-\log(t/\gamma-1)>0$). Use the larger $\ell$ and smaller upper budgets in (12) to bound all its rows from above. On 96 equal closed intervals covering $[1/4,1/3]$, exact rational enclosures give uniform upper bounds for its three nonzero candidate rows, in their displayed order, of
$$
 -0.127506427,\qquad -0.610087245,\qquad -2.765582678 .
$$
For reproduction put $v=(1-3\gamma)/(1-\gamma)\le1/3$, $h=(1+v)/(1-v)$ in (13). The integrand becomes $2\operatorname{atanh}(v)/(1-v)$. Its coefficient of $v^k$ is $\sum_{1\le j\le k,\ j\ {\rm odd}}2/j\le2k$. Integrate the terms $0\le k\le36$. The remaining integral lies in $[0,2v^{38}/(1-v)]$. Endpoint monotonicity of $I,I_3,\ell$ therefore encloses all 96 cells. Using differences of $I_3$ gives rational bounds for the weighted integral in (13) as well. Feasibility of the zero row in (12) follows from $U\ge H$ since $C<1.15$, $V\ge0,\ K>0$, and the other rows are negative. The switched bound of §5 also preserves this witness. Throughout the strip its coefficient is at least $8\log(3/2)>K/W_N$ by $C<1.15,\ e<1.10$, and every feasible table has $v\le K$. Thus these dispersion estimates reach below $0.38$ in the cubic strip and yield no positive model LP margin in the fourth-root strip. The pointwise test from (11) still applies to any measured target with a strictly positive margin.

## 7. Verification and formal boundary

The companion Python lab uses the standard library and exact rational arithmetic for every inequality. Its decimal endpoints are displays of outward rational bounds. It recomputes 2,495 finite rows on 499 even targets at five exact ceilings, the threshold brackets, continuum cells and switched integrals. It independently checks 41 prime-pair and ordered prime-quadruple counts by trial division. At $N=12000,z=36$ it obtains $aa=596,\ rr=988,\ ss=272,\ rb_2=213,\ b_2b_2=34$. Both forms of (3) give 596.

The standalone Lean 4.36.0 package uses Init and Std. It proves the finite decomposition, bilinear identities, nonnegative slack and tagged quadrature bounds. It also checks the exact Maynard split interval, an admissible split for Lichtman’s direct estimate and the rational inequalities used at the two sieve support levels. The integral module represents limiting values by their rounded lower Darboux cuts on rational refinements. Its proper-inclusion theorems give the coarser brackets and prove $U_T<4I$ for every rational $1/3\le\gamma<1/2$. The last result bounds the density separately on the two halves of the integration interval. The theorem `two_primes_at_subgolden_cut` uses the exact integer-ceiling condition $(z-1)^{29}<N^{11}\le z^{29}$. It takes the measured $3rr+ss$ lower bound, the upper sieve bound with its allowed error and the positive normalization as explicit hypotheses. The formal normalization is rational. For an asymptotic application one may take $W=\lceil W_N\rceil$, because $W_N\gg N/\log^2 N$ and hence $W/W_N=1+o(1)$ uniformly in even $N$. The theorem yields a pair of genuine primes $p,q\ge2$ with $p+q=N$. The manuscript supplies the dispersion arguments, the all-large-target upper estimate and the identification of the formal Darboux cuts with the classical real integrals. The Lean audit checked the transitive axiom dependencies of all 495 declarations by their defining package module, including private and generated declarations. The accepted kernel dependencies are `propext`, `Classical.choice` and `Quot.sound`. Run the first three verification commands in the package directory and the last in the project directory.

```sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubGoldenRoughChowla1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 tracks/wave13_1plus1_subgolden_rough_chowla/subgolden_rough_chowla_lab.py --verify
```
