# AP3 · Three modulus factors and four Buchstab terms in binary Goldbach duality

## 1. Main results

For even $N$, fix $1/3\le g<1/2$ and set $z=\lceil N^g\rceil$. On the integer interval $[z,N-z]$, let $a$ indicate primes, $r$ indicate integers whose prime factors are all at least $z$, $b$ indicate products of two such primes counted with multiplicity, and $s=r(-1)^{\Omega}$. Extend by zero and write $fg=(f*g)(N)$ for ordered additive convolution. Use the normalizations
$$
 W_N=2\prod_{p>2}\left(1-\frac1{(p-1)^2}\right)
      \prod_{p\mid N,\ p>2}\frac{p-1}{p-2}\frac N{\log^2N},
 \quad I(g)=\log((1-g)/g),\qquad K(g)=1+I(g)+I(g)^2.
$$

**Theorem 1 (upper bound and crossing).** The explicitly rounded staircase $C$ of §§4–6 satisfies, for each fixed $g$ and uniformly over even targets,
$$
 rb\le (U(g)+o(1))W_N,\qquad U(g)=\int_g^{1/2}\frac{C(\alpha)}{\alpha(1-\alpha)}\,d\alpha .
$$
The unique zero of $M=K-U$ lies in the open interval
$$
               (0.3682226717192,\ 0.3682226717193).
$$
There are two proofs of the distribution input for this staircase. The first uses published external results and the frequency count of §3. The second allows Proposition 5.2 of Lichtman's September 2023 preprint. Both prove all of the same retained inequalities. The interval encloses the zero of this particular cost profile. The preceding AO3 profiles had zeros in $(.3741244892013,.3741244892014)$ and $(.3695484720516,.3695484720517)$ respectively. [AO3](../wave21_1plus1_sub38pub_sub370_rough_chowla/THEOREMS.md) · [Exact coefficients, policies and endpoint enclosures](results.json)

| $g$ | Strict certified inequality for $M(g)$ |
|---|---:|
| $3/8$ | $>0.03901856333466576$ |
| $28/75$ | $>0.02929516225380857$ |
| $373/1000$ | $>0.02736055710487144$ |
| $93/250$ | $>0.02157692873892030$ |
| $13/35=26/70$ | $>0.01828560976900699$ |
| $371/1000$ | $>0.01582362515541867$ |
| $10/27$ | $>0.01221675831032740$ |
| $369/1000$ | $>0.00440747316861448$ |
| $7/19$ | $>0.00112325935046357$ |
| $11/30$ | $<-0.00877580412664057$ |

**Theorem 2 (individual prime pair).** At any positive-margin benchmark in the table let $e=10^{-4}$. Every sufficiently large even $N$ which satisfies the arithmetic hypothesis
$$
            3rr+ss\ \ge\ 4(K(g)-e)W_N
$$
has primes $p,q$ with $p+q=N$. The hypothesis is for the individual target and its own cutoff. To prove the assertion, all contributing arguments are strictly below $N\le z^3$, whence $r=a+b$, $s=-a+b$. At a pair of arguments $i,j$,
$$
4a_i a_j=3r_i r_j+s_i s_j-2(r_i b_j+b_i r_j).
$$
Sum at $i+j=N$ and use symmetry to get $4aa=3rr+ss-4rb$. Theorem 1 gives $rb\le (U(g)+e)W_N$ eventually and the listed margins exceed $2e$. Positivity of $aa$ gives the two primes. Proving the score lower bound for every sufficiently large even $N$ remains open. In particular, the negative entry at $11/30$ is an obstruction for this staircase alone. [Kernel extraction theorems](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/Conclusion.lean)

## 2. Direct three-factor dispersion

Write $m=p_1p_2\asymp x$, $p_1\le p_2$, $\alpha=\log p_1/\log m$. Use the original smaller prime as the short sequence, $Y=x^n$, $n=\alpha$, $M\asymp x/Y$. Let $Q=x^a$, $S=x^b$, $R=x^c$, $t=a+b+c$, $k=7/32$. This uses the ABL squared-bound exponent $2\vartheta$ with $\vartheta\le7/64$. The letters $a,b$ in this section denote exponents. A nonzero shift $A=N\ll x\log^H x$ is retained throughout. For the raw published AM3 estimate the feasible *closed* inequalities are
$$
\begin{gathered}
0\le a,b,c,\quad a\le n,\qquad 2n+b+2c\le1,\\
 k(1+\max(0,2n+2c+3b-1))+n+a+5b+2c\le2,\qquad
 2n+a+4b+3c\le2 . \tag{1}
\end{gathered}
$$
The prime block satisfies the rough-support and coprime Siegel–Walfisz hypotheses on $1/3\le n\le1/2$. No decomposition of that block is required. Some pins are handled by a separate input decomposition in §4. All analytic applications use strict power gaps before passage to the limiting exponents. [AM3, §3](../wave19_1plus1_sub370_rough_chowla/THEOREMS.md) · [Maynard II, Proposition 6.8, Lemma 8.1 and Proposition 8.2](https://arxiv.org/pdf/2006.07088)

Here are the length and uniformity checks. Remove short indices dividing $A$. Their total discrepancy is $O(x^{o(1)}(M+QRS))$ by summing $M/d'+1$ and $M/\varphi(d')+1$ over the admissible modulus $d'$. This ensures $mn_i-A\ne0$ in divisor truncations. The smooth portions of $R,S$ have combined size $d=x^{o(1)}$ after the small-smooth-part estimate. Truncate divisor weights at a suitable power of $\log x$. Cauchy–Schwarz and global divisor moments bound $\sum_{u\ll x,u\ne A}\tau(u)^j\tau(|u-A|)^h$ by $x\log^{O_{H,j,h}(1)}x$. The zero frequencies, coprime SW subtraction and primitive-class CRT therefore have the same logarithmic saves for these moving shifts. The ratio $Y/(Qd)$ has a power gap and $M\gg x^{1/2-o(1)}$. The first Poisson length is $H_1\ll x^{t+n-1+o(1)}<1$ because $n+t\le2n+b+2c$ with strict room. In Maynard I Lemma 14.5, $R'\ll RS$ gives $QdR'\le x^{t+o(1)}<x^{2/3}$ and $Qd(R')^2\le x^{2t-a+o(1)}<Mx^{1-\epsilon}$. Here all levels used are below $3/5$. The reciprocity phase $e(Ah/(qd r'_1r'_2 n_1))$ has size of argument $O_H(\log^{H+5}x)$ because $|h|\ll Qd(R')^2\log^5x/M$ and $YM\asymp x$. Its mixed logarithmic derivatives cost fixed log powers. Partial summation in its five variables leaves the allowed rectangular restrictions. [Maynard I, Lemma 14.5](https://arxiv.org/pdf/2006.06572#page=52) · [Maynard III, smooth divisor estimates](https://ora.ox.ac.uk/objects/uuid%3Ada3b7279-d413-4ab1-962e-afa5d67507c2/files/s6w924c97m)

Opening the second square gives lengths
$$
 H\ll x^{o(1)}QR^2S^2/M,\quad F\ll Y/Q,\quad B\ll YR,\quad
 C_1\ll YRS,\quad Z\asymp S^2,\quad U\ll U_0=x^{o(1)}YR^2S^3/M .
$$
Use the actual rough dyadic lengths in this display, then increase them in the final monotone power tests. Empty nonzero-frequency ranges contribute zero. The diagonal is $O(x^{o(1)}HSBFC_1)$, sufficient under $Y^2R^2S<x^{1-\epsilon}$. This also implies $H\ll S$ from $a<n$, and $U_0\ll S^2$. At full comparison lengths $YRS\le(YR)S^2$ also for bounded $S$. In ABL's literal dyadic convention keep $n_2r_1,s_1,s_2$ odd, set its last index to the singleton 2 and use multiplier $2A$. Then the inverse phase modulo $2c'$ reduces to the required phase modulo $c'$. The auxiliary congruence modulus is 1. Remaining sign choices follow by conjugation. The norm comparison and resulting spectral tests follow in §3. [Assing–Blomer–Li, Theorem 2.3](https://arxiv.org/pdf/2005.13915#page=4)

**Sharp raw ceiling.** At $n=3/8$, AO3's two-factor value is $821/1448$. The maximum of (1) is $167/284$, attained in the closure at $(a,b,c)=(3/8,25/142,21/568)$. The gain is exactly $2163/102808$, between $0.0210$ and $0.0211$. For example $(.3749,.1758,.0366)$ satisfies the strict analytic tests at $n=3/8$. To see the ceiling write $d_0=n-a$. The diagonal implies $b\ge2t-1+2d_0$. The first spectral inequality implies $(2+2k)t+(3+k)b+(1+2k)d_0\le2$ by replacing the maximum by its second argument. Substitution gives $t\le(5+k)/(8+4k)=167/284$. The ceiling is attained at $a=n,b=25/142,c=117/284-n$ for $1/3\le n\le117/284$. For $117/284\le n\le1/2$ the diagonal bounds the total by $1-n$ and the slots $(n,1-2n,0)$ attain it. Thus the complete direct raw envelope is $\min(167/284,1-n)$. [Exact linear certificates](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/ThreeSlots.lean)

**Obstruction to a raw ordinary upper at $.587$.** In units of $1/5000$ take 12 entries of size 225 and 232 entries of size 1. Their mass is 2932. Every odd upper cube-prefix and every even square-prefix has demand at most 2935. For any raw admissible slots at $n=3/8$ with $t\ge2932/5000$, (1) forces $a<9(.045)$, $b<4(.045)$ and $c<.045$. Independent vertex enumeration gives the exact separate maxima $3/8,11413/64375,193/5000$. Hence the slots can carry at most $8+3+0=11$ of the twelve larger primes. The prefix tests have slack and moderate exponents can be perturbed to represent distinct primes. The tuple remains outside the deleted sets of the published modified support (3-6). In fact $p_2+p_4=.09$ and $p_2+p_3+p_4=.135$ in exponent coordinates, below the corresponding $1/4-3\eta$ thresholds in its published level range. The modified upper has its own main-term coefficient in Proposition 4.4, bounded by $1.000081F$ for $1\le s\le3$. We use ordinary weights throughout. [Lichtman, *Algebra & Number Theory* 19 (2025), (3-5), (3-6) and Proposition 4.4](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf)

## 3. A sharper bound from published inputs

Keep the multiplier $2A$ outside the ABL coefficient index. Up to divisor-bounded multiplicities, the coefficients are dominated by tuples
$$
 z'=s_1s_2,\qquad u=f(h_1s_2-h_2s_1)\ne0,\quad
 |f|\ll F,\quad 0<|h_i|\ll H,\quad s_i\asymp S.
$$
For each $\ell\ge1$ let $b^{(\ell)}_{u,z'}=b_{\ell u,z'}$. We claim
$$
 \|b^{(\ell)}\|_2^2\ll x^{o(1)} F(HS)^2/\ell . \tag{2}
$$
For fixed $z',fk$ there are $x^{o(1)}$ possible $s_1,s_2,f,k$ by divisor bounds, since $fk\ne0$. After Cauchy–Schwarz one therefore counts the square of the number of representations of $k=h_1s_2-h_2s_1$ for each such tuple. Assign $d\mid\ell$ to $f$, $e=\ell/d$ to $k$, using $d=(\ell,|f|)$. There are $O(F/d)$ possibilities for nonzero $f$. Write $s_i=g a_i$, $(a_1,a_2)=1$, $k=gk'$. At fixed $a_i,k'$ the allowed pairs lie on an affine lattice line with primitive direction $(a_1,a_2)$, giving multiplicity $O(1+gH/S)$. Bound one factor of the squared multiplicity by this. For the other, write $w_1=h_1a_2,w_2=h_2a_1$. These nonzero signed products have size $O(L)$, $L=HS/g$, with $w_1\ne w_2$ and $e/(e,g)\mid w_1-w_2$. There are $O(L^2(e,g)/e)$ such pairs by counting the nonzero multiples possible as differences and then choosing the first entry. Each product has $x^{o(1)}$ signed factorizations. Summing over $g\ll S$ costs
$$
 \sum_g\frac{(e,g)}{g^2}+\frac HS\sum_{g\ll S}\frac{(e,g)}g\ll x^{o(1)}
$$
by summing over divisors of $e$ and using $H\ll S$. Summing over $d\mid\ell$ proves (2). No uniformity in the prime factors of the moving multiplier has been lost. For comparison, the preprint obtains a divisor-sensitive estimate in its proof of (5.13). [Lichtman, v1, §5](https://arxiv.org/pdf/2309.08522v1#page=22)

In the ABL bound squared, the regular term has majorant
$$
 (2A)^k\sum_{\ell\mid(2A)^\infty,\ell\le2U}\ell^k
 \{C_1(Z+U/\ell)(C_1+BZ)+2AUZ\}\|b^{(\ell)}\|_2^2 .
$$
The sum of $\ell^{k-1}$ over the displayed smooth divisors is $x^{o(1)}$ uniformly. For instance the Euler product over $p\mid2A$ has log $O((\log x)^k)$ using $p_j\ge j+1$. The regular bracket, including $(2A)^k$, costs $x^{k+o(1)}Y^2R^2S^5$. The other term has bracket $C_1^2B\sqrt{Z(Z+U)}+B^2UZ\ll x^{o(1)}(Y^3R^3S^4+Y^2R^2S^5)$. Multiply both by $F(HS)^2\ll x^{o(1)}YQR^4S^6/M^2$, compare with $(Y^2R^2S^3)^2$, and cancel at the actual dyadic lengths. The resulting sufficient conditions replace the raw spectral comparisons by
$$
 k+n+a+5b+2c\le2,\qquad 2n+a+4b+3c\le2 . \tag{3}
$$
Using the unrestricted norm and bounding $\ell^k$ by $\max(1,2U)^k$ instead recovers (1). This deduction uses the published ABL theorem and Maynard reduction. The weighted count (2) accounts for the difference between the two results. [ABL, published article](https://doi.org/10.1016/j.aim.2021.108076)

Lichtman v1 Proposition 5.2 allows three independent modulus factors and $|A|<x^{1+\epsilon}$. Its hypotheses on the short variable are roughness, a coprime SW condition and the stated size inequalities. There is no $n\le1/3$ hypothesis in that proposition. Its spectral arms at the moving residue exponent 1 are the first of (3) and
$2k(n+c-b)+n+a+5b+2c\le2$. If $n+c-b\ge0$, the second of (3) implies this since $2k\le1$. If $n+c-b<0$, use the first of (3). Thus (3) supplies a common sufficient region. The $1/3$ restriction in short-factor applications belongs to their factorization step. [Proposition 5.2, specified v1](https://arxiv.org/pdf/2309.08522v1#page=20)

With $\delta=n-a\ge0$ the common window, in addition to nonnegative capacities, is exactly
$$
 v+2\delta\le b,\qquad 3b\le2-k-2t-\delta,\qquad b\le2-3t-2\delta,
 \qquad v=2t-1. \tag{4}
$$
Its exact direct envelope on the whole interval $1/3\le n\le1/2$ is $T=\min(153/256,1-n)$. The diagonal and first spectral test give the two upper bounds, and the triple $(n,2T-1,1-T-n)$ attains both branches in their respective ranges. At $n=3/8$ the slots are $(3/8,25/128,7/256)$. At the first capacity $a=n$, a prescribed middle prime satisfying (4) leaves an arbitrarily two-factorable quotient. The last bin has positive capacity across open direct pin regions. For example, at $n=3/8$, a middle pin $.196$ admits $t=.595$ with last capacity $.024$. A last pin $.060$ admits $t=.564$ with middle capacity $.129$. The two free slots split the quotient in either example. The third slot need not improve the base for every pin location. At $c=0$ the ordinary direct input supplies every two-factorable vector at
$$
 t\le B_D(\alpha)=\min(1-\alpha,(2-k+3\alpha)/5).
$$
This is a base level for a complete upper support. It differs from the conditional assignment of an unprescribed support at the peak. [Kernel polytope and tail lemmas](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/ThreeSlots.lean)

## 4. From prime boxes to ordinary sieve supports

For the direct base take $n=\alpha$. On remaining boxes use the order-three Heath–Brown decompositions of the two original prime blocks as in AM3 §3. A factor of length between $x^{3\rho}$ and $x^{1/3+O(\rho)}$ supplies a rough SW input. When all short factors are smaller, group them and apply the one- or two-free-variable estimates in Maynard II. Their $2/3$ level leaves a power gap above every level used here. The preliminary rough restriction is $P^-\ge z_0=x^{o(1)}$. Prime powers, strip boundaries and the exceptional $m=N$ give negligible remainders by the shifted divisor estimates in §2. On fixed relative-width prime boxes, the ordered smaller input prime supplies $d\alpha/[\alpha(1-\alpha)]$. The primitive local sieve density for $p\nmid N$ is $1/(p-1)$, with primes of $N$ omitted. Pre-sieving at $D^{\xi^2}$ with length $D^\xi$ recovers $W_N$ by the fundamental lemma. Omitting primes of $N$ from subsequent polynomial ranges costs $O_\xi(\log N/D^{\xi^2})$ in harmonic mass. The fixed number of Buchstab integrations preserves these errors. [AM3, §§1, 3–4](../wave19_1plus1_sub370_rough_chowla/THEOREMS.md) · [Maynard II, Lemmas 6.5, 6.11 and 7.1](https://arxiv.org/pdf/2006.07088)

The ordinary weight at nominal exponent $t$, with prescribed primes of total exponent $a_0$, has decreasing free exponents $p_j$. For an upper quotient, $a_0+\sum_{i<j}p_i+3p_j\le t$ at odd $j$. The lower quotient has the cube test at even $j$. For indices following a cube test, the preceding cube and the ordering imply the square test. At the first index of a lower quotient, a nonzero lower main term requires $2y<t-a_0$, so $2p_1\le t-a_0$. If $2y\ge t-a_0$, the zero lower bound supplies the reference whenever needed. Upper at a cutoff beyond the residual level uses its reciprocal extension, obtained by sifting to the level. The square tests imply greedy packing into any two nonnegative slots of the specified total capacity. Use ordinary Rosser–Iwaniec remainders with the short common weight and size partition. The assignments below are fixed for the whole size box. Products of independent slot sums are then legitimate dispersion coefficients. Within equal prime bins retain the permutation factors. Coincidences of polynomial-size primes contribute $O(x^{1-c(\xi)+o(1)}+D^{1+O(\xi)+o(1)})$ by square divisibility, and the preliminary sieve deals with the small primes. [Iwaniec, *A new form of the error term in the linear sieve*](https://doi.org/10.4064/aa-37-1-307-320) · [Lichtman, published Theorems 2.10 and 2.12 and §5](https://msp.org/ant/2025/19-1/ant-v19-n1-p01-p.pdf)

The uniform base is $t_0=249/448$. At $\delta=0$ the permitted middle interval is $[v,u]$, $u=\min(2-3t,(2-k-2t)/3)$. At $t_0$, $v=25/224$, $u=25/112=2v$. A largest pin up to $1/5$ can freeze the middle when it exceeds $v$. If all entries are smaller than $v$, start at middle capacity $v$, fill the first and middle as available, and freeze at the first middle overflow after the first also fails. The new middle lies in $[v,2v]$. The square-prefix condition leaves sufficient peripheral room. This proves the base upper at $b_0=.060$ and the baseline lower after any one pin up to $1/5$. A direct base uses two arbitrary capacities, and any ordered prefix satisfying the square tests can be prepended. For a prescribed middle subset with sum $b$, its level is
$$
 \theta(b)=\min((1+b)/2,(2-k-3b)/2).
$$
The extra requirement $3t+b\le2$ holds on either arm relevant here by checking their joint $b=25/128$ and the endpoints. The inequality holds throughout the nonnegative feasible range of these two arms. A subset certificate explicitly tests $t-b\ge .334$ and all remaining peripheral demands $\sum_{i<j}p_i+2p_j\le t-b$, and then uses a two-factorable tail. This covers merged pairs, triples, quadruples and the choice that freezes a later pin.

General one- and two-pin lifts use (4) with $n$ in every closed interval $[i/1000,(i+1)/1000]$, $0\le i<334$. In thousandth units round the middle upper endpoint down. For each placement of the pinned prefix, let its actual loads be $a_1,b_1,c_1$. The five possible certificates have the following meanings.

1. Freeze the middle at $b_1\in[v,u]$. The first and third have capacities $n,t-n-b_1$.
2. Start the middle at $v$, then grow it up to $u$ at a first overflow. This requires all subsequent primes to be at most $w=u-v$.
3. Freeze the last slot at $c_1$, hence the middle at $t-n-c_1\in[v,u]$.
4. Interchange the two preceding movable slots, starting the last at $t-n-u$ and permitting growth to $t-n-v$. This also requires a tail bounded by $w$.
5. Freeze the first at $a_1$. Set $\delta=n-a_1$ and $b=\max(b_1,v+2\delta)$. Test both upper inequalities in (4) and sufficient room for $c_1$. The remaining square tail splits in the two open slots.

Every test uses the worst endpoint of each prefix-load interval. When only bounded-tail modes cover all $n$, branch on the next free exponent above $w$, using its inherited upper cutoff and current cube or square limit. Partition the possible interval in steps of at most $.004$, append the chosen cell to the prefix and repeat. After four such refinements an unfinished branch fails. The empty or small tail is already covered at the parent. The formal implication from an accepted stream to an assignment for every rational exponent vector is `certified_packing`. The endpoint-monotone inequalities in the same five cases apply to real exponents. The proof stream identifies selected prefix placements. The checker computes their endpoint intervals, the required number of children and every child cutoff. A placement may depend on the input dyadic interval. The marked input cells are covered in full. A strictly reserved application can scale the nominal exponents and the capacities by $1-\epsilon$, starting with the first-input coordinate $(n-\eta)/(1-\epsilon)$ and $\eta\ll\epsilon$. This reserves $a<n$. In decomposed cases take $\rho$ small compared with the extra $.334-1/3$ coverage. On direct windows use their interiors and subsequently exhaust their endpoints. The diagonal and spectral right sides acquire strict room under the scaling, absorbing $O(\eta)$ and the final bin inflation. [Packing search and exact replay](threebin_rough_chowla_lab.py) · [Kernel checker](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/Prefix.lean) · [Packing soundness](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/PackingSound.lean) · [Frozen subsets and uniform row](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/FrozenSound.lean)

## 5. The four Buchstab terms

Let $F_0=e^{-\gamma_E}F$, $f_0=e^{-\gamma_E}f$ be the normalized dimension-one functions. Write
$$
 L_T(a,y)=f_0((T-a)/y)/y,\qquad V_T(a,y)=F_0((T-a)/y)/y .
$$
With fixed cutoffs the first expression increases and the second decreases with $T$. The integration measure of a pin of exponent $q$ is $dq/q$. Start with the ordinary base upper at $.060$ and raise its cutoff towards $1/5$ by Buchstab subtraction. It gives the reference upper $2/t$ at $1/5$, because $5t\le3$. The improved reference after the first pin is $B=B(q)=\max(t,\theta(q))$ wherever the middle row improves. The one-pin credit is
$$
 A(t)=\int_{.060}^{1/5}\bigl[L_B(q,q)-L_t(q,q)\bigr]\,dq/q .
$$
The support of this difference starts at $2t-1>.060$. It may stop before $1/5$ on a high row. The two linear arcs and the constant reference are evaluated separately in §6.

The signs of the next levels can be read from two identities for a residual exponent $D$. For $D\ge2z'$,
$$
 L(D,z')=L(D,c)-\int_c^{z'} V(D-r,r)\,dr/r.
$$
Here $L(D,y)=f_0(D/y)/y$ and likewise for $V$. The companion identity is
$$
 V(D,r)=V(D,d)-\int_d^r L(D-s,s)\,ds/s .
$$
It extends through the reciprocal part of $F_0$ by the zero of $f_0$. Both follow by integrating the sieve delay equations. Buchstab identities for the populations use the same ordered pins, so substituting certified sieve bounds at the new cutoff has exactly the indicated sign.

For the first lower at fixed $q$, choose $c\le q$ (at least $.072$ whenever $q\ge.072$) and use a certified total level $T_1$ at $c$. Each subtracted second upper at $r\in[c,q)$ may stay at $r$ or choose $d\le r$, down to $.060$. Improve its upper at $d$ to $T_2$. On each new $s\in[d,r)$ improve the third lower to $T_3$ at $s$, or choose a smaller $e\le s$, improve the third lower at $e$, and improve the fourth upper for $u\in[e,s)$ to $T_4$. The last options reach $.036$. Those are sieve cutoffs on an auxiliary quotient. Write $\Delta L_j=L_{T_j}-L_B$ and $\Delta V_j=V_B-V_{T_j}$ at the appropriate prescribed sum and common cutoff. Relative to the one-pin reference the positive credit is
$$
 \Delta L_1(c)+\int_c^q\!\left\{
 \Delta V_2(d)+\int_d^r\!\left[\Delta L_3(e)+\int_e^s\!\Delta V_4(u)\,du/u\right]ds/s\right\}dr/r. \tag{5}
$$
Choices $d=r$ or $e=s$ suppress their inner integrals. Each box uses one policy. Although the original prime supplies a direct base on its admissible interval, each pinned term counts the same original prime-product box and may independently use the decomposed short input of §4. The code reports the third component using $e=s$ and the fourth as the nonnegative increment obtained by replacing that entire choice. Missing improvements use the reference.

For reference admissibility, $B\ge3q$ throughout these outer bands. In a mixed row the pin $q$ occupies the middle and $2r\le B-q$ ensures placement of the second pin. A nonzero third reference requires $q+r+3s<B$ and allows the peripheral square test for $s$. For an $e<s$ expansion we check $B_{\min}\ge q_h+r_h+3s_h$ on the whole box, which also implies $r+s+2u\le B-q$ throughout. In a uniform or direct reference prepend the same ordered pins with these square tests. A child zero lower uses the zero bound. These checks justify all baseline terms before subtraction. Numerical gains use an upper envelope of $B$. Existence of the reference uses its independent **lower** envelope. Adjacent intervals cover all ordered possibilities, including diagonals.

High pins use the separate interval $q\in[784,791]/4000$. There the second pin $r$ can freeze the middle, with $2q\le\theta(r)-r$. Only an improvement over $B(q)$ is taken. There is one additional directly verified rectangle
$$
 \alpha\in[.375,.376],\quad q\in[788,789]/4000,\quad r\in[710,711]/4000.
$$
Freeze $a=q+r$ in the first slot at $T=477/800$, and put $b=2T-1+2(\alpha-a)$ in the middle. The upper corner gives $q+r\le3/8$. The lower corner and $\alpha=.376$ maximize the deficit and pass both upper tests (4). The remaining capacities are positive, and the free tail splits in them. Here $B(q)=\theta(q)$ is above the direct two-bin level, and $\theta(r)<\theta(q)$ throughout, so the swapped contribution on this rectangle is zero. At the common cutoff $r$ both upper functions use $2/(T-q-r)$ or $2/(B-q-r)$. The new rectangle contributes at least $81\cdot10^{-9}$ to the row on this $\alpha$-strip, counted once.

## 6. Exact evaluation

All decimals defining geometry, cutoffs and bounds denote rationals. The harmonic quadrature mesh is $1/4000$ in each pin. The integrand uses a shared lower bound on a macrobox of width $.002$ in each variable. Some packing witnesses use a surrounding $.004$ cell. Thus function values need not be evaluated on every fine cell. If an interval has endpoints $l/1000,h/1000$, use the lower mass
$$
 10^{-10}\left\lfloor10^{10}\sum_{j=4l}^{4h-1}\frac1{j+1}\right\rfloor .
$$
Within an equal macroband, $m$ ordered variables have exactly $1/m!$ of the product measure by symmetry. This recovers diagonal halves, sixths and twenty-fourths. The high-pin switched rectangles use the fine mesh directly. All four improvements are rounded down in $10^{-9}$ units after each stage of weighting. The extra diagonal summaries in the JSON overlap the four reported components and are diagnostics.

For the one-pin integral substitute $u=1/q$. Where $\theta(q)>t$, the endpoints in $u$ are $\max(5,3/(2-k-2t))$ and $1/(2t-1)$. Split at $u=128/25$. A segment with affine argument $m u+c$ contributes $[G(m u_2+c)-G(m u_1+c)]/m$, where $G(s)=0$ for $s\le2$ and $G'(s)=2\log(s-1)/s$ on the required range $2\le s\le4$. With $v=(s-2)/s$, sum the first 40 terms of $4\sum_{j\ge1}H^{\rm odd}_j v^{j+1}/(j+1)$, $H^{\rm odd}_j=\sum_{i\le j,\ i\rm\ odd}1/i$. The residual is between zero and $4v^{42}/(1-v)$. The log boxes sum the first 32 odd powers of $2\operatorname{atanh}v$, with residual at most $2v^{65}/(65(1-v^2))$. Round outward to $10^{-20}$. [Rational Darboux bounds](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/Quadrature.lean)

For other gains let $a_l,a_h$ bound the spent exponent and $y_l,y_h$ the actual cutoff. An upper gain within the reciprocal regime is at least $2(T-B)/[(B-a_l)(T-a_l)]$. In the general case integrate a lower derivative bound over four adjacent rational level intervals, flooring the internal division points to the level grid. For a lower gain start at $\max(B,a_h+2y_h)$ to exclude its zero portion. On an interval with upper level $t'$, use $S=\lceil40(t'-a_l)/y_l\rceil/40$ and divide the derivative lower bound by $y_h^2$. The table lower-bounds $f_0'$ on $[2,S]$ or $-F_0'$ on $[1,S]$ respectively. Basic entries use $(F_0(S-1)-f_0(S))/S$ or $(F_0(S)-f_0(S-1))/S$ and monotonicity. On $[1,3]$ the upper slope magnitude is $2/S^2$. The classical bound $f_0(S)\le e^{-\gamma_E}<9/16$ follows, for example, from $\gamma_E>H_{512}-\log 513>\log(16/9)$. For $S\le5$ one also has the upper bound $[2\log(S-1)+(S-4)_+^3/18]/S$, obtained by integrating the delay equation. On the ranges used for $F_0(S)$, $SF_0(S)=2+G(S-1)$. For the upper slope up to $S=5$, $f_0(S-1)$ uses its elementary log formula. [AO3, §6](../wave21_1plus1_sub38pub_sub370_rough_chowla/THEOREMS.md) · [AM3, §7](../wave19_1plus1_sub370_rough_chowla/THEOREMS.md)

For larger $S$, $F_0\ge e^{-\gamma_E}\ge f_0$. Consequently
$f'_0(s)\ge [F_0(s-1)-F_0(s)]/s$ and
$-F'_0(s)\ge [f_0(s)-f_0(s-1)]/s$ for $s\ge3$.
Integrate the opposite slope on 39 intervals of length $1/40$, discarding the fortieth interval. At $s\le S$ the right endpoints are bounded by $S-i/40$, $1\le i\le39$. The established uniform slope bounds at those smaller endpoints give a bound everywhere needed. For the upper slope also cap this bootstrapped result at $2/9$ to include $1\le s\le3$. For lower slopes at $2\le s\le3$ the same comparison with $F_0(s-1)-F_0(s)$ holds. Use the larger of the basic and recursive certificates, floor to $10^{-8}$ and use zero beyond $S=10$. This avoids extrapolating any elementary formula beyond its range. [Kernel sum and slope implementation](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/QuadratureCheck.lean)

The direct search uses $t=i/3200$ above the uniform base and through $239/400$. For each $t$ subtract the independent one-pin credit $A(t)$ and the improvements of (5) and the high-pin strip. In (5) use the next available higher cap in place of $t$ when forming the upper envelope of $B$. Round the charge upward to $10^{-7}$. Retain it when it decreases the preceding charge. This gives the uniform level and 59 direct levels. Their nested direct intervals have endpoints $\max(1/3,(5t-2+k)/3)$ and $1-t$. Choosing the least admitted charge and inserting the two strip endpoints produces 121 pieces. The upper cap $.598$ exceeds the sharp level, so its additional certified credit is zero. Each such row still receives its own one-pin credit. The two profiles use identical independently applicable distributions on these rows. [All row and pin policies](results.json)

| Reference cap | Seed | Second | Third | Fourth increment | Switched |
|---:|---:|---:|---:|---:|---:|
| $249/448$ | .000067094 | .004629000 | .020734570 | .012898691 | .000013875 |
| .572 | .000019783 | .003364595 | .014896798 | .011375263 | .000013875 |
| .590 | 0 | .000072925 | .001902381 | .001981225 | .000013875 |
| .594 | 0 | .000010571 | .000260760 | .000128387 | .000013875 |
| .598 | 0 | 0 | 0 | 0 | 0 |

On the uniform row the single band $q\in[.112,.114]$ contributes $(2871,70013,700365,198383)$ in the four $10^{-9}$ units, with first cutoff $.072$ and first total level $.580$. The first row charge is $3.4006843$. Every piece satisfies $3<C<4$. A constant charge $c$ on $[l,h]$ contributes $c(I(l)-I(h))$. On interiors $M'=(C-1-2I)/(g(1-g))>0$, since $I\le\log 2$. The piecewise integral is continuous across row changes. The exact rational log enclosures give
$$
 M(.3682226717192)\le-0.0000000000003916775,\qquad
 M(.3682226717193)\ge 0.0000000000001744848.
$$
The intermediate value theorem and strict increase give the stated unique zero. At $11/30$, the further required decrease of the weighted mean of $C$ is $-M(11/30)/\log(19/11)$, between $.0160569118707050$ and $.0160569118707051$. This identifies the additional integral improvement needed at that benchmark. For a finite Lean statement use rational tagged samples for the logarithms. Given the real score inequality in Theorem 2, first arrange the upper error at most $eW_N/2$. Choose sufficiently fine rational tagged sums $U',K'$, then choose rational $W'>0$ between $rb/(U'+e)$ and $(K-e)W_N/(K'-e)$. This supplies both hypotheses even when the real score is exactly at its lower bound. [Root cuts and benchmarks](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1/Conclusion.lean)

## 7. Reproduction and formal scope

The generator uses Python integers and `Fraction`. Verification rebuilds the choices, geometry proof streams, harmonic masses, all ordered sums, the staircase, and endpoint enclosures. It compares the complete JSON and every generated Lean witness against the files on disk. The standalone Lean package uses the pinned Lean 4.36.0 toolchain and an empty dependency list. Its finite calculations use kernel reduction. The analytic distribution and sieve estimates, their asymptotics and the passage to the continuous functions in Theorem 1 are mathematical arguments in §§2–6. The Lean extraction takes a finite normalized upper bound and the score inequality as hypotheses, with the explicit divisor characterization of `Nat.Prime`. [Exact verifier](threebin_rough_chowla_lab.py) · [Lean package](../../lean/ThreeBinSub372RoughChowla1Plus1/ThreeBinSub372RoughChowla1Plus1.lean)

Run the first command in this track and the remaining three in the Lean package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B threebin_rough_chowla_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh ThreeBinSub372RoughChowla1Plus1
~~~

The exact Python replay matches the stored data and the generated Lean certificates. Lake completed 186 build jobs. The axiom audit examined 10,726 declarations, including private and generated names, and permitted only `propext`, `Classical.choice` and `Quot.sound`. [Axiom audit implementation](../../lean/ThreeBinSub372RoughChowla1Plus1/VerifyAxioms.lean)

The recorded build precompiled the 68 `Band` modules in batches before the final `lake build`. Three concurrent workers hit the shared 10 GiB limit during precompilation. Two concurrent workers completed the remaining modules. The whole-package `leanchecker --fresh ThreeBinSub372RoughChowla1Plus1` replay from an empty kernel environment exited with status 0. It used 53 minutes 20 seconds of CPU time. The cgroup recorded a memory peak of 4,461,178,880 bytes (4.15 GiB) under the 10 GiB limit.
