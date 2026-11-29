# AA2. An effective exceptional-set bound for sums of two primes

For real \(Y\ge4\), put
\[
 E_{\mathbb P}(Y)=\#\{4\le n\le Y:2\mid n,\ \nexists\, p,p'\ {\rm prime},\ n=p+p'\}.
\]
Repeated primes are allowed. In particular \(4=2+2\).

**Result.** The argument below gives the unconditional bound
\[
 \boxed{E_{\mathbb P}(Y)\ll_{\rm eff}Y^{45347/45348}.}
\]
The exponent is numerical. The proof gives computable constants in the \(O\)-bound and in the lower threshold for \(Y\). Their numerical values are not evaluated here. This is a conservative exponent for a smoothed Montgomery–Vaughan argument. The package proves the finite reduction to this very count. Zero distribution, the circle-method estimates and their instantiation over the real numbers are mathematical inputs to the package.

Two distinctions matter for the exponent. At \(P=X^\varpi\), Montgomery–Vaughan (7.1) controls the relative error by a small **constant** \(\exp(-c/\varpi)\). A zero at distance \(a/\log P\) from 1 has weight \(X^{-a/\log P}=e^{-a/\varpi}\). Log-free density and the ordinary zero-free region therefore do not supply the proposed uniform \(O(X^{1-\delta_0})\) error by this argument. Positivity needs only a constant relative margin. Also, the square of the circle sum contains two pole–character cross terms. The sign and size of the character–character term alone do not bound their sum. [Montgomery–Vaughan, Theorem 1 and §§6–8](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

## AA2.1. The two exceptional-character factors

Write \(e_q(t)=e^{2\pi i t/q}\), \(c_q(n)=\sum_{a\bmod q}^{*}e_q(an)\). Let \(D\) be a signed fundamental discriminant with conductor \(r=|D|>1\), and \(\chi=(D/\cdot)\). Write \(r=r_2s\), where \(r_2=1,4,8\) and \(s\) is odd squarefree. Define \(r^*=\prod_{p\mid r,\ p\ge5}p\). For even \(n>0\) the principal series and the quadratic series are
\[
 S=\sum_{q\ge1}\frac{\mu(q)^2 c_q(-n)}{\phi(q)^2},
 \qquad S_{11}=\sum_{r\mid q}\frac{\tau_q(\chi)^2 c_q(-n)}{\phi(q)^2}.
\]
Here \(\tau_q\) uses the character **induced to modulus \(q\)**, extended by zero off the units. The sum runs over all positive multiples of \(r\). Its square is an algebraic square, with its sign retained.

For a primitive character, the complete sum \(G_r(b)=\sum_h\chi(h)e_r(bh)\) is \(\bar\chi(b)\tau_r\) at units by substitution. If \(p\mid (b,r)\), primitivity supplies a unit \(v\equiv1\bmod r/p\) with \(\chi(v)\ne1\). Multiplication by \(v\) leaves the phase unchanged, hence the sum vanishes. Finite Parseval now gives \(\phi(r)|\tau_r|^2=r\phi(r)\). For real \(\chi\), complex conjugation gives \(\overline{\tau_r}=\chi(-1)\tau_r\), so \(\tau_r^2=\chi(-1)r\).

For \(q=rk\), insert \(\sum_{d\mid(h,k)}\mu(d)\) to remove the extra nonunits. The \(d\)-summand contains \(\chi(d)\sum_{b\bmod q/d}\chi(b)e_{q/d}(b)\). Summing the lifts of a residue modulo \(r\) kills it unless \(d=k\). Thus
\[
 \tau_q=\mu(k)\chi(k)\tau_r.
\]
This includes the case of a prime common to \(k\) and \(r\), and nonsquarefree \(k\). An extra \(\mu(k)^2\) in the quadratic sum makes no change. For squarefree \(k\) coprime to \(r\), the Chinese remainder theorem gives \(c_q=c_rc_k\) and \(\phi(q)=\phi(r)\phi(k)\). In particular a factor 2 outside an odd conductor is summed in \(k\). At an even conductor there is no such free factor.

Put \(B_p=1+c_p(n)/(p-1)^2\). Then
\[
 S=\prod_p B_p,\qquad
 S_{11}=\frac{\chi(-1)r c_r(n)}{\phi(r)^2}\prod_{p\nmid r}B_p.
\]
The products converge absolutely for each fixed \(n\). Away from the finitely many prime divisors of \(nr\) the error from 1 is \(O(p^{-2})\). The unit sum gives \(c_p=p-1\) for \(p\mid n\) and \(-1\) otherwise. Dividing \(p c_p/(p-1)^2\) by \(B_p\) therefore gives \(1\) for \(p\mid n\) and \(-1/(p-2)\) for \(p\nmid n\), at every odd \(p\mid r\). The latter is \(-1\) at 3. For even \(n\), \(B_2=2\). Subtracting the sum over even residues from the complete sum gives
\[
 c_{2^a}(n)=2^a{\bf1}_{2^a\mid n}-2^{a-1}{\bf1}_{2^{a-1}\mid n}.
\]
The table includes the sign before the global multiplier \(\chi(-1)\).

| \(n\bmod8\) | \(c_4(-n)\) | \(c_8(-n)\) | \(b_2(1,n)\) | \(b_2(4,n)\) | \(b_2(8,n)\) |
|---:|---:|---:|---:|---:|---:|
| 0 | 2 | 4 | 1 | 1 | 1 |
| 2 | −2 | 0 | 1 | −1 | 0 |
| 4 | 2 | −4 | 1 | 1 | −1 |
| 6 | −2 | 0 | 1 | −1 | 0 |

Indeed \(b_2(2^a,n)=2^a c_{2^a}(n)/(2\phi(2^a)^2)\) for \(a=2,3\). Consequently
\[
 \frac{S_{11}}S=\chi(-1)b_2(r_2,n)
               \prod_{\substack{p\mid s\\p\nmid n}}\frac{-1}{p-2}.
 \tag{1}
\]
If \(r^*\nmid n\), or \(8\mid r\) and \(n\equiv2\bmod4\), then \(|S_{11}|\le S/3\). At a conductor divisible by 8 the latter progression gives exactly zero. For \(r_2=4\) both even progressions have absolute local ratio one. In all cases \(|S_{11}|\le S\). Since \(r\le24r^*\) and \(r^*\) is odd,
\[
 \#\{1\le n\le X:2\mid n,\ r^*\mid n\}
 =\left\lfloor X/(2r^*)\right\rfloor\le\lfloor 12X/r\rfloor.
 \tag{2}
\]
This upper bound also applies to \((X/2,X]\).

**The mixed series.** Write \(S_{01}\) for the coefficient using one principal and one exceptional character, before the negative sign of the exceptional zero. Its summand is \(\mu(q)\tau_q(\chi)G_{q,\chi}(-n)/\phi(q)^2\). An even conductor forces \(4\mid q\) and kills \(\mu(q)\). At an odd conductor its coefficient at \(r\) vanishes for \((r,n)>1\) by primitivity. For \((r,n)=1\) that coefficient is \(\mu(r)\chi(n)r/\phi(r)^2\). CRT supplies exactly the same unrestricted Euler factors at primes outside \(r\), since all three Gauss factors there are principal. Hence
\[
 S_{01}/S=
 \begin{cases}
 \mu(r)\chi(n)/\prod_{p\mid r}(p-2),&r\ {\rm odd},\ (r,n)=1,\\
 0,&\text{otherwise}.
 \end{cases} \tag{3}
\]
For example \(D=5,\ n=8\) gives \(S_{11}/S=-1/3,\ S_{01}/S=1/3\). At unit archimedean weight the combination \(1-2/3-1/3\) vanishes. This example tests the algebra without positing a zero at conductor 5. In the actual exceptional strip the effective conductor bound below controls the mixed terms.

### Excluding all conductors dividing 24

The signed discriminants are \(-3,-4,+8,-8,+12,+24,-24\). This follows either from the fundamental-discriminant criterion (\(D\) squarefree and \(D=1\bmod4\), or \(D=4d\) with \(d\) squarefree and \(d=2,3\bmod4\)), or by enumerating homomorphisms from the unit groups to \(\{\pm1\}\) and removing the ones factoring through a proper divisor. There are two characters each at 8 and 24.

Put \(F_D(z)=\sum_{a=1}^{r}\chi(a)z^{a-1}\). Direct multiplication gives:

| \(D\) | \(F_D(z)\) |
|---:|---|
| −3 | \(1-z\) |
| −4 | \(1-z^2\) |
| +8 | \((1-z^2)(1-z^4)\) |
| −8 | \((1+z^2)(1-z^4)\) |
| +12 | \((1-z^4)(1-z^6)\) |
| +24 | \((1+z^4)(1-z^6)(1-z^{12})\) |
| −24 | \((1+z^4)(1+z^6)(1-z^{12})\) |

For \(\sigma>0\), integrate the geometric period sum:
\[
 \Gamma(\sigma)L(\sigma,\chi)
 =\int_0^\infty u^{\sigma-1}
       \frac{e^{-u}F_D(e^{-u})}{1-e^{-ru}}\,du.
\]
For a finite number of periods there is an additional factor \(1-e^{-Kru}\). The infinite integrand is \(O(u^{\sigma-1})\) at zero, by the factor \(1-z^h\), and decays exponentially at infinity. Dominated convergence and Dirichlet convergence justify the identity throughout the stated interval. The integrand is positive. For \(\sigma\in[1/2,1]\), \(\Gamma(\sigma)<3\) by splitting its integral at 1. On \(1\le u\le2\), \(u^{\sigma-1}\ge1/2\) and \(1/9\le e^{-u}\le1/2\), since \(2<e<3\). Every negative binomial is at least \(1/2\), and every positive one is at least 1. This gives the rational lower bound \(1/(54\cdot2^{m_D})\), where \(m_D\) counts negative binomials. The smallest of the seven bounds is \(1/216\).

The Lean proof also gives \(L\ge1/16\) directly from Dirichlet blocks. On positive integers \(w(n)=n^{-\sigma}\) is decreasing and convex, so \(w(a)-w(a+h)\) is nonnegative and decreases in \(a\). Two negative binomials produce a nonnegative second difference. Positive binomials add translates. For the first period use \(w(1)=1\), \(nw(n)^2\le1\), \(nw(n)\ge1\). For example at \(D=8\) the lower bound is \(1-3/5-9/20+1/7>1/16\). The other six rational comparisons appear in `first_period`. All subsequent complete periods are nonnegative. Taking the ordinary limit preserves the first-period floor. Thus a real zero \(3/4<\beta\le1\) requires \(r^*\ge5\). At \(\beta>1\) the absolutely convergent Euler product already excludes zeros.

## AA2.2. A numerical effective choice of the arc width

Use the upper dyadic endpoint \(X\) and set \(P=X^\varpi,\ T=P^2\). The letter \(T\) is the **joint zero-density box** (conductors and heights at most \(T\)). Only conductors at most \(P\) enter the major arcs. The height restriction \(|\Im\rho|\le T\) applies throughout the following zero count.

**Published input.** Thorner–Zaman, Propositions 6.2–6.4, give the constants
\[
 a=1/20,\quad A=10^{103},\quad c=198.
\]
Except for at most one simple real quadratic zero, \(1-\Re\rho\ge a/\log T\) in this box. The number of remaining zeros with \(\Re\rho\ge1-u\) is at most \(A\Delta T^{cu}\) for \(0\le u\le1\). Here \(\Delta=1\) without an exceptional zero, and \(\Delta=(1-\beta)\log T\) with one. If the exceptional conductor exceeds \(P\), ignore that zero, use the pole-only expansion and enlarge \(\Delta\) to 1. For an extracted zero Theorem 2.6 gives \(r>400000\) and \(1-\beta\ge100/(\sqrt r\log^2 r)\). Along \(T=P^2\) the factor \(T^{198u}\) equals \((P^2T)^{99u}\). This conversion is specific to the chosen relation between height and arc width. These are joint-family bounds with a numerical prefactor. A density exponent alone would not specify a numerical arc width. [Thorner–Zaman, Theorem 2.6 and §6, pp. 21–22](https://arxiv.org/pdf/2208.11123)

Put \(B=\log X/\log T\). For \(B>c\), writing \(X^{-v}=\int_v^\infty(\log X)X^{-u}\,du\) and summing with multiplicities gives
\[
 Z:=\sum_{\substack{\operatorname{cond}\chi\le P,\ |\Im\rho|\le T\\
                       \rho\ {\rm unextracted}}}X^{\Re\rho-1}
 \ \le\ A\Delta\,\frac{B}{B-c}e^{-a(B-c)}.
 \tag{4}
\]
For \(u>1\) the count is bounded by its value at 1, so the same increasing majorant works on the entire integral. When \(B\ge2c\), it suffices that
\[
 2A\,2^{24}\le 2^{\lfloor(B-c)/20\rfloor}
 \quad\Longrightarrow\quad Z\le2^{-24}\Delta .
\]
For integer \(B\), the least value passing this particular sufficient test is **7558**, with floor 368. Its predecessor fails the rational test. This gives \(\varpi=1/(2B)=1/15116\). Equation (4) exhibits the constant-size zero-free loss and, in the exceptional branch, the additional linear repulsion factor. In the notation \(e^{-c_{\rm DH}/\varpi}\) the exponential part here is \(e^{ac}e^{-a/(2\varpi)}\), with \(a/2=1/40\). The linear factor comes from the repelled **density** bound. These numbers refer to this normalization only.

### Smoothed transfer from zeros to the actual major-arc coefficients

The constants in this transfer matter because a hidden multiplier of \(Z\) could invalidate the numerical choice of \(B\). Choose an explicit \(C^{12}\) cutoff \(0\le w\le1\), supported in \([1/8,1]\), equal to 1 on \([3/16,3/4]\). For instance let \(h(v)\) be the normalized integral of \(z^{12}(1-z)^{12}\) from 0 to \(\min(1,\max(0,v))\), and take \(w(v)=h(16v-2)h(4-4v)\). All derivative bounds needed below are effective from rational polynomials.

First use the genuine-prime sum \(S_p(\alpha)=\sum_p(\log p)w(p/X)e(p\alpha)\). Fix an even integer \(X/2<n\le X\). Around each reduced \(b/q,\ q\le P\), use \(|v|\le P/(qX)\). These arcs are disjoint for large \(X\), by separation of distinct reduced fractions. For \(s=\sigma+i\gamma\), define the continuous transform
\[
 M_s(v)=\int_0^\infty w(y/X)y^{s-1} e(vy)\,dy.
\]
The prime sum weighted by a primitive \(\chi\) equals the pole transform \(M_1\) for the principal term (coefficient +1), the exceptional transform \(M_\beta\) for the extracted zero (coefficient −1), plus a residual \(W_\chi(v)\). These are separate character expansions. Set \(W=\sum_{\operatorname{cond}\chi\le P}^{*}\|W_\chi\|_{L^2(|v|\le P/X)}\).

Here are details of the error. Mellin inversion with \(-L'/L\) on \(\Re s=2\) for the \(\Lambda\)-weighted sum, followed by shifting to \(-1/2\), gives the pole residue and the negative zero residues \(-M_\rho(v)\). The trivial zero at 0, when present, costs \(O(1)\). On the new line the functional equation, the absolutely convergent logarithmic derivative at \(3/2-it\) and the gamma factors give \(L'/L\ll\log(2q(|t|+2))\). The contour shift follows by taking heights away from ordinates, using the logarithmic derivative partial fraction expansion and the effective local zero count \(O(\log(2q(|t|+2)))\) per unit interval. Those estimates give horizontal integrals tending to zero along such heights. The absolute convergence of the smooth zero sum then removes the choice of heights. All of these estimates are uniform in the primitive character. The zero-count estimate also follows by differencing the effective counting formula used in the proof of Thorner–Zaman Lemma 2.8. [Thorner–Zaman, §2](https://arxiv.org/pdf/2208.11123)

Integration by parts in \(\log(y/X)\) gives, for \(0\le k\le10\) and \(-1/2\le\sigma\le2\),
\[
 |M_{\sigma+it}(v)|\ll_k X^\sigma(1+P)^k(1+|t|)^{-k}.
\]
Use \(k=2\) on the shifted line. Use \(k=10\) and sum the zero count on dyadic height intervals beyond \(T\). The high zeros cost \(O(XP^{10}T^{-9}\log(2qT))\) per character. Removing the proper prime powers in the original sum costs \(O(\sqrt X\log^2 X)\), by counting at most \(\sqrt X\) possible bases for each exponent up to \(\log_2 X\). The shifted line costs \(O(X^{-1/2}(1+P)^2\log(2q))\). In contrast the low-zero multiplier has an explicit constant: real-line Plancherel on \(M_\rho\) gives \(\|M_\rho\|_2\le 8\sqrt X X^{\Re\rho-1}\). Both pole transforms have norm at most \(\sqrt X\), since \(y\ge X/8\ge1\). There are at most \(P^2\) primitive characters for \(P\ge2\). Therefore
\[
 \frac W{\sqrt X}\le 8Z+
 O\!\left(P^{-11/2}\log(2X)+X^{-1/2}P^{5/2}\log^2(2X)
          +X^{-3/2}P^{9/2}\log(2X)+P^{5/2}/X\right).
\]
The displayed remainder is effectively \(o(P^{-1/2}/\log X)\) at the chosen width. Page's bound supplies \(\Delta\gg P^{-1/2}/\log X\) whenever a zero is extracted. Uniformly for effectively large \(X\) we obtain
\[
 W\le 2^{-16}\sqrt X\,\Delta. \tag{5}
\]

**Uniform coefficient bound.** Expand \(S_p(b/q+v)\) in characters using finite Fourier inversion on the units. Every weighted prime exceeds \(P\), so the \(v\)-sum depends only on the inducing primitive character. For a fixed pair of primitive characters \(\chi,\psi\) of conductors \(r,s\), summing over \(b\) gives the arithmetic coefficient
\[
 A_q=\phi(q)^{-2}\tau_q(\bar\chi)\tau_q(\bar\psi)G_{q,\chi\psi}(-n),\qquad [r,s]\mid q.
\]
Absolute values factor by CRT. At a prime dividing \([r,s]\), only the precise exponent \(p^b\Vert[r,s]\) can contribute, by the induction formula for either Gauss sum. The two Gauss factors there each have modulus at most \(p^{b/2}\). For \(p\mid n\), use \(|G|\le\phi(p^b)\), giving a local factor at most \(p/(p-1)=B_p\). For \(p\nmid n\), the frequency is a unit, so \(|G|\le p^{b/2}\) by the same induction formula applied to the primitive character inducing the product. Dividing by \(B_p\) gives at most \(p^{1-b/2}/(p-2)\). This is at most 1 for \(p\ge5\) and less than 2 at 3. The prime 2 always divides \(n\). Outside \([r,s]\), the ratio of the absolute local series to \(B_p\) is 1 for \(p\mid n\), and \(1+2/[p(p-2)]\) otherwise. Since \(\sum_{j\ge3}2/[j(j-2)]=3/2\), we obtain the explicit inequality
\[
 \sum_q |A_q|\le 2e^{3/2}S(n)<16 S(n).
\]
Applying Cauchy–Schwarz on each actual \(v\)-interval, and enlarging the residual norms to their common interval, bounds all terms with at least one residual by
\[
 16S(n)(4\sqrt X W+W^2).
 \tag{6}
\]
The factor 4 allows the principal and exceptional transforms in either position. The regular error is \(<S(n)X\Delta/256\) by (5). The pole-only case satisfies the same estimate with \(\Delta=1\).

**Completing the pole terms.** Put \(J=\int w(y/X)w((n-y)/X)\,dy\). Inserting \(y^{\beta-1}\) in one slot gives \(J_{01}\), and in both gives \(J_{11}\). The full-line Fourier integrals give these convolutions at \(n\). Thus the completed major model is
\[
 S(n)J-2S_{01}(n)J_{01}+S_{11}(n)J_{11}. \tag{7}
\]
In the pole-only case it is \(S(n)J\). We have \(0\le J_{01},J_{11}\le J\) and \(J\ge X/16\) by taking \(|y-n/2|\le X/32\). Also \(S(n)\ge1\) for even \(n\): its factor 2 at the prime 2 suffices since \(\prod_{j\ge2}(1-j^{-2})=1/2\). For \(X\ge64\) the support gives \(y(n-y)\ge X^2/64\ge X\). Writing \(g=\min(1,(1-\beta)\log X)\) gives
\[
 J-J_{11}\ge J(1-X^{-(1-\beta)})\ge Jg/2. \tag{8}
\]

For the original discrete cutoff \(P<m,n-m\le X\), take \(J_{\rm disc}=\sum_m1\) and \(I_{\rm disc}=\sum_m[m(n-m)]^{\beta-1}\) on those pairs. There are \(n-O(P+1)\gg X\) pairs. The larger summand exceeds \(X/4\), and the smaller exceeds \(P\ge4\), so \(m(n-m)\ge X\). The same \(gJ_{\rm disc}/2\) gap follows. The smooth cutoff above fixes the multipliers in the numerical transfer.

The truncation and incomplete integrals in (7) cost
\[
 O_\epsilon(X^{1+\epsilon}P^{-1}(n,r)), \tag{9}
\]
with \(r=1\) in the pole-only case. Here is an effective proof for the smooth cutoff. The relative cost for one modulus is \(O(\min(1,q/P))\), by one integration by parts in the Fourier transforms \(M_1,M_\beta\) for the tails \(|v|>P/(qX)\), or by their \(L^2\) norms when \(q>P\). Their derivative bounds are uniform in \(3/4<\beta<1\). Multiply this cost by \(X|A_q|\) and use \(\min(1,q/P)\le(q/P)^{1-h}\), \(0<h<1\). For the square term the fixed coefficient at \(r\) is bounded by \(r(n,r)/\phi(r)^2\), since \(|c_r(n)|\le(n,r)\). For the mixed term it is at most \(r/\phi(r)^2\) when nonzero. The free \(k=q/r\) has absolute squarefree coefficients \(|c_k(n)|/\phi(k)^2\). Its weighted product has local factors \(1+O(p^{-1-h})\) off \(n\), and factors at most 3 at primes dividing \(n\). The fixed factor \(r^{1-h}r/\phi(r)^2\) and the product \(3^{\omega(n)}\) are each \(O_\epsilon(X^\epsilon)\) for \(r,n\le X\). To see effectivity, for sufficiently large primes each fixed local factor is at most the prescribed \(p^\epsilon\). Bound the finite remaining primes individually. The convergent tail off \(n\) is bounded by an integral over positive integers. Taking \(h\) and the auxiliary exponents successively small gives (9). The same proof with fixed factor 1 applies to the principal term.

For odd \(r\) coprime to \(n\), \(\prod_{p\mid r}(p-2)\ge\sqrt{r/3}\), using \(p-2\ge\sqrt p\) at \(p\ge5\). Since the actual exceptional \(r>400000\), (1) and (3) bound the **combined** absolute losses in (7) by \(SJ/3\). In the other cases the mixed coefficient vanishes. Hence (7) is at least \(2SJ/3\) everywhere that \(r^*\nmid n\) or \(b_2=0\). At every even \(n\) it is at least \(gSJ/2\), by (8) and the coprime estimate. This proves the requested uniform main-term statements, including the two mixed terms.

### Minor arcs, the conductor split and aggregation

For completeness take the full weighted sum \(S_\Lambda=\sum_m\Lambda(m)w(m/X)e(m\alpha)\). On the circle \(|S_\Lambda-S_p|\ll\sqrt X\log^2 X\). The union of the major arcs has measure \(O(P^2/X)\). Thus transferring the **major coefficient** from \(S_p^2\) to \(S_\Lambda^2\) costs \(O(\sqrt X P^2\log^3 X)\) uniformly. At our width this is \(o(XP^{-1/2}/\log X)\), effectively. The full Fourier coefficient, after removal of pairs with a proper prime power in either slot, is exactly the weighted sum over **two primes**. Its removal costs \(O(\sqrt X\log^3 X)\) at each \(n\), using the same count of bases, two choices of slot, and weights bounded by \(\log^2 X\). Pairs with two proper powers need only be removed once. In particular, if \(n\) is missing, the full coefficient equals this removable mass.

Let \(R_{\mathfrak m}\) be the minor-arc coefficient of \(S_\Lambda^2\). Dirichlet approximation on the minor arcs gives \(P<q\le X/P\), \(|\alpha-b/q|\le q^{-2}\). The Vinogradov–Vaughan prime-sum estimate gives \(S_p\ll XP^{-1/2}\log^{17}(2X)\). For partial summation with \(w\), use MV Lemma 3.1 at upper endpoint \(y\in[X/8,X]\), with its lower denominator parameter \(P/8\). Primes below the original lower limit in the lemma cost \(O(P\log X)\), which is absorbed. The bound also holds for \(S_\Lambda\) by the preceding comparison. Orthogonality and the elementary estimate \(\sum_{p\le X}\log p\ll X\), with the proper powers bounded separately, give \(\int_0^1|S_\Lambda|^2\ll X\log(2X)\). Hence Bessel gives
\[
 \sum_{X/2<n\le X}|R_{\mathfrak m}(n)|^2
 \le\int_{\mathfrak m}|S_\Lambda|^4
 \ll X^3P^{-1}\log^{35}(2X). \tag{10}
\]
The symmetric arcs and real weights give real Fourier coefficients. [Montgomery–Vaughan, §3, Lemma 3.1 and (3.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

1. **No extracted zero.** Equations (5)–(9) give \(R_{\mathfrak M}(n)\ge(7/8)SJ\) for every even \(n\) in the block, for effectively large \(X\). A missing \(n\) therefore costs \(\gg X^2\) in (10), after the prime-power removal. This branch costs \(O(X^{1-\varpi}\log^{35}(2X))\).
2. **Large exceptional conductor, \(X^\eta<r\le P\).** Charge (2) for multiples of \(r^*\). Independently, discard points with \((n,r)>P^{1/2}\). Even outside the multiples of \(r^*\) the truncation (9) can involve a large proper divisor of \(r\). There are at most \(\sum_{d\mid r,\,d>P^{1/2}}\lfloor X/d\rfloor\le XP^{-1/2}\tau(r)\) such points. For every \(\epsilon>0\), \(\tau(r)\ll_\epsilon r^\epsilon\) effectively: absorb \(a+1\le 2^a\) into \(p^{\epsilon a}\) for large primes, and maximize \((a+1)p^{-\epsilon a}\) separately at each smaller prime. On the remaining points the completed main term has the \(2/3\) margin. Equation (9) is \(o(X)\) there. Equations (5)–(7) give a positive major coefficient \(\gg X\), and (10) supplies the same minor-arc count as in branch 1.
3. **Small exceptional conductor, \(r\le X^\eta\).** At the optimized split \(\eta=\varpi/2\), every point has \((n,r)\le P^{1/2}\). For every even \(n\) the completed main term is \(\ge SJg/2\). Here \(\Delta\le g\), so the regular error in (6) is \(<SJg/16\). The effective conductor bound gives \(g\gg X^{-\eta/2}/\log(2X)\). Thus (9) and the prime-power errors are effectively \(o(Xg)\). In particular the major coefficient exceeds the stripping cost by \(\gg X^{1-\eta/2}/\log(2X)\). Dividing (10) by the square of this threshold gives \(O(X^{1-(\varpi-\eta)}\log^{37}(2X))\). This bound retains the full cost of the effective Page lower bound.

For \(0<\eta<\varpi\) the pre-logarithmic saving given by this argument is
\[
 \min(\varpi,\eta,\varpi-\eta,\varpi/2).
\]
If \(\eta>\varpi/2\), discard the same large-gcd set in the small branch as well. On its complement (9) is still \(o(Xg)\), since \(\eta<\varpi\). The terms \(\eta\) and \(\varpi-\eta\) have fixed sum \(\varpi\), so the optimum occurs at \(\eta=\varpi/2=1/30232\). Every strictly smaller saving absorbs the logarithms and the divisor loss. For the headline result take \(\delta=\varpi/3=1/45348\). This is a choice with slack. The endpoint \(1/30232\) is the supremum of this optimization before logarithms. Effective absorption of \((\log(2X))^m\) into \(X^\epsilon\) follows, for instance, by expanding \(\exp(\epsilon\log X)\) to order \(m+1\).

Summing the dyadic bound over \((Y/2^{j+1},Y/2^j]\) costs a factor at most \(1/(1-2^{-(1-\delta)})\). Bound the finite initial range by its length. This gives the stated result for all \(Y\ge4\), with integer counts at \(\lfloor Y\rfloor\). No finite computation of Goldbach representations is required for this step.

### Provenance of the exponent

Montgomery–Vaughan's effective Theorem 1 has an unspecified positive saving. Their Lemma 4.3 explains how to make Gallagher's short-interval estimate effective. The original proof takes a larger truncation height and uses the effective conductor lower bound. Here the fixed smooth support and the explicit joint-box estimate (4) permit the shorter height \(T=P^2\). Jutila's sharper density exponent has a different prefactor. Huxley's \(12/5\) as quoted in MV (9.1) concerns the zeta-function density estimate in their short-interval argument. Heath-Brown's numerical work treats zero-free regions and the least prime in a progression. None of these numbers replaces the prefactor and range checks in (4). [Gallagher](https://doi.org/10.1007/BF01403187) · [Jutila](https://www.mscand.dk/article/download/11701/9717) · [Montgomery–Vaughan](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Heath-Brown](https://doi.org/10.1112/plms/s3-64.2.265)

Li's \(0.914\) and Pintz's \(0.72\) are stronger exponents for the classical exceptional set. Pintz explicitly records the ineffective threshold for both. They supply historical context. The effective numerical choice above uses Thorner–Zaman's zero estimates and the multiplier bound (6). [Li, Theorem](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf) · [Pintz, §1 and Theorem 1](https://arxiv.org/abs/1804.09084)

## AA2.3. Exact arithmetic and the Lean boundary

`mv_dichotomy_lab.py --verify` rebuilds the seven period polynomials from the Kronecker symbols, checks the rational Mellin bounds, performs the finite Fourier comparisons and compares every byte with `results.json`. For the Fourier comparison it constructs \(\Phi_q\) by monic integer division, squares the actual Gauss polynomial by cyclic convolution and reduces modulo \(\Phi_q\). Ramanujan sums are separate unit sums reduced in the same ring. It covers all signed fundamental conductors dividing each of \(72,120,168,280,300,420\), including induced zero Gauss sums. It checks all even residue classes in each box against (1) and independently checks (3) using the conditional mean of \(\chi(a)\) over \(a,n-a\) both units. Divisor boxes factor exactly. A cutoff \(q\le Q_0\) would test a different identity. The file also records the two adjacent integer tests for \(B\), the optimal conductor split and the selected saving.

The standalone package uses Lean 4.36.0 and its standard library. Its counter tests bounded divisors and all candidate prime pairs. The kernel proves that the executable test is equivalent to the existential definition of a Goldbach representation.

| Declaration | Content |
|---|---|
| `ramTwo_from_complete`, `odd_euler_factor`, `one_third`, `singularSeriesRatio` | Signed local arithmetic, rational inequality, and the product margin for a conductor supplied in its primitive factorization. The CRT and analytic Euler-series identifications are proved above. |
| `count_even_multiples`, `large_gcd_count` | Actual counts on duplicate-free lists of positive integers, including the \(12X/r\) and large-gcd bounds. |
| `primitive24`, `positive_character_polynomial`, `no_real_zero_divisor24` | Exhaustive finite character classification and a \(1/16\) lower bound for every limit of the indicated Dirichlet blocks with the elementary power-weight laws. The interpretation \(w(n)=n^{-\sigma}\), convexity and Dirichlet convergence are justified in AA2.1. Lean has no imported complex \(L\)-function library. |
| `primePowerStripping`, `powerMass_le_explicit` | Exact identity for all supported weights and an explicit cap from possible square and higher-power bases. Every missing representation in the proof concerns two primes. |
| `GallagherLogFreeZeroDensity`, `DeuringHeilbronnRepulsion`, `PageEffectiveSiegelBound`, `VaughanMinorArcMeanSquare` | Explicit **inputs** at the level of the arc inequalities derived above. The declarations capture the consequences used by counting. They do not prove the raw complex-analytic theorems in Lean. |
| `siegelDichotomySplit`, `two_thirds`, `besselMinorArcCounting`, `dyadic_transfer` | Construct the discard mask, derive its cost, subtract the contaminated mass and charge genuine exceptions to minor-arc energy. The analytic inputs contain no exceptional-set estimate. |
| `exponent_certificate`, `optimal_split`, `aligned_dyadic`, `dyadicAggregation`, `dyadic_all_X`, `all_cutoffs` | Exact rational tests, balancing, the true dyadic count difference and integer-power bounds up to arbitrary integer cutoffs. |

**Matching the analytic parameters.** In Lean \(x=2^k\) is the lower endpoint, \(X=2x\), \(d=45348\), and \(t=2^{\lfloor k/(8d)\rfloor}\). Thus \(P\asymp t^{24}\) with effective fixed factors. Use the integer cutoff \(t^{12}\asymp X^\eta\) for both the conductor and gcd splits. The bounded-factor change preserves the branch inequalities. Use `weight` equal to \(\Lambda(m)w(m/X)/\sqrt X\) and divide both arc coefficients and (7) by \(X\). Take the fixed height \(H=1/128\), so that \(SJ/X\ge8H\). The two signed losses are \(-S_{11}J_{11}/X\) and \(2S_{01}J_{01}/X\). Equations (1)–(9) give the `major` fields with total error measured relative to the pole and with the factor \(g\) on small conductors. On large conductors the truncation consumes a fixed fraction of the pole. Page gives \(g t^7\ge1\) eventually on small conductors, and the stripping budget times \(t^7\) tends to zero. Uniformly for \(r\le P\), \(\tau(r)\le C t^4\) by the elementary effective divisor bound. Equation (10) gives normalized energy times \(t^{22}\le CxH^2\), since \(t^2\) absorbs the logarithms. Choose an integer \(C\) and an effective starting block covering these estimates.

The kernel concludes \((E_{\mathbb P}(Y))^d\le(16K)^dY^{d-1}\) for all integers \(Y\ge4\), and \((E_{\mathbb P}(2x)-E_{\mathbb P}(x))^d\le(32K)^d x^{d-1}\) for every integer \(x\ge2\). Here \(K=256(3C+24)+2^{k_0}\). Integer powers encode the exact rational exponent without assumptions about real rounding. All analytic inputs remain visible in the theorem type. `VerifyAxioms.lean` checks transitive dependencies against the allowed three core axioms.

From the track directory:

```sh
systemd-run --user --scope -p MemoryMax=12G python3 mv_dichotomy_lab.py --verify
cd ../../lean/MontgomeryVaughan1Plus1
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh MontgomeryVaughan1Plus1
```
