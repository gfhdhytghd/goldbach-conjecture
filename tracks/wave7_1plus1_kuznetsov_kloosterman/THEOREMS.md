# AA1 · Kernel separation and cross-modulus dispersion for binary Goldbach

For \(M=K\asymp\sqrt N\), applying Cauchy in \(m\) alone reduces the exponent of the equal-modulus, zero-frequency, identical-tuple term from \(1\) to \(3/4\). On distinct coprime moduli, a pair of invertible slopes has **zero** correlation at frequency zero. At a nonzero unit frequency its normalized complete correlation has absolute value **one**. There are \(\asymp N/M\) effective frequencies in a coprime critical pair. An estimate uniform in the even target still needs cancellation in their weighted sum. The full physical norm estimate below gives exponent \(1\). The finite Goldbach implication is conditional.

## 1. Two exact DFI identities

Put \(Q=\sqrt N,\ Z_Q=\sum_{v\ge1}\omega(v/Q),\ c_*=Q/Z_Q\). Use a nonnegative smooth bump supported inside \((1/2,1)\). The normalized identity uses \(Z_Q>0\), which holds for sufficiently large \(Q\) if the bump is positive on an interval. For instance \(Q=2\) has no integer strictly between \(Q/2\) and \(Q\). The finite Goldbach branch includes these small targets. Write \(e(z)=\exp(2\pi iz)\), \(e_q(z)=e(z/q)\) and \(S_w(\alpha)=\sum_m\Lambda(m)w(m/N)e(m\alpha)\). The kernel and the normalization are those of [Track E, (1)–(2)](../frontier_attack/THEOREMS.md) and [Heath-Brown, Theorem 1 and Lemmas 5, 9](https://ora.ox.ac.uk/objects/uuid%3Abbd3c62f-f010-44b5-8be5-87e903fb0084/files/m7ec02df6e1b8303a66e7a6015ecb6044).

**Theorem AA1.1.** Suppose the support of \(w\) lies inside \((1/2-\eta/2,1/2+\eta/2)\), \(0<\eta\le1/2\). For \(w(m/N)w(n/N)\ne0\) put \(k=m+n-N\). Then \(|k|<\eta Q^2\). For \(q\ge2\eta Q\) and every \(j\ge1\),
\[
 \frac{|k|}{qQj}<\frac{\eta Q}{qj}\le\frac1{2j}\le\frac12 .
\]
Thus every term of \(h_-\) vanishes, including at the lower modulus endpoint. On this support the entire kernel is
\[
 h_+(q/Q)=Q\sum_{j\ge1}\frac{\omega(qj/Q)}{qj}.
\]
For \(q\ge Q\) this is zero as well. The same proof applies to continuous \(z,n/N\) in the two endpoint supports. The uncentered summand in (M0) is exactly
\[
 \frac{c_*}{N}h_+(q/Q)\sum_{a\bmod q}^{*} e_q(-Na) S_w(a/q)^2.
\]
The pole uses \(h_+(q/Q)(\int w)^2\) in its double integral. No Fourier tail estimate is involved. In terms of the original \(\beta\)-integral this is evaluation of the separated endpoint polynomials at \(\beta=0\). A chosen global smooth extension of \(h\) need not have Fourier transform supported at zero.

For the multiplier \(u\) denoted \(\ell\) in Track M, \(g=(u,q),\ r=q/g\), (M6) becomes
\[
 V_{u,g}^{(0)}(r,h,n)=h_+(gr/Q)\,\widehat w\!\left(\frac{Nh}{ur}\right).
 \tag{A1}
\]
This holds wherever the outside \(w(n/N)\) contributes. The lift \(t\mid N-n\), the second spectral index \(T=h(N-n)/t\), and \(4\pi\sqrt{|sT|}/r\) still depend on \(n\). In particular the Bessel test expressed as a function of its argument in (M19) still depends on \(n\) through the change of variable. [Track M, (M0), (M5)–(M6), (M18)–(M20)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

**Theorem AA1.2.** For every signed integer \(k\),
\[
 \sum_{q\ge1}c_q(k)h_+(q/Q)=
 \frac{N}{c_*}{\bf1}_{k=0}
 +Q{\bf1}_{k\ne0}\sum_{b\mid |k|}\omega(b/Q).
 \tag{A2}
\]
The second term denotes an empty contribution at zero. Indeed \(c_q(k)=\sum_{dt=q,\ d\mid k}d\mu(t)\) by inclusion–exclusion of nonunits and full additive orthogonality. Consequently
\(\sum_{q\mid v}c_q(k)=\sum_{d\mid(v,k)}d\sum_{t\mid v/d}\mu(t)=v\,{\bf1}_{v\mid k}\).
Reindex \(v=qj\) in \(h_+\). The result is \(Q\sum_{v\mid k}\omega(v/Q)\), with all positive \(v\) allowed at \(k=0\). This also proves the unnormalized formula when \(Z_Q=0\). In \(h_-\) the samples on divisors of a nonzero \(k\) are \(-\omega(|k|/(vQ))\). The involution \(v\leftrightarrow |k|/v\) cancels the two sums. At zero all reverse samples vanish.

Put \(A_m=\Lambda(m)w(m/N)\). Multiplying (A2) by \(c_* A_m A_n/N\) and summing gives
\[
\begin{aligned}
 R_w(N)&=\mathcal L_+(N)-\mathcal C_{\rm off}(N),\\
 \mathcal L_+&=\frac{c_*}{N}\sum_q h_+(q/Q)
       \sum_{a(q)}^*e_q(-Na)S_w(a/q)^2,\\
 \mathcal C_{\rm off}&=\frac{c_*}{Q}
    \sum_{Q/2<b<Q}\omega(b/Q)
       \sum_{\substack{m+n\equiv N\bmod b\\m+n\ne N}} A_m A_n .
\end{aligned} \tag{A3}
\]
All sums are finite. The correction is nonnegative. It includes both primes and proper prime powers in the translated progressions. Only the final diagonal positivity test below yields two primes.

## 2. Uniformity in the width

**Theorem AA1.3.** To vary the width, fix \(W\ge0\) in \(C_c^\infty((-1/2,1/2))\), \(W(0)>0\), and put \(w_\eta(u)=W((u-1/2)/\eta)\). Then
\[
 I_{w_\eta}=\eta\int W(z)W(-z)\,dz .
\]
This normalization is necessary for comparability to \(\eta\). A support upper bound alone also allows an arbitrarily small amplitude. The singular-series main term therefore has size \(\asymp_W\eta N\mathfrak S(N)\). For logarithmic shrinking, the fixed-order seminorms in the pole calculation grow only by fixed powers of \(\log N\). More explicitly, the approximate identity for \(h\) applied to \(w_\eta*w_\eta\) costs finitely many derivatives for each chosen order. In the weighted Euler-product tail in Track E one can absorb these powers in \(N^\epsilon\). This identifies the pole main term in this regime without assuming a prime-pair asymptotic.

Here is the zero-height calculation under Dirichlet GRH. A log-coordinate interval \(J_\eta\) covering the endpoint support has length \(\lambda\asymp\eta\) and midpoint \(v_0\). For a height block \(H\le|\gamma|<2H\), or the initial block \(|\gamma|<2\) with \(H=1\), the **exact** Gram integral is
\[
 \left\|\sum b_\gamma e^{i\gamma v}\right\|_{L^2(J_\eta)}^2
 =\lambda\sum_{\gamma,\gamma'}b_\gamma\overline{b_{\gamma'}}
  e^{i(\gamma-\gamma')v_0}
  \operatorname{sinc}\!\left(\lambda(\gamma-\gamma')/2\right),
\quad \operatorname{sinc}(0)=1 .
\]
Majorize the interval by a fixed smooth nonnegative bump rescaled to length \(\lambda\). Its Gram entries are \(O(\lambda(1+\lambda|\gamma-\gamma'|)^{-2})\). With \(L_H=\log(2d(H+2))\), the unit-interval zero count for a primitive conductor \(d\) is \(O(L_H)\), including multiplicities. The absolute row sum is \(O(L_H\min(1,\lambda H))\): use the total number \(O(H L_H)\) or sum the decaying majorant over unit bins. Hence
\[
 \left\|\sum b_\gamma e^{i\gamma v}\right\|_{L^2(J_\eta)}^2
 \ll H L_H^2\min(1,\eta H)\,\|b\|_\infty^2.                 \tag{A4}
\]
At \(H\gtrsim1/\eta\), this argument pays no factor of \(\eta\). For example, frequencies \(1,\ldots,H\) with phases aligned at the midpoint have squared integral \(\gg H\) on a window of width \(1/H\). This illustrates the Gram bound and makes no claim about alignment of actual zeros.

Set \(x=q/Q\). In log coordinates the Schur row and column bounds of the absolute kernel \(w_\eta(u)w_\eta(v)h(x,u+v-1)\) are \(O(1)\), by Track E (2) and bounded coordinate Jacobians. After \(j\) logarithmic derivatives on one side the bounds are \(O_j((x^{-1}+\eta^{-1})^j)\) by Leibniz. For \(x<2\eta\) this is \(O_j(x^{-j})\). Apply the unitary character pairing of Track E and (A4) to height blocks \(H,H'\). In the larger noninitial block integrate by parts after dividing its coefficients by the corresponding height to power \(j\). Dropping the two optional factors \(\min(1,\eta H)^{1/2}\), the bound is
\[
 \ll_j\varphi(q)\sqrt{HH'}\,L_H L_{H'}\,
             \min(1,(x\max(H,H'))^{-j}),
\]
where one may use conductor \(q\) in the logs. The GRH normalization \(N^{1/2+1/2}/N=1\) is essential. Summing the smaller dyadic height, then the larger below and above \(1/x\), gives
\[
 |Z_2(q)|\ll_W\varphi(q)(Q/q)\log^2(2N),\qquad
 \sum_{q<2\eta Q}|Z_2(q)|\ll_W\eta N\log^2(2N).               \tag{A5}
\]
The **upper height scale** \(Q/q\) exceeds \(1/(2\eta)\) in this range. Individual heights can be lower. The high end of the sum prevents an additional width saving by (A4). Relative to the nominal main term the resulting envelope is \(O_W(\log^2(2N)/\mathfrak S(N))\). This is the uniform log-squared gap of this estimate, not an asymptotic lower bound on a zero sum. [Track E, (4), (7)–(9) and the pole calculation](../frontier_attack/THEOREMS.md)

**At square-root physical width.** If \(\eta\le1/(2Q)\), the support gives \(|m-N/2|<Q/4\) and \(|k|<Q/2<b\), so (A3) has \(\mathcal C_{\rm off}=0\). Every positive modulus decouples. The Mellin transforms of the translated bumps now resolve frequencies up to order \(1/\eta\), of order \(Q\) at \(\eta=1/(2Q)\), even for \(q\asymp Q\). Indeed after \(u=1/2+\eta z\) their phase derivative in \(z\) is \(\gamma\eta/(1/2+\eta z)\). More generally the differentiation scale for the full kernel is \(x^{-1}+\eta^{-1}\). These are decay scales, not hard height cutoffs. At this width the *nominal* main term has size \(Q\mathfrak S(N)\). The fixed-width asymptotic and its error cannot simply be transported to this power-shrinking family. The condition \(\eta\asymp Q^{-1}\) alone is insufficient for exact vanishing. For \(N=100,\eta=1/Q\), \(53+53-100=6\) and \(5<6<10\). Bumps positive at these sample positions give a positive off term even with two genuine primes.

## 3. Completion while retaining the modulus signs

**Theorem AA1.4.** Let \(q\sim D,\ \gamma_q=\nu_q/q\), and let \(V\ge0\) be smooth of compact support. Let \(i=(s_i,h_i,k_i)\), \(A_i=h_i k_i\),
\[
 F_q(m)=\sum_i c_{q,i}S(s_i,h_i(N-mk_i);q),\qquad
 S(s,t;q)=\sum_{x\in U_q}e_q(sx+t\bar x).
\]
A finite packet may have complex coefficients. The same \(\alpha_m\) occurs for every \(q\). With \(V_m=V(m/M)\) define
\[
 B=\sum_m V_m\alpha_m\sum_q\gamma_q F_q(m),\quad
 \mathcal A_m=\sum_m V_m|\alpha_m|^2,\quad
 \mathcal D_\times=\sum_m V_m\left|\sum_q\gamma_q F_q(m)\right|^2 .
\]
Then \(|B|^2\le\mathcal A_m\mathcal D_\times\). For nonnegative \(\gamma_q\), Cauchy within each \(m\) gives \(\mathcal D_\times\le(\sum_q\gamma_q)\sum_{q,m}\gamma_q V_m|F_q(m)|^2\), hence the new certificate is always at least as tight as (Y3) for a common \(\alpha_m\).

For moduli \(p,r\) (letters need not denote primes) set \(g=(p,r), L=[p,r], a=L/p=r/g,\ b=L/r=p/g\). Poisson on each class modulo \(L\) gives exactly
\[
 \mathcal D_\times
 =\sum_{p,r}\gamma_p\overline{\gamma_r}\frac M L
       \sum_{\ell\in\mathbb Z}\widehat V(M\ell/L)
       \sum_{i,j}c_{p,i}\overline{c_{r,j}}\mathcal K_{p,r}(i,j;\ell,N).
 \tag{A6}
\]
The Fourier transform takes the negative sign. Thus the twist in \(\mathcal K\) is \(e_L(+\ell m)\). The effective length is \(L/M=pr/(gM)\). Integrating \(V\) by parts proves arbitrary polynomial decay beyond that scale.

In inverse unit coordinates \(u=\bar x,\ v=\bar y\) put \(P_i(u)=s_i\bar u+Nh_i u\) (in the appropriate local ring). Summing \(m\bmod L\) first gives
\[
 \boxed{\quad\mathcal K_{p,r}=
 L\!\!\sum_{\substack{u\in U_p,\ v\in U_r\\a A_i u-b A_j v\equiv\ell\bmod L}}
           e_p(P_i(u))\,e_r(-P_j(v)).\quad}                         \tag{A7}
\]
Indeed the initial phase is \(e_L(aP_i-bP_j+m(\ell-aA_i u+bA_jv))\). This proves an all-modulus evaluation, including negative indices, zero slopes and modulus one.

* **Coprime moduli.** Write \(G_{p,i}(t)=\sum_{u\in U_p,\ A_i u=t\ (p)} e_p(P_i(u))\). Using \(e_{pr}(\ell m)=e_p(\bar r\ell m)e_r(\bar p\ell m)\), or reducing (A7) modulo the two coprime factors, gives
  \[
    \mathcal K_{p,r}=pr\,G_{p,i}(\ell\bar r)\,
                         \overline{G_{r,j}(-\ell\bar p)}.              \tag{A8}
  \]
  In a prime field an invertible slope has one preimage at each nonzero frequency and none at zero. A zero slope has no preimage at nonzero frequency. At zero it contributes the entire \(S(Nh_i,s_i;p)\), with value \(p-1\) if both entries vanish, \(-1\) if exactly one vanishes, and the usual \(2\sqrt p\) bound otherwise. In particular the generic local factors in (A8) are *single phases*, so asking for another pointwise square-root gain there is impossible.
* **Overlapping moduli.** For every \(u\in U_p\) require \(b\mid aA_i u-\ell\). Put \(t=(aA_i u-\ell)/b,\ d=(A_j,r)\). If \(d\nmid t\), there are no lifts. Otherwise sum the unit lifts \(v\bmod r\) of \(v=(t/d)\overline{A_j/d}\pmod{r/d}\). At modulus one this admits all unit lifts. Multiply their phases by \(L e_p(P_i(u))\). The two elementary divisions are equivalent to the original congruence mod \(L=br\). This works at unequal powers of the same prime and when \(p=r\) gives exactly (Y4). The fibre size is at most \(g(A_i,b)(A_j,r)\): the first congruence has at most \(g(A_i,b)\) residues since \((a,b)=1\). Interchanging sides gives the symmetric alternative. For unit slopes it is at most \(g\).

For the **whole packet** put \(G_q(t)=\sum_i c_{q,i}G_{q,i}(t)\). Then \(F_q(m)=\sum_{t(q)}G_q(t)e_q(-mt)\). In (A6) the inner tuple sum divided by \(L\) is exactly \(\sum_{at-bu=\ell\ (L)}G_p(t)\overline{G_r(u)}\). Define \(J(x)=\sum_{q:qx\in\mathbb Z}\gamma_qG_q(qx)\) on the finite set of fractions \(x=t/q\pmod1\). The full zero mode equals
\[
 \mathcal D_0=M\widehat V(0)\sum_x|J(x)|^2.                         \tag{A9}
\]
Equality of two fractions means their common reduced denominator divides \((p,r)\). On a pairwise coprime family the distinct-pair zero term is \(M\widehat V(0)(|\sum_q\gamma_qG_q(0)|^2-\sum_q|\gamma_qG_q(0)|^2)\). For all unit slopes with \(q>1\), the fractions have exact denominator \(q\), so **every** distinct-modulus zero term vanishes, even with overlapping moduli. A single square for \(x=0\) misses coincident nonzero fractions on imprimitive composite-modulus packets. [Track Y1, (Y1)–(Y8)](../wave5_1plus1_dispersion_deligne/THEOREMS.md)

## 4. Theorem AA1.5 · Which estimates save a power?

Use \(M=N^\mu,\ K\asymp N/M,\ D\asymp Q,\ 0<\mu<1\). An entry \(E\) means an upper envelope \(N^{E+\epsilon}\) **after** multiplying the energy by \(\mathcal A_m\ll M N^\epsilon\) and taking a square root. Signed components are bounded in absolute value. Its corresponding energy exponent is \(2E-\mu\). No upper exponent here asserts that a physical sum attains it. We take \(|\nu_q|,|\beta_k|\ll N^\epsilon,\ k\asymp K,\ h=1\) unless stated otherwise. The width is fixed or logarithmically shrinking where smooth seminorms are used. The term “one \(s\)” assigns a single Fourier residue coefficient \(1\). For the physical packet the normalized coefficient is
\[
 \lambda_{q,s}=\frac{c_*}{N}\sum_n\Lambda(n)w(n/N)S(-n,-s;q),\qquad
 c_{q,s,k}=\lambda_{q,s}\beta_k .                                  \tag{A10}
\]
Use \(h_+\) in \(\nu_q\) once. This is (Y2) at exact \(\beta=0\), obtained using (Y1). A smooth weight on \(mk/N\) can still require a Mellin integral. At a fixed Mellin parameter the separate unit-modulus twists can be absorbed into \(\alpha_m,\beta_k\). The physical estimates below also allow the original product weight as specified.

### Equal moduli

On the prime unit block with \(p\nmid N\), the identical-tuple term at \(\ell=0\) has \(\mathcal K_{p,p}=p(p-1)\). Its exact energy is
\[
 M\widehat V(0)\sum_p\frac{|\nu_p|^2}{p^2}(p-1)
                   \sum_{s,k}|\lambda_{p,s}\beta_k|^2.
\]
For one \(s\) this is \(O_\epsilon(MK N^\epsilon)\), attaining this power for full intervals and unit weights, up to prime-counting logs. The square-root bound is \(M\sqrt K\), compared with \(M\sqrt{DK}\) in (Y3). The second copy of \(1/p\) in the energy, together with \(O(D)\) choices of the common modulus, gives the factor \(D^{-1/2}\) in the bound. In the Vaughan normalization (Y11) gives the same upper exponent for the self term. This is an exponent comparison for populated blocks. In fact the squared ratio for the identical-tuple certificate is a weighted average of \(\gamma_p/(\sum_r\gamma_r)\) with nonnegative weights from the old self term. Restriction to primes can change logarithms, and a block supported on a single modulus has ratio one. No pointwise saving for \(S\) was used here.

Write \(b_0=(1/2-\mu)_+\). At zero shift the other constant phases have \(k_1=k_2\bmod p,\ s_1=s_2\bmod p\) on this block. There are \(O(K(1+K/p))\) ordered \(k\)-pairs. Generic prime fibres have \(|\mathcal K_{p,p}|\ll p^{3/2}\) by the rational-function Weil bound in (Y8). Inserting these bounds with \(M/p\) and \(|\nu_p|^2/p^2\) gives the following exponents.

| Equal-modulus contribution | Energy exponent | \(E\), one \(s\) | \(E\) at \(\mu=1/2\) |
|---|---:|---:|---:|
| Identical tuple, zero shift | \(1\) | \((1+\mu)/2\) | \(3/4\) |
| All zero-shift constant pairs | \(1+b_0\) | \((1+\mu+b_0)/2\) | \(3/4\) |
| Nonzero-shift constant pairs when \(s=0,\ M\lesssim D\) | \(1+2b_0\) | \((1+\mu+2b_0)/2\) | \(3/4\) |
| Generic zero-shift fibre | \(7/4-\mu\) | \(7/8\) | \(7/8\) |
| Generic shifted envelope when \(M\lesssim D\) | \(7/4-\mu+b_0\) | \(7/8+b_0/2\) | \(7/8\) |

For example, the generic zero-mode energy is \(O_\epsilon(M K^2D^{-1/2}N^\epsilon)\). The shifted contribution gains the dual-length factor \(1+D/M\) in the energy. When \(M/D\) exceeds a fixed positive power of \(N\), all nonzero integer shifts for equal moduli are rapid tails. A nonzero multiple of \(p\) then cannot masquerade as a new zero mode. More generally such multiples always have argument at least \(M\) in \(\widehat V\). For (A10), summing over \(s\) by its absolute first moment adds \(1/4\) to the generic \(E\), leaving the zero-constant estimate unchanged by the second moment. Thus even some equal-modulus *termwise* full-carrier estimates exceed \(1\). The self-pair calculation by itself says nothing about the full signed equal-modulus contribution. [Track Y1, (Y8)–(Y11)](../wave5_1plus1_dispersion_deligne/THEOREMS.md)

### Distinct moduli, frequency zero

On exact-denominator packets the answer is identically zero by (A9). For distinct primes the only remaining possibility is a pair of zero reduced frequencies. For one \(s=1\), \(G_p(0)=S(1,N;p)\sum_{p\mid k}\beta_k\), by symmetry of the two arguments of \(S\). The local bound \(2\sqrt p\) and \(O(K/p)\) multiples when any occur give square-root exponent at most \(3/4\); if \(K\) is smaller than every modulus, the contribution is empty. For (A10) the corresponding \(s\)-contraction is \((c_*p/N)\sum_n\Lambda(n)w(n/N)c_p(N-n)\). The elementary fixed-progression bound here allows exponent \(1\) when \(K\gtrsim D\).

For all moduli in the **physical** packet there is an explicit bound for (A9), valid also for the absolute sum of the ordered modulus-pair contributions at zero. Put \(P(u/q)=\sum_n\Lambda(n)w(n/N)e_q(-nu)\). After summing \(s\), a fraction \(x=a/d\) in lowest terms receives
\[
 J(x)=\frac{c_*}{N}\sum_{\substack{q\sim D,\ d\mid q\\ k\asymp K,\ u\in U_q\\ku/q=x\ (\bmod 1)}}
        \nu_q\beta_k\,P(u/q)e_q(Nu).                               \tag{A11}
\]
For \(q=dj\) one needs \((k,q)=j\). There are \(O(K/j)\) eligible \(k\) if any occur and at most \(j\) lifts of \(u\) for each. At fixed \(x\) the total number of triples is \(O(KD/d)\). Apply Cauchy to their absolute values and sum over \(x\). In the resulting square sum each \((q,k,u)\) has \(d=q/(q,k)\), while \(\sum_{k\asymp K}(q,k)\ll K\tau(q)\) by divisors. The additive large sieve on the separated unit fractions gives \(\sum_{q,u}|P(u/q)|^2\ll N^{2+\epsilon}\). Thus the sum of squared absolute-amplitude envelopes is \(O_\epsilon(K^2N^\epsilon)\), and the zero-mode energy is \(O_\epsilon(MK^2N^\epsilon)\). Its square-root exponent is \(1\). This includes shared denominators at composite moduli. It is a bound on the specified arithmetic packet. Arbitrarily scaling its coefficients changes this power. [Montgomery–Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

### Distinct moduli, nonzero frequencies

For coprime prime unit packets, (A8) has magnitude \(pr\) at each \((\ell,pr)=1\) and vanishes otherwise. Put \(H_{pr}=pr/M\). The prefactor \(M/(pr)\) in (A6) cancels the pointwise size down to \(M\). For two full \(k\)-intervals, summing all tuples and shifts in absolute value gives
\[
  |\mathcal D_{\ne,\,*}|_{\rm termwise}
       \ll_\epsilon M K^2(D^2/M)N^\epsilon,\qquad
  E_{\rm point}=1+\frac{1-\mu}{2}.                                \tag{A12}
\]
Here \(\mathcal D_{\ne,\,*}\) denotes the sum with \(p\ne r,\ell\ne0\), including both signs of \(\ell\). For unit weights, \(\nu\) positive on an interior prime block, and a fixed nonzero nonnegative \(V\), this is the power of the **absolute envelope**: on \(1\le|\ell|\le cH_{pr}\) the transform has magnitude bounded below, and deleting multiples of \(p,r\) leaves a positive proportion. The corresponding energy exponent is \(3-2\mu\). At balance these are \(5/4\) and \(2\), respectively. The termwise error is already too large on distinct coprime unit moduli.

The same upper powers apply with all positive moduli and one \(s\). Indeed \(\sum_{\ell\ne0}|\widehat V(\ell/H)|\ll_V H\) for every \(H>0\). For the overlapping pair use \(H=L/M\) and the bound \(g(k_i,b)(k_j,r)\) on its fibre. The factor \(g\) cancels in \(gH=pr/M\). Summing each gcd over \(k\asymp K\) costs only \(K N^\epsilon\). For (A10), orthogonality in \(s\) gives
\[
 \sum_s|\lambda_{q,s}|^2=(c_*/N)^2q\sum_{u\in U_q}|P(u/q)|^2 .
\]
The large sieve then bounds \(\sum_{q\sim D}q^{-1}\sum_s|\lambda_{q,s}|^2\ll N^\epsilon\). Cauchy on \(s\) and \(q\) gives \(\sum_q q^{-1}\sum_s|\lambda_{q,s}|\ll D^{1/2}N^\epsilon\). Thus the full-carrier termwise bound adds \(1/4\) to (A12) after the square root. At balance it gives \(3/2\), with energy exponent \(5/2\). Coefficients on an additional \(h\)-range must be counted with their own norms and gcd weights.

There is a second **Weil** estimate if one sums \(\ell\) before taking absolute values. For coprime unit \(A_i,A_j,s_i,s_j\), the exact normalized value on \((\ell,L)=1\) is \(e_L(C\ell+B'\bar\ell)\), where CRT specifies
\[
 C\equiv Nh_i\bar A_i\ (p),\quad C\equiv Nh_j\bar A_j\ (r),\qquad
 B'\equiv r^2s_i A_i\ (p),\quad B'\equiv p^2s_j A_j\ (r).
\]
It is zero off the units for unit slopes (with moduli \(>1\)); this formula also covers coprime composite moduli. Fourier completion in \(\ell\) gives complete sums \(S(C+t,B';L)\). The sum of the absolute transformed smooth weights, including \(H/L\), is \(O_V(1)\) for \(1\le H=L/M\le L\), by Poisson applied to \(\widehat V\). Since \((B',L)=1\), the Weil bound gives \(O_\epsilon(L^{1/2+\epsilon})\) for this weighted \(\ell\)-sum. Taking the better of this and \(O(H)\) gives
\[
 E_{\ell\text{-completion}}=1+\tfrac12\min(1-\mu,1/2)
\]
for the one-\(s\) unit packet. For nonunits the gcd factor or the full exceptional fibre must be kept. No second pointwise Deligne estimate is available on a fibre that is a single point. [Pascadi, Lemma F](https://arxiv.org/html/2404.04239v3)

**Length regimes.** For \(M<D^2\), coprime pairs have both the integer zero mode and nonzero modes in the Poisson formula. The coefficient of the zero mode may vanish identically. For general pairs, test \(M\) against \(D^2/g\) separately. At \(M\asymp D^2\) retain the full bounded, rapidly weighted series. If \(M/D^2\ge N^\delta\) then every nonzero mode is \(O_A(N^{-A})\) after polynomially bounded coefficient sums. The inequality \(M>D^2\) without a power margin gives decay in the ratio, not arbitrary powers of \(N\). For \(D\asymp\sqrt N,\ 0<\mu<1\), the power-separated long-\(M\) regime is **empty**. It cannot supply a missing critical-block estimate.

### What the spectral large sieve actually bounds

A direct test of Kuznetsov on (A6) is possible on a smooth one-index packet. Take \(s=h=1\) for every modulus, \(\beta_k\) independent of \(q\), all \(q\) with a smooth \(\nu(q/D)\), and restrict the \(m,k\) boxes so \(T=N-mk\asymp N>1\). At fixed \(m\) apply level-one Kuznetsov to
\(\sum_{q}\nu(q/D)S(1,T;q)/q\). Its test in \(x=4\pi\sqrt T/q\) is supported at \(x\asymp1\) and has bounded scaled derivatives. One can separate \(T/N\) **before** the trace formula: on a fixed dyadic \(x\)-window insert a smooth cutoff equal to one on the support, and Fourier-expand \(\nu(4\pi\sqrt{T/N}\,Q/(Dx))\) in \(\log(T/N)\) with a compact extension. The separated \(x\)-tests and each of their fixed derivatives decay faster than any power of the separation parameter. All spectral parameter tails are rapidly decreasing for these smooth compact tests, by the Bessel differential equation. There is no large \(sdb/r\) phase in this one-index example.

Use spectral Cauchy between the coefficient at index \(1\) and the coefficients at \(T=N-mk\). The latter form a sequence of squared norm \(O_\epsilon(KN^\epsilon)\), since \(k\mapsto T\) is injective. The regular spectral large sieve up to height \(U\) costs \(O_\epsilon((U^2+N^{1+\epsilon})\|\cdot\|_2^2)\) at level one. The index-one side costs \(O_\epsilon(U^2+U^\epsilon)\). The bounds cover the holomorphic and continuous spectra in the matching normalizations. At \(x\asymp1\) the exceptional factor \(\max(1,x^{-2\theta})\) is bounded even with \(\theta=7/64\). Summing dyadic heights with Bessel decay now gives
\[
 \left|\sum_q\frac{\nu(q/D)}q\sum_k\beta_k S(1,N-mk;q)\right|
 \ll_\epsilon (NK)^{1/2}N^\epsilon,\quad
 \mathcal D_\times\ll_\epsilon M N K N^\epsilon,\quad
 E_{\rm spectral}=1+\frac{\mu}{2}.                                  \tag{A13}
\]
The sparse support gives two refinements. At a fixed \(T\), write the normalized level-one Hecke coefficient as \(\lambda_f(T)\). The finite-place Kim–Sarnak bound and multiplicativity give \(|\lambda_f(T)|\le\tau(T)T^{7/64}\) for Maaß forms. Holomorphic forms and Eisenstein series have the divisor bound in this normalization. The index-one spectral mass with the rapidly decaying transforms is \(O_\epsilon(N^\epsilon)\). Thus an alternative fixed-\(m\) estimate has \(E=1+7/64\). Even the Ramanujan exponent zero in this argument gives \(1\). [Sarnak, Theorem 2](https://web.math.princeton.edu/sarnak/baltimore.pdf)

A stronger **spectral bound for the signed moment** follows by keeping all \(m\) in the last step. Write \(U(T)=\sum_q\nu(q/D)S(1,T;q)/q\). The same trace-formula proof with an arbitrary sequence \(a_T\) on \(T\asymp N\) gives \(|\sum_T a_T U(T)|\ll_\epsilon \sqrt N\,N^\epsilon\|a\|_2\). By duality \(\sum_{T\asymp N}|U(T)|^2\ll_\epsilon N^{1+\epsilon}\). Cauchy on \(k\) and the multiplicity bound \(\#\{(m,k):mk=N-T\}\le\tau(N-T)\), with \(mk>0\), imply
\[
 \sum_m V_m\left|\sum_k\beta_k U(N-mk)\right|^2
 \ll_\epsilon K N^\epsilon\sum_{T\asymp N}|U(T)|^2
 \ll_\epsilon KN^{1+\epsilon}.                                      \tag{A13a}
\]
Thus the energy exponent is \(2-\mu\) and the square-root exponent is \(1\) throughout this smooth model. This also bounds its **signed distinct-modulus nonzero-frequency component** at exponent \(1\). Subtract the entire equal-modulus energy and the distinct-modulus zero term. The former is \(O_\epsilon(MK^2N^\epsilon)\) by \(|S(1,T;q)|\ll_\epsilon D^{1/2}N^\epsilon\). For the latter, at a reduced denominator \(d\mid q\), one has \(|G_q(qa/d)|\ll K N^\epsilon\) by counting \(O(K/(q/d))\) multiples and at most \(q/d\) lifts each. Summing absolute amplitudes in (A9) costs \(O_\epsilon(MK^2\sum_{d\le2D}\varphi(d)/d^2\,N^\epsilon)\). Both subtracted contributions have \(E\le1\). A prime-only modulus cutoff or a rough \(q\)-dependent carrier cannot be inserted into this smooth level-one test for free. [Pascadi, Proposition E and Lemmas D, G, H](https://arxiv.org/html/2404.04239v3)

For the **physical** (A10), use (Y1) to return to the geometric side of (M19). This permits a second, independently normalized spectral calculation with the decoupled test (A1). Open \(k=vz,\ v>V_{\rm Vaughan}\) with weight \(\Lambda(v)\), put \(v\asymp Y,\ u=mv\asymp X=MY\), and let \(z\) be free. Consider a smooth modulus block, the unit layer \(g=d=t=1\) and \(h=1\). After Poisson in \(z\) the phase is \(e_q((N-n)\bar u)\). The rough coefficient in \(u\) is a divisor convolution. For any trial vector \(a_m\) replacing \(V_m\alpha_m\),
\[
 \left\|\sum_{mv=u}a_m\Lambda(v){\bf1}_{v\asymp Y,\ v>V_{\rm Vaughan}}\right\|_2
 \ll_\epsilon N^\epsilon \sqrt Y\,\|a\|_2 .
\]
Cauchy on the divisors and summation over products prove this estimate. Smooth dyadic cutoffs on \(k=vz\) may be Mellin-separated: after the change of variable in (M6) the cutoff depends on \(Nz'/mK\), with \(z'\) in the endpoint support. This costs bounded scaled seminorms or powers of logarithms. Thus the rough two-index norm for \((N-n,u)\) is \(O_\epsilon(\sqrt{NY}\,\|a\|_2 N^\epsilon)\).

The DI inequality in (M8) uses \(C=D,\ E\asymp1,\ R=X,\ T\asymp N\). The dummy smooth variable of length \(E\) selects only the integer 1. The net prefactor from (M6) is \(1/X\). At \(D\lesssim X\ll N\),
\[
 \mathcal D_{\rm DI}^2\asymp
 D(X+N)(D+X)+D^2\sqrt{(X+N)X}+NX\asymp DNX .
\]
For \(X\asymp D\) the three summands have powers \(2,7/4,3/2\). The resulting bound for the linear functional on \(a\) is \(O_\epsilon(N\sqrt{D/M}\,\|a\|_2N^\epsilon)\). Taking the supremum over \(\sum V_m|\alpha_m|^2=1\) gives energy \(O_\epsilon(N^2D/M\,N^\epsilon)\) for this reassembled \(h=1\) unit layer. With \(\mathcal A_m\asymp M\) its exponent is \(5/4\). The calculation applies where the Vaughan factor ranges admit \(X\); it includes the actual \(\Lambda(n)\). Other layers and all lifts remain in the full physical sum. For example, the large-\(g\) layers of (M10) can individually have exponent below one. A bound for an \(h=1\) layer in the multiplier-Poisson expansion does not give a bound for a selected \(\ell\) in (A6); the two Fourier decompositions differ. [Track M, (M6), (M8)–(M11)](../wave3_kloosterman_gl2_attack/THEOREMS.md) · [Drappeau, Theorem 2.1](https://arxiv.org/pdf/1504.05549)

The independence in (A1) also gives a **power-saving subrange for the actual prime endpoint**. Within \(X\asymp D,\ g=d=t=h=1\), keep the single \(s=1\) term of (M19). Its trace level \(b_1\) ranges over the divisors of \(u\) with weight \(\mu(b_1)\). For fixed \(u\asymp Q\) and \(T=N-n\asymp N\), the test is at \(x=4\pi\sqrt T/r\asymp1\). Besides smooth cutoffs it contains
\[
       h_+(r/Q)\widehat w(N/(ur))\,\xi(1/r)e(-u/r).
\]
Its scaled derivatives in \(r\) are bounded (polylogarithmic seminorms also suffice). Separate \(T/N\) as above. At cusp \(\infty\) of \(\Gamma_0(b_1)\) the large-sieve parameter is \(1/b_1\). Spectral Cauchy with the fixed coefficient at 1 gives
\[
 \left|\sum_n\Lambda(n)w(n/N)\operatorname{Kuz}_{b_1}
      (1,N-n;\Phi_{u,n})\right|
   \ll_\epsilon N^\epsilon\sqrt{N(1+N/b_1)}.
\]
Indeed the squared first-index norm is \(O_\epsilon(U^2+1)\) on a spectral shell of height \(U\ge1\), and the second one costs \(O_\epsilon((U^2+N/b_1)N^{1+\epsilon})\). Summing shells uses the smooth test decay. Its bounded Bessel argument supplies uniform exceptional-spectrum weights for \(|\Im t_f|\le7/64\). Now \(\sum_{u\asymp X}|\alpha'_u|/X\ll_\epsilon N^\epsilon\|a\|_2/\sqrt M\) for the convolution above. Summing \(\tau(u)\) via its pointwise bound gives \(E\le1\) for all levels in this slice, and **\(E\le1-\delta/2\)** if only levels \(b_1\ge N^\delta\) are kept. The associated energy exponents are \(2-\mu\) and \(2-\mu-\delta\), respectively. The level-one summand is present in the complete Möbius expansion. Large levels of this one Fourier slice alone do not control (A6). [Pascadi, (3.7), (3.13), Proposition E and Lemma H](https://arxiv.org/html/2404.04239v3)

On (M19) itself the arithmetic factors include
\(e(-sdb/r),\ t\mid N-n,\ T=h(N-n)/t\), and the level divisors of \(|h|db\). At \(D\asymp Q\), \(x=4\pi\sqrt{|sT|}/r\gg\sqrt{g|sh|}\), so the small-\(x\) exceptional loss is bounded. Derivatives in the modulus of the phase \(e(-sdb/r)\) still cost powers of \(|sdb|/r\). A bound on \(|\Im t_f|\) cannot shorten the regular spectral large-sieve length \(N\) in (A13), or remove the first positive DI term above. In (A6) directly, the inverses of the other modulus occur in both local phases and the true \(\lambda_{q,s}\) is a prime sum depending on \(q,s\). There is no deduction of an exponent \(1-c(7/64)\) for these weights. An improvement would require an estimate that actually averages this joint arithmetic data. [Track M, (M19)–(M22)](../wave3_kloosterman_gl2_attack/THEOREMS.md) · [Pascadi, Theorem C and the exceptional-spectrum large sieve](https://arxiv.org/html/2404.04239v3)

### A stronger unconditional bound for the entire physical moment

For (A10) one can bound the **norm (not just the value at \(\mu(m)\))** by duality. Insert any \(|z_q|\le1\) in the modulus coefficient. For a trial \(\alpha\), contract the \(s\)-sum exactly, and define the product polynomial with coefficients \(f(a)=w(a/N)\sum_{mk=a} V_m\alpha_m\beta_k\). Use bounded smooth weights, or the corresponding separated Mellin component with the dyadic product cutoff. By divisor Cauchy,
\(\sum_a|f(a)|^2\ll_\epsilon K N^\epsilon\sum_m V_m|\alpha_m|^2\).
Both additive polynomials have length \(O(N)\). The reduced fractions \(u/q,\ q\sim D\), have spacing \(\gg D^{-2}\). Apply Cauchy between their values, then the additive large sieve on each side. This gives
\[
 |B_z|\ll_\epsilon \frac{N+D^2}{N}
     \sqrt{NK}\,N^\epsilon \|\alpha\|_{\ell^2(V)},\qquad
 \mathcal D_{\times,z}\ll_\epsilon NK\,N^\epsilon .                  \tag{A14}
\]
Indeed \(\mathcal D_{\times,z}^{1/2}\) is the supremum on the weighted unit ball, also if some \(V_m=0\). For the unseparated product weight the rows are physical rows in \(m\); Fourier completion with the period \(L\) is applied after separating that weight. Averaging (A14) over independent auxiliary signs \(z_q=\pm1\) gives the same upper bound for the entire equal-modulus energy. This averaging is a deterministic projection identity and makes no randomness assumption on primes. By (A11) the distinct-zero energy in absolute value is \(O_\epsilon(MK^2N^\epsilon)=O_\epsilon(NK\,N^\epsilon)\). Subtracting these two parts proves
\[
 |\mathcal D_{\ne,\,*}^{\rm physical}|\ll_\epsilon N^{2-\mu+\epsilon},
 \qquad E_{\ne,\,*}^{\rm physical}\le1 .                             \tag{A15}
\]
Here (A15) is for each separated physical packet with all Fourier residues restored; (A14) permits any bounded modulus cutoff. An arbitrary restriction on the tuples *inside* a Kloosterman sum need not retain the additive sieve proof. [Track Y1, (Y1), (Y2), (Y11)](../wave5_1plus1_dispersion_deligne/THEOREMS.md) · [Montgomery–Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Thus the single-\(s\) self term has exponent \(<1\) for all fixed \(0<\mu<1\). On distinct unit moduli the residual sum is precisely (A6) with \(p\ne r,\ 0<|\ell|\lesssim pr/(gM)\) and the coefficients of (A8) or (A7). Its pointwise envelope exceeds exponent one throughout this range. The physical signed bound (A15) reaches one. An effective saving in the full Cauchy criterion would require control of the *sum* of all these energies, including the shared-denominator zero terms when present. No lower bound of order \(N\) for the signed physical block, and no impossibility theorem for spectral methods, follows from these exponent calculations.

## 5. From the estimates to two genuine primes

For a critical block split the signed Type II contribution into \(m\)-windows with a nonnegative partition of unity. Let \(T_{II,J}\) denote the uncentered sum, with the complete Kloosterman contraction or equivalently the physical Ramanujan sum. For one separated packet, the strict Cauchy test for a budget \(t>0\) and \(\mathcal A_m>0\) is
\[
 \operatorname{Re}\mathcal D_{\ne,*}
  < t^2/\mathcal A_m-\mathcal D_{=}-\operatorname{Re}\mathcal D_{\ne,0}.
 \tag{A16}
\]
Here \(\mathcal D_{=}\) contains *all* equal-modulus frequencies. If \(\mathcal A_m=0\), the packet vanishes. The equivalent inequality \(\mathcal A_m\mathcal D_\times<t^2\) concerns this certificate. It gives no necessary condition for a prime pair.

The all-even bridge uses the exact finite physical rows, so recombination of all \(s\), nonunits, zero residues and the two endpoints is part of the proof. A collection of bounds on Mellin packets used to establish the row estimates must be integrated with their actual weights. Write \(P\) for the full pole, \(S_{\rm small}\) for the small centered physical block, \(I_{\rm crit}\) for the short and Type I terms on critical blocks, and \(P_J\) for each critical pole. The exact identity is
\[
 R_w=P+S_{\rm small}+I_{\rm crit}+\sum_J(T_{II,J}-P_J).
\]
The formal sufficient hypothesis bounds signed cross energies window by window, sums their radii, and charges both pole signs to obtain an effective two-sided bound on \(T_{II,J}-P_J\). A one-sided lower bound already suffices if it leaves
\[
  R_w(N)>2\|w\|_\infty^2\lfloor\sqrt N\rfloor\log^2 N.
\]
To see the stripping bound, fix an endpoint \(p^j,\ j\ge2\). For each \(p\le\sqrt N\), \(\sum_{j\ge2:p^j\le N}\log p\le\log N\); the other endpoint has \(\Lambda\le\log N\). Bound both weights and charge either endpoint. Strict surplus leaves \(m=p,\ n=q\) with \(p,q\) prime and \(p+q=N\). The singular series has a positive lower bound on even integers.

In the formal theorem the finite-range premise covers \(4\le N\le4\cdot10^{18}\). Above it the hypotheses specify the small-modulus identity and error bounds, pole and short/Type I costs, the signed critical-block certificate, and a **strict effective margin at each even target**. A qualitative \(o(N)\) with unknown starting point cannot establish overlap. The published finite enumeration supplies an external result. The local kernel checks a separate finite predicate through 64. The uniform effective analytic inputs remain open. [Lean proof and assumptions](../../lean/KuznetsovKloosterman1Plus1/README.md) · [Oliveira e Silva, Herzog and Pardi](https://sweet.ua.pt/tos/bib/4.12.html)

## 6. Reproducible certificates

The standard-library Python lab uses exact rational samples depending on \(t^2\). Thus \(h_\pm/Q\) is rational even for nonsquare \(N\). Its compact piecewise polynomial bump tests the finite identities, which require only sample values and support. The numerical Type II part separately uses smooth exponential bumps. Across eight even targets, including nonsquares, the lab checks 1,888 signed shifts with the forward divisor formula and the full forward–reverse normalization. There are 30,329 critical reverse-kernel checks across 32 width/target choices. The physical diagonal identity is also checked coefficient by coefficient in the formal monomials \(\log p\,\log r\), with all genuine prime-power endpoints counted. In 24 of the 32 cases at least one off coefficient is nonzero.

For 16 ordered modulus pairs, six index/target choices per pair and every residue of \(\ell\), the code compares 2,178 literal three-variable sums with (A7) after exact integer reduction modulo \(\Phi_L\). It independently checks the lift algorithm on every pair and (A8) on coprime pairs. Three additional hand-specified comparisons fix the sign and shared-denominator convention. With \(i=j=(1,1,1),\ N=30,\ (p,r)=(3,5)\), the \(\ell=1\) answer is \(15 e_{15}(4)\), and the zero mode vanishes. With \(N=12,\ (p,r)=(4,6),\ (i,j)=((0,1,2),(0,1,3))\), the zero-mode answer is \(48\). Both left and right Kloosterman sums equal \(2(-1)^m\); their common reduced denominator is \(2\), and neither has a zero-frequency coefficient.

The physical experiment takes \(\alpha_m=\mu(m){\bf1}_{m>U}\), \(\beta_k=\sum_{v\mid k,v>V_0}\Lambda(v)\), \(U=V_0=\lfloor N^{1/5}\rfloor\), the full \(\Lambda(n)\) endpoint, and \(h_+\) on a top critical block. The \(1/q\) from (Y1) and the \(c_*/N\) normalization are both retained. Each \(B\) is checked a second way using the original primitive additive circle sum. The numbers in the table are floating-point diagnostics. “Cross contribution” is the signed sum over all distinct-modulus pairs in the physical energy, before the Cauchy square root.

| \(N\) | \(M\) | \(K\) | Signed \(B\) | (Y3) bound | \(m\)-only bound | Cross contribution |
|---:|---:|---:|---:|---:|---:|---:|
| 256 | 4 | 16 | −3.77 | 14.59 | 4.27 | −8.25 |
| 256 | 8 | 8 | −9.96 | 30.94 | 17.20 | 34.72 |
| 256 | 16 | 4 | 4.40 | 21.65 | 8.97 | −2.03 |
| 4096 | 16 | 64 | −22.84 | 335.50 | 87.71 | 520.62 |
| 4096 | 32 | 32 | −48.18 | 597.82 | 165.85 | 913.03 |
| 4096 | 64 | 16 | 26.39 | 684.75 | 181.62 | 443.61 |
| 8192 | 32 | 64 | −47.74 | 675.17 | 192.34 | 2111.65 |
| 8192 | 64 | 32 | −3.55 | 837.38 | 226.68 | 1193.60 |
| 16384 | 64 | 64 | 20.82 | 3048.02 | 556.18 | 3696.90 |

Run from this directory. The verifier recomputes the exact coefficient digests, compares all exact records, and checks the floating-point data with tolerance. The scope limits the entire process group.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G python3 -B cross_modulus_lab.py --verify
~~~

[Lab](cross_modulus_lab.py) · [Exact coefficients and numerical records](results.json)
