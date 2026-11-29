# Track Y1 · Dispersion for binary Goldbach

**Result.** One summation by additive orthogonality reduces the three-variable complete correlation to an explicitly punctured line, or to a product of two one-variable sums on an exceptional plane. On the nonconstant line the unnormalized bound is \(4p^{3/2}\). On its constant fibres the magnitude is exactly \(p(p-1)\) or \(p(p-2)\). At \(M=K\asymp\sqrt N\), the zero-mode self-pair already has exponent \(1\) in the absolute Cauchy bound. The generic pointwise bound, summed in absolute value, is weaker still. The remaining estimate concerns a **signed weighted sum**. It has not been proved for all even targets.

All prime representations below use ordinary primality and two summands. Write \(e_q(z)=\exp(2\pi iz/q)\), \(U_q=(\mathbb Z/q)^\times\), \(S(s,t;q)=\sum_{x\in U_q}e_q(sx+t\bar x)\), and \(Q=\sqrt N\). The integer \(\ell\) denotes the new dual frequency in \(m\). It is distinct from the multiplier called \(\ell\) in Track M.

## 1. Which Type II sum is being estimated?

Track M applies Vaughan at one endpoint of the physical \(\delta\)-sum. Its left Type II coefficient at \(a\) is
\[
f_{II}(a)=\sum_{mk=a}\alpha_m\beta_k,\qquad
\alpha_m=\mu(m){\bf1}_{m>U},\quad
\beta_k=\sum_{v\mid k,\,v>V}\Lambda(v).
\]
The other endpoint is \(\Lambda(n)w(n/N)\). Write \(P_J\) for the pole block in (M0). With the cutoffs (M4), the critical physical block is \(T_{II,J}-P_J+O_A(N^{-A})\). Track M's (M19) plus (M20) is exactly \(T_{II,J}\) on the geometric side. It has a Fourier index \(s\), a separate prime-power endpoint \(n\), an oscillating weight \(e(-sdb/r)\), \(r=q/g\), the lift condition \(t\mid N-n\), and the \(r=1\) and \(s=0\) pieces. A bare prime weight at \(s\) is not the coefficient of (M19). In that normalization, replacing the lift or deleting either exceptional piece changes the problem. [Track M, (M3)–(M7), (M19)–(M22)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

There is another **exact** route from the physical block to the proposed kernel. For *every* \(q\ge1\), \(n,T\in\mathbb Z\),
\[
 \frac1q\sum_{s(q)} S(-n,-s;q)S(s,T;q)=c_q(T-n).                 \tag{Y1}
\]
In the two unit variables \(x,y\), the sum over \(s\) imposes \(y=\bar x\). The remaining phase is \((T-n)x\). This proves (Y1) without coprimality of either endpoint. Set \(T=N-mk\). Insert (Y1) into the physical \(T_{II,J}\), leaving the full weight \(c_*w(mk/N)w(n/N)K(q/Q,(mk+n-N)/N)/N\) in place. This identity gives a genuinely normalized version of the trilinear sum with \(h=1\). It includes *all* residue classes \(s\) and every composite \(q\). It recombines Track M's imprimitive terms in the original physical sum. It does not identify each new \(s\) with the old spectral \(s\).

In Fourier variable \(\xi\) for the smooth kernel, a convenient normalization of the resulting coefficient is
\[
 \lambda_{q,s,\xi}=\frac{c_*}{N}
 \sum_n\Lambda(n)w(n/N)e(\xi n/N)S(-n,-s;q).                      \tag{Y2}
\]
The exterior weight is \(H_{q/Q}(\xi)e(-\xi)\); the remaining endpoint has \(w(mk/N)e(\xi mk/N)\). The factor \(1/q\) in the trilinear form comes from (Y1). The normalization \(c_*/N\) occurs **once**. On a dyadic \(m,k\) block, the latter smooth weight can be separated by Mellin inversion on \(mk/N\), with arbitrarily rapid transform decay and polynomial cost in \(1+|\xi|\) for each fixed number of derivatives. Rapid decay of \(H\) absorbs that cost on \(q\asymp Q\); the critical lower logarithmic endpoint costs powers of \(\log N\). Rough endpoint factors stay in \(\alpha_m,\beta_k\).

This specifies a physical coefficient for which the bookkeeping below applies. In the more general displayed form from the task, the ranges, normalizations and possible dependence of \(\Lambda_1(s)\widehat W_q(h)\) are unspecified. Multiplying those weights by \(N^b\) changes every exponent by \(b\). Section 4 gives a formula in their norms and separate exponents under stated normalizations.

## 2. Exact dispersion and completion, all moduli

Let \(i=(s_i,h_i,k_i)\), \(A_i=h_i k_i\), and let \(c_{q,i}\) include the \(s,k,h\) coefficients of a separated summand. Write
\[
 F_q(m)=\sum_i c_{q,i}S(s_i,h_i(N-mk_i);q),\quad
 B=\sum_q\frac{\nu_q}{q}\sum_m V(m/M)\alpha_{q,m}F_q(m).
\]
Take nonnegative smooth cutoffs \(\nu_q,V\), with \(V\) smooth and compactly supported. A signed smooth multiplier can be put in a coefficient using a smooth majorant equal to one on its support. Bounds with a polynomially growing number or mass of indices permit rapid truncation; the identities themselves hold for finite packets. This uses the Cauchy step of Linnik/BFI dispersion, without invoking a distribution theorem for unrelated arithmetic weights. [Bombieri, Friedlander and Iwaniec](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6385-11511_2006_Article_BF02399204.pdf)

Set \(\mathcal A=\sum_q(\nu_q/q)\sum_m V(m/M)|\alpha_{q,m}|^2\). Then
\[
 |B|^2\le\mathcal A\,\mathcal D,\qquad
 \mathcal D=\sum_q\frac{\nu_q}{q}\frac Mq\sum_{\ell\in\mathbb Z}
 \widehat V(M\ell/q)\sum_{i,j} c_{q,i}\overline{c_{q,j}}\,
                       \mathcal K_q(i,j;\ell,N).                      \tag{Y3}
\]
Here \(\widehat V(y)=\int V(t)e(-yt)\,dt\). Group by \(m\bmod q\) and use Poisson on each class. This gives the positive twist \(e_q(\ell m)\) in the complete sum. The dual length is \(q/M\); the frequency sum has rapidly decreasing tails and no hard cutoff. The entire \(\mathcal D\) is real and nonnegative.

**Complete correlation theorem.** In the definition, sum \(S_i(m)\overline{S_j(m)}e_q(\ell m)\) over \(m\bmod q\), with the classical unnormalized \(S\). Inverse unit coordinates \(u=\bar x,\ v=\bar y\) give
\[
 \boxed{\mathcal K_q=q\!\!\sum_{\substack{u,v\in U_q\\ A_i u-A_j v=\ell\ (q)}}
 e_q(s_i\bar u-s_j\bar v+N(h_i u-h_j v)).}                          \tag{Y4}
\]
Indeed the coefficient of \(m\) before summation is \(\ell-A_i u+A_j v\). Its character sum is exactly \(q\) or zero. The linear congruence, the factor \(q\), and the sign of \(\ell\) all matter.

For an explicit composite-modulus algorithm put \(g=(A_j,q)\), \(d=q/g\). For each unit \(u\), require \(g\mid A_i u-\ell\); then take all unit lifts of
\(v\equiv ((A_i u-\ell)/g)\overline{A_j/g}\pmod d\). At \(d=1\) all residues lift. For \(q=\prod d\), \(d=p^\nu\Vert q\), let \(t_d=(q/d)^{-1}\bmod d\). Then
\[
 \mathcal K_q(i,j;\ell,N)=\prod_{d\Vert q\ {\rm(primary)}}
 \mathcal K_d((t_ds_i,t_dh_i,k_i),(t_ds_j,t_dh_j,k_j);t_d\ell,N).   \tag{Y5}
\]
This follows from \(e_q(z)=\prod_de_d(t_d z)\) and CRT in the three original variables. The product for \(q=1\) is 1. CRT separates coprime **prime powers**. A repeated prime cannot be replaced by a product of independent \(\mathbb F_p\) factors. For example, scaling both \(s,h\) pairs and \(\ell\) by \(p\) at \(p^\nu,\ \nu\ge2\), gives \(p^3\) times the corresponding \(p^{\nu-1}\) sum, by counting lifts of \(m,x,y\). Formula (Y4) still evaluates the primitive and partially imprimitive cases exactly.

There is also an exact form that retains cancellation between tuples. Define
\[
 G_q(t)=\sum_i c_{q,i}\!\!\sum_{\substack{u\in U_q\\ A_i u=t\ (q)}}
                     e_q(s_i\bar u+Nh_i u).
\]
Then \(F_q(m)=\sum_tG_q(t)e_q(-mt)\) and
\[
 \sum_{i,j}c_{q,i}\overline{c_{q,j}}\mathcal K_q(i,j;\ell,N)
       =q\sum_{t(q)}G_q(t)\overline{G_q(t-\ell)}.                    \tag{Y6}
\]
This is finite Fourier orthogonality. It includes \(t=0\), multiple preimages and empty fibres. For (Y2) on a prime unit block, \(h=1\), \(t\ne0\), the \(s\)-sum can be performed first. Up to the separated smooth factors it gives
\[
 G_p(t)=\frac{c_*p}{N}\sum_{p\nmid k}\beta_k e_p(Nt\bar k)
     \sum_n\Lambda(n)w(n/N)e(\xi n/N)e_p(-nt\bar k).
\]
Thus the shifted correlation involves the actual prime endpoint in different residue frequencies.

## 3. Exact prime-field strata and bounds

All equalities in this section are in \(\mathbb F_p\). Put \(A=A_i,\ B=A_j,\ s=s_i,\ s'=s_j\). For \(AB\ne0\), let
\[
 a=\ell/A,\quad C=N(h_i-h_j A/B),\quad D=-s'B/A,\quad d=N h_j\ell/B .
\]
On the fibre \(v=(A/B)(u-a)\), division of (Y4) by \(p\) gives the phase
\[
                 f(u)=d+Cu+s/u+D/(u-a).                              \tag{Y7}
\]

| Fibre | Exact expression or constant-phase condition | Size on the constant fibre |
|---|---|---|
| \(AB\ne0,\ \ell=0\) | \(\mathcal K_p=p S(C,s+D;p)\). Constant iff \(N(Bh_i-Ah_j)=0\) **and** \(As=Bs'\). | \(p(p-1)\) |
| \(AB\ne0,\ \ell\ne0\) | Domain \(u\notin\{0,a\}\). Constant iff \(N(Bh_i-Ah_j)=0,\ s=s'=0\). | \(p(p-2)e_p(d)\) |
| \(A=0,\ B\ne0\) | Empty if \(\ell=0\). Otherwise fix \(v=-\ell/B\); the free sum is \(S(Nh_i,s;p)\) times \(p e_p(-s'\bar v-Nh_jv)\). Constant iff \(Nh_i=s=0\). | Magnitude \(p(p-1)\) |
| \(A\ne0,\ B=0\) | Empty if \(\ell=0\). Otherwise \(u=\ell/A\); the free sum is \(S(-Nh_j,-s';p)\) times \(p e_p(s\bar u+Nh_i u)\). Constant iff \(Nh_j=s'=0\). | Magnitude \(p(p-1)\) |
| \(A=B=0\) | Empty if \(\ell\ne0\). Otherwise \(\mathcal K_p=p S(Nh_i,s;p)\overline{S(Nh_j,s';p)}\), with two free coordinates. | \(p(p-1)^2\) if both factors are constant |

For the plane, each factor separately equals \(p-1\) when both parameters vanish, \(-1\) when exactly one vanishes, and has absolute value at most \(2\sqrt p\) when both are nonzero. For a genuine two-dimensional fibre the natural scale after orthogonality is \(p\cdot p=p^2\). One constant factor can raise this to \(O(p^{5/2})\). The table gives exact values even where the actual size is smaller than the geometric upper bound. For \(p=2,3\) the same formulae hold, including punctured domains with zero or one rational point. The constant conditions refer to the rational function over the algebraic closure.

**Proof of the generic bound and completeness of the exceptional locus.** Remove the punctures from \(\mathbb P^1\). Let \(t\) be their number (2 for a torus, 3 for a shifted unit fibre). Let \(r\) be the number of *actual* poles after combining coefficients. In (Y7) with \(\ell\ne0\) these are at \(\infty,0,a\) for the three respective nonzero coefficients \(C,s,D\). At \(\ell=0\), test \(C,s+D\). Every pole is simple. A function \(g^p-g+\mathrm{const}\) with a pole has pole order divisible by \(p\); hence every nonconstant phase here gives a geometrically nontrivial Artin–Schreier sum. The Weil bound on the line with its actual poles removed gives \((2r-2)\sqrt p\) for \(r\ge1\). Deleting the other \(t-r\) regular points costs at most \(t-r\). Equivalently the conductor formula gives Euler characteristic \(2-2r\) and the curve Riemann hypothesis supplies weight one. Multiplication by the orthogonality factor gives
\[
    |\mathcal K_p|\le p\big((2r-2)\sqrt p+t-r\big)\le4p^{3/2}.         \tag{Y8}
\]
For zero poles the sum is exactly the number of allowed points times its phase. On the plane use the two independent factors. This proof classifies geometric failure of the square-root argument; it does not assert a lower bound for every nonconstant trace. [Cochrane and Pinner, rational-function exponential sums](https://www.math.ksu.edu/~cochrane/research/stepmix.pdf)

In particular, \(A=B\) alone is neither necessary nor sufficient for a zero-mode constant. With \(A=B=1,\ h_i=1,\ h_j=2,\ s=s'=1,\ p\nmid N\), the answer is \(-p\). With \(k_i=k_j=2,\ (s,h_i)=(1,1),\ (s',h_j)=(3,2),\ p=5,\ N=12\), the answer is \(20\) despite \(A\ne B\). When \(p\mid N\), the zero-mode unit condition reduces to \(As=Bs'\). For \(\ell\ne0\) and \(ABss'\ne0\) there is **no** geometrically constant fibre.

## 4. Exponent accounting

Use \(q\asymp Q,\ MK\asymp N,\ M=N^\mu\), with fixed positive \(\mu,1-\mu\). Factors \(N^\epsilon\) cover logarithms, divisor multiplicities and fixed smooth seminorms. The bounds below are exponents of *specified estimates after taking the Cauchy square root*. They do not give lower bounds for \(|B|\).

First restrict to primes, \(A_i\ne0\), and write \(\langle X\rangle=\sum_{p\asymp Q}\nu_p X_p/p\), \(\mathcal A\ll M N^\epsilon\). Define
\[
 T_p=\sum_i|c_{p,i}|,\quad
 D_{0,p}=\sum_{i,j\ {\rm constant\ at}\ 0}|c_{p,i}c_{p,j}|,\quad
 D_{*,p}=\sum_{i,j\ {\rm constant\ at\ nonzero\ shift}}|c_{p,i}c_{p,j}|.
\]
The last condition is independent of the chosen nonzero residue. Let \(L=Q/M\). For \(M\ll Q\), absolute values in (Y3) and (Y8) give the following separate contributions to a bound for \(|B|\):
\[
 \begin{array}{ll}
 \ell=0,\ {\rm constant}: & M Q^{1/2}\langle D_{0,p}\rangle^{1/2},\\
 \ell\ne0,\ {\rm constant}: & M Q^{1/2}(1+L)^{1/2}\langle D_{*,p}\rangle^{1/2},\\
 {\rm nonconstant}: & M Q^{1/4}(1+L)^{1/2}\langle T_p^2\rangle^{1/2}.
 \end{array}                                                          \tag{Y9}
\]
Each line allows \(O_\epsilon(N^\epsilon)\). For the generic zero frequency omit the length factor. Indeed the two prefactors before taking roots are \(\mathcal A\) and \(M/p\). The local input is \(p^2\) or \(p^{3/2}\); the effective count is \(\sum_\ell|\widehat V(M\ell/p)|\ll 1+p/M\). Nonzero multiples of \(p\) are zero residues and have rapid decay since \(M\ge N^\eta\). If \(M/Q\ge N^\eta\) for fixed \(\eta>0\), **every** nonzero integer frequency is a rapid tail. At constant \(M/Q\) retain the full decaying series. For other strata (Y3) uses the exact table in §3, multiplying each pair mass by its own bound before summing. In particular a plane term cannot be assigned \(p^{3/2}\).

### 4.1 A unit block with explicit powers

Take \(h=1,\ p\nmid N,\ p\nmid k,\ k\asymp K,\ |\beta_k|\ll N^\epsilon\), and \(c_{p,s,k}=\lambda_{p,s}\beta_k\). In the zero-mode diagonal one must have \(k_1=k_2\bmod p\) **and** \(s_1=s_2\bmod p\). The number of ordered \(k\)-pairs is \(O(K(1+K/p))\), attained in order for a full interval and unit weights. The shifted constant case requires \(s_1=s_2=0\) and the same \(k\)-congruence. In particular its contribution is exactly zero when only nonzero \(s\) occur.

For one \(s\) of weight 1, put \(b=(1/2-\mu)_+\). The three exponents from (Y9) are
\[
 E_0=\tfrac34+\tfrac{\mu}{2}+\tfrac b2,\quad
 E_* = E_0+\tfrac b2\quad(s=0),\quad
 E_{\rm gen}=\tfrac98+\tfrac b2.                                      \tag{Y10}
\]
The latter shifted bound is a uniform envelope for generic nonzero \(s\); for \(s=0\) the local nonconstant phases have fewer poles. At \(\mu>1/2\) the two shifted columns become rapid tails, and the generic **zero-mode** exponent from (Y8) is \(9/8\). The end regions are understood within the chosen Vaughan cutoffs.

| \(\mu\) | Zero-mode constant | Shifted constant with \(s=0\) | Generic shifted, one \(s\) | Generic shifted, carrier (Y2) |
|---:|---:|---:|---:|---:|
| \(1/4\) | \(1\) | \(9/8\) | \(5/4\) | \(3/2\) |
| \(3/8\) | \(1\) | \(17/16\) | \(19/16\) | \(23/16\) |
| \(1/2\) | \(1\) | \(1\) | \(9/8\) | \(11/8\) |
| \(5/8\) | \(17/16\) | rapid | rapid | rapid |
| \(3/4\) | \(9/8\) | rapid | rapid | rapid |

For the last column,
\[
 \left\langle\sum_s|\lambda_{p,s,\xi}|^2\right\rangle\ll N^\epsilon,
 \qquad
 \left\langle\Big(\sum_s|\lambda_{p,s,\xi}|\Big)^2\right\rangle
       \ll QN^\epsilon .                                               \tag{Y11}
\]
In fact the first left side, before bounding, equals
\((|c_*|/N)^2\sum_p\nu_p\sum_{x\in U_p}|S_\Lambda(-x/p+\xi/N)|^2\)
by orthogonality in \(s\), with \(S_\Lambda\) containing the smooth prime-power endpoint. The reduced fractions are \( \gg Q^{-2}\) apart. The additive large sieve and \(\sum_{n\le N}\Lambda(n)^2\ll N\log^2(2N)\) give the bound uniformly in \(\xi\). Cauchy on \(s\) gives the second inequality. Hence the diagonal exponent is unchanged; for the generic bound add \(1/4\) to the single-\(s\) exponent. This is a calculation for an explicit completion of the physical block. It does not assume independent signs for the prime coefficients. [Montgomery and Vaughan, The large sieve](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

**Where the power is lost.** Even at \(L\asymp1\), \(p\asymp M\asymp K\), self-pairs with \(s_1=s_2,\ k_1=k_2\) yield the scale \(M\sqrt{QK}=N\) for the single-\(s\) Cauchy bound (up to logarithms). The \(p\)-sum restricted to primes can save logarithms; the statement concerns the exponent. For example, on a fixed-shape prime block with \(\alpha_m=1,\ \beta_k=\log Q\), one nonzero \(s\) and \(V\) positive on an interval, the self-pairs alone give \(\sqrt{\mathcal A\mathcal D_{\rm self}}\asymp N\), by the prime number theorem. This example tests the procedure of taking absolute values on separate terms. It is not a lower bound for the Vaughan sum or for the signed second moment. For \(M<Q\) the repeated \(k\)-classes already keep \(E_0=1\); the nonzero dual length additionally costs \(N^{b/2}\) on the shifted absolute bounds. For \(M>Q\) there is no nonzero-frequency power obstruction, although the zero-mode bound can worsen. Physical \(mk+n=N\) in (M14), tuple self-pairing, and the Poisson zero mode refer to different decompositions.

For the **entire** dyadic physical summand there is a useful independent comparison. Before (Y1), the shifted additive large sieve on the two endpoint polynomials gives \(O_\epsilon(N^{1+\epsilon})\), including composite moduli. Each polynomial has support of length \(O(N)\) and squared norm \(O_\epsilon(N^{1+\epsilon})\), since \(|f_{II}(a)|\ll \tau(a)\log N\). Divide the product of the two sieve bounds after Cauchy by \(N\), and integrate the rapidly decaying kernel. The same argument works for a dyadic \(m,k\) restriction by the divisor bound. The \(11/8\) above describes the loss in termwise local Weil estimation; it does not supersede the \(1+\epsilon\) estimate for the signed total. Primes dividing \(N\), \(p\mid k\), arbitrary \(h\)-lengths and repeated prime factors must keep their own weights. There is no single global three-exponent answer independent of these choices. [Track M, discussion after (M11)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

## 5. The remaining estimate and the Goldbach implication

**Shifted dispersion criterion.** For \(\mathcal A>0\) and target \(T>0\), the exact condition for the particular Cauchy certificate \(\mathcal A\mathcal D<T^2\) is
\[
 \operatorname{Re}\sum_q\frac{\nu_q M}{q}
     \sum_{\ell\ne0}\widehat V(M\ell/q)
        \sum_{t(q)}G_q(t)\overline{G_q(t-\ell)}
 <
 \frac{T^2}{\mathcal A}-
 \sum_q\frac{\nu_q M}{q}\widehat V(0)\sum_{t(q)}|G_q(t)|^2.            \tag{Y12}
\]
This follows from (Y3) and (Y6) with no discarded diagonal. Equivalently one can isolate the positive tuple self-pairs and put all remaining tuples, including distinct tuples at \(\ell=0\), on the left. A bound on the absolute size of the nonzero shifts alone cannot fix a zero mode that has already exhausted the budget. A large self-pair in an expansion of \(\sum_t|G_q(t)|^2\) can still cancel with other tuples. If \(\mathcal A=0\), \(B=0\). The source physical sum may be small even if this particular Cauchy certificate fails.

To apply this sufficient test, budgets for all separated summands must reassemble with the actual integral, modulus and dyadic weights and the pole. One may also estimate the centered block directly. Write \(H_J=T_{II,J}-P_J=\mathcal S_J+\mathcal E_J-\mathcal P_J\). Let \(P\) be the total pole, \(S_{\rm small}\) the small centered physical sum, and \(I_{\rm crit}\) the total short and Type I contribution in the critical blocks. The exact normalized identity is
\[
 R_{w,\Lambda}(N)=P+S_{\rm small}+I_{\rm crit}+\sum_J H_J .
\]
The weakest **one-sided** condition for this particular stripping threshold is precisely
\[
 \sum_J H_J > 2W_{\max}^2\lfloor\sqrt N\rfloor(\log N)^2
                         -P-S_{\rm small}-I_{\rm crit}.                \tag{Y13}
\]
This equivalence concerns the weighted positivity test. An individual even number may have a prime pair outside the support of \(w\). For a genuine analytic sufficient hypothesis one can demand a fixed positive fraction of \(NI_w\mathfrak S(N)\) survive the signed error, or the stronger per-block (M22). Neither (Y8) nor the finite experiments imply (Y13). [Track E, equations (12)–(13)](../frontier_attack/THEOREMS.md)

With (M22), \(\sum_J|H_J|\le\varepsilon_0(N)Q\sum_J\#J\le\varepsilon_0(N)N\). Track F estimates the mixed term \(Z_1\); its bound does not estimate the small-modulus double-zero term. Track M uses Dirichlet GRH for this latter upstream input. With that small-modulus control and the stated pole/Type I/local bounds, the qualitative conclusion is \(R_{w,\Lambda}=NI_w\mathfrak S(N)+o(N)\). On even \(N\), \(\mathfrak S(N)=2C_2\prod_{p\mid N,p>2}(p-1)/(p-2)\ge2C_2>0\). The product for \(C_2\) is bounded below by \(\prod_{j=2}^\infty(1-j^{-2})=1/2\). The other local factors are at least one. [Track F, (F1), (F18)–(F19)](../wave2_spectral_large_sieve/THEOREMS.md)

For the stripping bound, the mass of one proper prime-power endpoint of base \(p\) is at most \(\sum_{j\ge2,\ p^j\le N}\log p\le\log N\). There are at most \(\lfloor\sqrt N\rfloor\) candidate bases. Bound the other endpoint by \(\log N\), multiply by \(W_{\max}^2\), and count either endpoint. The factor 2 covers ordered pairs with both endpoints proper as well. Strictly exceeding the bound gives two actual primes. For even \(N\ge6\) both are odd, since the only even prime is 2. The Lean proof also gives the exact weighted census before the inequality. [Lean statements and proof map](../../lean/SpectralDispersion1Plus1/README.md)

**Finite overlap matters.** The published computation covers every even \(4\le N\le4\cdot10^{18}\). A qualitative \(o(N)\) statement gives no overlap threshold. For instance a function equal to 1 up to any specified \(X>4\cdot10^{18}\) and zero afterwards is \(o(1)\). The all-even Lean theorem requires an effective strict error budget at every even \(N>4\cdot10^{18}\), or equivalently sufficient analytic estimates starting at a known threshold with verified finite coverage to meet it. The published computation is a finite-range premise in Lean. No certificate for its \(4\cdot10^{18}\) runs is supplied here. [Oliveira e Silva, Herzog and Pardi](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

## 6. Exact lab and numerical distributions

The program represents \(\mathcal K_q\) by an integer polynomial reduced modulo \(\Phi_q\). At a prime \(p\), if \(H_t\) is the exact histogram of intercepts satisfying (Y4), the \(t\)-th coefficient for \(0\le t<p-1\) is \(p(H_t-H_{p-1})\). The literal reference implementation builds the two Kloosterman polynomials for every \(m\), multiplies them by exact cyclic convolution and applies the twist. Base \(2^{32}\) prevents carries because the entire raw triple count is smaller than \(2^{32}-1\) on the tested range. No floating-point computation enters the algebraic equality or the support count.

The deterministic sample covers all **82** primes in \([53,509]\), with **19,352** tuples. It checks the exact fibre cardinality and constancy of the intercept histogram in every case. It compares the literal triple sum at every prime, with **88** literal prime comparisons in total. A further **44** tests cover \(q=1\), composite moduli, CRT twists and repeated prime factors. The modulus of a complex number and the summaries below use double precision. The following distributions pool the indicated strata; constructed degeneracies are deliberately oversampled. They do not estimate how often a random global Vaughan tuple degenerates.

| Prime unit stratum | Tuples | Median \(\lvert\mathcal K_p\rvert/p^{3/2}\) | 90th percentile | Maximum |
|---|---:|---:|---:|---:|
| \(\ell=0\), nonconstant | 738 | 0.737 | 1.559 | 1.964 |
| \(\ell=0\), constant | 246 | 16.248 | 21.424 | 22.517 |
| \(\ell\ne0\), nonconstant | 2,460 | 0.837 | 1.532 | 2.994 |
| \(\ell\ne0\), constant | 164 | 16.187 | 21.378 | 22.472 |

The JSON includes every prime's summary, all nonunit strata, both normalizations \(p^{3/2}\) and \(p^{1+\dim(\mathrm{fibre})/2}\), exact example vectors, and a digest of the complete ordered coefficient stream. Recompute an arbitrary tuple, including a composite modulus, with the order shown below. [Program](dispersion_lab.py) · [Results](results.json)

~~~sh
python3 -B dispersion_lab.py --verify
# q s1 h1 k1 s2 h2 k2 ell N
python3 -B dispersion_lab.py --exact 5 1 1 2 3 2 2 0 12
~~~

The second command returns \([20,0,0,0]\). The coefficient-stream SHA-256 is \(\mathtt{67d4b760292d8bbd5218d6a5080012ed117e4cc877bdb024f38acb1821aa9208}\).

