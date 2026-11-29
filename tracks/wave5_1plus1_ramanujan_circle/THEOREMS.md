# The discrete circle identity for two primes

For every integer $N\ge2$, averaging the **unnormalized** Fourier inversion formula over $N\le M\le2N$ gives
$$
\boxed{\frac{3N(N+1)}2 R_f(N)=
 \sum_{q=1}^{2N}\left(\left\lfloor\frac{2N}{q}\right\rfloor-
 \left\lfloor\frac{N-1}{q}\right\rfloor\right)
 \sum_{a\bmod q}^{*} S_f(a/q)^2 e(-Na/q).}                                      \tag{1}
$$
Here $f$ can be the von Mangoldt weight, the logarithmic weight on true primes, or the indicator of true primes. Every pair is ordered. The formula and its shifted versions are unconditional.

The classical main term $N\mathfrak S(N)$ has an exact discrete model. A rational center $b/s$ carries its mass both at the center and at other grid points. We compute the two masses separately in (12). The sign of the second contribution, after the centers are combined, can be negative. Section 6 gives a strict arithmetic example along powers of two. The estimate still needed for all even $N$ is (21).

## 1. Single grids and shifted averages

Put $e(x)=\exp(2\pi i x)$, $e_q(x)=e(x/q)$, and use $0\le a<q$ for residue representatives. The asterisk means $(a,q)=1$. For $q=1$ the single representative is $0$. Write
$$
 S_f(\alpha)=\sum_{1\le n<N} f(n)e(n\alpha),\qquad
 C_f(t)=\sum_{\substack{1\le u,v<N\\u+v=t}} f(u)f(v),\qquad R_f(N)=C_f(N).
$$
Thus $F_f(\alpha)=S_f(\alpha)^2 e(-N\alpha)=\sum_h C_f(N+h)e(h\alpha)$ has frequencies $|h|\le N-2$. For $M\ge N-1$, orthogonality gives
$$
 M R_f(N)=\sum_{k=0}^{M-1}F_f(k/M)=\sum_{q\mid M} B_f(q;N),\qquad
 B_f(q;N)=\sum_{a\bmod q}^{*} F_f(a/q).                                         \tag{2}
$$
Indeed $M\mid u+v-N$ forces $u+v=N$. The frequency $k$ belongs to exactly one block. Take $d=(k,M)$, $q=M/d$, $a=k/d$, so $k=da$. The proof also gives the bilinear convolution with two different weights. The support restriction is sharp for general inputs. At $M=N-2>0$, both $1+1$ and $(N-1)+(N-1)$ alias into the target.

For any integer $H\ge0$, set
$$
 X=N+H,\quad A=A_{N,H}=\sum_{r=0}^{H}(N+r)=(H+1)(N+H/2),\quad
 W(q)=\lfloor X/q\rfloor-\lfloor(N-1)/q\rfloor .
$$
Summing (2) counts precisely the pairs $(q,d)$ with $N\le dq\le X$. Hence
$$
 A R_f(N)=\sum_{q\le X}W(q)B_f(q;N)
         =\sum_{d\le X}\ \sum_{\lceil N/d\rceil\le q\le\lfloor X/d\rfloor}B_f(q;N). \tag{3}
$$
In particular $|W(q)-(H+1)/q|<1$. With $H=N$, one has $W(1)=N+1$ and $W(q)=1$ for $N<q\le2N$. Also $\sum_{q\le X}W(q)\varphi(q)=A$. A sparse family of moduli has its own divisibility counts. Averaging the *normalized* inversions would instead give each $q$ weight $\sum_{q\mid M}1/M$, up to the common averaging factor.

For $M=N+r$,
$$
 e_M(-Nk)=e_M(rk),\qquad e_q(-Na)=e_q(ra)\quad(q\mid M).                         \tag{4}
$$
This includes $r=0$ and every $k$. Even when the twist is $1$, the remaining factor is $S_f^2$. For $r=1$ and even $M$, the twist at $k=M/2$ is $-1$. For real $f$, replacing the square by its absolute square computes a **difference** correlation. For example, at $N=10,M=13$, the input supported with weight one on $3,7$ gives $2$ by (4). Reversing the shifted sign or using the absolute square gives $0$. For $f=\Lambda$, Parseval on any such grid gives $M^{-1}\sum_k|S_f(k/M)|^2=\sum_{n<N}\Lambda(n)^2\sim N\log N$. A short window leaves this energy in each grid. [Track A, §2](../analytic_rh_circle/THEOREMS.md)

## 2. Integer kernels and exact prime stripping

Let $c_q(h)=\sum_{a\bmod q}^{*}e_q(ah)$. Kluyver's formula and expansion of the ordinary square give
$$
\begin{split}
 c_q(h)&=\sum_{v\mid(q,h)} v\mu(q/v)
       =\mu(q/g)\varphi(q)/\varphi(q/g),\qquad g=(q,h),\\
 B_f(q;N)&=\sum_{|h|<N}C_f(N+h)c_q(h)
    =\sum_{v\mid q}\mu(q/v)v\sum_j C_f(N+jv).
\end{split}                                                                       \tag{5}
$$
In the last sum, out-of-support coefficients are zero. This is a real, signed block for real weights. Transposing the finite sums yields the integer identity
$$
 \sum_{q\le X}W(q)c_q(h)
   =\sum_{\substack{N\le M\le X\\ M\mid h}}M
   = A\,\mathbf1_{h=0}\quad (|h|<N).                                               \tag{6}
$$
The first equality follows from $\sum_{q\mid M}c_q(h)=M\mathbf1_{M\mid h}$. It proves (3) coefficient by coefficient even for formal indeterminates in place of prime logarithms. Thus (3) can be verified without storing complex roots or assuming independence of the logarithms. [Track Q phase and trace construction](../../lean/GaussKloostermanDuality/README.md)

Take $f_\Lambda(p^j)=\log p$ for $j\ge1$, $f_{\mathbb P}(p)=\log p$, and zero elsewhere. Also let $G(N)=R_{\mathbf1_{\mathbb P}}(N)$. Define
$$
 D(N)=\sum_{\substack{u+v=N\\\text{at least one entry is a proper prime power}}}
                \Lambda(u)\Lambda(v).
$$
Each ordered pair enters this sum once. Then $R_{\mathbb P}=R_\Lambda-D$ and $G>0$ exactly when $R_{\mathbb P}>0$. The number of possible higher powers below $N$ is at most $\sqrt N+N^{1/3}\log_2 N$. Each choice fixes the other entry, so $0\le D(N)\ll \sqrt N\log^2(2N)$. Equations (1)–(6) apply separately to $R_\Lambda,R_{\mathbb P},G$.

## 3. The principal character and the factor $1/q$

For $f=\Lambda$, write $\psi_q=\sum_{n<N,(n,q)=1}\Lambda(n)$, $\Psi_\chi=\sum_{n<N}\Lambda(n)\chi(n)$, and
$\tau(\bar\chi)=\sum_{b\bmod q}^{*}\bar\chi(b)e_q(b)$. All characters below are modulo $q$. For each unit $a$,
$$
\begin{split}
 S_\Lambda(a/q)&=P_q+E_{q,a},\qquad P_q=\frac{\mu(q)}{\varphi(q)}\psi_q,\\
 E_{q,a}&=\sum_{\substack{p\mid q\\ p^j<N,\ j\ge1}}\log p\,e_q(ap^j)
       +\frac1{\varphi(q)}\sum_{\chi\ne\chi_0}
             \tau(\bar\chi)\chi(a)\Psi_\chi .
\end{split}                                                                       \tag{7}
$$
Character orthogonality recovers $e_q(an)$ on the units. The principal Gauss sum equals $\mu(q)$, also for nonsquarefree $q$. The nonunit sum includes *all* the indicated powers. With $u_q=\mu(q)^2/\varphi(q)^2$,
$$
 B_\Lambda(q;N)=u_q\psi_q^2c_q(-N)
       +\sum_{a\bmod q}^{*}e_q(-Na)\,[\,2P_q E_{q,a}+E_{q,a}^2\,].                \tag{8}
$$
The prime-weight version uses $\sum_{p<N}\log p\,\chi(p)$ and only $j=1$ in the nonunit sum. For the unweighted prime count replace each $\log p$ by $1$.

The exact principal contribution from $q\le Q$, in units of $R_\Lambda$, is
$A^{-1}\sum_{q\le Q}W(q)u_q\psi_q^2c_q(N)$. There is no multiplicative $q$ in (8). At $q=1,H=N$ the numerator is $(N+1)\psi(N-1)^2$, or asymptotically $2N/3$ after division by $A$. For $M=N$ the grid samples exactly the denominators dividing $N$. Progressions of other moduli enter through neighboring points.

## 4. Where the singular-series main term lies

Define the full series and its truncation by
$$
 \mathfrak S(t)=\sum_{s\ge1}u_s c_s(t)
 =\prod_p\left(1+\frac{c_p(t)}{(p-1)^2}\right),\qquad
 \mathfrak S_P(t)=\sum_{s\le P}u_s c_s(t)\quad(t\ge1).
$$
For even $t$ this equals $2C_2\prod_{p\mid t,\ p>2}(p-1)/(p-2)$, where
$C_2=\prod_{p>2}(1-1/(p-1)^2)$. For odd $t$ the factor at $2$ gives zero. Absolute convergence for fixed $t$ follows from $|c_s(t)|\le(s,t)$ for squarefree $s$ and $\varphi(s)^{-2}\ll_\epsilon s^{-2+\epsilon}$. Grouping the gcd bound by divisors of $t$ gives the uniform tail $O_\epsilon(\tau(t)P^{-1+\epsilon})$. [Track A, equations (3)–(5)](../analytic_rh_circle/THEOREMS.md)

For a cutoff $P$, translate the unnormalized Fejér kernel to each reduced center.
$$
 K_N(x)=\left|\sum_{j=0}^{N-1}e(jx)\right|^2
       =\sum_{|h|<N}(N-|h|)e(hx),\qquad
 \mathcal B_P(x)=\sum_{s\le P}u_s\sum_{b\bmod s}^{*}e_s(-Nb)K_N(x-b/s).            \tag{9}
$$
This choice of kernel corresponds to the continuous interval $[0,N]$ with midpoint sampling. Indeed $V_N(\beta)=\sum_{j=0}^{N-1}e((j+1/2)\beta)$ satisfies $V_N(\beta)^2e(-N\beta)=K_N(\beta)$. The original finite prime sums still use the strict endpoints $1\le n<N$.

For every real $\theta$ and $M\ge N$,
$$
 \sum_{k<M}K_N(k/M-\theta)=MN,\qquad
 \sum_{k<M}\mathcal B_P(k/M)=MN\mathfrak S_P(N).                                  \tag{10}
$$
Only the zero Fourier mode in (9) survives. In particular the archimedean coefficient in this model is **exactly $N$**. For fixed $N$ the limit $P\to\infty$ exists coefficientwise, hence uniformly, as the finite polynomial
$$
 \mathcal B(x)=\sum_{|h|<N}(N-|h|)\mathfrak S(N+h)e(hx).
$$
All $N+h$ here are positive. This limit first sums the unit numerators at each $s$. Absolute summation over individual centers of the infinite series is unnecessary. Equations (3) and (10) yield the exact decomposition
$$
 R_f(N)=N\mathfrak S(N)+\mathcal E_f(N,H),\qquad
 \mathcal E_f=\frac1A\sum_{q\le X}W(q)\sum_{a\bmod q}^{*}
          \big[F_f(a/q)-\mathcal B(a/q)\big].                                      \tag{11}
$$
We use this comparison for $\Lambda$ and the logarithmic prime weight. The usual scale of the unweighted count is different. The total value of the remainder in (11) is independent of $H$, although its individual terms change.

**Center mass and complementary divisors.** A fixed unit $b/s$ occurs *at its center* on exactly $W(s)$ grids. Its Fejér value there is $N^2$. All its other grid nodes together carry $NA-N^2W(s)$ before multiplication by the phase and $u_s$. Consequently the two model contributions summed over all centers $s\le P$ are exactly
$$
 C_{\rm center}=\frac{N^2}{A}\sum_{s\le P}W(s)u_s c_s(N),\qquad
 C_{\rm off}=N\mathfrak S_P(N)-C_{\rm center}.                                     \tag{12}
$$
These are signed sums. Center and off-center refer to a node **relative to one center** inside the superposition (9). For $H=N$ the fraction of a fixed center's own unsigned Fejér mass at exact hits is $NW(s)/A=2/(3s)+O(1/N)$. For $H\to\infty,\ H=o(N)$ this fraction tends to $1/s$ for fixed $s$.

To locate the off-center mass, write a sampled node in lowest terms $a/q=k/M$, $M=dq$. If $a/q\ne b/s\bmod1$, the circular distance is at least $1/(sq)$. A node within $L/N$ therefore has $q\ge N/(sL)$, hence
$$
              d\le (X/N)sL.                                                        \tag{13}
$$
Outside that neighborhood the sum of $K_N$ on an $M$-grid is $O(MN/L)$ for $1\le L\le N/2,\ M\ge N$. To see this, use $K_N(x)\le\min(N^2,1/(4\|x\|^2))$ and count $O(M/N+1)$ grid points in each shell of width $1/N$. Summing over the centers gives a normalized absolute tail $O(N\log(2P)/L)$, since $\sum_{s\le P}u_s\varphi(s)\ll\log(2P)$. Thus small exact denominators carry the hits, and nodes with small complementary divisors carry nearly all of their neighbors. The filter $d\le D$ also contains points far from every selected center.

**Actual major contribution under GRH.** Take $P=\lfloor N^{1/24}\rfloor,\ L=P$. On the circle mark the union $\mathcal A$ of intervals of radius $L/N$ about all reduced $b/s,\ s\le P$. They are disjoint for large $N$ since $2P^2L<N$. GRH for Dirichlet $L$-functions, including RH at conductor one, gives the progression error $O(\sqrt N\log^2(2sN))$ per reduced class for endpoints up to $N$. Partial summation in each class costs $O(1+L)$. The nonunit prime powers contribute $O(\omega(s)\log N)$. Replacing $\int_0^N e(t\beta)\,dt$ by $V_N(\beta)$ costs $O(N|\beta|)$ by interval-by-interval comparison. The strict upper endpoint costs at most $O(\log N)$. Thus for $|\beta|\le L/N$,
$$
 S_\Lambda(b/s+\beta)=\frac{\mu(s)}{\varphi(s)}V_N(\beta)
       +O\!\left(s\sqrt N(1+L)\log^2(2sN)\right).
$$
Both the original sum and its principal approximation are $O(N)$. On an $M$-grid the fraction of marked points is $O(P^2(1+L)/N)$. Summing the error of the **squares** there, and then extending each diagonal Fejér model to its full grid by the tail estimate, gives uniformly for $M\ge N$
$$
 \frac1M\sum_{k/M\in\mathcal A} F_\Lambda(k/M)
   =N\mathfrak S_P(N)+O\!\left(\sqrt N P^3(1+L)^2\log^2(2PN)
                        +N\log(2P)/L\right)
   =N\mathfrak S(N)+o(N).                                                         \tag{14}
$$
The last step uses the series tail above and $\tau(N)\ll_\epsilon N^\epsilon$, with $\epsilon$ sufficiently small. The same proof applies to the logarithmic prime weight by removing higher powers with total mass $O(\sqrt N\log N)$. A grid-size-weighted average of the single-grid estimates preserves the uniform error. If $H\le N$, the two pieces in (14) consist of exact centers $q=s\le P$ and near-center points $d\le2PL$, up to the stated model tail. The unmarked Fourier coefficient still contributes to the representation count. [GRH progression estimates, Lee](https://arxiv.org/abs/2301.13457)

## 5. An explicit zero remainder, including endpoints and Euler factors

Use $\eta=\chi^*$ for the primitive character inducing $\chi\bmod q$, and let $c$ be its conductor. Put
$$
 J_N(z)=\frac{N^{z+1}-(N-1)^{z+1}}{z(z+1)},\qquad
 U_\eta(z)=-L'(z,\eta)/L(z,\eta).
$$
For the primitive principal character take $L=\zeta$. The endpoint-correct formula is
$$
\begin{split}
 \Psi_\chi={}&\mathbf1_{\eta=\mathbf1}(N-\tfrac12)-\sum_{\rho_\eta}J_N(\rho_\eta)
                    +B_\eta-D_\chi,\\
 B_\eta={}&\operatorname*{Res}_{z=0}U_\eta(z)J_N(z)
       +\frac1{2\pi i}\int_{\Re z=-1/2} U_\eta(z)J_N(z)\,dz,\\
 D_\chi={}&\sum_{\substack{p\mid q\\p\nmid c}}\sum_{p^j<N}\log p\,\eta(p)^j
 \qquad(j\ge1).
\end{split}                                                                        \tag{15}
$$
Zeros in the open critical strip have their multiplicities.

 Start on $\Re z=2$, using the absolutely convergent series for $U_\eta$. The inverse Mellin kernel $x^{z+1}/(z(z+1))$ gives $(x-n)_+$ on the $n$-th coefficient. Differencing $x=N,N-1$ gives exactly $\mathbf1_{n<N}$ for integers $n$. Shift to $\Re z=-1/2$ along zero-avoiding heights. The pole at $1$ has weight $J_N(1)=N-1/2$. The residue at zero includes the double-pole case of even nonprincipal $\eta$. The integral retains the contribution to the left of that line. The functional equation bounds its logarithmic derivative by $O(\log(2c(|t|+2)))$ there. The zero series is absolutely convergent since $J_N(\rho)=O_N((1+|\Im\rho|)^{-2})$ for large height and the unit-height count is $O(\log(2c(|t|+2)))$.

Write $U_\eta(z)=-m_0/z+b_0+O(z)$ at zero. The residue is $b_0-m_0[N\log N-(N-1)\log(N-1)-1]$. The vertical integral is $O(N^{-1/2}\log^2(2cN))$, by applying $J_N(z)=z^{-1}\int_{N-1}^N t^z\,dt$ up to height $N$ and the original difference above it. Removing the missing Euler factors gives $D_\chi$. These steps to (15) use no GRH. Under GRH substitute $\rho=1/2+i\gamma$. Keeping $B_\eta,D_\chi$ is essential to an exact formula.

For each unit $a$, set $t_{\chi,a}=\tau(\bar\chi)\chi(a)/\varphi(q)$ and
$$
 Z_{q,a}=-\sum_\chi t_{\chi,a}\sum_{\rho_\eta}J_N(\rho_\eta),\qquad
 G_{q,a}=\sum_{\substack{p\mid q\\p^j<N,\ j\ge1}}\log p\,e_q(ap^j)
    +\sum_\chi t_{\chi,a}
       [\,\mathbf1_{\eta=\mathbf1}(N-\tfrac12)+B_\eta-D_\chi\,].
$$
Thus $S_\Lambda(a/q)=G_{q,a}+Z_{q,a}$. In particular the computable expression for the remainder in (11) is
$$
 \mathcal E_\Lambda=
 \frac1A\sum_{q\le X} W(q)\sum_a^*
 \left\{e_q(-Na)\,[G_{q,a}^2+2G_{q,a}Z_{q,a}+Z_{q,a}^2]-\mathcal B(a/q)\right\}. \tag{16}
$$
For $S_{\mathbb P}$, subtract $\sum_{p^j<N,\ j\ge2}\log p\,e_q(ap^j)$ from $G_{q,a}$. Formula (16) explicitly includes correlations between pairs of zeros through $Z^2$. Taking absolute values of individual zero terms discards the target phase. An explicit formula for a **sum over targets** answers a different estimation question. [Languasco and Zaccagnini, theorem on the summatory representation count](https://arxiv.org/abs/1011.3198)

## 6. Small denominators and signed complementary contributions

Here take $H=N$ or $H=\lfloor\sqrt N\rfloor$, $D_0=\lfloor\sqrt N\rfloor$, and $Q=\lfloor N^{1/2-\delta}\rfloor$ for fixed $0<\delta<1/2$. The experiment uses $\delta=1/10$. On GRH the error in (7) satisfies
$$
 \sum_{a\bmod q}^{*}|E_{q,a}|^2\ll qN\log^4(2qN)\quad(q\le 2N).                    \tag{17}
$$
To prove this, subtract the uniform unit-class mass $\psi_q/\varphi(q)$ in residue space. Character Parseval makes the sum of squared unit-class discrepancies
$\varphi(q)^{-1}\sum_{\chi\ne\chi_0}|\Psi_\chi|^2\ll N\log^4(2qN)$ by the GRH character-sum bound. The sum of squared nonunit masses is at most $O((\omega(q)\log N)^2)$. Additive Parseval multiplies these bounds by $q$, even after restricting to primitive frequencies. The standard GRH bound also follows by splitting (15) at height $N$, using the finite-difference bound $O(\sqrt N/|\rho|)$ below it and $O(N^{3/2}/|\rho(\rho+1)|)$ above it, together with the endpoint terms. [Explicit GRH estimates for $\Psi_\chi$, Lee](https://arxiv.org/abs/2301.13457)

For $q\le O(\sqrt N)$ these windows give $W(q)/A\ll1/(Nq)$. The normalized squared error up to $Q$ is $O(Q\log^4(2N))$ by (17). The principal energy is $O(N)$, since $\sum_q1/(q\varphi(q))<\infty$. Cauchy–Schwarz controls the mixed term by $O(\sqrt{NQ}\log^2(2N))$. In the principal term replace $\psi_q$ by $N$ using (15) on GRH, with error $O(\sqrt N\log^2(2qN))$ in $\psi_q$. Replacing $W(q)$ by $(H+1)/q$ costs $O(N\log(2Q)/(H+1))$ in the normalized result. We obtain
$$
 \frac1A\sum_{q\le Q}W(q)B_\Lambda(q;N)
   =\frac{N^2(H+1)}{A}\sum_{q\le Q}\frac{u_q c_q(N)}q+o(N).                       \tag{18}
$$
The prefactor is $2N/3$ for the wide window. For $H=o(N)$ it is $(1+o(1))N$. At small denominators the factor $1/q$ therefore survives averaging.

For a disjoint split, assign all pairs with $q\le Q$ to the first part, those with $q>Q,d\le D_0$ to the second, and the others to the third. The third part has $Q<q\le X/(D_0+1)\le 2\sqrt N$. Even the sum of absolute values of its blocks divided by $A$ is
$$
 \ll N\sum_{q>Q}\frac{1}{q\varphi(q)}+\sqrt N\log^4(2N)
 \ll N\frac{\log(2Q)}{Q}+\sqrt N\log^4(2N)=o(N)                                  \tag{19}
$$
on GRH. Use $|B_q|\le\sum_a^*|S_\Lambda(a/q)|^2$, (17), and $|P_q|^2\varphi(q)\ll N^2/\varphi(q)$. Equations (13), (14), (18), and (19) locate the predicted main term and the unresolved coefficient. The second part also contains unmarked frequencies of large denominator. Bounding their signed sum is the remaining pointwise problem.

**A strict short-window overshoot.** Let $N=2^j$. In the short window, the exact-center model (12) with $P=Q$, divided by $N$, approaches
$\prod_p (1+c_p(N)/(p(p-1)^2))$. The factor $c_p(N)$ is fixed along this sequence. The tail tends to zero absolutely and the floor error divided by $N$ is $O(\log(2Q)/(H+1))$. Its ratio to $\mathfrak S(2^j)=2C_2$ is
$$
 \frac34\prod_{p>2}\frac{p(p-1)^2-1}{p((p-1)^2-1)}
 \ >\ \frac{5824709263}{5797291500}\ >1.                                         \tag{20}
$$
The rational number uses just $p=3,5,7,11,13$. Every remaining factor exceeds one. Thus the complementary signed **model** contribution is negative by a fixed multiple of $N$ along this sequence for sufficiently large $j$. On GRH, (18) gives the same leading coefficient for the actual small-denominator sum. Determining the actual total still requires its remainder.

## 7. Pointwise condition for two true primes

Let $\mathcal A$ be a symmetric set of marked rational points, for instance the arcs of (14). Define $I_{\mathcal A}$ by summing $F_\Lambda$ on its sampled nodes and dividing by $A$. The exact, phase-retaining complementary coefficient is
$$
\begin{aligned}
 I_{\mathfrak m}
 &=\frac1A\sum_{r=0}^{H}
     \sum_{\substack{0\le k<N+r\\ k/(N+r)\notin\mathcal A}}
        S_\Lambda(k/(N+r))^2 e_{N+r}(rk)\\
 &=\frac1A\sum_{q\le X}W(q)
     \sum_{\substack{a\bmod q\\(a,q)=1\\ a/q\notin\mathcal A}} F_\Lambda(a/q)\\
 &=\sum_{|h|<N} C_\Lambda(N+h)\!
   \left[\mathbf1_{h=0}-\frac1A\sum_{q\le X}W(q)
    \sum_{\substack{a\bmod q\\(a,q)=1\\a/q\in\mathcal A}} e_q(ah)\right].
\end{aligned}
$$
The last equality follows from (6). Pairing opposite frequencies shows that both portions are real. For every target, $R_{\mathbb P}=I_{\mathcal A}+I_{\mathfrak m}-D$. In (14), a bound $I_{\mathfrak m}\ge-(2C_2-\eta)N$ with fixed $\eta>0$ would suffice for all sufficiently large even targets. The pointwise signed bound is an additional hypothesis.

For even $N\ge4$, positivity after prime-power stripping is equivalent to
$$
    \boxed{\;\mathcal E_\Lambda(N,H)>D(N)-N\mathfrak S(N).\;}                       \tag{21}
$$
Indeed the difference between its two sides is $R_{\mathbb P}(N)$. Equivalently, the weighted numerator on the right of (3) must exceed $A D(N)$. Section 4 gives a GRH main term on the marked nodes. The finite identities, GRH input in (17), and short shift in (4) supply no uniform one-sided bound on (16) of the strength of (21). The Lean implication assumes a strictly positive excess for the specified target. Its conclusion contains two actual primes. [Formal proof and audit](../../lean/RamanujanFourier1Plus1/README.md)

## 8. Finite profiles

The experiment evaluated $T(q;N)=W(q)B_\Lambda(q;N)$ at **all** $1\le q\le N+H$, for every integer $2\le N\le4000$, including odd targets. This gives 16,003,998 wide-window values and 8,168,717 short-window values. The survey stores the signed sums in five disjoint bands for each window, plus the individual target's logarithmic prime coefficient and ordered true-prime count. Seven benchmark targets store the full wide-window arrays for all three weights. Any individual raw value or exact log polynomial is available from the lab, including at $N=5000$. [Data and encoding](results.json)

| $N$ | $A_{N,N}$ | $R_\Lambda(N)$ | Higher-power weight $D(N)$ | $R_{\mathbb P}(N)$ | Ordered true-prime count |
|---:|---:|---:|---:|---:|---:|
| 10 | 165 | 7.826798 | 0.960906 | 6.865892 | 3 |
| 100 | 15,150 | 162.078247 | 15.896697 | 146.181550 | 12 |
| 1,000 | 1,501,500 | 1880.070221 | 57.025630 | 1823.044591 | 56 |
| 2,048 | 6,294,528 | 2413.951045 | 298.667789 | 2115.283256 | 50 |
| 2,310 | 8,007,615 | 10346.516863 | 239.324196 | 10107.192667 | 228 |
| 4,000 | 24,006,000 | 6804.011419 | 35.960750 | 6768.050669 | 130 |
| 5,000 | 37,507,500 | 8873.598448 | 551.129322 | 8322.469127 | 152 |

For $N=10$, the exact prime polynomial is $2\log3\log7+(\log5)^2$. The higher-power pairs are $(2,8),(8,2)$, with total $2(\log2)^2$. All 1,999 even targets from 4 through 4000 had a positive *true-prime count* in this run.

**Which denominators contribute?** Entries below are signed contributions to $R_\Lambda$, divided by $A$. The first three numeric columns form the disjoint partition of `6. The last column is a separate view of the upper band and overlaps the dual column.

| $N$ | $H$ | $q\le Q$ | $q>Q,\ d\le D_0$ | $q>Q,\ d>D_0$ | $N<q\le N+H$ |
|---:|---:|---:|---:|---:|---:|
| 100 | 100 | 80.296 | 80.835 | 0.948 | 70.254 |
| 1,000 | 1,000 | 952.483 | 925.955 | 1.633 | 792.688 |
| 2,048 | 2,048 | 1826.444 | 591.623 | −4.116 | 752.688 |
| 2,048 | 45 | 2718.956 | **−300.611** | −4.394 | 29.610 |
| 2,310 | 2,310 | 2872.395 | 7459.690 | 14.432 | 5453.506 |
| 4,000 | 4,000 | 3790.949 | 3022.237 | −9.174 | 2732.373 |
| 4,000 | 63 | 5652.901 | 1166.732 | −15.622 | 1257.252 |
| 5,000 | 5,000 | 4780.616 | 4095.396 | −2.413 | 3624.773 |

At $N=4000,H=4000$, the five consecutive denominator bands contribute $3790.949,-9.486,35.232,254.944,2732.373$. Their edges are $1, Q+1, \lfloor\sqrt N\rfloor+1,\lfloor N/2\rfloor+1,N+1,2N+1$. The exact-center model with $P=Q=27$ gives $3834.194$ at hits and $3549.571$ off center. Their sum is the *truncated model* $N\mathfrak S_{27}(N)=578946235/78408$. The observed total is $6804.011$. The full $N\mathfrak S(N)$ is between $7041.661266$ and $7041.731685$. At $N=2804,H=52$, even the upper band alone is negative, contributing $-124.971143$.

![Cumulative signed denominator contributions for two shift windows at N=2048 and N=4000](denominator_profile.png)

The curves cumulate the signed blocks in increasing order of $q$. Both windows end at the same target coefficient. The short window ends at $q/N=1+H/N$.

**Arithmetic and verification.** The prime sieve is checked against independent trial division through 5000. For each detailed case we form $C_f$ by carry-free integer polynomial squaring, apply (5) at every $q$, and check (2) at every $N-1\le M\le2N$. At $H=0,1,\lfloor\sqrt N\rfloor,N$, we test (6) in integer arithmetic at every signed frequency from $-(N-1)$ to $N-1$. Thus both sides for the original logarithms have identical formal coefficients. At $N=2,3,10,17$ we also expand the logarithmic monomials independently and compare their integer coefficients. The survey uses a separate incremental polynomial square and segmented divisor sums. On the overlapping detailed targets the two implementations agree at every denominator.

For numerical evaluation set $L_p=\lfloor2^{96}\log p\rfloor$. Correctly rounded decimal logarithms at 85 digits, with both neighboring decimals converted to exact rationals, certify every floor. All transforms of these weights use unbounded integers. For any single raw $T_q$, replacing $\log p$ by $2^{-96}L_p$ changes it by at most
$$
 2(N-1)^2\,\mathrm{bitlength}(N)\,W(q)\varphi(q)\,2^{-96}.
$$
This follows by bounding the difference of each pair product and $|c_q|\le\varphi(q)$. For $N\le5000,H\le N$ the bound is below $9\cdot10^{-17}$, since $W(q)\varphi(q)\le N+H$. For a normalized band sum replace $W(q)\varphi(q)$ by $1$ in this bound, using $\sum_qW(q)\varphi(q)=A$. The displayed logarithmic values add at most half a unit in the last decimal. Integer indicator counts and the fraction $N\mathfrak S_Q(N)$ are exact. The interval for the full singular series uses directed decimal arithmetic for primes through 100000 and the tail bound $\sum_{m>y}(m-1)^{-2}\le1/(y-1)$.

An independent complex DFT folds the original prime-base logarithms modulo each $q$, evaluates the positive transform, squares it, and multiplies by the negative target phase on units. The benchmark records the maximum real and imaginary errors and the residual of the complete weighted sum in each window. Across every denominator at all seven targets and all four windows, the largest full-average discrepancy after division by $A$ was below $1.10\times10^{-11}$. The largest real discrepancy of an individual unnormalized primitive block was below $8.20\times10^{-8}$. [Numerical lab](ramanujan_circle_lab.py)

**Reproduction.** Run these commands in this directory with Python and NumPy. The default run rebuilds the saved report. The figure command also requires Matplotlib. A second run in the same environment reproduced the 2,013,971-byte report byte for byte (SHA-256 `76087736691f78201c92b555320539ab2c8a0d4ef3f2e68c241b3e8e08c15181`). Queries print JSON to standard output. The symbolic query gives triples $[p,t,c]$ for $c\log p\log t$.

```sh
OPENBLAS_NUM_THREADS=1 python3 -B ramanujan_circle_lab.py
python3 -B ramanujan_circle_lab.py --figure
python3 -B ramanujan_circle_lab.py --profile 4000 --H 63
python3 -B ramanujan_circle_lab.py --profile 5000 --q 4999
python3 -B ramanujan_circle_lab.py --symbolic 10 3 --weight prime_log
```
