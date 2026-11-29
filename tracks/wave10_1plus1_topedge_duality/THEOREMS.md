# AD2 · Pointwise additive duality at the critical edge for two true primes

The proposed large-gcd **squared norm is false for the actual Vaughan coefficient**. On prime moduli in any interior top-block interval of positive weight, its contribution alone is \(\gg N^2/\log N\). A fixed divisor product gives the stated sieve gain. Summing those products loses the gain. The signed large-gcd term still has the unconditional pointwise upper bound \(O_\varepsilon(N^{1+\varepsilon})\). Its **right principal-character part** does have a pointwise bound \(O_\varepsilon(N^{1+\varepsilon}/G)\). The outstanding arithmetic estimate concerns the signed correlation with nonprincipal prime sums.

For \(g\le G=N^\rho,\ 0<\rho<v\), the completion frequency \(s=0\) is \(O_B(N/\log^B N)\) unconditionally for every fixed \(B\), and \(O_\varepsilon(N^{1+\varepsilon}\sqrt{G/U})\) on ordinary RH. The Poisson frequency \(h=0\) has empty support on these small-gcd rows. In the three-factor decomposition the physical contribution from proper prime powers \(v'\asymp B\) is \(O_\varepsilon(N^{1+\varepsilon}B^{-1/4})\). A surviving prime \(v'>q\) forces \(gk\mid a\) on a retained-unit level. On a Möbius dyad \(a\asymp N^\alpha\), the RH speed frontier is \(p<\alpha/2\). Sections 4–5 give the level-band refinements, their scopes, and the surviving region for these inequalities. The final Goldbach implication has an effective pointwise margin and two genuine prime endpoints.

## 1. Which norm the primal sieve actually controls

Use \(Q=\sqrt N,\ Q/\log^4(2N)\ll D\le Q,\ q\asymp D,\ q\le Q\). The fixed smooth nonnegative \(w\) has compact support inside \((3/8,5/8)\), with \(w(1/2)>0\). Set \(J_w=\int w>0\), \(U=V=\lfloor N^v\rfloor,\ v=1/4-\delta_0/2\), and
\[
 \alpha_u=\sum_{av'=u,\ a>U,\ v'>V}\mu(a)\Lambda(v'),\quad
 F_q(j)=\sum_{u,z:(u,q)>G}\alpha_u w(uz/N)e_q(juz),\quad
 S_q(j)=\sum_n\Lambda(n)w(n/N)e_q(jn).
\]
Here \(e_q(x)=\exp(2\pi i x/q)\). On the top block \(q\in[Q/2,Q]\), \(W_q=c_*\omega(q/Q)/(q/Q)\) is bounded, and the signed uncentered tail is exactly \(N^{-1}\sum_q W_q\sum_{j(q)}^*F_q(j)S_q(j)e_q(-Nj)\). In particular, this pairing keeps the target \(N\) fixed. On other critical blocks use the original smooth delta kernel. [AA1, §1](../wave7_1plus1_kuznetsov_kloosterman/THEOREMS.md) · [M, (M0), (M3)–(M6)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

For \(g=(u,q)\) open \((u/g,q/g)=1\) by a Möbius divisor \(b\), with sign \(\mu(b)\). Write \(k=gb,\ u=kv_0,\ q=kr\). For fixed \(k\), the reduced polynomial has index \(j_0=v_0z\ll N/k\). Its coefficients are \(w(kj_0/N)\sum_{v_0z=j_0}\alpha_{kv_0}\), bounded by \(O_\varepsilon(N^\varepsilon)\), since \(|\alpha_u|\le\log u\). All units of \(q\) project to units of \(r\), including \(r=1\). Every unit fiber has cardinality \(\varphi(kr)/\varphi(r)\le k\). For example, expand the unit condition on \(k\) by a divisor \(d\mid k\). In a unit class modulo \(r\) there are \(k/d\) hits at \(d\mid j\) if \((d,r)=1\), and zero otherwise. The count is constant in the unit class. Summing over the classes gives the totient ratio.

Distinct reduced samples for this fixed \(k\) have circular separation \(\gg(k/D)^2\). With one sample the elementary one-point Cauchy bound suffices. Montgomery–Vaughan's inequality for arbitrary complex coefficients on an integer interval gives the **lifted** squared norm
\[
 E_{g,b}\ll_\varepsilon k\left(\frac Nk+\frac{D^2}{k^2}\right)
                     \frac{N^{1+\varepsilon}}k
 \ll_\varepsilon \frac{N^{2+\varepsilon}}k
               \left(1+\frac{D^2}{Nk}\right).
 \tag{1}
\]
At each \(q\), Cauchy over its divisor pairs costs at most \(\tau(q)^2\). The remaining sum of the bounds (1) involves \(\sum_{g>G,b:\,gb\ll D}1/(gb)\). Even \(\sum_{G<g\le2G}1/g\) has constant order. With the proposed weight \(k^{1-\delta}\) the inverse-weight divisor sum at a fixed \(q\) can cost \(N^\varepsilon/G^{1-\delta}\), but the other squared norm now involves \(\sum_{g,b} k^{1-\delta} E_{g,b}\), priced by \(N^{2+\varepsilon}\sum_{g,b} k^{-\delta}\). These factors cannot be independently replaced by better bounds. On the right \(\sum_{q,j}^* |S_q(j)|^2\ll(N+D^2)N^{1+\varepsilon}\); hence pointwise Cauchy gives \(O_\varepsilon(N^{1+\varepsilon})\) for the tail. [Montgomery–Vaughan, *The large sieve*, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

For a lower block let \(x=q/Q,\ y=m/N+n/N-1\). Compactly extend the kernel in the three normalized coordinates \(q/D,m/N,n/N\) from the support, using a fixed padded modulus interval. From the delta sum \(\sum_{\ell\ge1}(\omega(x\ell)-\omega(|y|/(x\ell)))/(x\ell)\), there are \(O(1/x)\) potentially active indices, and fixed \(i\) derivatives in \(y\) cost at most \(O((x\ell)^{-i})\) per term in addition to the prefactor. Near \(y=0\) each reverse bump vanishes on a neighborhood. Scaled modulus derivatives act by fixed derivatives of the bumps on compact arguments. As \(x\gg D/Q\), any fixed mixed seminorm costs \((1+Q/D)^{O(1)}\). Fourier expansion on the compact box, integrating twice in each coordinate (or more for derivatives), has absolutely integrable majorant of this size. At each frequency both endpoint coefficient bounds above survive the separated unit twists. Minkowski or the triangle inequality for the signed bilinear form pays that majorant once. This gives explicit dependence of the form \((1+Q/D)^{O(1)}\), a polylogarithm on the stated partition. No hard interior cutoff is differentiated. [AB1, §3](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md)

### A lower bound with the physical coefficients

Choose primes \(q\) in a fixed interval \(c_1Q<q<c_2Q\) where the top weight is bounded below in absolute value. Take \(0<\rho<1/2\); then \(G<q\). Only \(q\mid u\) occurs in \(F_q\), so its value is independent of \(j\). Write \(m=q l,\ T=N/q\). First take \(c_1^2>\sup\operatorname{supp}w\) for ease of notation. Then \(l<q,\ l>U,V\) on the support. Exactly two contributions are possible:

* If \(q\mid a\), set \(a=qa'\). The cut \(a>U\) is automatic and \(\mu(qa')=-\mu(a')\). The \(a'z\)-sum collapses by \(\mu*1=\mathbf1_{\{1\}}\), giving \(-\sum_l\Lambda(l)w(l/T)\).
* If \(q\mid v'\), prime-power support forces \(v'=q\). This gives \((\log q)\sum_l w(l/T)\sum_{a\mid l,a>U}\mu(a)\). Since \(l>1\), replace the inner sum by \(-\sum_{a\mid l,a\le U}\mu(a)\).

Thus
\[
 F_q(j)=-\sum_l\Lambda(l)w(l/T)
       -(\log q)\sum_{a\le U}\mu(a)\sum_z w(az/T)
       =-T J_w+o(T).
 \tag{2}
\]
Indeed \(\sum_z w(az/T)=(T/a)J_w+O_w(1)\) by a Riemann sum, uniformly in \(a\). The total discretization error \(O(U\log q)\) is \(o(T)\). The unconditional Mertens estimate \(M(x)\ll_B x/\log^B(2x)\), partial summation, and \(1/\zeta(1+)=0\) give \(\sum_{a\le U}\mu(a)/a\ll_B\log^{-B}(2U)\). The prime number theorem with partial summation evaluates the first term uniformly for \(T\asymp Q\). For an arbitrary interior interval, discard \(q\mid l\) before doing the calculation. Only \(O(1)\) such \(l\) occur; their actual divisor-weighted terms and the terms removed from the displayed formulas cost \(O_\varepsilon(N^\varepsilon)\) per modulus. This extends (2) to any admissible nonzero bump. [Lee–Leong, Theorem 2.2, (21)](https://arxiv.org/html/2208.06141v5#S2) · [Johnston–Yang, explicit prime number theorem](https://arxiv.org/abs/2204.01980)

There are \(\asymp Q/\log N\) primes in the chosen fixed relative interval. Consequently, for every sufficiently large even \(N\),
\[
 \sum_{q\in[Q/2,Q]}\sum_{j(q)}^* |W_q F_q(j)|^2
 \ \gg_w\ \sum_{q\ {\rm as\ above}} (q-1)(N/q)^2
 \ \gg_w\ N^2/\log N. \tag{3}
\]
For any fixed \(\rho>0\) in range, select \(\varepsilon<\rho\) to contradict the proposed squared bound \(N^{2-\rho+\varepsilon}\). Fixed positive \(1-\delta\) in a \(G^{1-\delta}\) denominator leads to the same contradiction. Equation (3) is a lower bound on a nonnegative norm. The signed correlation with \(S_q(j)e_q(-Nj)\) has no such lower bound from this argument.

### Part of the signed tail that can be discharged

Expand the right endpoint on the units in multiplicative characters and split off prime powers with \((n,q)>1\). The latter have total absolute weight \(O(\omega_0(q)\log N)\) per modulus, where \(\omega_0\) counts distinct prime factors. Their sample norm is \(O_\varepsilon(DN^\varepsilon)\), giving \(O_\varepsilon(DN^\varepsilon)\) after pairing with the left and dividing by \(N\). The right principal component is the constant
\[
 M_q^{\rm ar}=\frac{\mu(q)}{\varphi(q)}
                   \sum_{(n,q)=1}\Lambda(n)w(n/N)\ll_\varepsilon N^{1+\varepsilon}/q.
\]
Both assertions hold for separated endpoint twists. For a fixed \(g\mid q\), the coefficient at each \(m=uz\) is \(O_\varepsilon(N^\varepsilon)\) and \(g\mid m\). Summing the \(j\)-phase with the target gives \(c_q(m-N)\). By Kluyver's divisor formula,
\[
 \sum_{\substack{m\ll N\\g\mid m}} |c_q(m-N)|
 \le \sum_{\substack{e\mid q\\(e,g)\mid N}} e\,O(N/[e,g]+1)
 \ll_\varepsilon N^{1+\varepsilon}(g,N)/g .
\]
Here \([e,g]\le q\le Q\). Summing \(1/q\) for \(g\mid q\asymp D\) costs \(O(1/g)\). Expanding \((g,N)\le\sum_{d\mid(g,N)}d\) gives \(\sum_{g>G}(g,N)/g^2\ll\tau(N)/G\). **The signed right principal part costs \(O_\varepsilon(N^{1+\varepsilon}/G)\) unconditionally.** This also works with the continuous principal approximation \(\mu(q)N J_w/\varphi(q)\).

Under **Dirichlet GRH**, nonprincipal right characters of conductor \(f\le F\) contribute \(O_\varepsilon(\sqrt N F N^\varepsilon)\) to the tail. In fact a smoothed nonprincipal character prime sum is \(O_\varepsilon(\sqrt N N^\varepsilon)\) on polynomial ranges. A character induced from primitive conductor \(f\) has Gauss sum of magnitude at most \(\sqrt f\): inclusion–exclusion on the additional primes and the full additive sum force \(q/f\) squarefree and coprime to \(f\) for a nonzero value. Orthogonality on the units gives squared energy \(\ll N^{1+\varepsilon}\sum_{q\asymp D}q^{-1}\sum_{f\mid q,f\le F}f^2\ll N^{1+\varepsilon}F^2\). Use (1) and Cauchy against this right projection. Taking \(F=Q/\sqrt G\) recovers the requested power for these conductors. In the lower-block Fourier separation the smooth prime-sum bound can cost fixed polynomial powers of the separation parameter by partial summation; integrate more derivatives of the kernel. The remaining high-conductor, nonprincipal correlation has no pointwise power estimate here. For prime \(q\), for example, the signed right fiber is a prime-progression discrepancy at the **specified** residue \(N\bmod q\). [Ernvall-Hytönen–Palojärvi, character explicit formula and the GRH progression bound](https://arxiv.org/pdf/2003.01925)

**A physical strip also saves unconditionally.** At fixed shift \(j=m+n-N\), each \(m\) determines \(n\); for each \(g\mid q,\ g>G\) there are \(O(N/g)\) possible \(m\) and their divisor and prime weights cost \(N^\varepsilon\). At \(j=0\), \(c_q(0)=\varphi(q)\le q\) gives total \(O_\varepsilon(D^2N^\varepsilon/G)\) after the \(1/N\) normalization. At \(0<|j|\ll N\), use
\(\sum_{q\asymp D,\,g\mid q}|c_q(j)|\ll (g,j)(D/g)\tau(|j|)\), by \((gr,j)\le(g,j)(r,j)\) and divisor counting. Summing \((g,j)/g^2\) as above bounds this single shift by \(O_\varepsilon(DN^\varepsilon/G)\). Thus the entire strip \(|j|\le J\) costs
\[
 O_\varepsilon\big((D^2+JD)N^\varepsilon/G\big).
\]
In particular \(|j|\le Q\sqrt G\) meets the requested \(N/\sqrt G\) scale even on the exact top block. The shift restriction is on the original physical sum. The conductor restriction above is on its additive samples. No estimate for the full off-diagonal nonprincipal term follows by summing the single-shift bound to \(J\asymp N\).

## 2. The two zero frequencies at a fixed target

For the remainder of the paper write \(g=(u,q),\ q=gr,\ u=gb,\ d\mid g,\ t=g/d,\ L=N-n=tn'\). In the physical Poisson sum on the free integer \(z\), the dual congruence is \(h\equiv-jb\bmod r\). Thus \((h,r)=1\). The Fourier argument is **exactly**
\[
 \frac{Nh}{ur}=\frac{Nh}{bq}.
\]
The normalized free-variable test is \(\widehat F(Nh/(ur))\), with \(F(y)=w(y)K(q/Q,y+n/N-1)\). Its fixed derivatives obey §1; on the top block it is \(h_+(q/Q)\widehat w(Nh/(ur))\). If \(b\le (N/D)N^{-\xi_0}\) for fixed \(\xi_0>0\), then \(|Nh/(bq)|\gg N^{\xi_0}|h|\) at every \(h\ne0\). Integrate by parts enough times to retain \((1+|h|)^{-2}\), absorb the polylogarithmic seminorms and all polynomial exterior masses, and obtain a **total** \(O_{A,\xi_0}(N^{-A})\) for every \(A\). In particular the small-gcd regular trace needs \(u>g(N/D)N^{-\xi_0}\). This is rapid decay, with no exact zero asserted at a finite \(N\). Conversely, at \(b\asymp N/D,\ h=1\) the Fourier argument can be of order one. [M, (M1), (M5), (M6)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

**Poisson zero.** A single mod-\(r\) progression has zero-mode density \(N/(ur)\). Summing its residue phases before imposing the original unit condition leaves \(h=0\) precisely when \(r=1\), equivalently \(q\mid u\). Here the density is \(N/u\) and the unit lift is \(c_q(L)\). For \(g\le G\) on a critical block, \(G<q\) for sufficiently large \(N\); there are no such rows. All \(r=1\) modes belong to the large-gcd tail. In particular its whole physical price already includes the \(r=1,\ h\ne0\) modes.

On the top block put \(A_{0q}=N J_w\sum_{q\mid u,\,u\le3N/4}\alpha_u/u\), with the cutoff fixed before Poisson in (M6), and \(M_q=\mu(q)NJ_w/\varphi(q)\). This includes multipliers having no integer \(z\) in the support; for such a multiplier the other \(h\) modes cancel its continuous zero. The exact centering for this pair of pieces is
\[
 R_{h=0,q}-{\cal P}_q =
 \frac{W_q}{N}\left[(A_{0q}-M_q)M_q c_q(N)
       + A_{0q}\sum_{j(q)}^* e_q(-Nj)(S_q(j)-M_q)\right]. \tag{4}
\]
Both constants are \(O_\varepsilon(N^{1+\varepsilon}/q)\). Since
\(\sum_{q\asymp D}(q,N)\ll D\tau(N)\), the first term summed over the block is \(O_\varepsilon(N^{1+\varepsilon}/D)\). The same order bounds the critical pole itself across the smooth partition. In the second term the prime discrepancy remains. The absolute bound for \(h=0\) alone is \(O_\varepsilon(N^{1+\varepsilon})\), using \(\sum_n|\Lambda(n)c_q(N-n)|\ll N^{1+\varepsilon}\) and \(\sum_{q\mid u}|\alpha_u|/u\ll N^\varepsilon/q\). Thus a progression's flat weight does not identify its Poisson zero with the global singular-series pole. [M, (M6), (M7), (M20)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

**Completion zero.** Now \(r>1\). The exact term with \(s=0\) is
\[
 c_* \sum_{g,d,r,u}\frac{\mu(d)t\alpha_u}{ur}
    \sum_{n:t\mid L}\Lambda(n)w(n/N)c_r(L/t)\,B_{q,n}(u),\qquad
 B_{q,n}(u)=\sum_{(h,r)=1}\widehat F(\lambda_0 h),\quad \lambda_0=N/(ur).
 \tag{5}
\]
The constraints are \(g\mid u,\ (u/g,r)=1,\ (d,r)=1,\ d\mid g\), with the block cutoff understood. In particular \(c_r(hL/t)=c_r(L/t)\). The *signed* sum of all \(h\) in (5) matters. Möbius inversion and Poisson give
\[
 B_{q,n}(u)=\sum_{\ell\mid r}\frac{\mu(\ell)}{\ell\lambda_0}
              \sum_{j\in\mathbb Z}F(j/(\ell\lambda_0)).
\]
A compact support strictly inside \((0,1)\) gives zero for sufficiently small \(\ell\lambda_0\), and \(O(\ell\lambda_0)\) summands otherwise. The value and the first scaled \(u\)-derivative are \(O(\tau(r)\log^C(2N))\), including the smooth critical kernels. The same argument bounds any fixed joint scaled derivatives with respect to the smooth external coordinates. Also \(\sum_{n:t\mid L}|\Lambda(n)c_r(L/t)|\ll (N/t)\tau(r)\log(2N)\) by counting multiples of each divisor of \(r\), since \(r\ll N/t\).

For comparison, the lifted fractions \(x=(a+jr)/(tr)\), \(a\in(\mathbb Z/r)^\times,\ j\bmod t\), from AC1 have multiplicity \(\le\tau(t)\) at fixed \(t\). The unweighted squared coefficient norm before \(S_\Lambda\) at fixed \(g,d\) is \(\ll N^\varepsilon t/g^2\), using \(O(N^\varepsilon/(gr))\) per lift. Primal Cauchy at a **single** \(N\) gives \(O_\varepsilon(N^{1+\varepsilon}\sqrt t/g)\) per \(g,d\), or \(O_\varepsilon(N^{1+\varepsilon}\sqrt G)\) after summation. One does better by keeping \(n'=(N-n)/t\) as the long variable. Its polynomial has length \(O(N/t)\), squared coefficient norm \(O((N/t)\log^2 N)\), sampled at distinct reduced \(a/r\). Since \((D/g)^2\ll N/t\), its sample norm is \(O_\varepsilon(N^{1+\varepsilon}/t)\). The left sample norm without the lift is \(O_\varepsilon(N^\varepsilon/g)\). Restoring \(t\) gives \(O_\varepsilon(N^{1+\varepsilon}/g)\) per \(g,d\). Slowly varying \(n\)-dependence in the left coefficient separates by §1 and the derivative bounds on \(B\), now in the normalized \(n\) coordinate. Summing gives exponent one. AC1's \(N^{1/2+\rho+\varepsilon}\) bound uses an additional **target average**. [AC1, §6, (18)](../wave9_1plus1_maass_ridge_extension/THEOREMS.md)

There is a stronger **unconditional pointwise** result for (5). Write
\(\mathcal L(N)=(\log N)^{3/5}/(\log\log N)^{1/5}\) for large \(N\). For fixed \(0<\rho<v\),
\[
 |R_{s=0,\,r>1,\,g\le G}(N)|\ll N\exp(-c_{v,\rho}\mathcal L(N)).
 \tag{6}
\]
Here there is no height-dependent Möbius twist. To verify uniformity, for \(x\in[N^\kappa,N^{O(1)}]\), \(m\le N^C\), use the convolution
\(\mu(n)\mathbf1_{(n,m)=1}=(\mu * \mathbf1_{d\mid m^\infty})(n)\).
For \(d\le\sqrt x\) the unconditional Mertens bound at \(x/d\) gives \(O((x/d)\exp(-c_\kappa\mathcal L(N)))\). For \(d>\sqrt x\) bound trivially and apply Rankin with \(\theta=1/\log\log N\). The Euler product \(\prod_{p\mid m}(1-p^{-1+\theta})^{-1}\ll_C\log^{C'}N\): at \(p\le\log^2 N\) one has \(p^\theta\le e^2\), and the reciprocal sum even over all integers in this range is \(O(\log\log N)\); there are \(O_C(\log N)\) larger prime divisors. The extra \(x^{-\theta/2}\) beats the desired exponential. Thus the same bound holds for the restricted Möbius sum, with a smaller positive constant. The case \(m=1\) is included. [Lee–Leong, Theorem 2.2, (23), for sufficiently large real \(x\)](https://arxiv.org/html/2208.06141v5#S2)

On dyads \(a\asymp A,\ v'\asymp B,\ u\asymp X\asymp AB\), allocate \(c=(a,g)\), \(a=ca'\), \(g/c\mid v'\). For a nonzero term \((a',gr)=1\) and \((v'/(g/c),r)=1\). At fixed \(v'\) the \(a'\)-interval has endpoints on scale \(A/c\gg N^{v-\rho}\); partial summation handles \(B_{q,n}(u)/u\). There are \(O(Bc/g)\) possible \(v'\) on a nonempty dyad. The scalar at fixed \(g,r,n\) is therefore
\[
 \ll \tau(r)\tau(g)\log^{C}N\,g^{-1}e^{-c'\mathcal L(N)}.
\]
A sharp short-multiplier cutoff at a fixed block and \(g\) just intersects this interval. For (6), sum the Ramanujan bound following (5); \(t\) cancels and \(\sum_{r\asymp D/g}\tau(r)^2/r\ll\log^3(2N)\). Also \(\sum_{g\le G}\tau(g)^2/g\ll\log^4(2N)\), by \(\tau^2\le\tau_4\) and elementary harmonic sums. Preserving these average divisor estimates is essential in an exponential/logarithmic saving.

Under **ordinary \(\zeta\)-RH**, AB1's restricted Möbius interval bound replaces the trivial scalar at \(g\mid u\) by \(O_\varepsilon(N^\varepsilon/\sqrt{g A})\) on a Möbius dyad. Summing (5) as above gives
\[
 |R_{s=0,g\le G}|\ll_\varepsilon N^{1+\varepsilon}\sqrt{G/U}.
 \tag{7}
\]
This is also a **Dirichlet-GRH** bound, since the conductor-one hypothesis is included. For \(v=15/64,\rho=1/256\) its exponent is \(453/512\). No cuspidal hypothesis enters. [AB1, (5), (16), (17)](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md)

One can see the limitation of using GRH only at the prime endpoint. On the top block, the \(n\)-sum before its exterior factors in (5), omitting the \(n\)-independent \(B\), equals
\[
 NJ_w\,\frac{\mathbf1_{(N,t)=(r,t)=1}}{\varphi(t)}
       \frac{\mu(r)c_r(N)}{\varphi(r)}
       +O_\varepsilon(rN^{1/2+\varepsilon})\qquad(\text{Dirichlet GRH}). \tag{8}
\]
Expand \(c_r\) with \(e\mid r\). The progression \(n\equiv N\bmod te\) has smoothed principal mass \(NJ_w/\varphi(te)\) if \((N,te)=1\), with error \(O_\varepsilon(N^{1/2+\varepsilon})\); if noncoprime it has \(O(\log^2 N)\) prime-power weight. For \(te\ge3\) all support endpoints have size \(\asymp N\ge te\); moduli 1 and 2 follow from ordinary RH and deletion of powers of 2. The local factor of \(\sum_{e\mid r}\mu(r/e)e\,\mathbf1_{(N,te)=1}/\varphi(te)\), apart from \(\mathbf1_{(N,t)=1}/\varphi(t)\), is zero on squareful \(r\). For \(p\Vert r\) it is 0 if \(p\mid t\), \(-1\) if \(p\mid N\) and \(p\nmid t\), and \(1/(p-1)\) otherwise. This proves the main term. Summing the absolute progression errors costs \(\sum_{e\mid r}e\). Equivalently, Gauss expansion at a reduced denominator \(f\) gives \(O_\varepsilon(N^\varepsilon(N/f+\sqrt{Nf}))\) pointwise for the prime polynomial; that supremum is insufficient for an RMS-to-pointwise transfer. In (8), after exterior \(t/r\) the error is \(O_\varepsilon(t\sqrt N N^\varepsilon)\) per modulus before the multiplier. At \(g=d=t=1\), summing \(r\asymp Q\) already costs exponent one without scalar cancellation. [Ernvall-Hytönen–Palojärvi, Theorems 1 and 3](https://arxiv.org/pdf/2003.01925)

## 3. Three factors, variable changes, and exact top-edge duality

Use dyads \(a\asymp A,\ v'\asymp B,\ z\asymp Z_0,\ X=AB\asymp u\). Here \(Z_0\) denotes the **free integer length**, not a Bessel argument. Write \((A,B,Z_0)=(N^\alpha,N^\beta,N^\gamma)\) at the level of powers. The limiting closed polytope is
\[
 \alpha+\beta+\gamma=1,\quad \alpha,\beta\ge v,\quad\gamma\ge0.
\]
Dyadic constants produce \(O(1/\log N)\) at finite \(N\). Let \(g\asymp N^\theta,\ d\asymp N^\kappa\) with \(0\le\kappa\le\theta\le\rho\). Away from equality faces, nonzero \(h\) requires \(\gamma\le 1/2-\theta\); the actual buffered cutoff is §2. The nonzero dyads have
\[
 H\lesssim \frac{XD}{gN}N^{o(1)},\quad |s|\asymp S< O(D/g),\quad
 P\asymp S d X/D.
\]
Here and below \(N^{o(1)}\) in a power diagram allows an arbitrarily small fixed cutoff loss in the estimates. Thus at the unit edge, putting \(\lambda=1/2-\gamma\),
\(H_{\max}\asymp N^\lambda\) at the level of powers, \(\lambda\le p=\log_N P\le\lambda+1/2\). For a fixed nonunit dyad the speed endpoints become \(\lambda+\kappa,\lambda+\kappa+1/2-\theta\) and the maximum level exponent becomes \(1/2-\theta\). The exact divisibilities still apply. A long free factor \(z\gg \sqrt N N^{\xi_0}\) kills all nonzero Poisson modes. A long \(v'\) carries \(\Lambda\), and a long \(a\) carries \(\mu\); neither admits this free-integer Poisson step.

**Proper prime powers in the multiplier can be priced before completion.** On a dyad \(v'\asymp B\), let \(v'=p^e,\ e\ge2\). There are \(O(\sqrt B\log(2B))\) possible \(v'\), since for each \(e\ge2\) there are at most \(O(B^{1/e})\) candidate bases. The number of triples \((a,v',z)\) on the physical support is \(O_\varepsilon(N^{1+\varepsilon}/\sqrt B)\), by summing \(O((N/v')\log N)\) factor pairs for each \(v'\). The proper-power part of the full physical sum, or of either exact-gcd region \(g>G,\ g\le G\), is
\[
                       O_\varepsilon(N^{1+\varepsilon}B^{-1/4}). \tag{9a}
\]
Indeed write \(k=gb_0\) after opening the gcd mask as in (1). The coefficient at \((av'/k)z\) has divisor-many representations. Its squared coefficient norm is bounded by \(N^\varepsilon\) times the number of the selected triples with \(k\mid av'\). The lifted sieve factor is \(k(N/k+D^2/k^2)\ll N\). After Cauchy over the divisor pairs at the same \(q\), sum the squared estimates in \(g,b_0\). A fixed triple can occur at only \(\sum_{k\mid av'}\tau(k)\ll_\varepsilon N^\varepsilon\) pairs. Its full left sample energy is therefore \(O_\varepsilon(N^{2+\varepsilon}/\sqrt B)\). Cauchy against the original prime polynomial proves (9a), with the kernel separation of §1. A blockwise interval in \(u/g\) at fixed \(g,D\) only restricts the coefficient support in this proof. Summing the \(B\ge V\) dyads costs at most \(O_\varepsilon(N^{1+\varepsilon}V^{-1/4})\). This bound prices the whole physical component. An isolated \(s\)- or level-band of that component needs its own estimate or a justified subtraction.

**A long prime imposes a level cutoff.** After (9a) one can carry the prime choices \(v'=p_0\) into the remaining completion. When \(p_0>q\), it is a unit modulo \(q\). In particular \(g=(ap_0,q)\mid a\). On a retained-unit level \(gk\mid ap_0,\ gk\mid q\), so \(gk\mid a\) exactly. On an expanded level \(k\mid hd(ap_0/g),\ gk\mid q\), so \(gk\mid hda\). These statements also hold at any \(p_0\) coprime to \(q\). Thus on \(\beta>1/2\) the actual retained levels have \(z_{\rm lev}+\theta\le\alpha\). The expanded levels have \(z_{\rm lev}+\theta\le\alpha+\log_N |h|+\kappa\), hence \(z_{\rm lev}\le\alpha+\lambda+\kappa-2\theta\) on a full \(h\)-range. For a prime top modulus in this long-prime sector, \(a\ll N^{1-\beta}<q\) and \(g=1\) exactly. Composite moduli still allow divisors of \(a\). These support restrictions shrink the surviving high-speed packet without interchanging either arithmetic coefficient with the smooth integer.

**The exact alternative polynomial.** On the top block first take \(g=d=t=1\), expand \(\alpha_u\) on the chosen factor dyads, and keep the signed \(s\)-interval \(I\) independent of \(u\) (it can depend on \(q\)). Let \(\xi\) be the compact smooth partition with \(\sum_m\xi(x+m)=1\) and let
\[
 K_{q,I}(j)=q^{-1}\sum_{s\in I}\xi(s/q)e_q(sj).
\]
Use signed representatives \(-q/2<j\le q/2\). In the opened Kloosterman sum set \(v=u+j\), \(a_0=h\bar v\bmod q\). For each unit \(a_0\), reverse Poisson on \(h\equiv a_0(u+j)\bmod q\). Its exact factor is \((u/N)\sum_z w(uz/N)e_q(-a_0(u+j)z)\). The normalized physical packet with all \(h\) is therefore
\[
 \frac1N\sum_q W_q\sum_j K_{q,I}(j)\sum_{a_0(q)}^*
 e_q(a_0N)S_q(-a_0)
 \sum_{\substack{u,z\\(u,q)=(u+j,q)=1}}\alpha_u w(uz/N)e_q(-a_0(u+j)z).
 \tag{9}
\]
The free factor is the one multiplied by the shift \(j\); swapping it with a prime-power factor would change the polynomial. An optional smooth \(z\)-dyad goes through Poisson in the test and returns on its original \(z\). Summation by parts gives \(|K_{q,I}(j)|\ll(1+|j|)^{-1}\) for interval or bounded-variation dyadic weights.

In (9) with \(X\gtrsim Q\), remove \(u+j=0\) before opening the two coprimalities by \(l_1,l_2\mid q\). Compatible conditions give one class of \(u\bmod L=[l_1,l_2]\). There are \(O(X/L)\) choices since \(L\le q\ll X\) (allow the auxiliary power loss at the buffered face). A nonzero signed index \((u+j)z\) has divisor-many preimages, absolute size \(O(N)\), and the squared coefficient norm is \(O_\varepsilon(N^{1+\varepsilon}/L)\). A reduced-fraction primal sieve for \(q\) multiples of \(L\) costs \(O(N)\). At the same \(q\), Cauchy over its divisor pairs costs \(N^\varepsilon\), and \(\sum_{l_1,l_2\ll Q}1/[l_1,l_2]\ll_\varepsilon N^\varepsilon\) by grouping the lcm. The left squared norm is consequently \(O_\varepsilon(N^{2+\varepsilon})\) for fixed \(j\). Cauchy against the right, division by \(N\), and the harmonic \(j\)-sum give **\(O_\varepsilon(N^{1+\varepsilon})\) pointwise for the recombined unit box**. Smooth product-speed weights on a dyadic box can be separated first with integrable fixed-derivative costs. For an arbitrary *sharp* coupled speed cut, \(K_{q,I(u)}(j)\) depends on \(u\) inside this polynomial; the above common-coefficient argument alone does not cover it. A full large-gcd or small-gcd physical sum before projection has exponent one by (1). The small-gcd upper residual obtained by subtracting an already power-saved lower-speed prefix has exponent one on RH. These scopes matter before capping an individual level estimate at one. [AC1, §6, (19)–(20)](../wave9_1plus1_maass_ridge_extension/THEOREMS.md)

**Long arithmetic factor and Gauss orthogonality.** In the unprojected unit-variable product let the long length be \(A=N^\alpha>Q N^\eta\), and the other product \(M\asymp N/A<q\) on the critical partition for large \(N\). Absorb the smooth product window by Mellin separation; let \(L_\chi\) and \(B_\chi\) be the long Möbius and short divisor polynomials. Dirichlet GRH gives \(|L_\chi|\ll_\varepsilon A^{1/2} N^\varepsilon\) including the principal character. This follows by Perron for \(1/L(s,\chi^*)\) on \(\Re s=1/2+\epsilon'\), with the finite Euler factors and polynomial-height twists as for AB1 (5). On that half-plane GRH gives \(L^{\pm1}\ll_\varepsilon(q(2+|\Im s|))^\varepsilon\) away from the principal pole, using the zero-free logarithm, convexity and three circles on fixed discs; \(1/\zeta\) has a zero at the principal pole. The overlap of an interval of length \(O(M)\) with each residue class is bounded. Hence \(\sum_\chi|B_\chi|^2\ll\varphi(q)MN^\varepsilon\). If \(\mathcal A(j)\) denotes the additive product polynomial on units, then exactly
\[
 \sum_{j(q)}^*|\mathcal A(j)|^2=
 \frac1{\varphi(q)}\sum_{\chi(q)}|\tau_q(\bar\chi)|^2
                    |L_\chi B_\chi|^2\ll_\varepsilon q N^{1+\varepsilon}.
 \tag{10}
\]
The corresponding supremum bound is \(O_\varepsilon(\sqrt{qMA}\,N^\varepsilon)\), of size \(N^{3/4+\varepsilon}\) at \(q\asymp Q\). The right prime sample norm squared per modulus under Dirichlet GRH is \(O_\varepsilon((qN+N^2/q)N^\varepsilon)\), by the same character Parseval, the principal Gauss sum and the prime-power correction. Thus the **paired** normalized bound is \(O_\varepsilon(qN^\varepsilon)\) per top modulus, or \(O_\varepsilon(N^{1+\varepsilon})\) after summing moduli. The shift \(e_q(-Nj)\) is unitary in this calculation and mixes the two character expansions. In particular one cannot sum a per-\(j\) \(N^{3/4}\) estimate as if the prime endpoint and all numerator sums had already been taken.

For a long \(\Lambda(v')\) one can apply the square-root argument to its nonprincipal characters; its principal character has a length-sized main term. The smooth integer coefficient, the unit mask and the original \(\Lambda\) are different. Even when \(az<q\), no-aliasing of this short product gives only the short-factor Parseval norm in (10). For general nonunits one must stratify the gcd before character expansions. Section 4 uses this stratification to obtain a Dirichlet-GRH improvement of a **projected level band**. Neither the long-prime switch nor a generic dispersion theorem with unrestricted smooth coefficients directly settles the original high-speed projection.

## 4. Multi-frequency level bands and Dirichlet character Parseval

The following are upper envelopes for specified estimates. Use \(|h|\asymp H,\ |s|\asymp S,\ k\asymp K\), \(B_0=X/g,\ R_0=D/g,\ H_0=\max(1,X/Q)\). On active blocks \(H\ll_\varepsilon H_0N^\varepsilon/g\), \(SH\ll_\varepsilon PN^\varepsilon/(gd)\); all critical logarithms are absorbed. In the first relation if \(X<Q\) an active nonzero frequency still requires \(g\ll N^{o(1)}\). Write \(A=N^\alpha\) for the actual Möbius dyad. The two choices of level have different meanings:

1. **Expanded level** is the original (M19) sum over \(k\mid r,\ k\mid hdb\) with weight \(\mu(k)\); a level alone permits \((h,r)>1\) and \((d,r)>1\).
2. **Retained units** keeps \((hd,r)=1\) and expands only \((b,r)=1\) by \(\sum_{k\mid(r,b)}\mu(k)\). This is a geometric regrouping after matching the complete trace. The two level sums agree exactly when all \(k\) are restored. Individual bands can differ, so their improvements cannot be interchanged on a prescribed spectral level.

Put
\[
 J_{\rm exp}=\sqrt{\min(H_0,K)/K},\qquad J_{\rm ret}=K^{-1/2}.
\]
For either choice \(J\), put \(L_P=\sqrt{P(1+P/Q)}\). The band, summed over the physical indices on the indicated dyads and over small \(g,d\), satisfies
\[
 |R_K|\ll_\varepsilon N^{1+\varepsilon}
 \begin{cases}
 \min\{H_0J,\ L_PJ^2\} & \text{unconditionally},\\
 \min\{H_0J,\ L_PJ^2,\ L_P\sqrt{P/A}\,J\} & \text{on ordinary RH}.
 \end{cases} \tag{11}
\]
Uniformly under Dirichlet GRH an additional bound is
\[
 |R_K|\ll_\varepsilon N^{1+\varepsilon}
              \big(\sqrt{H_0}\,J+H_0/\sqrt A\big). \tag{12}
\]
The bound for a full \(h\)-range uses geometric summation/dyadic logarithms and its upper scale; it does not declare every individual \(h\) to have that size. Prices (11)–(12) include a full selected \(s\)-dyad. Smooth dyadic weights and interval cuts in the product \(sdu\) are allowed. For the latter separate the integer product at a half-integer by truncated Perron of polynomial height; the separated \(s,u\) twists preserve the Parseval and interval estimates below at logarithmic cost. Tests with an extra smooth \(z/Z_0\) factor have the same joint seminorms after Poisson. Lower-block \(n\)-dependence separates in \(n'/(N/t)\), as in §1 and (5).

**Finite Parseval and collisions (the \(H_0\) term).** Look first at the expanded level. At a fixed \(r,h,k\), put \(l=(h,r),\ m=k/(k,hd)=k/(k,ld)\). Then \(m\mid b\) and \(m\mid r\). Apart from bounded common smooth weights the \(s\)-polynomial is
\[
 A_{s,h,k}(r)=\sum_{b\asymp B_0,\ m\mid b}\frac{\alpha_{gb}}{gb}\,W\,e_r(-sdb).
\]
The smooth weight can be separated from any independent \(s\)-weight before Parseval. In \(b=m b_1\) each residue of \(dmb_1\) has \(O(1+B_0(d,r/m)/r)\) possible representatives. With \(\#b\ll B_0/m\) on a nonempty dyad and \(B_0/r=X/D\gg N^{-\varepsilon}\) on the active part (use an arbitrarily small tail buffer),
\[
 \sum_{s(r)}|A_{s,h,k}(r)|^2\ll_\varepsilon
          N^\varepsilon\,d/(g^2m)
 \le N^\varepsilon d^2(k,l)/(g^2 k). \tag{13}
\]
The normalized inverse sum \(r^{-1}\sum_s \xi(s/r)A_{s,h,k}e_r(sv)\) has squared norm over \(v\) at most \(O(1/r)\) times (13); at most two signed representatives of each \(s\) occur. Restrict to unit \(v\) and map to \(a=(h/l)\bar v\bmod r_1\), \(r_1=r/l\). This map has at most \(l\) lifts. Different \(h/l\) at fixed \(l\) number \(O(H/l)\); Cauchy and their sum give a factor \(O((H/l)^2)\). Cauchy over \(k\mid lr_1\) **at the same modulus** costs only a divisor count. Since \(r\) is a multiple of \([k,l]\), its reciprocal sum is \(O(1/[k,l])\) on a nonempty dyadic block. The squared norm of the combined coefficient at reduced \(a/r_1\) for this \(l\) is at most
\[
 N^\varepsilon(H/l)^2(d/g)^2 \sum_{k\asymp K}(k,l)^2/k^2. \tag{14}
\]
At each fixed \(l\), the prime progression polynomial in \(n'\) has sample norm \(O_\varepsilon(N^{1+\varepsilon}/t)\), and the lift restores \(t\). The remaining Minkowski sum obeys
\[
 \sum_{l\le 2H}\frac1l\sqrt{\sum_{k\asymp K}(k,l)^2/k^2}
 \ll_\varepsilon \frac{N^\varepsilon}{\sqrt K}
     \sum_{l\le2H}\frac1l\sum_{\substack{e\mid l\\e\le2K}}\sqrt e
 \ll_\varepsilon N^\varepsilon\sqrt{\min(H,K)/K}. \tag{15}
\]
Indeed nonempty multiples of \(e\) contribute \(O(K/e)\) terms, and their reciprocal harmonic sum over \(l\) costs \(O(\log N/e)\). Finally \(Hd/g\ll H_0dN^\varepsilon/g^2\), summable over \(g,d\mid g\) at \(N^\varepsilon\) cost. For retained units \(l=1,(d,r)=1,m=k\); use (14) with no \(l\)-sum. This proves the first estimate inside (11).

**Joint \((s,h)\) product (the \(\sqrt P\) term).** For \(m_*=gm\mid u\), the trivial scalar costs \(O_\varepsilon(N^\varepsilon/m_*)\). On RH repeat the divisor allocation for (7) with \(m_*\) in place of \(g\) and retain \(A\) in place of its lower bound \(U\). This gives
\(\ll_\varepsilon N^\varepsilon/\sqrt{m_* A}\) on a scalar interval with common multiplicative twist. The linear phase \(e_r(-sdu/g)\) on this \(u\)-dyad costs \(O(\sqrt P)\) in single-variable Mellin \(L^1\). This follows by Cauchy with the weight \(1+(\nu/P)^2\) and Plancherel, since one scaled derivative costs \(O(1+P)\) and \(P\gtrsim1\) up to a cutoff buffer. The unconditional scalar bound ignores this phase in absolute value. The two squared estimates are
\[
 |A_{s,h,k}|^2\ll_\varepsilon N^\varepsilon\left(\frac{(k,ld)}{gk}\right)^2,\qquad
 |A_{s,h,k}|^2\ll_\varepsilon N^\varepsilon\,\frac{P(k,ld)}{A g k}
                    \quad(\zeta\text{-RH}).
\]
With \(h=lh_1\) restore the unit \(v\)-lifts by inclusion–exclusion. For a fixed \(j\mid l,\ (j,r_1)=1\), there is a contribution only at \(l/j\mid s\). Writing \(s=(l/j)s_1\), its coefficient at \(e_{r_1}(an')\) is \(\mu(j)/(j r_1)\) times the sum of the scalars with phase \(e_{r_1}(s_1h_1\bar a\bar j)\). This follows by writing the divisible lift \(v=jv_0\) and summing a complete class of \(l/j\) values for \(v_0\). It remains valid for \(r_1=1\). Integer products \(s_1h_1\ne0\) have divisor-many preimages and a given residue has \(O(1+SHj/(l^2r_1))\) products. Finite Parseval, Cauchy over \(k\mid lr_1\) and the sum of \(1/r_1\) for \(k/(k,l)\mid r_1\) bound the squared norm for each \(l,j\) by
\[
 \ll_\varepsilon \frac{N^\varepsilon (P/A) SH}{g j l^2}
       (1+SH/R_0)
       \sum_{k\asymp K}\frac{(k,l)(k,ld)}{k^2}. \tag{16}
\]
Here (16) uses RH and counts \(O(Sj/l)\) nonzero \(s_1\) and \(O(H/l)\) nonzero \(h_1\) on nonempty dyads. Use \((k,ld)\le d(k,l)\) and (15). As \(SHd/g\ll PN^\varepsilon/g^2\) and \(SH/R_0\ll (P/Q)N^\varepsilon\), summing over \(j\mid l,d\mid g,g\) gives the last entry of (11). For retained units there is just \(l=j=1\) and \(m=k\). [AC1, §4, (11)–(13a)](../wave9_1plus1_maass_ridge_extension/THEOREMS.md)

Unconditionally, in (16) replace \((P/A)(k,l)(k,ld)/(gk^2)\) by \((k,l)(k,ld)^2/(g^2k^3)\). Its divisor part is bounded by \(d^2(k,l)^3/k^3\). Grouping multiples of \(e\mid l\) as in (15) gives
\[
 \sum_{l\le2H}\frac1l\sqrt{\sum_{k\asymp K}\frac{(k,l)^3}{k^3}}
 \ll_\varepsilon \frac{N^\varepsilon}{K}
 \sum_{l\le2H}\frac1l\sum_{\substack{e\mid l\\e\le2K}}e
 \ll_\varepsilon N^\varepsilon\frac{\min(H,K)}{K}.
\]
The exterior factor is \(d\sqrt{SH}/g\ll N^\varepsilon\sqrt{Pd}/g^{3/2}\), summable over \(d\mid g,\ g\le G\) with a divisor loss. With retained units the square root of \(\sum_{k\asymp K}k^{-3}\) is \(O(1/K)\). These are the two values of \(J^2\) in the unconditional entry of (11).

**Dirichlet-GRH refinement inside (13).** Before multiplying the residue by \(d\), stratify \((b,r)=J_0\); necessarily \(m\mid J_0\mid r\). Put \(j_0=gJ_0,\ r_2=r/J_0,\ u=j_0 w_0\) with \((w_0,r_2)=1\). Multiplication by \(d\) causes at most \(d\) collisions. In a stratum allocate \(c=(a,j_0)\) so that \(a=ca_1\), \(v'=(j_0/c)v_1\), \(w_0=a_1v_1\). Nonzero Möbius terms have \((a_1,j_0)=1\). Both free factors are units mod \(r_2\). Let \(A'=A/c,\ B'=Bc/j_0\); these lengths are bounded below by a positive constant on nonempty dyads. Separate smooth factors and dyadic product endpoints at polylogarithmic or \(N^\varepsilon\) cost. At **every** character mod \(r_2\), including the principal, the free Möbius sum is \(O_\varepsilon(\sqrt{A'} N^\varepsilon)\) under Dirichlet GRH; the primes of \(j_0\) give finite Euler factors as in (10). The coefficients of \(v_1\) are bounded by \(\log N\); no cancellation or smoothness is required of \(\Lambda((j_0/c)v_1)\). Character Parseval on \(w_0\bmod r_2\) therefore gives unnormalized squared mass
\[
 \ll_\varepsilon N^\varepsilon A'B'(1+B'/r_2)
  = N^\varepsilon\frac X{j_0}\left(1+\frac{Bc}{gr}\right).
\]
This includes \(r_2=1\); the last factor is exactly the possible short-variable alias. Summing over the divisor strata, using \(c\le gJ_0\), and multiplying by \(dr/X^2\) for additive Parseval and normalization replaces the right of (13) by
\[
 \ll_\varepsilon N^\varepsilon d
        \left(\frac{r}{g X m}+\frac1{gA}\right).
 \tag{17}
\]
For retained units the exterior \(d\) can be replaced by 1, since multiplication by \(d\) permutes residues. The first term in (17) repeats (14) with an extra factor \(O(1/H_0)\) up to the buffer. The second gives squared norm
\[
 \ll_\varepsilon N^\varepsilon (H/l)^2 \frac{d}{gA}
                  \sum_{k\asymp K}(k,l)/k.
\]
The last sum is \(O_\varepsilon(N^\varepsilon)\) by expanding divisors of \(l\). Sum \(1/l\) and use \(H\sqrt{d/g}\ll_\varepsilon H_0N^\varepsilon/g\). This proves (12). This use of multiplicative orthogonality is stronger than (10) on some high-level bands. It supplies no global \(1/\sqrt G\) for the left polynomial of §1.

## 5. The explicit power regions

Write \(z_{\rm lev}=\log_N K\), distinct from the free integer \(z\). Ignoring arbitrarily small cutoff buffers, the exact continuous domain used for the unit-edge worst-case calculation is
\[
 0\le\lambda\le\tfrac12,\quad
 v\le\alpha\le\tfrac12+\lambda-v,\quad
 \beta=\tfrac12+\lambda-\alpha,\quad\gamma=\tfrac12-\lambda,\quad
 \lambda\le p\le\tfrac12+\lambda,\quad 0\le z_{\rm lev}\le\tfrac12 .
 \tag{18}
\]
This is the power diagram for the maximum active \(h\)-range. At \(g=N^\theta,d=N^\kappa\) intersect it with the narrower support in §3, with the corresponding shifted lower speed endpoint. After the physical price (9a), intersect the open sector \(\beta>1/2\) at \(g=d=1\) also with \(z_{\rm lev}\le\alpha\) for retained units or \(z_{\rm lev}\le\alpha+\lambda\) for the original expanded levels. For example, \((\alpha,\beta,\gamma)=(1/4,9/16,3/16)\) forbids retained \(z_{\rm lev}=3/8\) at every speed. At \((15/64,33/64,1/4)\), even the expanded level \(z_{\rm lev}=1/2\) is absent. On the closure of the raw long-prime sector the largest excesses over these level cutoffs are \(1/2-v\) and \(1/2-2v\) respectively. Divisibility, squarefreeness and actual nonvanishing still matter at a given \(N\).

Put
\[
 j_*=(z_{\rm lev}-\lambda)_+\text{ for expanded levels},\qquad
 j_*=z_{\rm lev}\text{ for retained units},\qquad (x)_+=\max(x,0),
\]
\[
 T=p+(p-\tfrac12)_+,\qquad
 B_0=\min(2\lambda-j_*,\,T-2j_*),\qquad
 B_\zeta=\min(B_0,\,T+p-\alpha-j_*).
\]
For the named level-band inequalities the exact exponents are
\[
 \begin{aligned}
 E_0&=1+B_0/2,\\
 E_\zeta&=1+B_\zeta/2,\\
 E_D&=\min\{E_\zeta,\ 1+\tfrac12\max(\lambda-j_*,\,2\lambda-\alpha)\}.
 \end{aligned}\tag{19}
\]
The three lines use respectively no zero hypothesis, ordinary RH, and Dirichlet GRH. Geometric recombination does not use a hypothesis on cuspidal forms. For any fixed saving \(\eta'>0\), the exact tests for the upper exponent in (19) to be **strictly below** \(1-\eta'\) are as follows.

* Unconditionally, \(j_*>2\lambda+2\eta'\) or \(2j_*>T+2\eta'\).
* Ordinary RH adds the alternative \(j_*>T+p-\alpha+2\eta'\).
* Dirichlet GRH also suffices if **both** \(j_*>\lambda+2\eta'\) and \(\alpha>2\lambda+2\eta'\).

Equality on a frontier gives only the boundary exponent, subject to \(N^\varepsilon\). The complement of these tests in each piece of (18) is the unpriced region **for that estimate**. Recombination supplies exponent one on the boxes specified in §3. An estimate for a whole box does not individually bound its signed subbands.

At \(\gamma=1/2\) these formulas give \(E_0=1-z_{\rm lev}/2+\min(0,p-z_{\rm lev})/2\) and \(E_\zeta=1-z_{\rm lev}/2+\min(0,p-z_{\rm lev},2p-\alpha)/2\). The familiar sufficient condition \(K\ge N^{2\eta'}\) applies at every speed on this edge, up to epsilon margins. If \(K>P\), the second unconditional estimate in (11) is stronger. For instance \(p=1/8,\ z_{\rm lev}=3/8\) gives \(E_0=11/16\). At \(\gamma<1/2\) there are \(N^{1/2-\gamma+o(1)}\) possible nonzero \(h\), and (19) gives the multi-frequency price. This computation preserves the collisions of the original expanded levels. At level one there is no \(\sqrt K\) price to exploit. The strict all-level scalar window is \(p<\alpha/2\), since \(\alpha<1\) and \(p<1/2\) throughout this window. It can intersect the permitted speeds only if
\[
             \alpha+2\beta<1 .
\]
In particular this direct scalar argument does not remove a long Mangoldt factor \(\beta>1/2\). Even \(\alpha>1/2\) can enter that window only if \(\alpha<1-2v\). The exactly closed-window maxima of \(\alpha,\beta\) are \(1-2v,\ 1/2-v/2\). The latter refers to optimizing \(\beta\) independently.

With \(v=15/64\), the point \((\alpha,\beta,\gamma,p,z_{\rm lev})=(33/64,15/64,1/4,1/4,0)\) has \(E_\zeta=127/128\). It lies well above the uniform AC1 frontier \(15/128\). At the same factor lengths but \(p=5/8,\ z_{\rm lev}=3/8\), (12) gives \(127/128\) for the regrouped retained-unit band under Dirichlet GRH. The expanded band has a different estimate there. At \((1/4,1/4,1/2,1/2,0)\) all three bounds equal one with either level convention. This is a concrete point remaining at exponent one in the recombined unit problem; it supplies no lower bound for a signed Goldbach error. Neither an optimal exponent among all methods nor an intrinsically irreducible arithmetic polytope is known from these computations.

For orientation, AB1's low cut is \(|s|db/Q\le N^{1/256}\) with \(g\le N^{1/256}\), not an equality between this expression and \(P=|s|du/D\) at arbitrary \(g,D\). AB1 obtains \(231/256+\varepsilon\) for the stated concrete parameters. AC1's ordinary-RH geometric proof saves at \(p<v/2\); its spectral proof uses ordinary RH plus GRH for the standard \(L\)-functions of the contributing primitive cuspidal \(GL(2)\) Maaß newforms (levels dividing the squarefree trace level, trivial nebentypus). Its continuous spectrum is treated separately because it can have a pole. Ordinary RH means all nontrivial zeros of \(\zeta\) have real part \(1/2\); Dirichlet GRH imposes this on every primitive Dirichlet \(L\)-function used, including conductor one. The cuspidal hypothesis is separate from Dirichlet GRH. In (19) adding cuspidal GRH to ordinary RH retains the geometric \(E_\zeta\) bound, and adding it to Dirichlet GRH retains \(E_D\). No zero-free half-plane of fixed width is assumed unconditionally. [AB1, §§1–3](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md) · [AC1, §§3–4](../wave9_1plus1_maass_ridge_extension/THEOREMS.md) · [Pascadi, Proposition E and Lemma H, with the regular-spectrum \(K^2+\mu(\mathfrak a)N^{1+\varepsilon}\) squared sieve](https://arxiv.org/html/2404.04239v3#S3)

## 6. Effective all-even implication

Let \(I_w=\int w(x)w(1-x)\,dx\), let \(0\le w\le W\), and let \(C_2\) be the twin-prime product. The finite representation on the left is \(R_\Lambda(N)=\sum_{m+n=N}\Lambda(m)w(m/N)\Lambda(n)w(n/N)\). Removing all representations with a proper prime power as either endpoint costs at most \(C_{\rm pp}=2W^2\lfloor\sqrt N\rfloor\log^2 N\). For even \(N\) the singular series is at least \(2C_2\). Write \(R_{\rm upper}\) for the signed sum of the remaining active upper-speed rows after restoring every retained level. If separately bounded whole level bands have been selected, include their prices in the lower-row price and leave their exact complement in \(R_{\rm upper}\). Define
\[
 V_N=2C_2NI_w+R_{\rm upper}
 -\bigl(C_{\rm pp}+c_{\rm pole}+2c_{\rm mixed}+c_{\rm double}
 +c_{\rm local}+c_{\rm I}+c_{\rm short}+c_{\rm zero}
 +c_{\rm lower}+c_{\rm trunc}\bigr).
\]
The pole price is the one-sided error in the full pole evaluation. The next three prices bound the mixed zero, double zero and local terms on the small-modulus side. The Type I price is for Type I **minus the critical pole**. The short, completion-zero and lower prices bound disjoint small-gcd sectors, and the truncation price bounds the error matching the physical active part to the completed rows. Matching is required on the original factor selectors, including their support and thresholds. A full-speed window or a retained-unit band may only be priced by a bound valid for that same sum. In particular (4) must not cause a second subtraction of the critical pole. The entire \(r=1\) contribution is already in the physical tail.

For the long-prime contraction of §3 one can use only prime \(v'\) in the completed rows. Then the matching remainder contains the entire active small-gcd contribution of the proper powers; (9a) prices that contribution once before frequency selection. The other two physical sectors keep their own original masks.

With these effective inputs the finite identity and inequalities prove
\[
          R_\Lambda(N)-C_{\rm pp}\ \ge\ V_N+\mathcal R_{>G}(N).
          \tag{20}
\]
Thus it suffices that the right side be strictly positive at each even \(N>4\cdot10^{18}\). One may split off the right principal projection, or under Dirichlet GRH the known conductor range, before testing the remaining signed error. The physical strip of §1 is an alternative decomposition of the same error; overlapping projections and strips must be kept disjoint when adding prices.

A second sufficient condition prices the tail directly from the original kernel at the given target. Keep the signed three-factor coefficient \(C^{>G}_{q,m}=\sum_{av'z=m,\ a,v'>U,\,(av',q)>G}\mu(a)\Lambda(v')\). With \(\delta_{q,N}\) the normalized Ramanujan delta summand and \(\psi_q\) the small-modulus weight of the finite physical partition, put
\[
 P_n=\Lambda(n)w(n/N),\quad
 T_n=\sum_{q,m}(1-\psi_q)\,C^{>G}_{q,m}\,w(m/N)\,
                    \delta_{q,N}(|m+n-N|),\qquad
 E_N=\left(\sum_nP_n^2\right)\left(\sum_nT_n^2\right).
\]
Finite Cauchy gives \(\mathcal R_{>G}(N)^2=(\sum_nP_nT_n)^2\le E_N\). The two explicit tests \(V_N>0,\ E_N<V_N^2\) therefore imply (20) is strictly positive. This computes a sufficient condition without an unspecified allowance for the full tail. A bound that makes either test pass for every remaining target is open here. The squared radius is in the physical \(n\)-coordinate and differs from the false fraction-sample estimate (3).

The two all-even Lean theorems combine either large-target test with the finite premise for \(4\le N\le4\cdot10^{18}\). The conclusion is \(\exists p_1,p_2,\ p_1,p_2\text{ prime},\ 2\le p_1,\ 2\le p_2,\ p_1+p_2=N\). The published finite computation supplies historical evidence for this premise; the package does not replay its computation. None of the zero hypotheses in §5 supplies the outstanding effective all-target margin. [Oliveira e Silva, Herzog and Pardi, *Empirical verification of the even Goldbach conjecture and computation of prime gaps up to \(4\cdot10^{18}\)*](https://sweet.ua.pt/tos/bib/4.12.html)

## 7. Proof and verification scope

The standalone Lean package proves the exact unit fiber, prime-modulus support and phase constancy for the physical coefficient, finite transposed Gram/Bessel and Cauchy inequalities, divisor and frequency partitions, integer-mesh window comparisons, and both implications in §6. For (1) the finite Bessel interface takes the row and column sums of a Gram majorant. In complex Fourier coordinates the Gram entry is the Dirichlet kernel at the difference of the two samples. Separation by \(\Delta\) bounds each absolute row sum by \(O(L+\Delta^{-1}\log(2M))\) for coefficient length \(L\) and \(M\) samples, by ordering the distances around the circle and summing reciprocals. Realification uses two coordinates per sample and changes only an absolute constant. The sharp separation theorem, the prime number theorem used in (2)–(3), the smooth transforms and the analytic error bounds in §§1–5 are mathematical arguments in this document. [Lean package and verification commands](../../lean/TopEdgeAdditiveDuality1Plus1/README.md)

The standard-library Python lab reconstructs the literal smoothed top block at \(N=256,448,512,1024\) in independent physical and Fourier coordinates. At \(N=1024\) the continuous \(h=0\) is \(5.83806429\), the other \(r=1\) modes give \(1.44271302\), and \(s=0\) at \(r>1\) gives \(-2.82469766\); restoring the remaining frequencies and centered Type I gives \(25.11336961\). Across the four targets the maximum completion reconstruction error per modulus was \(5.33\cdot10^{-15}\). The lab also checks the shifted identity (9), the proper-power and fixed-product sieve inequalities, targetwise Cauchy bounds, prime-modulus collapse on five additional scales, all 45,150 unit fibers for \(q\le300\), and the principal coefficients in (8). The long-prime guards passed on 21,944 retained and 216,306 expanded rows. Exact rational optimization evaluated the six envelopes on the union of 183 feasible arrangement vertices. The Fourier integrals in the finite test use smooth periodic quadrature. Run the following from the workspace root to reproduce the stored results. [Verification program](topedge_duality_lab.py) · [Recorded results](results.json)

~~~sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 tracks/wave10_1plus1_topedge_duality/topedge_duality_lab.py --verify
~~~
