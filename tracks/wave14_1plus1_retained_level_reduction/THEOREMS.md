# AH1 · Retained levels and target mean squares for two genuine primes

At the cut \(\beta_*=3/8\), the maximum of the AD2 Dirichlet-GRH **single-speed-band upper exponent** drops from \(177/128\) to \(21/16\). The complete fast high-level sum satisfies a stronger result. At every retained divisor \(k>1\), Fourier inversion in the completion variable annihilates the sum over **all** speeds. Thus the fast tail is the negative of its own zero and slow terms, up to the rapidly small spectral complement. For \(v=15/64,\ \rho=\sigma=1/256,\ p_*=7/64\), this proves
\[
 |R_{\ge}^{\rm ret}(N)|\ll_\varepsilon N^{87/128+\varepsilon},\qquad
 \sum_{\substack{Y\le N\le 2Y\\2\mid N}}|R_{\ge}^{\rm ret}(N)|^2
      \ll_\varepsilon Y^{47/32+\varepsilon}.
 \tag{1}
\]
Both estimates in (1) are unconditional. A fixed linear threshold has **zero** high-level failures for sufficiently large \(Y\). Under Dirichlet GRH, the low-level second moment is \(O_\varepsilon(Y^{5/2+\varepsilon})\). A one-sided pointwise margin for the low ridge then suffices for binary Goldbach; the remaining exceptional-count estimate for two primes is \(O_\varepsilon(Y^{1/2+\varepsilon})\). The low-ridge pointwise margin remains open.

## 1. Physical normalization and the two level divisors

Use the supplied AF2 pole transfer, AD2 level estimates, AB1 trace transforms and AC1 speed projection. These names and equation numbers identify the input calculations in the assignment. In particular we import the **physical** estimates preceding AF2 (10), including its unweighted mixed-term estimate. We give the proofs of the changed estimates below.

Let \(N\) be even, \(Q=\sqrt N,\ L=\log(2N)\). Fix real \(0\le w\le W\), smooth with compact support inside \((3/8,5/8)\), \(w(1/2)>0\). Write
\[
 R_\Lambda(N)=\sum_{m+n=N}\Lambda(m)\Lambda(n)w(m/N)w(n/N),\quad
 M(N)=I_w\mathfrak S(N)N,\quad I_w=\int w(x)w(1-x)\,dx.
\]
Here \(\mathfrak S(N)=2C_2\prod_{p\mid N,p>2}(p-1)/(p-2)\), with \(C_2=\prod_{p>2}(1-1/(p-1)^2)>0\). In particular \(M(N)\ge c_w N\), \(c_w=2C_2I_w>0\). The modulus partition above \(Q/L^4\) is smooth, with \(q\asymp D\le O(Q),\ q\le Q\); use AF2's collar for a sharp lower endpoint. Its delta kernel is denoted by \(\mathcal H(q/Q,(m+n-N)/N)\), and its normalization by \(c_*/N\). On the critical blocks each fixed scaled derivative of the compact endpoint and modulus tests costs a fixed power of \(L\). The classical delta-symbol construction provides this normalization. [Heath-Brown, *A new form of the circle method*](https://ora.ox.ac.uk/objects/uuid%3Abbd3c62f-f010-44b5-8be5-87e903fb0084)

Put \(U=V=\lfloor N^v\rfloor,\ 0<\rho<v<1/4,\ G=N^\rho,\ \sigma=1/256,\ \rho+\sigma<p_*<v/2\). Keep \(0<\beta_*<1/2\). The physical allocation sends \(g=(u,q)>G\) to the centered tail, strips proper prime powers from the remaining multiplier, and prices the short interval \(b=u/g\le 2Q N^{-\xi_0}\) for fixed \(\xi_0>0\) by Poisson decay before projecting the active polynomial. Thus \(u=ap_0,\ a>U,\ p_0>V\) prime, with coefficient \(\mu(a)\log p_0\). Write \(\alpha_u\) for the sum of these coefficients, with the indicated factor dyads as needed. Divisor bounds give \(|\alpha_u|\ll N^\varepsilon\). The free physical integer is \(z_f\) in \(m=uz_f\). In a completed trace write \(q=gr,\ d\mid g,\ t=g/d,\ t\mid N-n,\ n'=(N-n)/t,\ T=hn'\). Here \(g\mid u,\ r>1\). At an opened level \(g\) is a candidate divisor. The smooth Poisson weight is
\[
 V_{u,g}(r,h,n)=\int w(y)\mathcal H(gr/Q,y+n/N-1)e(-Nhy/(ur))\,dy,
 \qquad e(x)=\exp(2\pi i x).
\]
Fix a real even \(\xi\in C_c^\infty((-1,1))\) with \(\sum_{j\in\mathbb Z}\xi(x+j)=1\). The common \(s\)-factor in the trace is
\[
 \xi(s/r)e_r(-sdb)S(s,T;r)/r,\qquad
 S(s,T;r)=\sum_{v_0\bmod r}^{*}e_r(sv_0+T\bar v_0).
 \tag{2}
\]
The exterior factors are \(c_*\mu(d)t\,\alpha_u/u,\ \Lambda(n)w(n/N),\ V_{u,g}\) and the smooth modulus weight. The \(s=0\) value in (2) is valid because \(\xi(0)=1\). Unit \(h\) excludes \(h=0\) for \(r>1\).

For every individual tuple the following integer identity holds:
\[
 \underbrace{\sum_{k\mid(r,|h|db)}\mu(k)}_{\rm expanded}
 ={\bf1}_{(|h|db,r)=1}
 =\underbrace{{\bf1}_{(hd,r)=1}\sum_{k\mid(r,b)}\mu(k)}_{\rm retained}.
 \tag{3}
\]
Indeed each distinct common prime supplies a factor \(1-1\) in the divisor sum. Multiplication by any common weight and summation proves the finite trace identity, including separate zero, slow and fast masks. The smooth \(h\)-tail converges absolutely and can be restored in (3). At \(N=64,\ q=r=7,\ a=3,\ p_0=5,\ n=31,\ h=7,\ s=3,\ g=d=1\), \(7\mid T\), so \(S=\sum_{v_0=1}^6e_7(3v_0)=-1\). The expanded \(k=1,7\) coefficients are \(-1,+1\). Both retained coefficients vanish. The per-band identities must retain the choice of grouping.

The index \(k\) below always denotes the *outer retained divisor*. A usual Kuznetsov formula sums over unrestricted multiples of its congruence level. To apply it, first discard \((k,hd)>1\), then open the external mask by \(\sum_{\ell\mid(hd,r)}\mu(\ell)\). Its trace has congruence level \([k,\ell]=k\ell\). The spectral packet at outer label \(k\) includes all these signed traces. Bounding it as a single unweighted \(\Gamma_0(k)\) spectrum would lose the modulus restriction. The fast stationary equations depend on \(P=|s|du/D,\ Z=4\pi g\sqrt{|sT|}/D,\ y=D/(gr)\), with padded window \(1/4\le 2|\tau|/A_\pm\le4\), \(A_\pm^2=(2\pi P)^2\mp Z^2\) for \(sT\gtrless0\), respectively. On the fast side \(Z^2/P\ll N^{o(1)}Q/D\) and \(P>N^{p_*}\). Thus \(Z/P\) is power-small. In the real Bessel integrals the phases are \(y(\pm Z\cosh v-2\pi P)\pm2|\tau|v\) or their \(\sinh v\) counterparts. The stationary equations give exactly \(2|\tau|=y A_\pm\). AB1's off-window integrations by parts apply without changing the test when \(\ell\) is introduced. The \(y\)-derivative of the holomorphic phase has magnitude \(\gg P\); the exceptional transform is rapidly small as in AB1. Only polynomially many exterior indices, divisor-many \(\ell\) per tuple, levels \(k\ell\le Q/g\), and polynomial spectral masses on shells occur. Arbitrarily many integrations pay all these costs, with the remote spectral shells summed using the Bessel differential equation. This transfers the rapid remainder to each selected outer band. Real cuspidal **and** Eisenstein stationary terms are included. [Pascadi, §3, Kuznetsov formulas and spectral large sieves](https://arxiv.org/abs/2404.04239)

Here “unconditional” uses no zero hypothesis. Ordinary RH places all nontrivial zeros of \(\zeta(s)\) on \(\Re s=1/2\). Dirichlet GRH places all nontrivial zeros of every primitive Dirichlet \(L(s,\chi)\), including conductor one, on that line. Induced characters are treated by deleting their finite Euler factors. A cuspidal GL(2)-GRH would assert the critical-line property for the standard \(L(s,f)\) of the primitive cuspidal Maaß forms in the trace. We do not use that hypothesis. The unconditional Kim–Sarnak bound \(|\Im\tau_f|\le 7/64\) for exceptional congruence eigenvalues in the normalization \(1/4+\tau_f^2\) suffices for the quoted transform tail; it is a spectral-parameter bound. [Pascadi, Theorem C](https://arxiv.org/abs/2404.04239)

## 2. The Fourier identity specific to a complete fast tail

**Nonunit completion lemma.** For any \(r\ge1\) and any integers \(x,T\),
\[
 {1\over r}\sum_{s\in\mathbb Z}\xi(s/r)e_r(-sx)S(s,T;r)
 =
 \begin{cases} e_r(T\bar x),&(x,r)=1,\\ 0,&(x,r)>1.\end{cases}
 \tag{4}
\]
Collect representatives of each \(s\bmod r\) using the periodization of \(\xi\). The remaining inner sum over \(s\bmod r\) is \(r{\bf1}_{v_0=x\bmod r}\). Only unit \(v_0\) occur. This proof also works at \(T=0\bmod r\).

Take \(x=db\). As soon as \(k>1,\ k\mid b,\ k\mid r\), there is no unit lift of \(db\). At fixed \(r,g,d,u,h,n,k\), the full expression (4) vanishes **before** summing \(h\), taking absolute values, or applying a sieve. Let \(\mathcal K\) be any collection of such retained levels independent of \(s\), for example \(K\le k<2K\) with \(k>1\), or \(k\ge N^{\beta_*}\). Define \(Z_{\mathcal K}\) at \(s=0\), \(B_{\mathcal K}\) at \(s\ne0\) in the union of \(|s|db/Q\le N^\sigma\) and \(P\le N^{p_*}\), and \(F_{\mathcal K}\) on its complementary speeds. These denote complete **geometric** sums with the same other selectors. Equation (4) gives
\[
 F_{\mathcal K}=-Z_{\mathcal K}-B_{\mathcal K},\qquad
 R_{\mathcal K}^{\rm ret}=-Z_{\mathcal K}-B_{\mathcal K}
                          +O_A(N^{-A})\quad(A>0).
 \tag{5}
\]
The second equality replaces the fast geometric sum by its stationary spectrum. Both signs of \(s\), the representatives near the ends of the periodizer, and **all** complementary speeds, including \(P>Q\), enter (5). A single interior speed dyad generally has a nonzero incomplete transform.

There is a different operation one can perform before Poisson. Opening \((b,r)=1\) on the physical polynomial gives genuine summands supported on \(k\mid b,r\), with phase \(e_{q}(a_0uz_f)\). In such a summand a primitive numerator has Poisson class \(h\equiv\pm a_0 b\bmod r\), so \(k\mid h\). For \(k>1\) this class is **incompatible** with the retained external mask \((h,r)=1\). For example \(q=4,\ g=1,\ k=b=2,\ a_0=1,\ z_f=1\) gives physical phase \(-1\), while (4) vanishes at \(x=2,\ r=4\). Both orders agree after all levels are restored. Section 5 computes the energy for the physical polynomial; Section 6 bounds the actual retained ridge.

## 3. Zero speed, slow speed and the pointwise high tail

A multiplier dyad has \(u\asymp X,\ a\asymp A,\ |s|\asymp S,\ |h|\asymp H,\ H_0=\max(1,X/Q)\). Repeated integration by parts in the Poisson weight allows
\[
 H\ll N^\varepsilon XD/(gN),\qquad SH\ll N^\varepsilon P/(gd),\qquad
 SH/(D/g)\ll N^\varepsilon P/Q.
 \tag{6}
\]
Every buffer here can be made arbitrarily small before the final exponent is fixed. Dyadic counts and fixed powers of \(L\) go into \(N^\varepsilon\). In particular \(P=g(Q/D)|s|db/Q\) puts the entire old slow cut inside the speed cut eventually, since \(\rho+\sigma<p_*\). We use the disjoint union at finite \(N\).

For a nonempty interval \(u\asymp X,\ m\mid u\), the absolute scalar bound for \(\sum\alpha_u/u\) is \(O_\varepsilon(N^\varepsilon/m)\). On ordinary RH its signed bound, also with a common multiplicative twist of polynomial height, is \(O_\varepsilon(N^\varepsilon/\sqrt{mA})\). To see the latter, set \(c=(a,m),\ a=ca_1,\ m/c\mid p_0\). On the support of \(\mu(a)\), \((a_1,m)=1\) and \(\mu(a)=\mu(c)\mu(a_1)\). Fixing \(p_0\) leaves an interval of length scale \(A/c\); the reciprocal zeta series with the primes of \(m\) removed gives \(O_\varepsilon(N^\varepsilon\sqrt{A/c})\) for its twisted Möbius sum. Shift half-integer Perron to \(1/2+\eta\) using \(1/\zeta(\sigma+it)\ll_{\eta,\eta'}(2+|t|)^{\eta'}\) there and a contour of fixed polynomial height. The finite Euler correction costs \(m^{o(1)}\); choosing the interior exponents small absorbs height losses. Multiply by \(1/X\), allow \(O((X/A)c/m)\) choices for \(p_0\) on a nonempty dyad, and sum over \(c\mid m\). Partial summation admits smooth amplitudes of bounded scaled variation. This is the AB1 scalar argument on the actual prime selector. [Carneiro–Chandee, bounds for \(\zeta\) in the critical strip](https://arxiv.org/abs/1008.4970)

**Zero speed.** In (2), \(S(0,hn';r)=c_r(n')\) since \(h\) is a unit. Put \(\lambda_0=N/(ur)\), \(f(y)=w(y)\mathcal H(gr/Q,y+n/N-1)\). Signed summation over \(h\) gives
\[
 \sum_{(h,r)=1}\widehat f(\lambda_0h)
 =\sum_{j\mid r}{\mu(j)\over j\lambda_0}
                       \sum_{v\in\mathbb Z}f(v/(j\lambda_0)).
\]
For sufficiently small \(j\lambda_0\) the inner sum is empty. Otherwise its number of terms is \(O(j\lambda_0)\). The result and each needed fixed scaled derivative in the smooth external variables are \(O_\varepsilon(N^\varepsilon)\), including the scaled \(u\)-derivative. The divisor formula for \(c_r\) gives \(\sum_{n:t\mid N-n}|\Lambda(n)c_r(n')|\ll_\varepsilon (N/t)N^\varepsilon\) since \(r\ll N/t\). At fixed \(g,d,k\) the modulus reciprocal sum over \(k\mid r,\ r\asymp D/g\) is \(O(1/k)\), including a nonempty last partial block. Apply the scalar estimates with \(m=gk\) at each \(n,r\), then sum \(g,d,k\). For a band or tail with \(k\ge K\ge1\) this gives
\[
 |Z_{\mathcal K}|\ll_\varepsilon N^{1+\varepsilon}
 \begin{cases}K^{-1}&\text{unconditionally},\\
 \min(K^{-1},\sqrt{G/(UK)})&\text{on ordinary RH}.
 \end{cases} \tag{7}
\]
Indeed the absolute sum is \(\sum_{g\le G}\tau(g)/g\,\sum_{k\ge K}k^{-2}\). The signed estimate replaces this by \(U^{-1/2}\sum_{g\le G}\tau(g)/\sqrt g\,\sum_{k\ge K}k^{-3/2}\). This also proves the all-level AF2 price at \(K=1\).

**Nonzero speed.** Here is the retained proof of the band inequalities. Define \(L_P=\sqrt{P(1+P/Q)}\). For \(k\asymp K\) use the \(u\)-scalar
\[
 A_{s,h,k}(r)=\sum_{gk\mid u}{\alpha_u\over u}\,W(u,r,h)e_r(-sdu/g)
\]
on the fixed dyads; separated smooth factors and sign selectors are understood. The right endpoint depends on \(n'\). Its common reduced samples for fixed \(N,t\) have \(\ell^2\)-norm \(O_\varepsilon((N/t)N^\varepsilon)\) by the primal additive large sieve on a polynomial of length \(O(N/t)\), squared coefficients \(O_\varepsilon((N/t)N^\varepsilon)\), denominators \(\ll D/g\), \((D/g)^2\ll N/t\). The exterior lift restores \(t\). Use \(a_1=h\bar v_0\bmod r\), a unit, so the remaining phase in the coefficient at \(a_1/r\) is \(e_r(sh\bar a_1)\). Fixed scaled derivatives of \(V\) on a critical block are polylogarithmic after absorbing an arbitrarily small Poisson buffer. Smooth separation in \(n\) therefore preserves these estimates. A sharp product cut in \(sdu\) is separated at a half-integer by truncated Perron; \(|s|\) and \(u\) then have separate twists of polynomial height. This costs logarithms and preserves Parseval and the twisted scalar bound.

* For fixed \(h,r\), Parseval on the inverse \(s\)-sum costs \(O(1/r)\sum_{s(r)}|A_{s,h,k}|^2\), allowing at most two signed representatives per residue. Since \(d\) is a unit, each occupied residue of \(db\) contains \(O(1+X/D)\) representatives of \(k\mid b\) and there are \(O(X/(gk))\) multipliers. Additive Parseval gives \(\sum_s|A_{s,h,k}|^2\ll_\varepsilon N^\varepsilon/(g^2 k)\) on the active range \(D/X\ll N^\varepsilon\). Cauchy over \(k\mid r\) at the same \(r\) costs \(\tau(r)\). Summation of \(1/r\) for each \(k\) costs \(O(1/k)\). Taking the norm, summing \(O(H)\) possible \(h\)'s, and using (6) gives \(O_\varepsilon(N^{1+\varepsilon}H_0/\sqrt K)\) after summing \(g,d\).
* Alternatively, group the nonzero products \(sh\) in the inverse-unit phase. Each residue has \(O(1+SH/(D/g))\) possible integer products, each with \(N^{o(1)}\) factorizations. Parseval, Cauchy over the divisors of the same modulus and the \(1/r\)-sum bound the **squared** coefficient norm at fixed \(g,d\) by
  \[
   N^\varepsilon SH(1+SH/(D/g))
       \sum_{k\asymp K} k^{-1}\sup_{r,s,h}|A_{s,h,k}(r)|^2 .
  \]
  The absolute scalar costs \(N^\varepsilon/(gk)\). On RH, single-variable Mellin separation of the phase in \(u/X\) costs \(O(\sqrt{1+P})\) by Plancherel and weighted Cauchy with one derivative. Use the signed scalar with \(m=gk\). On active nonzero dyads \(P\gg N^{-o(1)}\). The respective sums in \(k\) cost \(O_\varepsilon(N^\varepsilon/(g^2K^2))\) and \(O_\varepsilon(N^\varepsilon P/(gAK))\). Insert (6), take square roots and pair with the right endpoint. The remaining weights are bounded by \(g^{-3/2}d^{-1/2}\) and \(g^{-1}d^{-1/2}\), respectively.
* With Dirichlet GRH, refine the first Parseval estimate by stratifying \(j=(b,r)\), so \(k\mid j\mid r\). Write \(m=gj,\ r_2=r/j,\ c=(a,m)\). The reduced product is \((a/c)(p_0c/m)\bmod r_2\) on units. Character Parseval on this product gives unnormalized squared residue mass \(\ll_\varepsilon N^\varepsilon (X/m)(1+Bc/(gr))\), \(B\asymp X/A\). In detail the twisted free Möbius sum has norm \(O_\varepsilon(N^\varepsilon\sqrt{A/c})\) at each character, including the principal, by the same Perron argument for the reciprocal primitive Dirichlet \(L\)-function. For fixed \(\eta>0\) its reciprocal on \(\Re s\ge1/2+\eta\) is conductor-height to the power \(o(1)\) under GRH. The other factor has length \(B'=Bc/m\), bounded divisor weights, and unnormalized character second moment \(\ll_\varepsilon\varphi(r_2)N^\varepsilon B'(1+B'/r_2)\) by counting equal residue classes. This includes \(r_2=1\). The prime selection and cutoff on \(a\) are preserved. Multiplying by \(r/X^2\) for additive Parseval, using \(c\le gj,\ j\ge k\) and Cauchy over divisor strata gives \(N^\varepsilon(r/(gXk)+1/(gA))\). In the first bullet the two terms contribute \(O_\varepsilon(N^{1+\varepsilon}(\sqrt{H_0/K}+H_0/\sqrt A))\), using \(H\ll N^\varepsilon H_0/g\) and \(D/X\ll N^\varepsilon/H_0\). [Conditional critical-strip bounds for primitive Dirichlet \(L\)-functions](https://link.springer.com/article/10.1007/s00009-023-02289-2)

Thus AD2 (11)–(12) for a single retained speed band have factors, after \(N^{1+\varepsilon}\),
\[
 \min\{H_0/\sqrt K,L_P/K\};\quad
 L_P\sqrt{P/A}/\sqrt K\ \text{also on ordinary RH};\quad
 \sqrt{H_0/K}+H_0/\sqrt A\ \text{also on Dirichlet GRH}.
 \tag{8}
\]
The \(K^{-1/2}\) factor has no loss from \(H_0\), since \((h,r)=1\) made the inverse a permutation. The expanded grouping has additional nonunit \(h\)-fibers. The sharp \(u\)- and prime selectors here are the same ones as in the geometric rows. [Montgomery–Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

For the old AB1 cut, \(P\ll N^{\rho+\sigma}L^4\). The retained **high** portion saves at least \(\beta_*-(\rho+\sigma)/2\) unconditionally. The **low** portion on RH costs \(O_\varepsilon(N^{1-v/2+\rho+\sigma+\varepsilon})\) by (8), summing \(K^{-1/2}\) over dyads. These imply the two original AB1 prices with their respective hypotheses. Alternatively the whole old row equals its expanded sum by (3). For the remaining slow speeds apply the RH geometric estimate in (8) with \(A\gg U\); the per-level AC1 proof corresponds to keeping one \(k\) before the divisor Cauchy. This gives \(O_\varepsilon(N^{1-v/2+p_*+\varepsilon})\) over **all** levels. On a tail \(k\ge K\) its unconditional price is \(O_\varepsilon(N^{1+\varepsilon}N^{p_*/2}/K)\); sum the dyadic geometric series. In particular (5) and (7) prove
\[
 |R^{\rm ret}_{\mathcal K}|\ll_\varepsilon
 N^{1+\varepsilon}\frac{1+N^{p_*/2}}{K}
 \quad(\mathcal K\subset[K,\infty),\ \min\mathcal K>1),
 \tag{9}
\]
for a full complementary-speed projection on a band or tail. The same argument on ordinary RH gives the additional bound \(O_\varepsilon(N^{1+\varepsilon}(\sqrt{G/U}+N^{p_*}/\sqrt U)/\sqrt K)\). In particular one could group **every** retained \(k\ge2\) in this RH error and keep only the \(k=1\) fast ridge as the analytic premise. That label still contains the external unit restriction and its auxiliary congruence levels.

## 4. Long primes and the exact single-band corner

At the finite integer level, \(gk\mid ap_0\) and \(gk\mid q\). If \((p_0,q)=1\), Euclid's lemma gives \(gk\mid a\). In particular this holds at \(p_0>q\). Thus **every summand is absent** if \(p_0>q\) and \(gk>a\). No cancellation is used.

Use the closed exponent diagram with \(X=N^{\alpha+\beta}\), \(p_0\asymp N^\beta,\ z_f\asymp N^\gamma,\ \lambda=1/2-\gamma,\ K=N^z,\ P=N^p\). Here \(z=z_\ell,\ p=p_s\), and \(\theta,\nu\) are the exponents of \(g,d\). The domain at maximum active \(h\)-range is
\[
 \begin{gathered}
 0\le\nu\le\theta\le\rho,\quad \theta\le\lambda\le1/2,\quad
 \gamma=1/2-\lambda,\quad \alpha+\beta=1/2+\lambda,\quad \alpha,\beta\ge v,\\
 \lambda+\nu\le p\le\lambda+\nu+1/2-\theta,\quad
 \beta_*\le z\le1/2-\theta,\qquad
 \beta>1/2\ \Longrightarrow\ z+\theta\le\alpha .
 \end{gathered} \tag{10}
\]
Constants and arbitrarily small truncation buffers apply on equality faces. Exact integer emptiness uses \(p_0>q,\ gk>a\); fixed strict exponent gaps imply it eventually. In particular AF2 (15) has \(\alpha=v<\beta_*,\ \beta=1-v>1/2,\ z=(\beta_*+1/2)/2\). It is absent whenever \(\beta_*>v\).

Set \(T_p=p+(p-1/2)_+\). The exponents from (8) are
\[
 \begin{split}
 E_0 &=1+\tfrac12\min(2\lambda-z,T_p-2z),\\
 E_\zeta &=\min(E_0,1+(T_p+p-\alpha-z)/2),\\
 E_D &=\min(E_\zeta,1+\tfrac12\max(\lambda-z,2\lambda-\alpha)).
 \end{split}\tag{11}
\]
These follow by substituting \(J=K^{-1/2}\), including when \(K\le H_0\). For \(z>1/4\), \(p<z+1/4\) implies \(T_p<2z\), so each such fixed-speed box has an unconditional power saving. Indeed if \(p\le1/2\) then \(T_p=p\le1/2<2z\); above \(1/2\), \(T_p=2p-1/2\). Uniformly at \(z\ge\beta_*>1/4,\ p\le z+1/4-\eta\), one may take \(\delta=\min(\beta_*-1/4,\eta)>0\) in \(N^{1-\delta+\varepsilon}\). This gives the whole prefix through \(N^{5/8-\eta}\) for the chosen cut. The condition \(\beta_*>v\) alone kills the old witness; the exact speed frontier from this branch for \(z\le1/4\) is \(p<2z\). For example \(z=31/128,\ p=125/256,\ \lambda=1/4,\ \alpha=\beta=3/8\) has \(2z<p<z+1/4\) and \(E_0>1\). This distinction matters for cuts between \(v\) and \(1/4\).

For \(z>1/4\), the exact closed region \(E_D\ge1\) of (11) is (10) intersected with
\[
 z\le2\lambda,\qquad p\ge z+1/4,\qquad
 \alpha+z\le3p-1/2,\qquad (z\le\lambda\ \text{or}\ \alpha\le2\lambda).
 \tag{12}
\]
Each of the three entries in the minimum must reach one. The second inequality forces \(p>1/2\), which yields the third inequality from the ordinary-RH branch. At \(\beta_*=3/8\), \(3p-1/2-z\ge2z+1/4\ge1\) throughout the first speed condition, while \(\alpha\le1-v<1\). Thus the third inequality is redundant there. This is a corner for the specified individual dyad estimates. If the proof sums priced individual dyads, remove only \(E_D\le1-\delta\) at one fixed \(\delta>0\). The complement is the corresponding enlarged corner. An unspecified strict gap depending on the dyad can tend to zero with \(N\).

**Sharp envelope optimization.** Fix \(v<\beta_*<1/2\). For every box in (10),
\[
  E_D\le1+(2\lambda-z)/2\le 1+(1-\beta_*)/2.
\]
The dual slack of the last inequality is \(2(1/2-\lambda)+(z-\beta_*)\), before division by two. For the matching primal point take
\[
  \theta=\nu=\gamma=0,\quad
  \lambda=1/2,\quad z=\alpha=\beta_*,\quad \beta=1-\beta_*,\quad
  p=3/4+\beta_*/2 .
\]
This satisfies the retained long-prime guard including its equality face. At this point \(2\lambda-z=T_p-2z=1-\beta_*\), \(T_p+p-\alpha-z=7/4-\beta_*/2\), and \(\max(\lambda-z,2\lambda-\alpha)=1-\beta_*\). This proves the exact maximum over the closed support. Requiring \(z>\beta_*\) instead gives the same supremum by taking \(z=\alpha\downarrow\beta_*\). At the rational cut \(3/8\), the speed is \(15/16\) and the maximum \(21/16=168/128\). The improvement over \(177/128\) is \(9/128\). The infimum over open level cuts is \(5/4\) as \(\beta_*\uparrow1/2\); no admissible cut attains it. In AF2 (13) the only price involving \(\beta_*\) is the old high slow saving \(\beta_*/2-3\rho/2-3\sigma\), which increases with \(\beta_*\). Moving the cut to \(3/8\) thus preserves the other positive savings. The extremal value measures an inequality for an isolated speed band; (5) applies to a different sum.

## 5. The actual energy of the proposed physical polynomial

Here the level divisor is opened **before Poisson**, solely to evaluate the expression in the question. Freeze a target scale \(Y,\ Q\asymp\sqrt Y\), and a separated weight; the moving tests are treated in §6. Write \(m_0=gk\), \(q=m_0r_1\), \(b=k b_1\). On this physical sum \(m=gkb_1z_f\le2Y\) as proposed. For fixed \(g,k\), put \(c_j=\sum_{b_1z_f=j}\alpha_{m_0 b_1}w(m_0j/Y)\) with the applicable multiplier masks. Set \(F(x)=\sum_{j\le 2Y/m_0}c_j e(jx)\). Its value at a primitive numerator depends only on \(a_0\bmod r_1\), since \(e_q(a_0m_0j)=e_{r_1}(a_0j)\). The exact, generally weight-dependent energy is
\[
 \mathcal E_{g,k}
 =\sum_{r_1\le Q/m_0}\frac{\varphi(m_0r_1)}{\varphi(r_1)}
       \sum_{i,j}c_i\overline{c_j}\,c_{r_1}(i-j),                    \tag{13}
\]
where the last \(c_{r_1}(\cdot)\) denotes a Ramanujan sum. A modulus weight contributes its squared modulus in each row. This follows by grouping unit lifts, then expanding the square.

For each unit \(u_1\bmod r_1\), the fiber has size
\[
 d(m_0,r_1)=m_0\prod_{\substack{\ell\mid m_0\\\ell\ {\rm prime},\ \ell\nmid r_1}}
                       (1-1/\ell)=\varphi(m_0r_1)/\varphi(r_1)\le m_0.
\]
Indeed the \(m_0\) lifts already avoid the primes of \(r_1\); inclusion-exclusion over the other primes deletes exactly their indicated fractions. This includes \(r_1=1\). The suggested upper bound \(\varphi(m_0)/\varphi((m_0,r_1))\) is false: \(m_0=r_1=2\) has two unit lifts and the proposed bound is one.

There are \(O(Y/m_0)\) coefficients, each \(O_\varepsilon(Y^\varepsilon)\). The distinct reduced fractions \(u_1/r_1\) have circular spacing \(\gg m_0^2/Q^2\). The one-sample case follows directly from Cauchy. Hence the **unlifted** left energy is
\[
 \ll_\varepsilon (Y/m_0+Q^2/m_0^2)Y^{1+\varepsilon}/m_0
 \ll_\varepsilon Y^{2+\varepsilon}/m_0^2.
\]
The lifted left energy (13) is \(\ll_\varepsilon Y^{2+\varepsilon}/m_0\). At the same original modulus \(q\), Cauchy over \((g,k)\) costs \(O(\tau(q)^2)\). The isolated **left-only** argument now sums \(1/(gk)\); the sum over \(K\le k<2K\) has constant order. It does not give a power of \(K\) for the whole band. [Montgomery–Vaughan, Theorem 1](https://doi.org/10.1112/S0025579300004708)

There is a better estimate for the **paired** physical band on Dirichlet GRH. For the right polynomial \(S_q(a)=\sum_n\Lambda(n)w_R(n/Y)e_q(an)\), put
\[
 B_q=\sum_{a(q)}^* |S_q(a)|^2
       \ll_\varepsilon Y^\varepsilon(qY+Y^2/q).
 \tag{14}
\]
On units expand in characters. Orthogonality gives \(\varphi(q)^{-1}\sum_\chi |\tau_q(\chi)|^2|\Psi_\chi|^2\) for the unit-endpoint energy. The principal term uses \(\tau_q(\chi_0)=\mu(q)\) and \(|\Psi_{\chi_0}|\ll Y\log Y\). Each nonprincipal \(\Psi_\chi\) is \(O_\varepsilon(Y^{1/2+\varepsilon})\) by the smoothed character explicit formula under Dirichlet GRH; imprimitive Euler deletions cost logarithms. Also \(\sum_\chi|\tau_q(\chi)|^2=\varphi(q)^2\) by finite Parseval. The nonunit powers have mass \(O(\omega_0(q)\log Y)\) per numerator (\(\omega_0\) counts distinct primes). This proves (14). The usual single-numerator estimate is \(O_\varepsilon(Y^\varepsilon(Y/q+\sqrt{Yq}))\), by Cauchy in the same expansion. [Ernvall-Hytönen–Palojärvi, character explicit formulas under GRH](https://arxiv.org/abs/2003.01925)

At a fixed \(u_1/r_1\) first sum \(|S_q(a)|^2\) **over its fiber**. Positivity bounds that sum by \(B_q\). Thus on critical \(q\), the coefficient energy of the normalized paired fixed-\((g,k)\) sum is bounded by \(Y^{-2}\sup B_q\) times the **unlifted** left energy, or \(O_\varepsilon(Y^{3/2+\varepsilon}/(gk)^2)\). This uses \(q\gg\sqrt Y/\log^4 Y\) for the principal term. Cauchy at the same \(q\) and \(\sum_{g\ge1,k\ge K}(gk)^{-2}\ll1/K\) give a paired coefficient energy \(O_\varepsilon(Y^{3/2+\varepsilon}/K)\). The dual target sieve costs \(O(Y+Q^2)=O(Y)\) in unnormalized energy. Thus the proposed, separately defined **pre-Poisson** high band does have a Dirichlet-GRH second moment \(O_\varepsilon(Y^{5/2+\varepsilon}/K)\). Lifting the left norm and then multiplying by the squared single-numerator supremum would miss this saving. Equation (4) explains why this calculation alone proves neither an identity nor a bound for the retained stationary high band.

## 6. Independent target bounds for the retained low and high ridges

Write \(\|A\|_{\mathrm{rms}}^2=|\mathcal I|^{-1}\sum_{N\in\mathcal I}|A(N)|^2\), with \(\mathcal I=[Y,2Y]\cap2\mathbb Z,\ |\mathcal I|\asymp Y\). For a complete fast band \(K\le k<2K,\ k>1\), or for the complete tail \(k\ge K,\ k>1\), (5) gives the following unconditional estimates:
\[
 \boxed{\quad
  \|R_{\mathcal K}^{\rm ret}\|_{\mathrm{rms}}
    \ll_\varepsilon Y^{1/2+\varepsilon}(Y^\rho+Y^{p_*})/K,\qquad
  \sum_{N\in\mathcal I}|R_{\mathcal K}^{\rm ret}(N)|^2
    \ll_\varepsilon Y^{2+2p_*+\varepsilon}/K^2 .
 \quad}                                                              \tag{15}
\]
For the moving cut \(k\ge N^{\beta_*}\) take \(K=Y^{\beta_*}\). In particular (15) is stronger than \(O_\varepsilon(Y^{5/2-\beta_*+\varepsilon})\) for the indicated high cut. It is a bound for the **whole complementary-speed projection** at these levels. Its proof does not bound the absolute sum of its fast speed boxes.

Here are details of the target sieve. First take separated weights independent of the target, leaving \(e(Nx)\) as the target phase. In the \(s=0\) subtraction the signed \(h\)-sum in §3 has already been taken. For \(s,h\ne0\) on the excluded slow slice, fix \(g,d,s,h\) and a multiplier dyad. Detect \(t\mid N-n\) by additive orthogonality. Since \(a_1=h\bar v_0\bmod r\) is a unit, the frequencies of both endpoints are
\[
       x=(a_1+jr)/(tr),\qquad j\bmod t,\qquad e(xN)e(-xn).
 \tag{16}
\]
At zero speed use the unit numerator in \(c_r(n')\) for \(a_1\). The exterior \(t\) cancels the \(1/t\) of the detector. The coefficient **before** the prime sum is uniformly
\[
 \ll_\varepsilon {Y^\varepsilon\over r}
       \sum_{\substack{k\mid r\\k\in\mathcal K}}\frac1{gk}
 \ll_\varepsilon {Y^\varepsilon\over grK}
 \ll_\varepsilon {Y^{-1/2+\varepsilon}\over K}.                       \tag{17}
\]
Indeed \(gk\mid u\), the multiplier weights have the absolute scalar bound on each nonempty dyad, and there are at most \(\tau(r)\) choices of \(k\) at this modulus. This proof works directly for the entire high tail. For \(s=0\) it uses the uniform signed \(h\)-sum before taking the absolute \(u\)-sum. For \(s\ne0\) the scalar phase and unit inverse phase have modulus one.

For fixed \(g,d\), the multiplicity of any *reduced* \(x\) in (16) is at most \(\tau(t)\). The common divisor of \(a_1+jr\) and \(tr\) divides \(t\); specifying that divisor and the reduced denominator fixes \(r\), then the numerator fixes \(a_1,j\). All reduced denominators are \(\le tr\le q\ll\sqrt Y\). The primal large sieve gives \(\sum_{x\ {\rm distinct}}|S(-x)|^2\ll_\varepsilon Y^{2+\varepsilon}\) for the right polynomial, by its length \(O(Y)\) and squared coefficients \(O_\varepsilon(Y^{1+\varepsilon})\). Combine repeated \(x\)'s with their multiplicity bound. By (17) the normalized Fourier coefficient vector has squared norm \(O_\varepsilon(Y^{1+\varepsilon}/K^2)\). The dual large sieve for all integer targets, followed by restriction to the even subset and division by \(|\mathcal I|\), costs a bounded factor. Here distinct reduced fractions have spacing \(\gg1/Y\); no orthogonality on the even interval is assumed. This gives \(O_\varepsilon(Y^{1/2+\varepsilon}/K)\) RMS per fixed tuple in this argument.

At \(s=0\), sum the norms over \(g\le O(Y^\rho),d\mid g\) to get \(O_\varepsilon(Y^{1/2+\rho+\varepsilon}/K)\). For excluded \(s\ne0\), (6) allows \(O_\varepsilon(Y^{p_*+\varepsilon}/(gd))\) pairs \(s,h\) per pair of dyads and \(g,d\). The old cut is contained in this prefix at large \(Y\); separately it would give \(O_\varepsilon(Y^{\sigma+\varepsilon}/d)\). Sum over \(g,d\) harmonically in the first estimate. Minkowski and (5) now prove (15). This argument never uses the Dirichlet-GRH supremum for high levels.

**Dependence on the target.** Work on a fixed comparable scale and pad the normalized coordinates \(N/Y\), \(n/Y\) and, for the restored physical polynomial, \(m/Y,q/D\). Smooth tests separate by Fourier inversion on a compact box, with an integrable majorant after any fixed number of derivatives. At zero speed apply this to the already resummed function in §3; its scaled derivatives have the same divisor/polylog bounds. For a nonzero \(h\) use rapid Fourier decay of the smooth Poisson integrand when scaled differentiation produces powers of \(Nh/(ur)\). The kernel has polylogarithmic seminorms on the critical partition. These arguments give a separated common right polynomial with the stated coefficient bound, at a total \(Y^\varepsilon\) cost. The bounded factor \(c_*(N)\) and scalar normalizations depending only on \(N/Y\) can be placed outside the synthesis.

For sharp integer comparisons \(m\le H(N)\), use truncated Perron at \(\lfloor H(N)\rfloor+1/2\) with real part \(1/\log(2Y)\). The external threshold factor is uniformly bounded on the contour. The remaining factors are separate multiplicative twists, of bounded modulus on the support. The logarithmic integral of \(1/|s|\) costs \(Y^\varepsilon\) over polynomial height; half-integer spacing gives arbitrary inverse-polynomial approximation after choosing the height sufficiently large relative to all finite masses. Take differences for intervals, and complements for strict lower cuts. Apply this at fixed \(g,D\) to \(u/g,\ |s|du,\ k,\ a,\ p_0,\ g\) as needed, retaining the prime predicate. Before separation restrict the high sum to \(k\ge K\), and the slow nonzero \(SH\)-dyads to the **largest** permitted \(SH\) on the target interval. These restrictions preserve (17) and the count of tuples. The support and derivative assertions also hold for the separated right test with fixed polynomial losses in a smooth transform frequency, paid by integrating more derivatives. This justifies the target sieve on common coefficients and its use with moving cuts. The finitely many comparable scales and logarithmic modulus dyads satisfy the same estimates.

**Low projection.** For completeness restore every \(k\) and every \(s\). Equation (3) restores the original small-gcd polynomial, with the same prime selector and active \(b\)-interval. Before Poisson its left squared sample norm is \(O_\varepsilon(Y^{2+\varepsilon})\): open the physical gcd, use (13) and the lifted sieve bound, Cauchy at each \(q\), and sum \(1/(gk)\) harmonically. Multiply by the squared right supremum \(O_\varepsilon(Y^{3/2+\varepsilon})\) on critical \(q\) and by \(Y^{-2}\) from normalization. The dual target sieve gives unnormalized moment \(O_\varepsilon(Y^{5/2+\varepsilon})\) on Dirichlet GRH. Subtract the complete zero and slow prefixes using (17) with \(K=1\) (its proof of the **prefix bounds** permits \(k=1\)). Their RMS is \(O_\varepsilon(Y^{1/2+p_*+\varepsilon})\). This recovers the all-level fast estimate with the retained masks. Equivalently apply AF2 (18) to the restored geometric trace, matching both rapid spectral complements. Now the high part has its **own** estimate (15), so the identity \(R_<^{\rm ret}=R_{\rm all}^{\rm ret}-R_\ge^{\rm ret}\) proves
\[
 \sum_{N\in\mathcal I}|R_<^{\rm ret}(N)|^2\ll_\varepsilon Y^{5/2+\varepsilon}
                   \qquad\text{under Dirichlet GRH}.                     \tag{18}
\]
The same proof even isolates the retained tag \(k=1\) by applying (15) to \(k\ge2\). This supplies the separate low-level second moment left open in AF2 §7.

### A single speed interval

One can also bound an individual retained **speed interval** on the target average without restoring its other fast speeds. This answers the band question when \(R_K\) designates one of the usual dyadic packets. For fixed dyadic speed/length windows on a common \(Y\)-block, or smooth moving dyadic speed windows, its RMS is
\[
 \ll_\varepsilon Y^{1/2+\varepsilon}\big(Y^\rho+H_0/K\big).
 \tag{19}
\]
Here \(H_0\) is the largest scale in the chosen multiplier dyad on the target block. The result includes an \(h\)-dyad, either sign, and the AF2 moving lower fast cutoff. Consequently for \(\beta_*>1/4\) the per-packet second moment is \(O_\varepsilon(Y^{2+2\rho+\varepsilon}+Y^{3-2\beta_*+\varepsilon})=o(Y^{5/2})\) for sufficiently small \(\varepsilon\). The canonical worst exponent in this bound is \(9/4\). Equation (15) is stronger for the complete fast band.

To prove (19), fix \(g,d,r\) and an output unit \(a_1\) in (16). Sum in \(s\) first while \(u\) and \(h\) are still fixed. With \(|j|_r=\operatorname{dist}(j,r\mathbb Z)\), Abel summation on an interval \(I\) gives
\[
 \left|r^{-1}\sum_{s\in I}\xi(s/r)e_r(sj)\right|
     \ll (1+|j|_r)^{-1},\qquad j=h\bar a_1-db.
\]
This bound is uniform in endpoints depending on \(u\); bounded-variation smooth dyads satisfy it as well. On a nonempty active dyad \(1+X/D\ll Y^\varepsilon X/D\) after restoring any rapid Poisson tail. For \(k\mid b,r\), multiplication by the unit \(d\) permutes the multiples of \(k\bmod r\). Each occurs \(O(1+X/D)\) times in the \(b\)-dyad. The reciprocal-distance sum over these multiples is
\[
 \ll (1+|h\bar a_1|_k)^{-1}+\log(2r)/k .
\]
Take the nearest multiple first; the remaining distances on either side increase in steps of \(k\). As \(h\) varies in an interval of length \(O(H)\), each residue \(h\bar a_1\bmod k\) occurs \(O(1+H/k)\) times. The sum of the first term over one period is \(O(\log(2k))\). Taking the absolute multiplier weights \(O(Y^\varepsilon/X)\) and summing over divisor-many \(k\mid r\) therefore gives a coefficient envelope \(O_\varepsilon(Y^\varepsilon(1+H/K)/(gr))\). The only signed sum used in this estimate is the interval sum in \(s\).

Apply the same primal and dual sieves at (16) as in the proof of (17). The RMS per \(g,d\) is \(O_\varepsilon(Y^{1/2+\varepsilon}(1+H/K))\). Since \(H\ll Y^\varepsilon H_0/g\), summing \(g,d\) gives (19). For fixed dyadic \(D,P\) the condition \(P\le |s|du/D<2P\) cuts out at most two intervals depending on \(u,d\), independent of \(N\); the other moving arithmetic masks in §6 have no \(s\)-twist. A smoothly moving speed weight can be separated in \(N/Y\) with integrably bounded variation in \(s/S\) by taking more derivatives in the compact smooth test. A dyad crossing the sharp AF2 lower fast cutoff is handled by subtracting its small-frequency prefix using (17), of RMS \(O_\varepsilon(Y^{1/2+p_*+\varepsilon}/K)\), absorbed in (19) for the stated high cut. This proof gives (19) on the standard dyadic partition; inserting an arbitrary rapidly varying target-dependent speed filter would require a new argument. In particular the original question about the **complete** fast tail with the exact moving sharp cut is covered by (15).

## 7. The twelve rows and the two-prime implications

With the same signs as AF2 (12) and the retained tagging of §1 the identity is
\[
 R_\Lambda=M+E_{\rm loc}-\sum Z_1-\sum\psi Z_1+\sum\psi Z_2
   +I_c+C_F+E_{\rm pp}+E_{\rm short}+E_0+E_{\rm slow}+E_{\rm off}
   +R_\ge^{\rm ret}+R_<^{\rm ret}.                                    \tag{20}
\]
In this equation \(E_0\) is the completion-zero **mass**, distinct from the exponent \(E_0\) of (11). To verify the splice, at one modulus write \(P=[M_0,M_0], B=[M_0,S], m=B-P,\ d_0=[S,S]-2B+P\) using the continuous pole \(M_0\) and the symmetric physical kernel. The small part gives \(2\psi m+\psi d_0\); the critical right correction supplies \((1-\psi)m\). Hence the mixed coefficients are \(m+\psi m\). In the positive-zero convention \(m=-Z_1+e_1,\ d_0=Z_2+e_2\). The pole evaluation error, the \(e_i\)'s and any sharp/smooth collar enter \(E_{\rm loc}\). On the remaining smooth critical bilinear form apply the disjoint Type I, centered large-gcd, proper-power, short-interval and active-prime decomposition. Formula (3) accounts for the last sector, and (2) partitions it into zero, slow, off and the two fast stationary sums. These operations give (20) without inserting any level mask into the full mixed term.

For clarity, the inherited absolute prices and the new prices for the twelve rows besides \(R_<^{\rm ret}\) are collected below. “Rapid” is \(O_A(N^{-A})\) for every \(A\); \(N^\varepsilon\) is implicit on power bounds.

| Signed row | Price | Hypothesis |
|---|---|---|
| \(E_{\rm loc}\) | \(N^{1/2+\varepsilon}\), plus \(N/L^2\) with sharp collar | Unconditional pole and local errors; Dirichlet GRH for the collar |
| \(-\sum Z_1\) | \(o(M(N))\), unweighted full-modulus bound | Unconditional AF2 (9) |
| \(-\sum\psi Z_1\) | \(N/L^3\) | Dirichlet GRH |
| \(+\sum\psi Z_2\) | \(N/L^2\) | Dirichlet GRH |
| \(I_c\) | Rapid, \(UV\ll QN^{-(1/2-2v)}\) | Unconditional |
| \(C_F\) | \(N(G^{-1/2}+V^{-1/4}+\sqrt{G/U}+(U/D)^{1/4})\) | Dirichlet GRH |
| \(E_{\rm pp}\) | \(NV^{-1/4}\), on the small-gcd physical side | Unconditional |
| \(E_{\rm short}\) | Rapid for the fixed short-\(b\) gap | Unconditional |
| \(E_0\) | \(N\sqrt{G/U}\) by (7) | Ordinary RH |
| \(E_{\rm slow}\) | \(N^{1+p_*}/\sqrt U\) by (8) on the whole slow union | Ordinary RH |
| \(E_{\rm off}\) | Rapid on the padded stationary windows | Unconditional |
| \(R_\ge^{\rm ret}\) | \(N^{1+p_*/2-\beta_*}\) by (5), (7), (8) | Unconditional |

The first eight bounds are precisely the AF2 physical inputs. Their sums are unchanged by an operation confined to the active regular trace. At the canonical parameters the high-row exponent is \(87/128\); the all-slow exponent is \(127/128\) and the completion-zero exponent is \(453/512\). All twelve rows are \(o(M(N))\) on Dirichlet GRH for the given cut. In applying a power bound take its outer \(\varepsilon\) smaller than the saving.

**Single-band corner reduction.** On Dirichlet GRH fix \(\delta>0\) and put in \(R_{\rm corner}\) the unpriced fast high dyads of (11), including the \(\delta\)-collar as specified after (12). The remaining high dyads give \(O_\varepsilon(N^{1-\delta+\varepsilon})\) by (8), with a fixed number of dyadic coordinates and smooth stationary matching. For fixed \(\kappa>0\) it suffices that at every sufficiently large even \(N\),
\[
          R_<^{\rm ret}(N)+R_{\rm corner}(N)\ge -(1-\kappa)M(N).
 \tag{21}
\]
**Complete-tail reduction.** At the same parameters it also suffices that
\[
                     R_<^{\rm ret}(N)\ge -(1-\kappa)M(N).              \tag{22}
\]
For (22) sum all high complementary speeds first and use (9); no high-corner hypothesis is required. In either case (20) gives \(R_\Lambda\ge(\kappa-o(1))M\). The end cost for all pairs with a proper prime power at either endpoint is at most
\[
                 C_{\rm end}=2W^2\lfloor\sqrt N\rfloor\log^2 N .
\]
Indeed for a fixed prime base \(p\le\sqrt N\), the sum of \(\log p\) over powers \(p^j\le N,\ j\ge2\) is at most \(\log N\). The partner is determined and costs at most \(\log N\), and there are two orientations. Therefore \(R_\Lambda>C_{\rm end}\) supplies \(N=p_1+p_2,\ p_i\ge2\) both prime. For \(N>4\) both are odd.

The corresponding **all-even** theorem takes \(N_0\ge4\), verification for even \(4\le N\le N_0\), and an effective strict reserve at *every* even \(N>N_0\): if the common signed rows are bounded below by \(-C_{\rm common}\), and the omitted signed high contribution by \(-C_H\), require \(C_{\rm end}+C_{\rm common}+C_H<\kappa M\). Use the priced complement in (21), or the zero/slow prefix with its rapid correction in (22). Splitting at \(N_0\) proves the implication for every even \(N\ge4\). Asymptotic constants here do not establish this effective overlap, or the pointwise hypothesis on the low ridge. The published finite computation verifies the two-prime claim up to \(4\cdot10^{18}\). [Oliveira e Silva–Herzog–Pardi, *Mathematics of Computation* 83 (2014)](https://www.ams.org/mcom/2014-83-288/S0025-5718-2013-02787-1/S0025-5718-2013-02787-1.pdf)

**Exceptional targets.** For fixed \(\eta>0\), (15) bounds the number with \(|R_{\mathcal K}^{\rm ret}|\ge\eta Y\) by \(O_\varepsilon(\eta^{-2}Y^{2p_*+\varepsilon}/K^2)\), unconditionally. For \(K=Y^{3/8}\) the exponent is \(-17/32+\varepsilon\). Thus this number is eventually zero, also a consequence of (9). For the low-level failures of (22) take \(0<\kappa<1\), so their absolute values exceed \((1-\kappa)c_wY\). By (18) their count is \(O_{w,\varepsilon}((1-\kappa)^{-2}Y^{1/2+\varepsilon})\) under Dirichlet GRH. All sufficiently large even targets missing a genuine prime pair are in this latter set. Sub-square-root elimination applies to the high component; the result for the full Goldbach exceptional set still has the low-level \(1/2+\varepsilon\) exponent.

## 8. Finite verification and proof boundary

The standalone Lean package proves (3) from its integer Möbius convolution, the genuine-prime divisibility and vanishing test, the full cyclic Kloosterman inversion on nonunits, and its cancellation on a finite sum of weighted bands. The rational module proves (11)–(12)'s inequalities, a parameterized maximum, matching feasible witnesses and the open-cut infimum. For target sequences it proves a Schur/Gram bound, a separate bound for the prefix, and
\[
 \sum_i L_i^2\le2\left(\sum_i A_i^2+\sum_i H_i^2\right),\qquad A_i=L_i+H_i ,
\]
with the associated failure counts. These statements use the actual tested sequences, and allow repeated or nonorthogonal realified Fourier columns. The retained-tag version of the finite delta/Vaughan ledger feeds an explicit proper-power stripping theorem and both all-even implications. Physical-to-spectral matching, continuous test estimates, GRH bounds, effective budgets and the finite verification range are analytic or arithmetic inputs at this interface. The package does not derive the zero hypotheses, the infinite large-sieve/trace formulas or an all-target ridge lower bound. The local Foundation contains the necessary AF2/AC1 finite proofs; the fiber calculation comes from AD2. All build dependencies are Init/Std or the Lean toolchain.

The Python lab checks 54,375 Möbius masks and 31,077 admissible long-prime divisibilities. Of 2,416 nontrivial-level completion tests, 2,266 have a nonzero short prefix although their complete sums vanish. The weighted regrouping test reconstructs both level expansions and the directly masked trace at five moduli, separately at zero, slow and fast speeds. The power grid is a check on the analytical certificate; the proof of the continuous maximum is the slack identity and witness in §4. The physical energy test compares direct unit-numerator squares with the integer Ramanujan Gram expression (13), and tests the right-fiber contraction separately.

The retained target test uses a frozen, separated geometric packet at \(Y=144,\ D=12,\ q\in\{8,10,12\},\ k\ge7\) on the high side. It takes \(p_0=5,\ n=71,\ a\ge4,\ u\le3Y/4,\ b>18\). The sampled left weight is \((m-54)(90-m)\) at \(54<m<90\), zero elsewhere, and the right test selects \(n=71\) with weight one. The common \(\log5\log71\) is divided out. Each residue of \(s\) has signed representatives with weights \((1-|s|/r)_+\) summing to one. All \(h\) in each unit class are periodized by reverse Poisson, giving \((u/Y)\sum_{z_f}w(uz_f/Y)e_r(-hz_f)\). Finite tests only need the sampled weights; smooth compact tests can interpolate them. The integer calculation in \(\mathbb Q[X]/\Phi_{120}\) compares two constructions for every target residue and each of six signed slices. One contracts \(h\) by a Ramanujan sum and tests \(t\mid N-n\) directly. The other constructs the Fourier vector on (16) with all lifts, followed by the target Gram matrix. Direct squared norms and cross terms use all 73 even targets of \([144,288]\). At speed threshold \(7/4,\ g=1\), the normalized low and high energies are \(21483661/2592\) and \(7301/2592\), and the cross term is \(-11081/2592\). A second run at threshold \(9,\ g\le2\) has a nonzero high slow component on every target residue. These tests exercise the exact cancellations and do not evaluate an infinite spectral sum.

The final audit loaded 27 library modules and checked 1,149 declarations, including 741 theorems. Every dependency passed the allow-list of propext, Classical.choice and Quot.sound. The fresh kernel checker and the exact Python verification both exited successfully. [Cyclic cancellation](../../lean/RetainedLevelGoldbach1Plus1/RetainedLevelGoldbach1Plus1/Levels.lean) · [Rational certificates](../../lean/RetainedLevelGoldbach1Plus1/RetainedLevelGoldbach1Plus1/Powers.lean) · [Bessel transfer](../../lean/RetainedLevelGoldbach1Plus1/RetainedLevelGoldbach1Plus1/TargetEnergy.lean) · [Prime-pair and failure-count theorems](../../lean/RetainedLevelGoldbach1Plus1/RetainedLevelGoldbach1Plus1/Goldbach.lean) · [Axiom audit](../../lean/RetainedLevelGoldbach1Plus1/VerifyAxioms.lean) · [Exact records](results.json)

From the workspace root, the following commands reproduce the checks. Each invocation uses the required memory scope.

~~~sh
scope=(systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
"${scope[@]}" python3 -B tracks/wave14_1plus1_retained_level_reduction/retained_level_lab.py --verify
cd lean/RetainedLevelGoldbach1Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh RetainedLevelGoldbach1Plus1
~~~

