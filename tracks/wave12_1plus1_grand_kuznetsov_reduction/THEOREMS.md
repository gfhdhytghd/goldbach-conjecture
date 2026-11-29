# AF2 · The pole splice and the level range of the binary Goldbach ridge

For the smooth binary Mangoldt convolution, Dirichlet GRH and a one-sided bound on **one signed, all-level, high-speed stationary sum** imply two genuine primes for every sufficiently large even target. The unweighted mixed term occurs with coefficient \(-1\) in the positive-zero convention of Track T. The other mixed term and the double-zero term on small moduli both save logarithms. No global Fourier separation of the small-modulus kernel is needed.

There is a restriction on the level in this conclusion. For \(0<\beta_*<1/2\), let \(R_<\) and \(R_\ge\) denote the portions of that stationary sum at expanded Kuznetsov levels \(k<N^{\beta_*}\) and \(k\ge N^{\beta_*}\). The sufficient one-sided hypothesis refers to \(R_<+R_\ge\). On a permitted long-\(h\) box, the Dirichlet-GRH upper exponent in AD2 (19) is \(1+(1-v)/2\), even at levels strictly above the cutoff. AB1's saving on high levels concerns its **low-frequency** slice. AC1's speed-projection mean square restores **all** levels. Consequently the cited estimates leave an additional fast high-level term if the hypothesis refers only to \(R_<\). Both signed sums include the real cuspidal and continuous spectra. Sections 5–7 give the exact optimization, the two resulting pointwise implications and the exceptional count.

## 1. Arithmetic normalization and the two pole conventions

Let \(N\) be even, \(Q=\sqrt N\), \(L=\log(2N)\). Fix \(w\ge0\) smooth of compact support inside \((3/8,5/8)\), with \(w(1/2)>0\). Write \(W=\|w\|_\infty\), \(I_w=\int w(x)w(1-x)\,dx\). Use the same real DFI bump \(\omega\) on both sides, smooth of mass one, supported in \([1/2,1]\). Set
\[
 e_q(a)=e^{2\pi i a/q},\quad c_q(b)=\sum_{j(q)}^*e_q(jb),\quad
 c_* = Q/\sum_{j\ge1}\omega(j/Q),\quad
 h(x,y)=\sum_{b\ge1}\frac{\omega(xb)-\omega(|y|/(xb))}{xb}.
\]
The star on a residue sum restricts it to units. For \(k=m+n-N\) on these supports, the exact sampled delta is
\[
 {c_*\over N}\sum_{q\le Q}c_q(k)h(q/Q,k/N)=\mathbf1_{k=0}.
 \tag{1}
\]
It follows by writing \(c_q(k)=\sum_{b\mid(q,k)}b\mu(q/b)\), canceling the convolution \(\mu*1\), and pairing the two divisors of each nonzero \(|k|\). At zero the normalizing sum remains. The support kills \(q\ge Q\) here. [Track E, (1)–(2)](../frontier_attack/THEOREMS.md) · [Heath-Brown, *A new form of the circle method, and its application to quadratic forms*](https://ora.ox.ac.uk/objects/uuid%3Abbd3c62f-f010-44b5-8be5-87e903fb0084)

For arrays of measures indexed by primitive \(j\bmod q\), use the symmetric **bilinear** form
\[
 [A,B]_q={c_*\over N}\sum_{j(q)}^* e_q(-jN)
   \iint w(x)w(y)h(q/Q,x+y-1)\,dA_j(x)\,dB_j(y).
\]
There is no complex conjugation between the endpoints. Conjugate samples together give real values. Put \(S_j=\sum_m\Lambda(m)e_q(jm)\delta_{m/N}\) and \(M_j=N\mu(q)\,dx/\varphi(q)\). Suppress \(q,j\) on measures. Then \(R_\Lambda(N)=\sum_{m+n=N}\Lambda(m)\Lambda(n)w(m/N)w(n/N)=\sum_q[S,S]_q\). Write \(P_q=[M,M]_q\), \(B_q=[M,S]_q\), and
\[
 m_q=B_q-P_q,\qquad d_q=[S,S]_q-2B_q+P_q.
 \tag{2}
\]
Here \(m_q\) is a **signed physical mixed term**. Track E and Track T use \(Z_1(q)=[M,Z]_q\) with \(Z\) the positive-multiplicity nontrivial-zero distribution. These have opposite leading signs. Distinguishing them also keeps the exceptional Euler factors and trivial zeros in the identity.

For clarity, define \(D_j\) by multiplying the mass of \(S_j\) at \(p^a\) by \(b_q(p^a)=1\) for \(p\nmid q\) and \(b_q(p^a)=\mu(p^c)/\varphi(p^c)\) for \(p^c\Vert q\). Primitive-character inversion and the explicit formula give \(D=M-Z-T\), where \(T\) is the projected trivial-zero distribution. This inversion applies on our support, where a prime power of a prime dividing \(q\) is greater than \(q\) for large \(N\). Put \(Z_2(q)=[Z,Z]_q\). Define the exact errors
\[
 e_1(q)=m_q+Z_1(q),\qquad e_2(q)=d_q-Z_2(q).
\]
In particular
\[
 e_1=[M,S-D]_q-[M,T]_q,\quad
 e_2=[S,S]_q-[D,D]_q-2[D,T]_q-[T,T]_q-2e_1.
 \tag{3}
\]
The signs follow by squaring \(M-Z=D+T\). These formulas let us pass between the one continuous endpoint in AE3 and the projection in Track T without modifying the other physical endpoint. [Track E, (3)–(5), (11)–(12)](../frontier_attack/THEOREMS.md) · [AE3, (1), (19)](../wave11_1plus1_centered_tail_cancellation/THEOREMS.md)

The total absolute price of (3), summed **after** the pairing at each modulus, is \(O_w(Q L^3)\). Here are details relevant to arbitrary bounded modulus masks. The nonunit prime powers have Mangoldt mass \(O(\log(2q))\) per modulus. Since \(|c_q|\le\varphi(q)\) and the integrated kernel has bounded \(L^1\) norm, \([M,S-D]_q\ll\log(2q)\). The density \(T_j\) is a sum of three bounded densities with phases \(e_q(j), e_q(-j),1\), so \([M,T]_q\ll1\). For one exceptional physical endpoint sum the other using the divisor formula for \(c_q\). A congruence modulo \(d\mid q\) on physical length \(N(q/Q)\) contains \(O(N(q/Q)/d+1)\) integers. The kernel has height \(O(Q/q)\) with summable tails in this length. This gives \(O(N\tau(q))\) before division by \(N\) and the endpoint logs. Summing the divisor function costs \(O(QL)\). Integrating a trivial-zero endpoint first gives \([D,T]_q\ll\tau(q)L\) and \([T,T]_q\ll q/N\). All these estimates are unconditional. [Track E, §4](../frontier_attack/THEOREMS.md)

The continuous pole evaluation is
\[
 \sum_q P_q=M(N)+O_{w,\epsilon}(N^{1/2+\epsilon}),\quad
 M(N)=I_w\mathfrak S(N)N,\quad
 \mathfrak S(N)=2C_2\prod_{p\mid N,\ p>2}\frac{p-1}{p-2},\quad
 C_2=\prod_{p>2}\left(1-(p-1)^{-2}\right)>0.
 \tag{4}
\]
Indeed the coefficients are \(a_q=\mu(q)^2c_q(N)/\varphi(q)^2\), the integrated pole kernel differs from \(I_w\) by \(O_A((q/Q)^A)\), and \(\sum q^\alpha|a_q|\ll_{\alpha,\epsilon}N^\epsilon\) for each \(0<\alpha<1\) by its Euler factors. Taking \(\alpha\) close to one bounds both tails. The factor \(c_*=1+O_A(Q^{-A})\) is harmless. [Track E, §4, pole evaluation](../frontier_attack/THEOREMS.md)

## 2. Exact one-sided pole closure and the small-modulus bound

At a scalar sample, write \(S_L=I_L+K_L+F_L\). For distinct endpoints put \(z_L=M_R(S_L-M_L)\), \(z_R=M_L(S_R-M_R)\), \(d=(S_L-M_L)(S_R-M_R)\). For any mask \(\psi\),
\[
\begin{split}
 S_LS_R-M_LM_R
 &=\psi(d+z_L+z_R)\\
 &\quad +(1-\psi)\{(I_L+K_L)S_R+(F_L-M_L)S_R+z_R\},\\
 \psi(z_L+z_R)+(1-\psi)z_R &= z_R+\psi z_L .
\end{split} \tag{5}
\]
Both lines follow by distributivity. They remain true after a common bilinear kernel pairing and summing over moduli. For identical tests, symmetry gives \(z_L=z_R=m_q\) after pairing, even when the integration variables differ. In AE3 (19) the **sum** of \((1-\psi_q)m_q\) is exactly the right correction \(\sum_n P_nB_n-\mathcal P_{\rm crit}\) with that mask. Thus \(2\psi_qm_q+(1-\psi_q)m_q=m_q+\psi_qm_q\). The unweighted physical term equals \(-Z_1(q)+e_1(q)\). In particular the Ford estimate is applied once to an **unweighted** sum. No level, prime multiplier, or smooth dyadic modulus weight is inserted into that estimate. [AE3, §1 and (19)](../wave11_1plus1_centered_tail_cancellation/THEOREMS.md) · [Track T, (T1)](../wave5_z1_ford_grh_push/THEOREMS.md)

Here is the kernel accounting on \(q\ll Q/L^B\). Write \(x=q/Q\). In the two-variable Mellin kernel use \(u+v=l,\ u/l=z\). The tangential phase is \(\gamma\log z+\eta\log(1-z)\). With one height zero and the other large, repeated tangential integration by parts costs no derivative of \(h(x,l-1)\). Its \(l\)-integral in absolute value is \(O(1)\). The mixed character coefficients have \(\ell^1\) norm at most one by orthogonality of the two Gauss vectors. The unit-interval zero count is \(O(\log(2q(2+|\eta|)))\). Dirichlet GRH supplies the common factor \(N^{1+1/2}/N=Q\). Hence
\[
                   |Z_1(q)|\ll_w QL .
 \tag{6}
\]
Equivalently the one-pole weight \(g_x(v)=w(v)\int w(u)h(x,u+v-1)\,du\) has uniformly bounded fixed \(v\)-derivatives: transfer derivatives to \(w(u)\) and use the kernel \(L^1\) bound. [Track E, (6), (10)](../frontier_attack/THEOREMS.md) · [Track F, §1](../wave2_spectral_large_sieve/THEOREMS.md)

For the double term, normalized character orthogonality makes the matrix with entries \(G_q(\chi\chi';-N)/\varphi(q)\) unitary, where \(G_q(\xi;t)=\sum_{j(q)}^*\xi(j)e_q(jt)\). The two external Gauss-vector norms leave \(\varphi(q)\). On a height block \(H\) the local \(L^2\) norm of the zero exponential sum in the log coordinate is \(O(\sqrt H\log(2q(H+2)))\): smooth the interval, expand the square and sum its rapidly decaying difference kernel with the unit-interval zero count. The coupled kernel has bounded row and column integrals, and \(j\) log derivatives on one side cost \(O_j(x^{-j})\) in those integrals. Schur's test and integration by parts on the larger height block give the pair of dyadic heights \(H,K\) the upper bound
\[
 \varphi(q)\sqrt{HK}\log(2q(H+2))\log(2q(K+2))
     \min(1,(x\max(H,K))^{-j}).
\]
At height one use the undifferentiated estimate. For \(K\le H\) summing \(\sqrt K\) costs \(O(\sqrt H)\); summing \(H\) to \(1/x\) costs \(O(1/x)\). With \(j>2\) the tail obeys the same bound, absorbing its extra height logarithms. Therefore on Dirichlet GRH
\[
 |Z_2(q)|\ll_w\varphi(q)(Q/q)L^2\ll_w QL^2 .
 \tag{7}
\]
The height range \(1+|\gamma|\lesssim1+Q/q\) has a real cost in this estimate. Track E (9) and Track F's aggregate Farey bounds do **not** establish \(|Z_2(q)|\ll q L^4\) uniformly on small \(q\). No additional Fourier-separation cost occurs in (6)–(7). In particular the supported sums cost \(O(NL^{1-B})\) and \(O(NL^{2-B})\), respectively. The exponent \(4-2B\) would use a different per-modulus estimate. [Track E, (7)–(10)](../frontier_attack/THEOREMS.md) · [Track F, (F2), §4](../wave2_spectral_large_sieve/THEOREMS.md)

Use \(B=4, Q_1=Q/L^4\). The literal sharp version takes \(\psi=\mathbf1_{q\le Q_1}\). For the spectral tests choose a smooth \(0\le\eta\le1\) equal to one for \(q\le Q_1\), zero for \(q\ge2Q_1\), with derivatives bounded in \(q/Q_1\). Split the remaining **whole** block
\[
 (1-\psi_q)([S,S]_q-B_q)
 =(1-\eta_q)([S,S]_q-B_q)+(\eta_q-\psi_q)(m_q+d_q).
 \tag{8}
\]
The last term is supported on \(Q_1<q<2Q_1\). Equations (3), (6), (7) give \(O(N/L^2+QL^3)\) for its total absolute modulus price. Consequently the small \(Z_i\) obtained from (5) can have the exact requested support, and every subsequent critical test is smooth and supported strictly above \(Q_1\). There is no spectral estimate with a differentiated hard endpoint. For a one-mask smooth version take \(\psi=\eta\). The last term of (8) is zero and the small terms are supported up to \(2Q_1\). The collar reconciles the two support requirements at the same boundary. On the critical partition \(q\asymp D\gg Q/L^4\), each fixed kernel seminorm costs \((1+Q/D)^{O(1)}\); the dyadic count and these logarithms are absorbed in \(N^\epsilon\). [AB1, §§3, 6](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md) · [AE3, §1](../wave11_1plus1_centered_tail_cancellation/THEOREMS.md)

One can make the separation cost on the **critical** blocks explicit for AE3's one-dimensional endpoint twist. Let \(\chi(y)=1\) on the compact physical difference support and extend smoothly with compact support. The derivative \(L^1\) estimates of Track E (2) give \(|\widehat{\chi h(x,\cdot)}(\nu)|\ll_j(1+x|\nu|)^{-j}\). For every fixed \(m\ge0\), integrating with \(j>m+1\) yields
\[
 \int_{\mathbb R}(1+|\nu|)^m
   \sup_{x\asymp D/Q}|\widehat{\chi h(x,\cdot)}(\nu)|\,d\nu
       \ll_m (1+Q/D)^{m+1}\ll_m L^{4(m+1)}.
\]
This is one sufficient bound for a test using \(m\) powers of frequency. Equations (6)–(7) instead use the coupled small-modulus kernel directly, with zero *additional* separation logarithms. [Track E, (2), (8)](../frontier_attack/THEOREMS.md) · [AE3, §1, lower smooth blocks](../wave11_1plus1_centered_tail_cancellation/THEOREMS.md)

Finally put \(d_F=1-(1+\log\log2)/\log2>0\), distinct from the Vaughan gap \(\delta_0\) below. Track T proves unconditionally
\[
 \left|\sum_{q\le Q} Z_1(q)\right|
 \ll N\frac N{\varphi(N)}
      \frac{(\log\log N)^{d_F-1}}{(\log N)^{d_F}}
 =o(M(N)).
 \tag{9}
\]
For even targets \(N/\varphi(N)\le\mathfrak S(N)/C_2\), by comparing each local factor. For fixed weights the small terms in (6)–(8) are also \(o(M(N))\) since \(M(N)\ge2C_2 I_w N\). [Track T, (T1), §4.3](../wave5_z1_ford_grh_push/THEOREMS.md)

## 3. Critical rows and the physical ledger

Put \(0<\rho<v=1/4-\delta_0/2<1/4, U=V=\lfloor N^v\rfloor, G=N^\rho\). In Vaughan's left endpoint, \(I\) consists of \(\Lambda_{\le V}\), \(\mu_{\le U}*\log\), and \(-(\mu_{\le U}*\Lambda_{\le V})*1\). The remaining triples \(m=apz\) carry \(\mu(a)\Lambda(p)\), \(a>U,p>V\). Until stripping, \(p\) here can be any prime power. Let \(u=ap\). First assign \(g=(u,q)>G\) to \(F\), including its proper powers and every \(r=q/g=1\) mode. On the remaining physical side assign all proper-power multipliers to \(E_{\rm pp}\). For the genuine-prime multipliers set \(b=u/g\); assign \(b\le 2QN^{-\xi}\) to \(E_{\rm short}\), with any fixed \(\xi>0\). We use \(\xi=1/32\) in the experiments. The rest is the active small-gcd sum. This order makes the four divisor-sum masks disjoint. No multiplier stripping is applied after selecting individual spectral frequencies.

The critical bilinear factor left after the right-pole transfer is \([S,S]-[M,S]\). Its first two pieces are \([I,S]\) and \([F-M,S]\). In particular the direct Type I estimate does not subtract a second critical pole. The estimates below hold on every critical block.

* \(\Lambda_{\le V}\) vanishes on the left support. The other Type I multipliers \(m_0\le UV\le QN^{-\delta_0}<q\) have no Poisson zero, and every nonzero frequency has Fourier argument at least \(N^{\delta_0}|h|\). Their total is rapidly small.
* The centered block has the Dirichlet-GRH price \(N^{1+\epsilon}(G^{-1/2}+V^{-1/4}+\sqrt{G/U}+(U/D)^{1/4})\). AE3 cancels the matched \(r=1\) and composite completion-zero main coefficients *inside* this block. Its folded, primitive-mean-zero prime sum has reduced denominator at most \(Q/G\); nonprincipal character Parseval gives the \(G^{-1/2}\) term. The other three terms already hold for the difference from that folded sum on ordinary RH.
* The small-gcd proper-power sector has signed price \(N^{1+\epsilon} V^{-1/4}\). There are \(O_\epsilon(N^{1+\epsilon}/\sqrt B)\) triples on a multiplier-power dyad of size \(B\). The lifted additive large sieve costs \(O(N)\) in squared norm and each triple hits divisor-many masks. Cauchy against the right endpoint gives the stated fourth root. For short \(b\), every physical \(h\) is nonzero since \(g\le G<q\). Its kernel argument \(Nh/(bq)\) yields rapid decay after allowing the critical seminorms.

These are fixed-target estimates. On lower critical blocks the same smooth frequency twist must be inserted in both the actual endpoint and its continuous pole before integration. [Track M, (M3)–(M7)](../wave3_kloosterman_gl2_attack/THEOREMS.md) · [AD2, §§1–3, (7), (9a)](../wave10_1plus1_topedge_duality/THEOREMS.md) · [AE3, (14)–(18) and the GRH estimate following (18)](../wave11_1plus1_centered_tail_cancellation/THEOREMS.md)

In the active sum write \(d\mid g, t=g/d, t\mid N-n, T=h(N-n)/t\), and let \(s\) be the completion frequency. The \(s=0\) sum over all unit \(h\) has ordinary-RH price \(N^{1+\epsilon}\sqrt{G/U}\). It follows by signed Poisson summation of the \(h\)-weight, the Ramanujan bound in \(n\), and the Möbius interval estimate at fixed prime multiplier. The prime-only restriction preserves that estimate, since it restricts the fixed variable. For \(sh\ne0\) the signed trace is the sum over \(u,n,g,d,h,s,k\) of the exterior weight \(c_*\alpha_u\Lambda(n)w(n/N)\mu(d)t\mu(k)/u\) times
\[
 \sum_{\substack{r\ge2\\ k\mid r}}{S(s,T;r)\over r}\,W_D(gr)\,V_{u,g}(r,h,n)\,
        \xi_0(s/r)e_r(-sdb),\qquad
 k\mid |h|db,\quad \alpha_u=\sum_{ap=u,\ a>U,\ p>V\ {\rm prime}}\mu(a)\log p .
 \tag{10}
\]
Here \(S(s,T;r)=\sum_{v(r)}^*e_r(sv+T\bar v)\). The case \(r\mid T,\ s\ne0\) stays in (10). The inner sum is over moduli \(r\ge2\) divisible by \(k\). Here \(W_D\) includes \(1-\eta\) and a smooth dyadic partition, \(\sum_{i\in\mathbb Z}\xi_0(x+i)=1\), and
\(V_{u,g}=\int w(z)h(gr/Q,z+n/N-1)e(-Nhz/(ur))\,dz\).
The test and the weights inside (10) fix the normalization of its Kuznetsov spectral side. The signed sum over the expanded levels \(k=b_1\) restores \((hdb,r)=1\). Before that restoration \(g\) is a candidate divisor of \(u,q\). At an individual level one cannot impose the restored unit identities a second time. [Track M, (M5)–(M6), (M18)–(M20)](../wave3_kloosterman_gl2_attack/THEOREMS.md) · [AB1, (1)–(5), (16)–(17)](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md)

Fix \(\sigma=1/256, 0<\beta_*<1/2\), and \(\rho+\sigma<p_*<v/2\). In particular \(2(\rho+\sigma)<1/2\). Define the **slow** row by the union of the old cut \(|s|db/Q\le N^\sigma\) and the speed cut \(P=|s|du/D\le N^{p_*}\). Count the intersection just once. The old cut implies \(P\ll N^{\rho+\sigma}L^4\), so eventually it is contained in the speed cut. Split the old cut at \(k=N^{\beta_*}\) and apply AB1 (2). On the rest of the slow row apply AC1 (11)–(13a) on ordinary RH and sum its \(1/k\) over all levels. The \(a\)-interval proof of the scalar estimate holds after restricting \(p\) to primes and \(b\) to the active interval. This uses no cuspidal \(L\)-function hypothesis. [AB1, (2), §§2–3](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md) · [AC1, §4, (11)–(13a)](../wave9_1plus1_maass_ridge_extension/THEOREMS.md)

On the remaining fast rows put \(Z=4\pi g\sqrt{|sT|}/D, y=D/(gr)\). The stationary equations are
\[
 A_J=\sqrt{(2\pi P)^2-Z^2}\quad(sT>0),\qquad
 A_K=\sqrt{(2\pi P)^2+Z^2}\quad(sT<0),\qquad
             2|\tau|=y A_{J,K}.
 \tag{11}
\]
Use a padded interval \(1/4\le2|\tau|/A_{J,K}\le4\) for a test supported on \(1/2\le y\le2\). The continuous \(y\) in (11) ranges over the test. A point spectrum need not contain any preassigned height. Both regular cusp forms and Eisenstein parameters can be stationary. The original high cut has \(Z^2/P\ll N^\varepsilon Q/D\) with an arbitrarily small truncation buffer. Thus \(2\pi P\gg Z\) by a power there. The holomorphic transform has no saddle, and the exceptional and off-window transforms decay arbitrarily fast after summation. Keep all speeds above the cut, including \(P>Q\). Assign the fast stationary contributions to \(R_\ge\) or \(R_<\) according to the expanded level. [AB1, §§4–6, (13)–(15)](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md) · [AC1, §§2–3, including the continuous-spectrum pole](../wave9_1plus1_maass_ridge_extension/THEOREMS.md) · [Pascadi, §3.3, Kuznetsov conventions](https://arxiv.org/abs/2404.04239)

The exact accounting has twelve rows besides the main term and \(R_<\):
\[
 R_\Lambda=M+E_{\rm loc}-\sum Z_1-\sum\psi Z_1+\sum\psi Z_2+
 I_c+C_F+E_{\rm pp}+E_{\rm short}+E_0+E_{\rm slow}+E_{\rm off}+R_\ge+R_< .
 \tag{12}
\]
Here \(E_{\rm loc}=\sum P_q-M+\sum((1+\psi)e_1+\psi e_2)+\sum(\eta-\psi)(m_q+d_q)\). Each critical term following \(\sum\psi Z_2\) uses \(1-\eta\). \(C_F\) is the paired \(F-M\) and \(E_{\rm off}\) includes the matching or truncation remainder. Equations (1)–(5), (8), the physical Vaughan partition and (10) prove (12). A finite implementation retains signed rows and the matching residual explicitly. [Physical ledger in Lean](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Ledger.lean)

## 4. Uniform price of each row

A numerical entry \(a\) in the price column means \(O_{w,\epsilon}(N^{1-a+\epsilon})\), with all dyadic and fixed logarithmic losses absorbed. “Rapid” means \(O_{w,A}(N^{-A})\) for every fixed \(A>0\). Ordinary RH concerns only the Riemann zeta function; Dirichlet GRH includes conductor one.

| Row in (12) | Positive saving or absolute price | Hypothesis and range |
|---|---|---|
| \(E_{\rm loc}\) | \(O_\epsilon(N^{1/2+\epsilon})\), plus \(O(N/L^2)\) for the sharp collar | Pole, Euler and trivial-zero parts unconditional; collar uses GRH |
| \(-\sum Z_1\) | (9) | Unconditional, unweighted, full range |
| \(-\sum\psi Z_1\) | \(O(N/L^3)\) | Dirichlet GRH |
| \(+\sum\psi Z_2\) | \(O(N/L^2)\) | Dirichlet GRH |
| \(I_c\) | Rapid | Unconditional, \(2v<1/2\) |
| \(C_F\) | \(\min\{\rho/2,v/4,(v-\rho)/2,(1/2-v)/4\}\) | Dirichlet GRH, \(0<\rho<v, D\gg Q/L^4\) |
| \(E_{\rm pp}\) | \(v/4\) | Unconditional, small-gcd physical multiplier powers |
| \(E_{\rm short}\) | Rapid | Unconditional, genuine-prime multiplier and short \(u/g\) |
| \(E_0\) | \((v-\rho)/2\) | Ordinary RH, small gcd, all its active \(h\) |
| \(E_{\rm slow}\) | \(\min\{\beta_*/2-3\rho/2-3\sigma,\ v/2-2\rho-3\sigma,\ v/2-p_*\}\) | First bound unconditional, other two on ordinary RH |
| \(E_{\rm off}\) | Rapid | Smooth critical partition, AB1's padded window and its truncations |
| \(R_\ge\) | AD2 (19), box-dependent, see (14) below | No uniform positive saving for these expanded-band estimates |

The separate stripping allowance \(C_{\rm end}=2W^2\lfloor\sqrt N\rfloor\log^2N\) has saving \(1/2\) up to logs. The last row and \(R_<\) together are the single all-level residual. The logarithmic bounds in the first four rows give no fixed power saving for their sum.

## 5. Exact rational optimization and the high-level test

First optimize the **power-priced rows with the fast ridge kept at all levels**, using the displayed AB1 estimates on the old cut and AC1's geometric estimate outside it. Write \(r=\rho,\ b=\beta_*,\ p=p_*,\ s=\kappa_{\rm pow}\) in this paragraph only. The LP is
\[
 \begin{gathered}
 0<r<v<1/4,\quad 0<b<1/2,\quad r+\sigma<p<v/2,\quad \sigma=1/256,\\
 s\le r/2,\quad s\le v/4,\quad s\le(v-r)/2,\quad s\le(1/2-v)/4,\\
 s\le b/2-3r/2-3\sigma,\qquad s\le v/2-2r-3\sigma,\qquad s\le v/2-p .
 \end{gathered} \tag{13}
\]
The remaining constraints \(2(r+\sigma)<1/2,\ p<1/4,\ UV\ll D,\ G\ll U\) follow. In particular \(N^{1/2}/(UV)\ge N^{\delta_0}\) and \(Q/L^4\gg UV\) eventually. AC1's extra restriction \(r<1/6\) is for its length projection; we use its speed projection. All numerical points below also satisfy \(r<1/6\). The strict lower speed condition in (13) makes the fast packet describable by its actual speed alone. Keeping the old cut as a separate predicate also works in the upstream estimates. The auxiliary frequency buffer in the Poisson/saddle truncation can be chosen after the outer epsilon. No fixed saving is charged merely for the width of the strict Type I gap, since arbitrarily many integrations by parts are available at each fixed positive gap.

At the canonical point choose \(b=v-r=59/256\), the AB1 balancing level. For the four AE3 entries the savings are \(1/512,\ 15/256,\ 59/512,\ 17/256\). The centered price is therefore \(O_\epsilon(N^{511/512+\epsilon})\). The completion zero has exponent \(453/512\). The two old-cut level estimates both have exponent \(231/256\), and the near-speed estimate has exponent \(127/128\). The fixed-point minimum saving in (13) is \(1/512\).

| Cut selection | \(v\) | \(\rho\) | \(\beta_*\) | \(p_*\) | Best price in (13) |
|---|---:|---:|---:|---:|---:|
| All four fixed, canonical | \(15/64\) | \(1/256\) | \(59/256\) | \(7/64\) | \(1/512\) |
| Fixed canonical \(v,p_*\), other cuts free | \(15/64\) | \(1/64\) | \(7/32\) | \(7/64\) | \(1/128\) |
| Fixed canonical \(v\), other cuts free | \(15/64\) | \(27/640\) | \(123/640\) | \(15/256\) | \(27/1280\) |
| Closure only, all cuts free | \(1/4\) | \(29/640\) | \(131/640\) | \(1/16\) | \(29/1280\) |

For the second row the last inequality of (13) is already an upper certificate. For the last two take positive dual weights \(4/5,1/5\) on \(s\le r/2\) and \(s\le v/2-2r-3\sigma\). The \(r\)-coefficient cancels exactly and gives \(s\le v/10-3\sigma/5\). Set \(s(v)=v/10-3\sigma/5,\ r=2s(v),\ b=v-r,\ p=v/4\). On \(15/64\le v<1/4\) substitution satisfies all inequalities. This can also be checked at the two ends since each slack is affine. At \(v=1/4\) the Type I power gap closes. Thus the supremum \(29/1280\) is sharp for (13) and **no admissible rational quadruple attains it**. The third row changes the extent of the fast speed range. These are optima for the specified estimates and objectives. [Rational LP proofs](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Exponents.lean)

**Including all fast high levels changes the feasibility question.** Already take \(g=d=t=1\). Use dyadic exponents \(a\asymp N^\alpha,\ p_{\rm mult}\asymp N^\beta,\ z_{\rm free}\asymp N^\gamma\), \(\lambda=1/2-\gamma\), \(z_\ell=\log_N k\), and \(p_s=\log_N P\) for the speed. The maximum \(h\)-dyad has length \(N^\lambda\). AD2's closed scale domain has
\[
 0\le\lambda\le1/2,\quad v\le\alpha\le1/2+\lambda-v,\quad
 \beta=1/2+\lambda-\alpha,\quad \lambda\le p_s\le1/2+\lambda,\quad 0\le z_\ell\le1/2 .
\]
For the **expanded** level in (10) let \(j=(z_\ell-\lambda)_+\), \(T_s=p_s+(p_s-1/2)_+\). At that scale AD2's Dirichlet-GRH exponent is
\[
 E_D=\min\left\{1+\tfrac12\min(2\lambda-j,\ T_s-2j,\ T_s+p_s-\alpha-j),\
              1+\tfrac12\max(\lambda-j,2\lambda-\alpha)\right\}. \tag{14}
\]
A general \(g=N^\theta,d=N^\nu\) restricts the lengths further, with \(0\le\nu\le\theta\le\rho\). The unit-\(g,d\) domain suffices for the obstruction. At \(\lambda=0\) there is a \(k^{-1/2}\) band saving at all speeds. At \(\lambda>0\) the factor in the expanded band is \(\sqrt{\min(H_0,K)/K}\), \(H_0=\max(1,u/Q)\) on the dyad \(k\asymp K\). Keeping \((hd,r)=1\) externally and expanding only the \(b\)-condition gives another geometric grouping. Its individual level bands differ. [AD2, (11)–(12), (18)–(19)](../wave10_1plus1_topedge_duality/THEOREMS.md)

For **every** admissible set of cuts in (13) take
\[
 \lambda=\tfrac12,\quad \alpha=v,\quad \beta=1-v,\quad\gamma=0,\quad
 p_s=\tfrac34,\qquad z_\ell=\tfrac12(\beta_*+\tfrac12).
 \tag{15}
\]
Here \(z_\ell>\beta_*,\ p_s>p_*\), and the expanded long-prime guard \(z_\ell\le\alpha+\lambda\) holds strictly. An exponent \(\alpha=v\) allows a dyad with \(a>U\); \(\gamma=0\) allows a bounded positive free integer. Likewise \(u\asymp N,\ |s|\asymp N^{1/4}<r\asymp Q\), and \(|h|\asymp Q\) is permitted by the transform. Divisibilities still apply, in particular \(k\mid hdb\); terms with \(k\mid h\) are part of an individual expanded trace. Substitution gives \(j=0,\ T_s=1,\ E_D=1+(1-v)/2\), or \(177/128\) at \(v=15/64\). Conversely \(j\ge0,\ \lambda\le1/2,\ \alpha\ge v\) give \(E_D\le1+(1-v)/2\) directly from the second branch of (14). Thus (15) attains the exact maximum of this **upper-envelope calculation** on the high bands. Its value measures the inequality, not an observed magnitude or a lower bound for the signed sum.

In particular the proposed rational price problem with \(s>0\) and \(E_D\le1-s\) on *every* fast high-level box is infeasible. If the LP allows a negative saving, the sharp constraint contributed by (14) is \(s\le(v-1)/2<-3/8\). Along the feasible family following (13) all the other power prices exceed this negative number. The supremum for that extended envelope is \(-3/8\), approached only from below. No argument in this maximization bounds the sum of the signed boxes more sharply by regrouping them. AC1's per-level near-speed estimate \(N^{1+\epsilon}P/(k\sqrt U)\) loses its \(1/k\) gain on summing a dyadic interval of levels and is insufficient on (15). Setting \(\beta_*=1/2\) would put essentially every active level into the hypothesis; it lies outside the open level-split question. [AC1, (9)–(13a)](../wave9_1plus1_maass_ridge_extension/THEOREMS.md) · [AD2, §§4–6](../wave10_1plus1_topedge_duality/THEOREMS.md)

## 6. Pointwise implications for two primes

**All-level single-ridge reduction.** Assume Dirichlet GRH. Fix the canonical parameters, or fixed admissible parameters for which (13) has a positive saving. Let \(R_{\rm all}=R_\ge+R_<\), with both real spectral families of (11). If, for some fixed \(\kappa>0\), every sufficiently large even \(N\) satisfies
\[
                  R_{\rm all}(N)\ge -(1-\kappa) M(N),                  \tag{16}
\]
then every sufficiently large even \(N\) is a sum of two genuine primes.

Indeed, the first eleven rows of (12), including the sharp collar when used, sum to \(o(M(N))\) by the ledger. In a power estimate choose its outer epsilon smaller than the saving before letting \(N\) grow. Hence \(R_\Lambda\ge(\kappa-o(1))M(N)\). For an endpoint \(p^j\le N,\ j\ge2\), one has \(p\le\sqrt N\) and \(\sum_{j\ge2:p^j\le N}\log p\le\log N\) at each fixed \(p\). For each such endpoint the other is determined and costs at most \(\log N\). Including both orientations gives \(C_{\rm end}\) from §4. Since \(C_{\rm end}=o(M(N))\), eventually \(R_\Lambda>C_{\rm end}\). The remaining positive weight contains \(p_1+p_2=N\) with both \(p_i\ge2\) prime. At \(N>4\) both are odd. Even a positive Mangoldt convolution below the cap can consist entirely of proper powers.

A smaller single residual is available whenever a **disjoint** collection of complete expanded fast level bands has \(E_D\le1-\delta\) with one fixed \(\delta>0\) in (14). Remove those bands from \(R_{\rm all}\) and add their signed mass to the priced rows. There are at most logarithmically many dyads in each of a fixed number of coordinates. Their total is \(O_\epsilon(N^{1-\delta+\epsilon})\), including the rapid spectral complements. The same proof of (16) now applies to the residual consisting of the low levels and the remaining fast high bands. This removes, for example, power-priced high levels at the bounded-\(h\) unit edge. The bands in (15) survive that test. [AD2, §§4–6, level-band estimates](../wave10_1plus1_topedge_duality/THEOREMS.md)

**Low-level criterion with its outstanding input.** If instead the hypothesis in (16) is imposed on \(R_<\), the same conclusion follows with the additional signed lower bound \(R_\ge\ge-o(M(N))\), or with the following precise finite reserve. Denote effective one-sided allowances for the eleven common rows by \(c_i(N)\) and for the fast high row by \(c_H(N)\). At each target it suffices that
\[
 R_<\ge-(1-\kappa)M,\quad R_\ge\ge-c_H,\qquad
            C_{\rm end}+\sum_{i=1}^{11}c_i+c_H <\kappa M .             \tag{17}
\]
Substitute the bounds in (12). This proves the low-level implication, while (14)–(15) explain why (17) has an extra analytic premise. If “Maaß” means cusp forms only, the omitted continuous stationary integral would also need its own lower allowance. It is included in (16) and (17).

For **every** even \(N\ge4\), require an integer \(N_0\ge4\), verification for all even \(4\le N\le N_0\), and the corresponding targetwise bounds and strict reserve for every larger even \(N\). Split at \(N_0\). This is an effective-overlap condition: asymptotic constants alone do not connect an unspecified starting point to the published verification through \(4\cdot10^{18}\). The package proves both finite implications with variable \(N_0\) and the divisor definition of primality. [Lean theorems](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Goldbach.lean) · [Oliveira e Silva, Herzog and Pardi, published finite verification](https://doi.org/10.1090/S0025-5718-2013-02787-1)

## 7. Target mean square and the exceptional set

Let \(Y\le N\le2Y\), and take \(0<\kappa<1\) for this count. For the all-level speed projection in (16),
\[
  \sum_{\substack{Y\le N\le2Y\\2\mid N}}|R_{\rm all}(N)|^2
                      \ll_\epsilon Y^{5/2+\epsilon}\qquad(\text{Dirichlet GRH}).
 \tag{18}
\]
The transfer from AC1 uses the following properties of the masks. Restore all levels and all \(s\) in the active prime-multiplier polynomial. One may restore the short \(b\)-slice too at a rapid error on the nonzero high slice, by the individual \(h\)-decay in §3. For the restored sum the gcd-restricted left polynomial has squared fraction-sample norm \(O_\epsilon(Y^{2+\epsilon})\): opening the gcd gives divisor pairs \(g,b_0\), lifts of multiplicity at most \(gb_0\) and reduced polynomial length \(O(Y/(gb_0))\). The lifted sieve price is \(O_\epsilon(Y^{2+\epsilon}/(gb_0))\) before the harmonic sums. Restricting the multiplier to primes preserves the divisor bound on these common coefficients. Under Dirichlet GRH the right prime/Mangoldt polynomial at a critical denominator is \(O_\epsilon(Y^{3/4+\epsilon})\), by Gauss expansion, with polylogarithms allowed at the lower critical endpoint. The \(1/Y\) normalization and dual additive large sieve in the target give the asserted \(O_\epsilon(Y^{3/4+\epsilon})\) RMS.

For the excluded \(s=0\) and slow \(s\ne0\) classes AC1 §6 gives RMS \(O_\epsilon(Y^{1/2+\max(p_*,\rho+\sigma)+\epsilon})\); the zero class alone costs \(O_\epsilon(Y^{1/2+\rho+\epsilon})\). This uses the absolute multiplier-divisor bound, valid also for the prime selector. A blockwise short \(b\)-cut at fixed \(g,D\) is an interval. Smooth moving tests separate before the target sieve, and a moving sharp product cutoff separates by half-integer Perron with logarithmic cost. The selected prime predicate is independent of the target. This argument redoes the coefficient estimate for prime multipliers. A pointwise price for an entire proper-power component alone would not bound its projected subbands. Applying the rapid complement in (11) gives (18) for the stationary sum itself. [AC1, §§5–6, (15)–(18), speed projection](../wave9_1plus1_maass_ridge_extension/THEOREMS.md)

If (16) fails then \(|R_{\rm all}(N)|>(1-\kappa)2C_2I_wY\). Chebyshev in (18) gives
\[
 \#\{N\in[Y,2Y]:2\mid N,\ R_{\rm all}(N)<-(1-\kappa)M(N)\}
 \ll_{w,\epsilon}(1-\kappa)^{-2}Y^{1/2+\epsilon}.                    \tag{19}
\]
For sufficiently large \(Y\) and fixed \(\kappa\), every even target lacking two genuine primes belongs to this set by §6. Equivalently an RMS exponent \(3/4+\epsilon'\) gives \(1/2+2\epsilon'\) in the count; rename epsilon. The requirement \(\kappa<1\) gives a positive linear threshold for this argument.

For \(R_<\), (19) holds **if the same second moment is supplied for \(R_<\)**. The bound on \(R_<+R_\ge\) does not imply this. For example, signed finite sequences \(a_N=-N,\ b_N=N\) have a zero sum at every target and order-\(Y\) RMS separately. This illustrates the inference about norms, without modeling the arithmetic coefficients. Even a pointwise \(O(N^{1-\delta})\) estimate for \(R_\ge\) with a small \(\delta>0\) would not transfer the \(3/4\) RMS exponent by triangle inequality. It *would* transfer the fixed-margin count by comparing thresholds, for example \((1-\kappa)M\) and \((1-\kappa)M/2\), at sufficiently large \(Y\). The Lean finite count uses the energy of the tested sequence, or the row and column bounds for its own Gram matrix. [AC1, (21)](../wave9_1plus1_maass_ridge_extension/THEOREMS.md) · [Finite one-sided exceptional and Bessel theorems](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Goldbach.lean)

## 8. Reproduction and proof boundary

The exact Python certificate uses 520 primitive samples across equal and distinct endpoint tests, signed rational weights, and masks attaining both 0 and 1 as well as intermediate values. It compares the direct bilinear expression with the transferred expression and compares the mixed sums separately. One exact arithmetic sample has \(N=64,\ q=7,\ a=3,\ p=5,\ n=31,\ h=7,\ s=3\). Here \(g=d=1\) and \(S(3,7(64-31);7)=-1\) by reduction modulo \(1+X+\dots+X^6\). Before the common exterior weight, the expanded levels \(1,7\) contribute \(-1,+1\). The fully restored unit mask is zero. Thus the same nonzero signed level coefficients can disappear from the recombined geometric sample. The LP certificate checks primal feasibility, the dual linear identity, the endpoints of the affine approaching family, and the high-band witness. Lean proves the corresponding statements for variables, including the strict nonattainment result.

The finite convolution lab uses \(w(x)=b(16(x-1/2)),\ \omega(x)=b(4(x-3/4))\), with \(b(t)=\exp(1-1/(1-t^2))\) for \(|t|<1\) and zero elsewhere. The common normalization \(c_*\) cancels any constant rescaling of \(\omega\). The canonical \(Q_1\) is less than one at the four test targets; at \(q=1\) even the small-gcd \(r=1\) row can then occur. The JSON records that finite residual explicitly. A second split at \(Q_1=Q/3\) exercises an interior transition. Its sharp version exercises (8). The proper-power endpoint cost is recorded as the actual difference of physical Mangoldt and true-prime weights.

| \(N\) | Physical \(R_\Lambda\) | True-prime mass | \(\sum m_q\) | \(\sum\psi m_q\), smooth \(Q/3\) | Critical right correction, same mask |
|---:|---:|---:|---:|---:|---:|
| 144 | 35.674603 | 35.674603 | 4.141086 | 3.780289 | 0.360797 |
| 256 | 15.070189 | 0 | −1.544847 | −1.173588 | −0.371259 |
| 400 | 0 | 0 | −11.155093 | −9.526506 | −1.628587 |

In each row the last two columns add to the full physical mixed term. The small side has *two* copies of its mixed term before (5). The finite program reconstructs \(Z_1,Z_2\) separately using \(Z=M-D-T\) with all three trivial-zero densities. It computes physical coefficients through the Vaughan divisors, then reconstructs the zero, slow and fast expanded-level contributions independently by complete geometric inversion. In that inversion
\[
 \sum_{\ell\equiv h\ (q)} V_{u,1}(q,\ell,n)
 =\frac{u}{N}\sum_z w(uz/N)h(q/Q,(uz+n-N)/N)e_q(-hz).
\]
The literal \(\ell=0\) transform must be subtracted at \(h=0\bmod q\) **before** dividing the nonzero frequencies into expanded levels. All test targets have \(\lfloor G\rfloor=1\). The finite geometric experiment uses disjoint modulus dyads; the analytic spectral estimates use smooth tests. Finite inverse traces include the off-window and holomorphic complements. At \(N=6\) the active candidate range is empty, since \(\lfloor3N/4\rfloor=4\) equals the short cutoff. All three spectral columns then equal exactly zero, and the prime pair \(3+3\) gives positive physical mass. For the three targets with active candidates, individual spectral masses cannot be read off from these geometric totals and are marked null. The lab increases continuous quadrature from 1,024 to 2,048 points in verification; the reported Euler-product tail allowance is independent of that quadrature comparison. These measurements give no all-target constant or spectral lower bound. [Verification lab](grand_kuznetsov_lab.py) · [Complete signed rows and certificates](results.json)

The stand-alone Lean 4.36.0 library has no external packages. Its local Foundation and MeanSquare modules retain the proved finite arithmetic from the AE3/AC1 libraries so the build uses only the toolchain. The new modules prove the finite asymmetric/symmetric splice, divisor masks, signed physical ledger, rational constraints and their LP certificates, effective prime implications, Bessel and failure counts. The matched spectral rows, integral/pole samples, analytic inequalities and the finite range of target verifications are inputs to the physical implication. RH, Dirichlet GRH, the trace formula and the infinite zero bounds have no formal proofs in this package. The audit checked 24 source modules and 1,120 library declarations, including 768 theorems. It visits private and generated declarations and checks that every source module is loaded. [Splice](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Splice.lean) · [Ledger](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Ledger.lean) · [Powers](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Exponents.lean) · [Goldbach and exceptions](../../lean/GrandKuznetsovGoldbach1Plus1/GrandKuznetsovGoldbach1Plus1/Goldbach.lean) · [Axiom audit](../../lean/GrandKuznetsovGoldbach1Plus1/VerifyAxioms.lean)

Run from the workspace root with Python 3 and NumPy installed.

~~~sh
scope=(systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
"${scope[@]}" python3 tracks/wave12_1plus1_grand_kuznetsov_reduction/grand_kuznetsov_lab.py --verify
cd lean/GrandKuznetsovGoldbach1Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh GrandKuznetsovGoldbach1Plus1
~~~
