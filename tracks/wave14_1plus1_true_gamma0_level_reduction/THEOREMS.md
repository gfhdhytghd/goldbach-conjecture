# AH4 · One outer divisor and the true congruence levels for binary Goldbach

The complete stationary sum over **all** outer retained divisors \(k\ge2\) costs \(N^{127/128+\varepsilon}\) pointwise on ordinary RH at the canonical cuts. Its target RMS is \(O_\varepsilon(Y^{39/64+\varepsilon})\) unconditionally. Under Dirichlet GRH the single outer tag \(k=1\) consequently has its own second moment \(O_\varepsilon(Y^{5/2+\varepsilon})\).

Inside that tag the trace levels are the squarefree \(\ell\mid (hd,r)\). At \(\ell\ge N^{3/8}\), under Dirichlet GRH, the **whole signed high-level tail** equals an explicit conductor-one right-endpoint contribution up to \(O_\varepsilon(N^{105/128+\varepsilon})\) pointwise and \(O_\varepsilon(Y^{89/128+\varepsilon})\) in target RMS. For a pointwise test one can further replace the correction by a real Ramanujan divisor sum. Its additive denominators are at most \(Q/N^{3/8}\). Thus only low true-level spectra enter the corrected Goldbach margin. Dropping the correction altogether requires the length conditions in §6. The bounds leave some high true levels at the longest Poisson lengths. The all-even margin is an additional hypothesis.

## 1. Normalization, hypotheses and supplied analytical inputs

Use \(e_b(x)=\exp(2\pi i x/b)\), including \(e_1(x)=1\) at integers. Let \(N\) be even, \(Q=\sqrt N\), and take fixed smooth \(0\le w\le W\) compactly supported in \((3/8,5/8)\), with \(w(1/2)>0\). Put
\[
 R_\Lambda=\sum_{m+n=N}\Lambda(m)\Lambda(n)w(m/N)w(n/N),\quad
 M=2 C_2 I_w N\prod_{p\mid N,\ p>2}\frac{p-1}{p-2},\quad
 I_w=\int w(y)w(1-y)\,dy,\quad C_2=\prod_{p>2}(1-(p-1)^{-2}).
\]
In particular \(M\ge c_w N,\ c_w=2C_2I_w>0\). An unqualified target RMS is the square root of the mean over \(\mathcal I=[Y,2Y]\cap2\mathbb Z\), with \(|\mathcal I|\asymp Y\). The little-oh moment threshold \(o(Y^{5/2})\) corresponds to a fixed RMS exponent strictly below \(3/4\).

Unconditional estimates use no zero hypothesis. Ordinary RH means that all nontrivial zeros of \(\zeta\) have real part \(1/2\). Dirichlet GRH makes this assertion for every primitive Dirichlet \(L(s,\chi)\), including conductor one. Imprimitive characters have their missing Euler factors treated separately. No cuspidal \(L\)-function zero hypothesis enters any estimate.

Use \(U=V=\lfloor N^v\rfloor,\ G=N^\rho,\ 0<\rho<v<1/4,\ \sigma=1/256,\ \rho+\sigma<p_*<v/2\). The canonical triple is \((v,\rho,p_*)=(15/64,1/256,7/64)\). In the critical partition \(Q/\log^4(2N)\ll D\ll Q,\ q=gr\asymp D,\ q\le Q,\ r>1,\ g\le G\). After the physical proper-power and short-product subtractions the multiplier is
\[
 u=ap_0=gb,\qquad
 \alpha_u=\sum_{ap_0=u,\ a>U,\ p_0>V\ {\rm prime}}\mu(a)\log p_0 .
\]
Factor dyads are \(a\asymp A,\ p_0\asymp B,\ u\asymp X\asymp AB\), \(u\ll N\). Let \(d\mid g,\ t=g/d,\ t\mid N-n,\ n'=(N-n)/t\). In the opened trace \(g\) is a candidate divisor. The physical unit conditions are restored by the signed sums. The regular trace has \(h\ne0\); retain this selector when opening a unit mask. Its summand, before the unit and divisor selectors, is
\[
 c_*\,\mu(d)t\,\frac{\alpha_u}{u}\,\Lambda(n)w(n/N)W_D(gr)
 V_{u,g}(r,h,n)\ \frac{\xi(s/r)}r e_r(-sdb) S(s,hn';r),
\quad S(s,T;r)=\sum_{v_0(r)}^* e_r(sv_0+T\bar v_0).                 \tag{1}
\]
Here \(c_*\) is the bounded delta normalization, \(W_D\) the smooth critical cutoff, \(\xi\) real even of compact support in \((-1,1)\) with \(\sum_{j\in\mathbb Z}\xi(x+j)=1\), and
\[
 V_{u,g}=\int w(y)\mathcal H(gr/Q,y+n/N-1)e(-Nhy/(ur))\,dy .
\]
For the usual unit-mass bump \(\omega\) on \([1/2,1]\), \(\mathcal H(x,z)=\sum_{j\ge1}(\omega(xj)-\omega(|z|/(xj)))/(xj)\) and \(c_*=Q/\sum_j\omega(j/Q)\). Fixed scaled derivatives of the critical compact tests cost powers of \(\log N\). [Heath-Brown, *A new form of the circle method*](https://ora.ox.ac.uk/objects/uuid%3Abbd3c62f-f010-44b5-8be5-87e903fb0084)

The zero-speed row has \(s=0\). The slow row has \(s\ne0\) and either \(|s|db/Q\le N^\sigma\) or \(P=|s|du/D\le N^{p_*}\). The former is eventually inside the latter. The fast row contains **every** other speed. In the supplied AH1/AF2 trace matching its real cuspidal and Eisenstein stationary part differs from this geometric row by \(O_J(N^{-J})\) for every fixed \(J\). The window is \(1/4\le 2|\tau|/A_\pm\le4\), \(A_\pm^2=(2\pi P)^2\mp (4\pi g\sqrt{|shn'|}/D)^2\) for \(shn'\gtrless0\). Opening \(\ell\mid(hd,r)\) leaves the smooth modulus test and its saddle unchanged. The trace formula at infinity then runs over multiples of \(\ell\) at outer tag one. Oldforms and Eisenstein series are included. A trace level need not equal the exact conductor of each primitive form. Polynomially many exterior terms and polynomial spectral mass on shells are absorbed in the arbitrarily rapid off-window bound. [Pascadi, §3, *Forum of Mathematics, Pi* 14 (2026)](https://arxiv.org/abs/2404.04239)

We use the supplied AF2 physical ledger and AH1 target matching as analytical inputs. For clarity, the ledger before the new partition is \(R_\Lambda=M+C+R_{\rm all}\). In the sign convention of positive zero multiplicities the eleven rows in \(C\) are the local error, the two mixed sums \(-\sum Z_1,-\sum\psi Z_1\), the double sum \(+\sum\psi Z_2\), direct Type I, centered large gcd, multiplier powers, short products, completion zero, slow speeds and the off-window error. Their respective absolute estimates are
\[
 O_\varepsilon(N^{1/2+\varepsilon})+O(N/\log^2 N),\quad o(M),\quad
 O(N/\log^3 N),\quad O(N/\log^2 N),\quad \mathrm{rapid},\quad
 N^{1+\varepsilon}(G^{-1/2}+V^{-1/4}+\sqrt{G/U}+(U/D)^{1/4}),
\]
\[
 N^{1+\varepsilon}V^{-1/4},\quad \mathrm{rapid},\quad
 N^{1+\varepsilon}\sqrt{G/U},\quad N^{1+\varepsilon}N^{p_*}/\sqrt U,\quad \mathrm{rapid}
\]
with implicit constants on power bounds. The full unweighted mixed estimate, direct Type I, physical multiplier-power, short and transform estimates are unconditional. The local power price is unconditional. The optional sharp collar, small-modulus mixed and double estimates, and the centered bound use Dirichlet GRH. The two active prefix prices use ordinary RH. The physical matching preserves the exact prime selector, the short-\(b\) boundary, and the original \(g>G\) subtraction, including \(r=1\). The full mixed estimate is applied before any level selection. These are the inputs from AH1 §§1, 3, 6–7 and AF2 §§2–4. The deductions below apply to this specified ledger.

Write \(R_0=D/g,\ H_0=\max(1,X/Q)\). For nonzero dyads \(s\asymp\pm S,\ h\asymp\pm H\), integration by parts in \(V\) permits
\[
 H\ll N^\eta XD/(gN)\ll N^\eta H_0/g,\quad
 SH\ll N^\eta P/(gd),\quad SH/R_0\ll N^\eta P/Q.                  \tag{2}
\]
Here and below the initial truncation \(\eta>0\) can be as small as needed for the final \(\varepsilon\). Outside the buffered support the summed error is rapid. Active nonzero rows have \(X/D\gg N^{-\eta}\).

## 2. All outer divisors above one

The retained expansion is \(\mathbf1_{(hd,r)=1}\sum_{k\mid(r,b)}\mu(k)\). Periodization and additive orthogonality give, at each tuple,
\[
 \frac1r\sum_{s\in\mathbb Z}\xi(s/r)e_r(-sx)S(s,T;r)
 =\mathbf1_{(x,r)=1}e_r(T\bar x),                                   \tag{3}
\]
with the right side defined as zero on nonunits. If \(k\mid r,b,\ k>1\), \(db\) is a nonunit. For any complete band or tail \(\mathcal K\subset[2,\infty)\) independent of \(s\), the geometric fast term is exactly \(-Z_{\mathcal K}-B_{\mathcal K}\), the negative zero and slow rows with the same selectors. The stationary term has the same identity up to rapid error. No lower power of \(N\) is needed in the cutoff on \(k\).

For reference, the estimates behind the summation are as follows. For \(m_*\mid u\) the absolute scalar on an active multiplier dyad costs \(N^\varepsilon/m_*\). On ordinary RH the signed scalar with a common polynomial-height multiplicative twist costs \(N^\varepsilon/\sqrt{m_* A}\). Put \(c=(a,m_*)\). Then \(a=ca'\), \((a',m_*)=1\) on nonzero Möbius support, and \(m_*/c\mid p_0\). At fixed \(p_0\) the Möbius interval costs \(O_\varepsilon(N^\varepsilon\sqrt{A/c})\). There are \(O(Bc/m_*)\) choices on a nonempty dyad. Divide by \(X\) and sum over \(c\mid m_*\). The same argument admits extra coprimality conditions in the free Möbius sum.

We use the standard conditional estimates for these intervals also below. On \(\Re s\ge1/2+\eta\), reciprocal primitive Dirichlet \(L\)-functions under Dirichlet GRH are \(O_{\eta,\epsilon}((q(2+|\Im s|))^\epsilon)\), with the conductor-one reciprocal vanishing at the pole. Deleting primes of an integer of polynomial size costs \(N^{o(1)}\) there, by the finite Euler product. Half-integer truncated Perron and a shift to this line give the twisted Möbius interval estimate, including at the principal character. In ordinary RH applications only the reciprocal zeta function occurs. For a nonprincipal character, the same argument with \(-L'/L\), using the GRH zero count on unit height intervals, gives \(O_\varepsilon(\sqrt B N^\varepsilon)\) for a twisted log-prime sum on a \(B\)-dyad. Removing higher powers costs \(O(\sqrt B\log^2 N)\). Truncation and twist heights are polynomial and all interior exponents can be reduced before applying these estimates. [Simonič, *Estimates for L-functions in the Critical Strip Under GRH*](https://link.springer.com/article/10.1007/s00009-023-02289-2) · [Ernvall-Hytönen and Palojärvi, character explicit formulas](https://arxiv.org/abs/2003.01925)

At zero speed unit \(h\) gives \(S(0,hn';r)=c_r(n')\), a Ramanujan sum. Writing \(f(y)=w(y)\mathcal H(gr/Q,y+n/N-1)\) and \(\lambda_0=N/(ur)\), Möbius inversion and Poisson give
\[
 \sum_{(h,r)=1}\widehat f(\lambda_0h)
 =\sum_{j\mid r}\frac{\mu(j)}{j\lambda_0}\sum_z f(z/(j\lambda_0)).
\]
The inner sum is empty for sufficiently small \(j\lambda_0\) and has \(O(j\lambda_0)\) terms otherwise. This resummed factor and its required scaled derivatives cost \(N^\varepsilon\). The divisor formula gives \(\sum_{n:t\mid N-n}|\Lambda(n)c_r(n')|\ll_\varepsilon (N/t)N^\varepsilon\), since \(r\ll N/t\). For \(k\ge K\), the sum of \(1/r\) on each dyad of multiples of \(k\) costs \(O(1/k)\). Applying the two scalar bounds with \(m_*=gk\) gives a zero price \(N^{1+\varepsilon}/K\) unconditionally and \(N^{1+\varepsilon}\sqrt{G/(UK)}\) on ordinary RH.

For a nonzero slow dyad, \(a_1=h\bar v_0\bmod r\) is a unit. At fixed \(N,t\) the right progression polynomial in \(n'\), sampled at distinct reduced \(a_1/r\), has norm \(\ll N^{1+\varepsilon}/t\) by the primal additive large sieve. Its length is \(O(N/t)\) and \((D/g)^2\ll N/t\). The exterior \(t\) restores \(N^{1+\varepsilon}\). In the other coefficient the phase is \(e_r(sh\bar a_1)\). Each nonzero product has divisor-many preimages, and each residue has \(O(1+SH/R_0)\) possible products. Normalized Parseval, Cauchy over \(k\mid r\) at the same modulus, and \(\sum_{r:k\mid r}1/r\ll1/k\) bound the squared coefficient norm by
\[
 N^\varepsilon SH(1+SH/R_0)\sum_{k\asymp K} k^{-1}\sup |A_{s,h,k}|^2 .
\]
Here \(A_{s,h,k}\) is the \(gk\mid u\) scalar with phase \(e_r(-sdu/g)\). The absolute bound is \(N^\varepsilon/(gk)\). The RH bound is \(N^\varepsilon\sqrt{1+P}/\sqrt{gk A}\). Mellin separation of the linear phase in \(u/X\) costs \(O(\sqrt{1+P})\) by weighted Cauchy and Plancherel with one scaled derivative. Equation (2) and \(P\le N^{p_*+o(1)}\ll Q\) now give \(N^{1+\varepsilon} N^{p_*}/\sqrt{UK}\) on RH. The absolute alternative is \(N^{1+\varepsilon}N^{p_*/2}/K\). The sums in \(g,d\mid g\) cost only divisor and harmonic losses. Summing the geometric dyads starting at \(K=2\) proves
\[
 \boxed{\ |R^{\rm ret}_{k\ge2}|\ll_\varepsilon
 N^{1+\varepsilon}(\sqrt{G/U}+N^{p_*}/\sqrt U)\ }.                  \tag{4}
\]
It holds on ordinary RH for the complete signed tail, each individual level, and every such fixed subcollection. At the canonical cuts it has exponent \(127/128\). [Montgomery and Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

For the target norm detect \(t\mid N-n\) and use \(x=(a_1+jr)/(tr)\), \(j\bmod t\). The detector cancels the exterior \(t\). Distinct reduced fractions have spacing \(\gg 1/Y\); repetitions at fixed \(g,d\) have multiplicity at most \(\tau(t)\). Indeed the canceling divisor divides \(t\), and once specified it fixes \(r\) from the reduced denominator. The primal sieve gives \(O_\varepsilon(Y^{2+\varepsilon})\) for the squared samples of the common prime polynomial. The dual large sieve over all integer targets costs \(O(Y)\) in energy, hence \(O(1)\) after restricting to even targets and normalizing. At fixed nonzero \(s,h,g,d\) the coefficient supremum is \(\ll Y^\varepsilon/(grK)\ll Y^{-1/2+\varepsilon}/K\) by the absolute \(gk\) scalar and a divisor count. At zero speed use the signed \(h\)-resummation first. Summing the zero norms over \(g,d\) costs \(Y^{\rho+\varepsilon}\), and the nonzero slow norms cost \(Y^{p_*+\varepsilon}\) by (2). Consequently
\[
 \|R^{\rm ret}_{k\ge2}\|_{\rm rms}\ll_\varepsilon Y^{1/2+p_*+\varepsilon},
 \qquad \sum_{\mathcal I}|R^{\rm ret}_{k\ge2}|^2\ll_\varepsilon Y^{2+2p_*+\varepsilon}
                                                                    \tag{5}
\]
unconditionally. The canonical second exponent is \(71/32\). For a subcollection \(k\ge K>1\) these bounds gain \(1/K\) and \(1/K^2\), respectively.

For the restored all-level second moment, the supplied physical sieve bound on Dirichlet GRH is \(\sum_{\mathcal I}|R_{\rm all}|^2\ll_\varepsilon Y^{5/2+\varepsilon}\). One way to see the normalization is to restore all \(s,k\), open the physical gcd with divisor product \(gk\), and sieve the left polynomial at reduced fractions after dividing the physical index by \(gk\). Its length is \(O(Y/(gk))\), coefficients are divisor bounded, and lifting costs at most \(gk\) in squared norm. Summing after Cauchy at fixed \(q\) gives left energy \(O_\varepsilon(Y^{2+\varepsilon})\). On critical \(q\) the right prime supremum is \(O_\varepsilon(Y^{3/4+\varepsilon})\) by character expansion. Squaring the physical normalization \(Y^{-1}\) and applying the dual target sieve gives \(Y^{5/2+\varepsilon}\). The zero/slow prefixes with \(K=1\) have RMS \(O_\varepsilon(Y^{1/2+p_*+\varepsilon})\) by the preceding proof. Subtract (5) in the actual identity \(R_1=R_{\rm all}-R^{\rm ret}_{k\ge2}\) to obtain
\[
                     \sum_{\mathcal I}|R_1|^2\ll_\varepsilon Y^{5/2+\varepsilon}.
                                                                    \tag{6}
\]
This argument uses independent estimates for both terms in the subtraction.

**Power budgets.** For (4) alone the saving is \(v/2-p_*\). AF2's older joint LP, which used two separate old-slow inequalities, has supremum \(29/1280\). Indeed \(s\le\rho/2,\ s\le v/2-2\rho-3\sigma\) imply \(s\le v/10-3\sigma/5\); the balancing family is \(\rho=2s,\ \beta_*=v-\rho,\ p_*=v/4,\ v\uparrow1/4\). The improved all-slow estimate permits dropping both old-slow inequalities for this ledger. The remaining power-priced rows constrain \(s\) by \(\rho/2,v/4,(v-\rho)/2,(1/2-v)/4,v/2-p_*\). They give \(3s<v/2-\sigma\). The new supremum is \(31/768\): take \(v=1/4-b,\ \rho=(v-2\sigma)/3,\ p_*=\rho+\sigma+b,\ s=\rho/2-b\), \(0<b<1/128\). Substitution gives \(s=31/768-7b/6\). The endpoint closes the strict Type I gap. Neither LP assigns a fixed power saving to the logarithmic mixed and collar bounds.

## 3. Exact unit fibers at a true trace level

Open the remaining \((hd,r)=1\) by \(\sum_{\ell\mid(hd,r)}\mu(\ell)\). Each \(\ell\le Q/g\) is a true \(\Gamma_0(\ell)\) trace in (1). Put \(e=(\ell,d)\), \(f=\ell/e\). Euclid's lemma applied to \(f\mid h(d/e)\) gives \(f\mid h\); also \(f\mid r\). Thus \(f\mid l=(|h|,r)\). If \(H_{\max}<\ell/e\), the window \(0<|h|\le H_{\max}\) is empty. In particular \(H_{\max}<\ell/G\) suffices. On writing \(X=N^{1/2+\lambda},\ g=N^\theta,\ d=N^\nu,\ \ell=N^z\) at the level of powers, the sharper necessary condition from (2) is
\[
 z\le\lambda-\theta+\log_N e\le\lambda-\theta+\nu\le\lambda .
\]
Here \(\gamma=1/2-\lambda\) is the free smooth-factor exponent. A strict violation by a fixed positive amount leaves only a rapid Poisson tail. This includes the proposed \(\lambda+\rho<z\). The finite inequality uses the upper endpoint of the \(h\)-window; equality in an exponent comparison does not imply emptiness.

Write \(r=lm,\ h=l h_1\), so \((h_1,m)=1\). For any signed \(s\) and any class \(u_2\bmod m\), put
\[
 F_{l,m}(u_2,s)=\sum_{\substack{v_0(lm)^*\\ v_0=u_2\bmod m}} e_{lm}(s v_0).
\]
A nonunit class has empty fiber. On a unit class the inverse phase descends exactly to \(e_m(h_1n'\bar u_2)\), and
\[
 F_{l,m}(u_2,s)=
 \sum_{\substack{j\mid l,\ (j,m)=1\\l/j\mid s}}
   \mu(j)\frac lj\,e_m\!\left(\frac{s}{l/j}\bar j u_2\right).          \tag{7}
\]
Indeed insert \(\sum_{j\mid(l,v_0)}\mu(j)\) into all lifts of \(u_2\). A contributing \(j\) is a unit modulo \(m\), and \(v_0=jv\) with \(v=\bar j u_2\bmod m\). The \(l/j\) unrestricted lifts give the indicated additive orthogonality. No division by a nonunit modulo \(m\) occurs. In particular the normalized contribution to the Kloosterman sum is
\[
 \frac{S(s,hn';r)}r
 =\sum_{\substack{j\mid l,\ (j,m)=1\\ i_0=l/j\mid s}}
        \frac{\mu(j)}{jm} S((s/i_0)\bar j,h_1n';m).
\]
The multiplier phase becomes \(e_{jm}(-(s/i_0)db)\). It places no general divisibility condition on \(b\) at a single speed.

There is also a closed form. Write \(l=b_s a_s\), \(b_s=\prod_{p\mid m}p^{v_p(l)}\), \((a_s,m b_s)=1\). On unit classes,
\[
 F_{l,m}(u_2,s)=\mathbf1_{b_s\mid s}\,b_s\,c_{a_s}(s)\,
                         e_m((s/b_s)\overline{a_s}u_2).                \tag{8}
\]
CRT splits the \(a_s\)-unit coordinate from the \(b_s m\)-coordinate. The former contributes \(c_{a_s}(s)\), since multiplying the frequency by a unit preserves a Ramanujan sum. All \(b_s\) lifts in the latter coordinate are units, giving the geometric sum and the phase in (8). Equivalently (7) evaluates to \(c_{a_s}(s/b_s)=c_{a_s}(s)\) when \(b_s\mid s\). From \(c_{p^a}(s)=p^a\mathbf1_{p^a\mid s}-p^{a-1}\mathbf1_{p^{a-1}\mid s}\), (8) has absolute value at most \((l,s)\), and is nonzero exactly if \(b_s\,a_s/\operatorname{rad}(a_s)\mid s\). At \(s=0\) it gives \(\varphi(lm)/\varphi(m)\), and finite Parseval gives \(\sum_{s(lm)}|F|^2=lm\,\varphi(lm)/\varphi(m)\) per unit class. With \(l=2,m=3,u_2=1,s=1\), the only unit lift is 1, so the sum is \(e_6(1)\). Coprimality of \(l,m\) does not force \(l\mid s\). The case \(m=1\) includes \(r\mid h\).

## 4. Whole complementary speeds and the cost of summing levels

The bounds here distinguish a fixed integer \(\ell\) and the signed interval \(L\le\ell<2L\), with its actual Möbius weights. Dyadic tails are sums of these intervals. The estimates for the signed interval on RH require an interval or smooth weight in \(\ell\); an arbitrary subset can destroy the Möbius cancellation.

First complete **all nonzero speeds**. Slow speeds are removed below. For each \(l,j\) in (7) set \(s=(l/j)s_1\) and label the reduced sample by \(a_1=h_1\bar u_2\bmod m\). Thus \(u_2=h_1\bar a_1\). The periodizer is now \(\xi(s_1/(jm))\). Sum in \(s_1\) at fixed \(b\), and subtract \(s_1=0\). For one output unit the exact scalar, apart from \(\mu(j)\), is
\[
 \sum_{g\mid u}\frac{\alpha_u}{u}V
 \left[\mathbf1_{j\mid db}\mathbf1_{db=h_1\bar a_1\bmod m}-\frac1{jm}\right].
                                                                    \tag{9}
\]
Indeed the full character has frequency \(j\bar j u_2-db\bmod jm\). Its vanishing as a residue is equivalent to the two conditions in (9). If \((d,m)>1\) the first term is empty. In it \(j_*=j/(j,d)\mid b\); multiplication by \(d j_*\) permutes the unit residues of \(m\) whenever the term is present. The subtraction has the same scalar at every unit. Smooth \(u\)- and \(n\)-weights in \(V\) are retained throughout.

Here are the details of recombining the true levels. They explain where the gain for a **summed** interval comes from. Write \(l\asymp T,\ m\asymp M_0=D/(gT),\ f=\ell/e\asymp F=L/e\). Only \(F\ll T\ll H\) occurs. Dyadic scales of quantities with integer support are at least a fixed positive constant. At fixed \(g,d,e\) put
\[
 l=f n_0,\quad j=j_f j_n,\quad j_f=(j,f),\quad i=f/j_f .
\]
Since \(\mu(\ell)\mu(j)\ne0\), \(f\) is squarefree, \((f,d)=1,\ e\mid n_0m,\ j_n\mid n_0,\ (j_n,f)=1,\ (j,m)=1\). Conversely use squarefree \(e\mid d,j_f,j_n,i\) with these conditions and \((i,j_f)=1\). This recovers each term exactly once. The sign is
\[
                 \mu(e)\,\mu(i)\,\mu(j_f)^2\,\mu(j_n).              \tag{10}
\]
In particular \(j_f\mid j_*\). The phase variables in (9) and \(Nh/(ur)=Nh_1/(um)\) are independent of \(i\). At fixed \(J_f\asymp j_f\), there are \(O_\varepsilon(N^\varepsilon (T/F)J_f)\) choices of \(n_0,j_n,j_f\). The remaining \(i\)-interval has length scale \(F/J_f\) and the sole arithmetic restriction on its Möbius sum is \((i,dj_fj_n)=1\). Dependence of \(e\mid n_0m\) and \((j,m)=1\) on \(m\) does not constrain \(i\). Absolute summation costs \(O(F/J_f)\). Ordinary RH costs \(O_\varepsilon(N^\varepsilon\sqrt{F/J_f})\) by §2. Finally there are \(O(H/T)\) admissible signed \(h_1\) on each nonempty block. With \(F\) a fixed integer (one \(\ell\)), there are only divisor-many choices of \(j_f\) and \(i\) is determined. All these estimates allow equality faces and constant-length dyads.

**Separation used here and in the target sieve.** On a comparable \(Y\)-block keep the integer dyads \(X,A,B,T,L,J_f\) fixed. Expand smooth factors in compact normalized coordinates. In particular the modulus coordinate is \(g i j_f n_0m/D\); use Mellin inversion in this product before saving in \(i\). In \(V\) the oscillatory argument \(Nh_1/(um)\) has no \(i\); fixed derivatives on the buffered support cost \(N^{O(\eta)}\), or use rapid decay when this argument is large. Repeated integration by parts in the compact Fourier or Mellin transforms makes their absolute majorants integrable, also with the finitely many polynomial derivative costs at the prime endpoint. Separate sharp product inequalities by truncated Perron at the half-integer above the largest permitted integer, at polynomial height. The contour has logarithmic total weight, and increasing its height makes the sum of the cutoff errors arbitrarily small. Moving target thresholds stay outside the synthesis as bounded scalars. The prime predicate remains on \(p_0\). This leaves independent polynomial-height twists where needed in \(i,a,p_0\), or fixed smooth right endpoint amplitudes; it never takes an absolute value of an \(i\)-sum depending arbitrarily on the coefficients before a claimed character cancellation. Enlarging the fixed dyadic ranges to the maximum on \([Y,2Y]\) preserves all support bounds up to constants. A fixed power gap pays the buffers. These arguments apply to the named partitions, not arbitrary target-dependent filters.

**Absolute and ordinary-RH estimates.** Write \(C_{m,a_1}\) for the pre-prime coefficient in (9), including its divisor and \(h_1\) sums, after separation. Before recombination the absolute supremum per output is \(\ll N^\varepsilon/(g j_*m)\). In the first term count one residue class modulo \(j_*m\) in \(b\asymp X/g\), and use \(j_*m\le r\), \(X/D\gg N^{-\eta}\). The flat term has the same bound. Over \(m\asymp M_0\) the corresponding Euclidean norm is \(\ll N^\varepsilon/(g j_*)\). The count in (10) therefore gives norm \(O_\varepsilon(N^\varepsilon H/g)\) unconditionally. On RH use \((J_f/F)^{1/2}/j_*\le1/\sqrt F\). The norm is \(O_\varepsilon(N^\varepsilon H/(g\sqrt F))\); its coordinate supremum gains an additional \(1/M_0\). At one fixed \(\ell\) the absolute norm is \(O_\varepsilon(N^\varepsilon H/(gF))\).

Pairing with the prime progression at fixed \(N\) costs \(N^{1+\varepsilon}\) as in §2. For the target norm use the lifted fractions \(x=(a_1+c m)/(t m),\ c\bmod t\), and the primal/dual sieves of §2 with \(m\) replacing \(r\). Using \(T\ll H_0/g\) in \(1/M_0\ll N^\varepsilon gT/Q\) gives the following table for **all nonzero speeds**, with epsilon losses implicit.

| Projection | Pointwise | Normalized target RMS |
|---|---:|---:|
| Signed interval, unconditional | \(N H_0\) | \(Y^{1/2}H_0^2\) |
| Signed interval, ordinary RH | \(N H_0/\sqrt L\) | \(Y^{1/2}H_0^2/\sqrt L\) |
| Single \(\ell\asymp L\), unconditional | \(N H_0/L\) | \(Y^{1/2}H_0^2/L\) |

Here the sums in \(g,d,e\) are harmless: for example the RH pointwise row has \(\sum_{g\le G}\sum_{e\mid d\mid g}\sqrt e/g^2\). For a fixed \(\ell\), \(e\mid\ell\) and \(e\mid g\); summing in multiples of \(e\) absorbs the extra \(\sqrt e\) whenever passing from a signed-interval \(1/\sqrt F\) estimate to \(1/F\). Explicitly \(e^\alpha\sum_{e\mid g}g^{-b}\ll_\varepsilon N^\varepsilon e^{\alpha-b}\) for \(b\ge1\), over polynomial bounded \(g\). Divisors of that fixed \(\ell\) cost \(N^\varepsilon\).

**Subtracting slow nonzero speeds.** There is no such supported speed for \(L\ge N^{p_*+\delta}\) with fixed \(\delta>0\): \(\ell\le |h|d\ll N^\eta P/(g|s|)\). For general \(L\) the following independent bounds suffice and give single-speed information too. At fixed \(l,j,m\) the inverse-\(s\) phase is \(e_m(s_1 h_1\bar j\bar a_1)\); the reduced input is \(e_{jm}(-s_1db)\). Keep the true-level weight \(\sum_{\ell\mid l(d,m),\,\ell\ \mathrm{selected}}\mu(\ell)\), of size at most \(N^\varepsilon\). It is independent of \(b,s_1,h_1\) after \((h_1,m)=1\). At a nonzero speed the scalar \(A_s\) has absolute bound \(N^\varepsilon/g\), or \(N^\varepsilon\sqrt{1+P}/\sqrt{gA}\) on ordinary RH. In particular there is no factor \(1/\ell\) in this scalar. The precise additive Parseval identity at step \(s=(l/j)s_1\), for fixed common multiplier weights \(b_b\), is
\[
 \sum_{s_1(jm)}\left|\sum_b b_b e_{jm}(-s_1db)\right|^2
 =jm\sum_{w(jm)}\left|\sum_{db=w\ (jm)} b_b\right|^2.               \tag{11}
\]
There are \(O(1+X(d,jm)/(g j m))\) multipliers per occupied class. At \(b_b\ll N^\varepsilon/X\) this costs \(N^\varepsilon(d,jm)/g^2\) on the active range. In the inverse transformation the distinct signed products \(s_1h_1\) have divisor-many representations; a residue contains \(O(1+SHj/(lR_0))\) such products on these dyads. Parseval over \(a_1\bmod m\) (enlarge the unit set after permuting units by inversion), and \(\sum_{m\asymp R_0/l}1/m\ll1\), give squared coefficient norm
\[
 \ll_\varepsilon N^\varepsilon\,\frac{SH}{j l^2}
           \left(1+\frac{SHj}{lR_0}\right)\sup |A_s|^2               \tag{12}
\]
per \(l,j,g,d\). Indeed there are \(O(Sj/l)\) nonzero \(s_1\)'s and \(O(H/l)\) nonzero \(h_1\)'s on nonempty blocks. Separating a sharp speed cut before this use of Parseval preserves these bounds. Summing \(1/l\) and divisor-many \(j\)'s costs \(N^\varepsilon\). Equations (2), (12) give single-speed prices \(N^{1+\varepsilon}\sqrt{P(1+P/Q)}\) unconditionally and also \(N^{1+\varepsilon}\sqrt{P(1+P/Q)}\sqrt{P/A}\) on ordinary RH. At one fixed \(\ell\), summing only \(f\mid l\) gains \(1/f\) before the sum over \(g,d\); \(e\mid\ell,g\) yields the global extra \(1/L\). In (12) one can keep \(l\ge f\) and \(j\gg l/S\) for a particular speed box.

For the target RMS, at fixed \(s,h\) there are divisor-many \(l\mid h\); each fixes \(r=lm\) at a given reduced denominator \(m\). Formula (8) bounds the normalized scalar per reduced numerator by \(Y^\varepsilon(s,h)/(gr)\). After lifting, the same \(\tau(t)\) multiplicity bound applies. For fixed \(h\), \(\sum_{0<|s|\ll S}(|s|,|h|)\ll S\tau(|h|)\), by expanding divisors that have a nonzero multiple in the interval. Hence on an arbitrary such single speed box the RMS is \(\ll Y^{1/2+\varepsilon}P\); at fixed \(\ell\) restrict \(h\) to the multiples of \(f\) and gain \(1/L\) after summation. These arguments allow the moving slow mask by the separation above. In particular the *entire* slow subtraction on any true-level interval costs \(N^{1+p_*/2+\varepsilon}\) unconditionally, \(N^{1+p_*-v/2+\varepsilon}\) on ordinary RH, and \(Y^{1/2+p_*+\varepsilon}\) in RMS unconditionally. These are additive prices where the slow range is present. All subsequent high-cut replacements use \(z_*>p_*\), so their only spectral matching error is rapid.

## 5. Dirichlet GRH and the surviving principal projection

This section uses Dirichlet GRH, including ordinary RH. Work first on dyads as in §4. In (9) split the vector on the units \(a_1\bmod m\) into its mean \(C^\parallel_m\) and its difference from the mean \(C^\perp_{m,a_1}\). We use both endpoints in their original roles. This split is on the reduced numerator before lifting.

For the first term in (9), \(M_*=g j_*\mid ap_0\). If \((d,m)>1\) this term is absent. Otherwise the variable on units is the product \((a/c)(p_0/(M_*/c))\bmod m\), up to multiplication by a unit and inversion, with \(c=(a,M_*)\). The quotient \(M_*/c\) is **either one or the prime \(p_0\)**. On each nonprincipal character the free Möbius factor has size \(\ll_\varepsilon N^\varepsilon\sqrt{A/c}\), since its extra coprimality is to \(M_*\). If \(M_*/c=1\) the free log-prime sum has size \(\ll_\varepsilon N^\varepsilon\sqrt B\) by the nonprincipal explicit formula. If \(M_*/c=p_0\) the prime is fixed, and its normalized quotient has length scale \(Bc/M_*\asymp1\). In both cases the product is \(\ll_\varepsilon N^\varepsilon\sqrt{X/M_*}\). This reasoning uses a genuine prime in the multiplier and treats the principal character separately. After dividing by \(X\), multiplicative Parseval (the factor \(1/\varphi(m)\) is essential) gives
\[
 \sum_{a_1(m)}^*|C^\perp_{m,a_1}|^2\ll_\varepsilon
          N^\varepsilon/(g j_* X)                                    \tag{13}
\]
**before** summing \(h_1,l,j\). The flat term in (9) disappears here. There are no nonprincipal characters at \(m=1\). The local mean of the first term is the signed scalar at \(M_*\mid u,\ (u/M_*,m)=1\), divided by \(\varphi(m)\). The zero subtraction is the scalar at \(g\mid u\), divided by \(jm\). The RH scalar estimate of §2 therefore gives
\[
 |C^\parallel_m|\ll_\varepsilon N^\varepsilon/(m\sqrt{g j_* A}).      \tag{14}
\]
Formulas (13)–(14) concern weights with the product and kernel separated before character Parseval. In particular the oscillatory \(s\)-phase has already been summed, and the principal free prime never receives a square-root estimate.

Use the counting and Möbius cancellation in (10) in these two estimates. The factor \(j_*^{-1/2}\) absorbs \(J_f^{1/2}\). After summing \(h_1,l,j\) on the stated dyads at fixed \(g,d,e\) we obtain
\[
  \|C^\perp\|_{\ell^2(m,a_1)}\ll_\varepsilon
      N^\varepsilon H\sqrt{\frac{M_0}{g X F}},\qquad
  \sup_m |C^\parallel_m|\ll_\varepsilon
      N^\varepsilon \frac{H}{M_0\sqrt{g A F}}.                      \tag{15}
\]
The triangle inequality is over the surviving integer parameters after the \(i\)-sum. This accounts for coherent contributions at the same reduced fraction. At fixed \(\ell\), replace \(F^{-1/2}\) by \(F^{-1}\). No target-orthogonality claim about different \(l\)'s has been used.

**Right principal part.** In the lifted target synthesis write \(x=(a_1+c m)/(t m)\) in lowest terms with positive denominator \(q_x\), and write \(S(-x)=\sum_n\Lambda(n)w_R(n/Y)e(-nx)\) for a separated right polynomial. Put \(I_R=\int w_R(y)\,dy\). Define the explicit continuous principal term and its remainder by
\[
 D_x=\frac{\mu(q_x)}{\varphi(q_x)}Y I_R,\qquad E_x=S(-x)-D_x.         \tag{16}
\]
The unreduced modulus \(t m=q/(dl)\) satisfies \(\ell t m\le q\), since \(f\mid l\) implies \(\ell\mid dl\). In particular every right denominator on the high band is at most \(Q/L\). The principal Dirichlet character inducing (16) has conductor one.

For any fixed denominator \(b_0\), character expansion on its units gives
\[
 |E_{u/b_0}|\ll_\varepsilon Y^{1/2+\varepsilon}\sqrt{b_0},\qquad
 \sum_{u(b_0)}^*|E_{u/b_0}|^2\ll_\varepsilon Y^{1+\varepsilon} b_0.  \tag{17}
\]
In detail the nonprincipal coefficients are Gauss sums times smoothed nonprincipal prime sums divided by \(\varphi(b_0)\). The latter sums save a square root on Dirichlet GRH; \(\sum_\chi|\tau_{b_0}(\chi)|^2=\varphi(b_0)^2\) by orthogonality. Cauchy gives the supremum, and character Parseval gives the second bound. The principal coefficient is \(\mu(b_0)/\varphi(b_0)\); its continuous approximation has error \(O_\varepsilon(Y^{1/2+\varepsilon}/\varphi(b_0))\) by ordinary RH with finite prime deletions. Nonunit prime powers have total weight \(O(\omega_0(b_0)\log Y)\), where \(\omega_0\) counts distinct prime divisors. This proves (17) including \(b_0=1\). Derivative factors from smooth twists are integrable in the separation of §4.

Define \(P_L(N)\) by using \(D_x\) in the complete nonzero-speed geometric sum (9), still multiplying by \(e(xN)\). Define \(D_L(N)\) by using **both** \(C^\parallel_m\) and \(D_x\). Here and below these symbols can denote the dyadic band or its indicated union. They are computable arithmetic corrections. Equivalently, without choosing an expansion of the smooth kernel, carry \(n\) as a real variable in the left coefficient of (9) and replace \(\sum_n\Lambda(n)w_R(n/Y)e(-xn)\) together with its \(n\)-dependent amplitudes by the ordinary integral in \(dn\), times \(\mu(q_x)/\varphi(q_x)\). In this prescription the detector has already been lifted. For \(D_L\), average (9) over the unit \(a_1\) first; the indicator of its unit residue then has weight \(1/\varphi(m)\) whenever \(j\mid db,\ (db,m)=1\). Restore exactly the exterior signs, the divisor factors of (7), and the tests from (1). For its remaining numerator sum use
\[
  \sum_{\substack{a_1(m)^*\\c(t)}} e(xN)\frac{\mu(q_x)}{\varphi(q_x)}
   =\sum_{\substack{w_0\mid t\\(w_0,m)=1}}
       \frac{\mu(tm/w_0)}{\varphi(tm/w_0)}c_{tm/w_0}(N).            \tag{18}
\]
Indeed the unreduced numerators are all classes modulo \(tm\) coprime to \(m\). Sorting by their gcd \(w_0\) with \(tm\) gives a bijection to the units of \(tm/w_0\). These corrections require no Maaß coefficients. The label “principal” here refers to Dirichlet characters of the arithmetic endpoints. The Eisenstein stationary spectrum remains included in \(R\).

**Proof of the pointwise and target prices.** The following bounds are for a signed interval of true levels, with \(N^\varepsilon\) or \(Y^\varepsilon\) implicit. Use the corresponding target scale for \(H_0,A,L\). A high cut beyond the slow range allows \(R_L\) to denote its whole stationary contribution. At smaller cuts apply the table to all nonzero speeds and subtract the slow estimate of §4.

| Part | Fixed target | Target RMS |
|---|---:|---:|
| \(C^\perp\) paired with \(S\) | \(N\sqrt{H_0}/L\) | see the next two rows |
| \(C^\perp D_x\) | bounded by \(N\sqrt{H_0}/L\) | \(Y^{1/2}H_0/\sqrt L\) |
| \(C^\perp E_x\) | \(N^{5/4}\sqrt{H_0}/L^{5/2}\) | \(Y^{3/4}\sqrt{H_0}/L^{3/2}\) |
| \(C^\parallel E_x\) | \(N H_0/(\sqrt A L^{3/2})\) | \(Y^{1/2}H_0/\sqrt{A L}\) |
| \(D_L\) | \(N^{1/2}H_0^2/\sqrt{A L}\) | \(Y^{1/2}H_0^2/\sqrt{A L}\) |

For the first row pair (15) with the progression polynomial in \(n'\) **before lifting**, at cost \(N^{1+\varepsilon}\). Use \(M_0\asymp D/(gT),\ T\gg F=L/e\). For \(C^\perp D_x\) at fixed \(N\), the sum of \(1/q_x\) over the \(t\) lifts of one unit is \(\ll_\varepsilon Y^\varepsilon/m\): expand the gcd of the numerator with \(t\) by divisors coprime to \(m\) and count the unique class of \(c\) modulo each divisor. Thus the pointwise endpoint norm on the unlifted \(m,a_1\) is \(\ll Y^{1+\varepsilon}\). In the RMS bound the crude Euclidean lift cost \(\sqrt t\) suffices. With \(q_x\ge m\), dual synthesis costs at most \(Y^{1+\varepsilon}\sqrt t/M_0\) times (15)'s first bound. Using \(T\ll H_0/g,\ H\ll Y^\eta H_0/g\), its sum at fixed \(g,d,e\) is \(\ll Y^{1/2+\varepsilon}H_0\sqrt{e/d}/(g\sqrt L)\).

For \(C^\perp E_x\), the same normalized dual sieve and (17) cost \(Y^{1/2+\varepsilon}t\sqrt{M_0}\) times the first bound in (15). With \(M_0\ll Q/(gT)\) this gives \(Y^{3/4+\varepsilon}\sqrt{H_0}/L^{3/2}\) after summation. More explicitly the remaining factor is \(e^{3/2}/(d g^{3/2})\ll1/g\). At a single target there are \(O(t M_0^2)\) lifted samples counted with multiplicity. Cauchy therefore costs at most \(Y^{1/2+\varepsilon}(tM_0)^{3/2}\) times (15)'s first bound. Since \(tM_0\ll Q/L\), this gives the pointwise row.

For the mean coefficient against \(E_x\), all units at denominator \(q_x\) together satisfy (17). For one \(m\) each \(q_x\mid tm\) contributes its primitive numerators once. Consequently the sum of endpoint squares over \(m\asymp M_0,a_1,c\) is \(\ll Y^{1+\varepsilon} t M_0^2\). Use the supremum in (15) and the dual sieve, combining repetitions at divisor cost. This gives RMS \(Y^{1/2+\varepsilon}\sqrt{t}H/\sqrt{g A F}\) per \(g,d,e\). For a single target multiply this bound by \(O(\sqrt t M_0)\) by Cauchy. Using \(t M_0\ll Qe/(d L)\) and \(e\le d\le g\) yields the stated pointwise result.

Finally \(|c_b(N)|\le(b,N)\), \(1/\varphi(b)\ll_\varepsilon Y^\varepsilon/b\) in this range. At fixed \(t\) the sum of the absolute divisor majorants in (18) over \(m\asymp M_0\) is \(O_\varepsilon(Y^\varepsilon)\). Indeed for \(v_0=t/w_0\), \((m v_0,N)/(m v_0)\le(m,N)/m\), and \(\sum_{m\asymp M_0}(m,N)/m\ll\tau(N)\) by counting multiples in a nonempty dyad. Multiply the second bound of (15) by \(Y^{1+\varepsilon}\) and use \(M_0^{-1}\ll Y^\varepsilon H_0/Q\). This proves the last row pointwise, hence also on the target average. The harmonic sums in \(g\) and all \(d,e\) divisor counts in these proofs are \(O_\varepsilon(Y^\varepsilon)\). At **one fixed** \(\ell\asymp L\) every entry in this table gains a further \(L^{-1/2}\), by the fixed-divisor calculation following (10). An interval contains order \(L\) integers; summing singleton bounds in absolute value would give different conclusions.

## 6. Exact power regions for these estimates

Put \(\lambda=\log_N H_0,\ \alpha=\log_N A,\ z=\log_N L\) on a fixed factor box, ignoring arbitrarily small cutoff buffers. The closed worst-case domain has \(0\le z\le\lambda\le1/2,\ \alpha+\beta=1/2+\lambda,\ \alpha,\beta\ge v,\ \gamma=1/2-\lambda\), intersected with the exact geometric support in §3. A long prime imposes no condition \(\ell\mid a\) here. For the full nonzero-speed sum the Dirichlet-GRH pointwise and RMS exponents given by §5 are
\[
\begin{split}
 E &=1+\max\{\lambda/2-z,\ \lambda-\alpha/2-3z/2,\
                         2\lambda-1/2-(\alpha+z)/2\},\\
 B &=1+\max\{\lambda-1/2-z/2,\ 2\lambda-1/2-(\alpha+z)/2,\
                         \lambda/2-1/4-3z/2\}.                       \tag{19}
\end{split}
\]
The RMS entry for \(C^\parallel E_x\) is dominated by the last row of the table since \(H_0\ge1\). The normalized exponent \(B\) gives a second moment \(O_\varepsilon(Y^{1+2B+\varepsilon})\). The extra slow prices when present are strictly sublinear on ordinary RH and strictly below \(3/4\) in RMS unconditionally. The unconditional and RH RMS alternatives from §4 may also be minimized with (19); on the canonical high region they make no improvement. For a whole interval define
\[
 z_P=\max\{\lambda/2,(2\lambda-\alpha)/3,4\lambda-1-\alpha\},
 \qquad z_M=\max\{2\lambda-1/2,4\lambda-1/2-\alpha,\lambda/3\}.       \tag{20}
\]
Then \(E<1\) exactly when \(z>z_P\), and \(B<3/4\) exactly when \(z>z_M\). Equality in the optimized exponent does not pay the epsilon loss. At fixed \(\ell\), use \(E-z/2,\ B-z/2\). For example, every *individual* \(\ell\ge N^{(1-v)/2+\delta}\) saves pointwise on Dirichlet GRH uniformly over lengths. The fixed-level moment test is \(z>\max(\lambda-1/4,2\lambda-1/4-\alpha/2,\lambda/4)\). These fixed-level prices do not establish the same assertion for the signed tail.

The unconditional and ordinary-RH rows in §4 give separate tests even without Dirichlet GRH. For the whole signed nonzero-speed interval their RMS exponents beat \(3/4\) when \(2\lambda<1/4\) and \(2\lambda-z/2<1/4\), respectively. At a fixed level the unconditional test is \(2\lambda-z<1/4\). None of those three pointwise rows beats \(1\) on the nonempty support \(z\le\lambda\). For a single nonzero-speed box, put \(p=\log_N P\ge0\) at power precision and \(T_p=p+\max(0,p-1/2)\). At a fixed level (12) instead gives a pointwise saving when \(T_p<2z\) unconditionally or \(T_p+p<\alpha+2z\) on ordinary RH. Its unconditional RMS saves when \(p-z<1/4\). Strict tests describe a fixed box; summing boxes with a stated power saving requires a fixed positive gap.

At the canonical high cut \(z\ge3/8\) the pointwise residual for (19) is exactly \(\alpha+z\le4\lambda-1\) on the closed support. The moment residual is \(z\le 2\lambda-1/2\) **or** \(\alpha+z\le4\lambda-1/2\). For finite summation use a fixed positive collar: remove boxes with \(E\le1-\delta\) for a pointwise reduction, and also require \(B\le3/4-\delta\) if transferring the separate second moment to the remaining sum. Dyadic counts and the rapid matching allow this subtraction. At \((\lambda,z,\alpha)=(3/8,3/8,81/128)\) the prices are \(13/16\) and \(191/256\); both save. At \(z\ge z_*,\ 0\le z_*\le1/2\), the maximum of each of (19) on the closed exponent diagram is \(3/2-(v+z_*)/2\). Bound every affine branch using \(\lambda\le1/2,\ z\ge z_*,\ \alpha\ge v\); \(\lambda=1/2,\alpha=v,z=z_*\) gives equality. For \(z_*=3/8\) the value is \(153/128\) for the interval and \(129/128\) for the singleton after subtracting \(z_*/2\). These are sharp maxima of the specified upper estimates, not lower bounds on the arithmetic sum. There is no full-speed annihilation at true levels analogous to (3) at \(k>1\): take \(r=2p,\ h=s=p\) for an odd prime \(p,\ d=1,\ (b,r)=1\). The unit fiber over \(1\bmod 2\) has size \(p-1\), its phase is constant and nonzero, and the complete transform (3) is a unit phase.

There is a stronger conductor statement than the yes/no test for the entire signed mass. The rows involving \(E_x\) give
\[
\begin{split}
 |R_L-P_L|&\ll_\varepsilon N^\varepsilon
 \left(N^{5/4}\sqrt{H_0}/L^{5/2}+N H_0/(\sqrt A L^{3/2})\right),\\
 \|R_L-P_L\|_{\rm rms}&\ll_\varepsilon Y^\varepsilon
 \left(Y^{3/4}\sqrt{H_0}/L^{3/2}+Y^{1/2}H_0/\sqrt{A L}\right).       \tag{21}
\end{split}
\]
For any fixed \(z_*>1/2-v\) both inequalities pay a fixed power against \(N\) and \(Y^{3/4}\), respectively, on **all** \(\ell\ge N^{z_*}\). Here \(z_*>p_*\) and \(v<1/4\). At \(z_*=3/8,\ v=15/64\), (21) gives \(105/128\) and \(89/128\); the second moment of the latter remainder is \(O_\varepsilon(Y^{153/64+\varepsilon})\). For a moving cut sum fixed dyads intersected with \(L\ge Y^{z_*}/2\), retaining the true indicator by the separation of §4. All constants may depend on the fixed cut. For a pointwise test alone,
\[
 |R_L-D_L|\ll_\varepsilon N^{1+\varepsilon}
                 \left(\sqrt{H_0}/L+H_0/(\sqrt A L^{3/2})\right),    \tag{22}
\]
by bounding \(C^\perp S\) before lifting and \(C^\parallel E_x\) afterwards. The complete high tail in (22) costs \(O_\varepsilon(N^{7/8+\varepsilon})\) **after** subtracting \(D_{\ge}\) at the canonical cut. Thus its possible pointwise obstruction is entirely double principal. Formula (21) localizes the remaining RMS obstruction to the explicit right principal projection, including its pairing with the nonconstant left vector. Formula (22) alone does not establish its \(3/4\) RMS analogue.

## 7. Two genuine primes and the exceptional count

Under Dirichlet GRH, (4) and the ledger give \(R_\Lambda=M+R_1+o(M)\). A sufficient condition for every sufficiently large even \(N\) is \(R_1(N)\ge -(1-\kappa)M(N)\) at every such \(N\), for fixed \(\kappa>0\). After opening the true levels there are three useful refinements at the canonical cut.

* By (19), keep the levels below the cut together with the collared high residual of (20). Their signed sum can replace \(R_1\) in the same one-sided test.
* Let \(R_{\rm low}\) contain just the true spectra at \(\ell<N^{3/8}\). By (22) the test on spectra can be written
\[
              R_{\rm low}(N) \ \ge\ -(1-\kappa) M(N)-D_{\ge}(N).
\]
The correction is the arithmetic expression (9), (10), (14)'s **actual mean**, and (18), with the continuous right endpoint in (16). Equation (14)'s bound must not be substituted as its value. All right additive denominators in that correction are at most \(N^{1/8}\).
* By (21), \(R_{\rm low}+P_{\ge}\) also suffices for the margin and has its own moment \(O_\varepsilon(Y^{5/2+\varepsilon})\), by (6) and the triangle inequality. The combined residual obtained by removing only boxes priced in both norms has the same moment. No standalone low-\(\ell\) moment follows by dropping a signed principal correction without a norm estimate for that correction.

Each sufficient margin yields \(R_\Lambda\ge(\kappa-o(1))M\). The total weight from a proper prime power at either endpoint is at most \(C_{\rm end}=2W^2\lfloor\sqrt N\rfloor\log^2 N\): for each prime base \(p\le\sqrt N\), the sum of \(\log p\) over exponents \(j\ge2,\ p^j\le N\) is at most \(\log N\). The partner is determined and costs at most \(\log N\). Thus strict excess over \(C_{\rm end}=o(M)\) gives \(N=p_1+p_2,\ p_i\ge2\), both prime. An effective all-even implication uses checked pairs up to \(N_0\ge4\) and requires the signed reserve to exceed \(C_{\rm end}\) at every even \(N>N_0\), using allowances for the common rows, the corrected outer prefix and the priced inner remainder. No calculation of that all-target reserve is assumed to have succeeded.

For \(0<\kappa<1\), failure of the \(R_1\) test costs at least \((1-\kappa)c_wY\) in absolute value. Equation (6) and Chebyshev give \(O_{w,\kappa,\varepsilon}(Y^{1/2+\varepsilon})\) such even targets. All sufficiently large targets with no genuine pair are among them. The same conclusion applies to the independently bounded combined residuals above. The count is an almost-all theorem; a margin at **each** sufficiently large target remains necessary for the stated all-target implication.

The test on \(R_{\rm low}+D_{\ge}\) has the same exceptional count: by (22) failure of its margin forces \(|R_1|\ge (1-\kappa)c_wY/2\) for sufficiently large \(Y\), so (6) applies directly.

## 8. Formal statements and reproducibility

The Lean package proves cyclic cancellation on all retained rows with \(k>1\) and identifies the surviving stationary outer label using the cutoff 2. Fourier amplitudes lie in a separate commutative ring; only an additive real-part projection is used in the ordered Goldbach ledger. The finite algebra includes (7), both branches of (8), existence of the coprime/shared split for every \(l,m>0\), the descent of the inverse character, the decomposition of the Kloosterman sum, the full selector in (9), and the conductor identity (18). The fiber proof applies to any primitive additive phase with cyclic orthogonality. Independently, the integer theorem proves the fiber identity in every translated Galois-trace coordinate using only integer Ramanujan sums.

The rational theorems prove all seven local-to-global exponent inequalities in §5, the two sharp high-band envelope maxima, the exact tests (20), the uniform cut for (21), and the revised power-ledger supremum. The all-even implications use the finite delta/Vaughan ledger, actual conjugate-paired spectral matching, effective prices and the prime-power stripping theorem. The exceptional theorem uses three independently budgeted finite Gram matrices and concludes a bound on targets without a pair of primes. The continuous estimates, GRH bounds, matching to Kuznetsov and the effective lower margin are not proved by the Lean kernel. The end-to-end theorems expose the required analytical/effective inputs. [Fiber proofs](../../lean/TrueGamma0LevelGoldbach1Plus1/TrueGamma0LevelGoldbach1Plus1/Congruence.lean) · [Integer trace coordinates](../../lean/TrueGamma0LevelGoldbach1Plus1/TrueGamma0LevelGoldbach1Plus1/IntegerFiber.lean) · [Principal numerator sum](../../lean/TrueGamma0LevelGoldbach1Plus1/TrueGamma0LevelGoldbach1Plus1/Principal.lean) · [Exponent certificates](../../lean/TrueGamma0LevelGoldbach1Plus1/TrueGamma0LevelGoldbach1Plus1/Regions.lean) · [Goldbach implications](../../lean/TrueGamma0LevelGoldbach1Plus1/TrueGamma0LevelGoldbach1Plus1/Reduction.lean)

The Python lab works over integers, rational numbers and exact cyclotomic quotient rings. For every factorization \(lm\le64\), every class \(u\bmod m\), and every frequency residue (plus signed boundary representatives), it compares direct unit enumeration to both fiber formulas. It checks 153,772 fiber values, 3,403 Parseval identities and 89,440 complete-minus-flat selectors. Of 2,364 nonunit outer rows, 2,154 have a nonzero tested prefix. It checks 18,273 signed reindexings in (10), 1,536 character factorizations of the genuine-prime multiplier, and 2,457 projection tests comparing lifted principal numerators to (18). The rational grid is a test of the symbolic inequalities; the maxima over the continuum follow from the affine bounds and witnesses in §6.

For its target comparison the lab freezes \(q\in\{6,8,10,12\}\), \(g\mid q,\ g\le3\), \(p_0=5,\ n=37,\ a\in\{2,3,5,6,7\}\). It divides out the common \(\log 5\log37\). Each signed speed representative has periodizer \((1-|s|/r)_+\); the slow cut in this finite test is \(0<|s|du\le56\). Both signs of \(1\le|h|\le r\) have weight \(1+(|h|\bmod3)\). These frozen weights exercise the finite identities. Ten nonzero signed arrays on the 61 even targets in \([120,240]\) are constructed both with the literal Kloosterman sum and with the divisor fibers and lifted target fractions. Their squared norms agree with the exact Gram calculation, including the repeated endpoint. For the inner split at \(\ell=3\) the field trace of the low/high cross term is \(-4377843184/73828125\). It is retained in the full energy. The experiment tests neither the infinite spectrum nor the all-target lower margin. [Exact verification program](true_gamma0_lab.py) · [Recorded results](results.json)

The standalone manifest has an empty package list. On Lean 4.36.0 the audit checks all 31 library source modules, 1,352 declarations and 873 theorems, including private/generated declarations. The transitive allow-list is propext, Classical.choice and Quot.sound. From the workspace root the commands are

~~~sh
scope=(systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
"${scope[@]}" python3 -B tracks/wave14_1plus1_true_gamma0_level_reduction/true_gamma0_lab.py --verify
cd lean/TrueGamma0LevelGoldbach1Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh TrueGamma0LevelGoldbach1Plus1
~~~

The exact lab verification, package build, transitive axiom audit and fresh independent kernel check all exited successfully.
