# AN5 · The Gram matrix, the double zeta residue, and true-level reduction for binary Goldbach

Let \(\mathcal I_Y=[Y,2Y]\cap2\mathbb Z\) and \(\mathcal E_Y(F)=\sum_{\mathcal I_Y}|F(N)|^2\). At the AM5 cut \(v=15/64,\ \beta=3/8\), a conjugate pair of zeta zeros gives an explicit nonzero **individual** coefficient for the completed volume. Distinct pairs with the same frequency must be added before deducing a lower bound. Under RH, simple zeros and \(J_{-1}(T)\ll_\epsilon T^{1+\epsilon}\), Theorems 3–4 below give the finite pointwise zero polynomial and an absolutely convergent expansion for its smoothed first moment. A nonzero grouped coefficient implies, on an unbounded sequence of dyadic blocks,
\[
 \mathcal E_Y(\mathcal V_{\ge})\gg Y^{217/64},\qquad
 \mathcal E_Y(D_{\ge})\gg Y^{217/64}.
 \tag{1}
\]
Linear independence over \(\mathbb Q\) of the **positive** zero ordinates suffices for nonvanishing at this cut. With the matched spectral inputs and Dirichlet GRH the same lower bound holds for the standalone low spectrum on those blocks. The exponent matches the AM5 upper envelope up to \(Y^\epsilon\). Ordinary RH alone leaves the standalone moment unresolved.

The odd prime columns have a positive Gram diagonal even at a fixed small prime. Moreover, under the same additional zero hypotheses including linear independence, the odd columns themselves attain the exponent in (1) along a sequence. So does the difference between the completed volume and its scalar column. There is no power saving from the prime denominator in the Gram diagonal. The other main result is independent of these zero statistics. The joint saving for the power-priced physical rows and the high-level replacement has supremum
\[
                 \min(\beta/2,1/24),\qquad 0<\beta\le 3/8 .
 \tag{2}
\]
It is attained precisely when \(\beta<1/12\). A true-level margin with \(\ell<N^{1/16}\), or with \(\ell<N^{1/32}\), suffices for two genuine primes under the matched ledger hypotheses. The one-sided margin remains an independent pointwise assumption.

## 1. Physical data and hypotheses

Fix \(w\ge0\) smooth of compact support in \((3/8,5/8)\), \(w(1/2)>0\), and the AF2 nonnegative mass-one smooth bump \(\omega\) on \([1/2,1]\). Write \(Q=\sqrt N,\ U=\lfloor N^v\rfloor,\ G=N^\rho,\ L=N^\beta\), \(B_m=\phi(m)/m\), \(T_t(N)=\mathbf1_{(N,t)=1}/B_t\). In arithmetic expressions \(M(n)\) denotes the Möbius function; \(\mu\) without argument is a modulus-cap exponent. Put \(c_*=Q/\sum_{j\ge1}\omega(j/Q)\),
\[
 H(x,s)=\sum_{j\ge1}\frac{\omega(xj)-\omega(|s|/(xj))}{xj},\qquad
 f_x(y)=w(y)\int w(1+s-y)H(x,s)\,ds .
\]
The sum of the original critical weights at \(q/Q=x\) is \(W_N(x)=1-\eta(x\log^4(2N))\), where the fixed smooth cutoff equals 1 up to 1 and 0 from 2 onwards. The mass vanishes for \(x\ge1\) on the physical support. Use the two normalized kernels
\[
 F_{0,N}(x)=W_N(x)\int f_x(y)[\gamma_E+\log(4y/3)]\,dy,\quad
 F_{H,N}(x)=W_N(x)\int f_x(y)\,dy,\quad F_{2,N}=(\log2) F_{H,N}.
 \tag{3}
\]
The half-integer extensions in AM5 permit \(C=3N/4\) here. Scaled derivatives on the critical support cost powers of \(\log(2N)\), and \(\int_{|s|\le1/4}|H(x,s)|ds\ll1\). These are the smooth physical kernel bounds used below. [AF2 §§1–3](../wave12_1plus1_grand_kuznetsov_reduction/THEOREMS.md) · [Kernel bounds, equations (1)–(2)](../frontier_attack/THEOREMS.md)

In AM5 (11) extended to \(a\le Y^2\), write \(a=gb,\ t=g/d,\ r=\ell k,\ e=(\ell,d)\). Thus \(r/f=ek\). Terms with \(M(gb)\ne0\) have \(g,b\) squarefree and \((g,b)=1\). With
\[
 S(g,d,b,\ell,k)=\mathbf1_{(db,\ell k)=1}-B_{\ell k},\qquad x=g\ell k/Q ,
\]
the extended array is exactly
\[
 c_*N\!\!\sum_{\substack{g\le G,\ d\mid g,\ U<gb\le Y^2\\ \ell\ge L,\ k\ge1}}
 \frac{M(d)M(gb)M(\ell)}{gb}\,S\,T_t(N)
 \left[F_{0,N}(x)+F_{H,N}(x)
 \sum_{\substack{P\mid ek,\ P\nmid t\\P\ {\rm prime}}}
       \frac{\log P}{(P-1)^2}c_P(N)\right].
 \tag{4}
\]
All summation indices are positive. The support forces \(r>1\) for sufficiently large \(N\). On even targets \(t\) even gives zero. Denote (4) by \(V^*\), its sum on the odd prime columns by \(O\), and by \(V_0=\mathcal V_{0,Y}\) the two terms with \(t\) odd, \(T_t\) replaced by 1, and only \(P=2\) retained. The difference \(V^*-V_0\) also contains the terms in \(T_t-1\) for these two columns.

We use the following inherited inequalities, with the same arithmetic and geometric selectors in every comparison. On ordinary RH, for \(\beta>v\), both \(|D_\ge-\mathcal V_\ge|\) and \(|\mathcal V_\ge-V^*|\) are \(O_\epsilon(Y^{1-(\beta-v)/2+\epsilon})\). Under Dirichlet GRH and the matching hypotheses, \(\mathcal E_Y(R_{\rm low}+D_\ge)\ll_\epsilon Y^{3-\beta+\epsilon}\). The high-row exponent constraints and the twelve physical prices are specified in §6. These inputs include matching of both real cuspidal and Eisenstein sums, oldforms and both frequency signs at the expanded \(\Gamma_0(\ell)\) level. They concern the physical von Mangoldt convolution with both endpoints in the support of \(w\). [AM5 §§1–5](../wave19_1plus1_lowlevel_gamma0_push/THEOREMS.md) · [AI2 §§2–7](../wave15_1plus1_double_principal_cancellation/THEOREMS.md) · [AH4 §§1–6](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md)

Write **Z** for ordinary RH, simplicity of all nontrivial zeta zeros, and
\[
 J_{-1}(T)=\sum_{0<\gamma\le T}|\zeta'(1/2+i\gamma)|^{-2}
              \ll_\epsilon T^{1+\epsilon}.
\]
Write **LI** for rational linear independence of their distinct positive ordinates. Z and LI are additional assumptions. For all new moment results one may keep the original AM5 parameters. The Mellin calculation itself works for \(0<v<\beta<1/2,\ 0<\rho<v\); transfer to a spectral array uses its stated input range.

## 2. Exact Gram on even targets

For an odd prime \(P\), \(c_P(2n)=P\mathbf1_{P\mid n}-1\). For the unit and the 2-column use the constant 1. Let \(A_P=\{(1,-1),(P,P)\}\) in the first case and \(A_P=\{(1,1)\}\) in the second. For \(t_1,t_2\) odd put \(u=\mathrm{lcm}(t_1,t_2)\). If \(a\le n\le b\), set \(C(h)=\lfloor b/h\rfloor-\lfloor(a-1)/h\rfloor\).

**Theorem 1.** The unnormalized Gram entry for the two columns \(T_{t_i}(2n)c_{P_i}(2n)\) is
\[
 \frac1{B_{t_1}B_{t_2}}\sum_{d\mid u}M(d)
 \sum_{(i,h)\in A_{P_1},(j,k)\in A_{P_2}} hk\, C([d,i,j]).
 \tag{5}
\]
An even \(t_i\) gives a zero entry. For the requested block use \(a=\lceil Y/2\rceil,\ b=\lfloor Y\rfloor\). The mean over a full period is \(C_u=B_u/(B_{t_1}B_{t_2})\) times one factor for each distinct odd column prime \(P\), with multiplicity \(h=1,2\):
\[
 \begin{cases}
 (-1)^h,&P\mid u,\\
 ((P-1)^h+(P-1)(-1)^h)/P,&P\nmid u .
 \end{cases}                                                   \tag{6}
\]
In a physical column \(P_i\nmid t_i\). Thus equal odd primes contribute \(C_u(P-1)\). Distinct odd primes contribute \(C_u\) if both cross-divide the other row's \(t\), and zero otherwise. In (5) the error against interval length times (6) is \(O(\tau(u)(1+P_1)(1+P_2)/(B_{t_1}B_{t_2}))\), with constants in place of absent primes.

*Proof.* Expand the two prime indicators and the single unit mask \(\sum_{d\mid (n,u)}M(d)\). Simultaneous divisibility is divisibility by the least common multiple. Each floor difference differs from interval length divided by that multiple by less than one. On a complete period, first condition on coprimality to \(u\). The Chinese remainder theorem makes the remaining prime residues uniform and independent. At a fresh prime the two possible values are \(P-1\) and \(-1\) with probabilities \(1/P\) and \(1-1/P\). This proves both formulas. For example, the normalized Gram for \((t,P)=(5,3),(3,5),(1,3)\) has rows \((5/2,1,2),(1,6,0),(2,0,2)\). \(\square\)

Including the two prime weights changes the diagonal at \(P\) to \(C_u(\log P)^2/(P-1)^3\). For fixed \(P\) this is a positive constant. Even a coefficient \(N\) at \(t=1,P=3\) gives cubic energy and small signed mean. The square of (4) contains varying arithmetic amplitudes as well as (5); replacing all amplitudes by their absolute values in a complete-period calculation cannot pay for these diagonals.

We need only fixed bounded probes for a lower bound. Let \(\chi\) be real, smooth, compactly supported in \((1,2)\). For a fixed odd prime \(P\) use the probe \(c_P(2n)\) or use 1. Partial summation using (5) gives
\[
 \sum_{\mathcal I_Y}\chi(N/Y)V^*(N)
 =\sum_{\mathcal I_Y}\chi(N/Y)V_0(N)+O_\chi(Y^{3/2+\epsilon}).
 \tag{7}
\]
With the \(c_P\) probe, the signed mean of \(O\) equals the unprobed mean of the following scalar row, with the same error \(O_{\chi,P}(Y^{3/2+\epsilon})\). Keep \(t\) odd, \(P\nmid t,\ P\mid ek\) and use kernel \(F_{H,N}\log P/(P-1)\). For \(V^*-V_0\) also include **minus** the two scalar rows of \(V_0\) restricted to \(P\mid t\). Indeed a unit-normalized \(T_t\) has correlation \(-1\) with \(c_P\) precisely on \(P\mid t\); an unrelated physical odd column retains a fresh zero-mean factor. A scalar coefficient independent of the target residue has zero complete-period correlation with \(c_P\).

For the error in each of these statements, freeze \(g,d,a,\ell,r\) and the moving column prime. The smooth coefficient including \(c_*N\) has supremum plus total variation \(O_\chi(Y^{1+\epsilon})\) after division by its arithmetic weights. Each moving hard threshold restricts to an interval. In (5) the discrepancy costs at most one power of the moving prime, absorbed by its squared totient denominator. There are divisor-many level and prime choices per \(r\), \(O(\sqrt Y/g)\) possible \(r\), and \(\sum_{a\le Y^2:g\mid a}1/a\ll(\log Y)/g\). These give the claimed error, including the endpoints. This argument does not apply first-moment cancellation to an unweighted square.

## 3. Summing the smooth cofactor first

For the unit row put \(h=1\). For a forced prime row put \(h=P/(P,e)\), so \(P\mid ek\) means \(k=hn\). Set \(K=db,\ B=\ell h,\ X=Q/(gB)\). A normalized physical kernel \(F\) is one of (3), with any fixed probe multiplier. At fixed \(g,d,a,\ell\) the entire cofactor sum is
\[
 \sum_{n\ge1}F(n/X)(\mathbf1_{(K,Bn)=1}-B_{Bn})
 =\sum_{j\ge1} d_j \sum_{m\ge1}F(jm/X),\quad
 d_j=M(j)\left[\mathbf1_{(K,B)=1,\ j\mid K}
            -B_B\frac{\mathbf1_{(j,B)=1}}j\right].                 \tag{8}
\]
Indeed \(\phi(Bn)/(Bn)=B_B\prod_{p\mid n,\ p\nmid B}(1-1/p)\). Opening this product and the unit mask proves (8) even for \((\ell,k)>1\). This is the exact unrestricted \(r'\)-summation.

**Theorem 2.** With \(\widetilde F(z)=\int_0^\infty F(x)x^{z-1}\,dx\), the main term of (8) is
\[
 X\widetilde F(1)
 \left[\mathbf1_{(K,B)=1}B_K -
       \frac{B_B}{\zeta(2)}\prod_{p\mid B}(1-p^{-2})^{-1}\right].     \tag{9}
\]
The exact remainder is \(\sum_j d_j(\sum_m F(jm/X)-(X/j)\widetilde F(1))\).
For a kernel supported in \((0,1]\) it is
\(O((\|F\|_\infty+\int|F'|)(\tau(K)+1+\log(2+X)))\).
The constant-density part of (9) is the product of local factors of \(B\). The first part couples the prime divisors of \(a/g\) and \(\ell\). It prevents separation into a function of \(a\) times a function of \(\ell\) in general. For \(g=d=h=1\), take \(K,B\in\{1,P\}\) for one prime \(P\). The determinant of the bracket in (9) is \(\frac{P}{P+1}[\zeta(2)^{-1}-(1-P^{-2})]<0\), since the Euler product has other factors strictly below one.

*Proof.* \(\sum_j d_j/j\) converges absolutely. The finite divisor sum and the Euler product \(\sum_{(j,B)=1}M(j)/j^2\) give (9). For \(j\le X\) the discrepancy against the integral is bounded by the variation, by rectangle summation. For \(j>X\) the lattice is empty and its discrepancy is \(O(X\|F\|_\infty/j)\). Sum the divisor-supported terms, the harmonic sum up to \(X\) and \(X\sum_{j>X}j^{-2}\) separately. The identification with the residue at \(z=1\) follows directly from the cofactor Dirichlet series \(\zeta(z)\sum_jd_j j^{-z}\) on \(\Re z>1\). In particular, a row with \(X=O(1)\) cannot generally discard this remainder. \(\square\)

We now sum this transform with **both** Möbius factors before moving its contour. Use \(s\) for the \(a\) exponent, \(w'\) for the \(\ell\) exponent (written \(w'\) to distinguish it from the bump), \(z\) for the cofactor exponent. At a prime \(p_0\) put \(x=p_0^{-s}, y=p_0^{-w'}, Z=p_0^{-z}, u=1/p_0\). For fixed squarefree \(g,d\mid g\), write \(G_p=\mathbf1_{p_0\mid g},D_p=\mathbf1_{p_0\mid d}\). The local series \(E_I,E_F\) for the two parts of \(S\) are
\[
 E_\bullet=\sum_{\substack{B',E=0,1;\ j\ge0\\G_p B'=0}}
 (-x)^{B'}(-y)^E Z^j\,b_\bullet,\quad
 b_I=\mathbf1_{(D_p+B')(E+j)=0},\quad
 b_F=\begin{cases}1&E+j=0,\\1-u&E+j>0.\end{cases}                 \tag{10}
\]
At a forced column prime additionally require \(j\ge1\) or \(D_p E=1\). The index \(B'\) is the prime exponent of \(b=a/g\), \(E\) that of \(\ell\), \(j\) that of \(k\). All conditions on \(t=g/d\) are kept in the \(g,d\) sum. Away from the exceptional primes of \(2g\) and the fixed probe, summing \(j\) gives
\[
 (1-Z)E_I=1-x-y+xZ,\qquad (1-Z)E_F=(1-x)[1-uZ-(1-u)y].
 \tag{11}
\]
These formulas display the mixed Euler factor at the two Möbius variables.

For any scalar row \(j_0\) specified in (7), let \(\mathcal H_{j_0,G}(s,w',z)\) denote the sum over the allowed squarefree \(g\le G,\ d\mid g\) of \(M(g)M(d)g^{-s-z}\) times
\[
 \frac1{\zeta(s+w')}\prod_{p_0}
 \frac{(1-Z)E_I}{(1-x)(1-y)(1-xy)}
 \;-\;
 \prod_{p_0}\frac{(1-Z)E_F}{(1-x)(1-y)} .                           \tag{12}
\]
Use \(\mathcal H_{j_0}\) for the same sum extended to all \(g\). Any overall minus sign or constant multiplier belongs to the row kernel. On the initial lines \(\Re s=\Re w'=5/4,\ \Re z=2\), the physical Dirichlet series is exactly
\(\zeta(z)\mathcal H_{j_0,G}(s,w',z)/[\zeta(s)\zeta(w')]\).
This follows by unique factorization in \(gb,\ell,k\), including the forced local test in (10).

For later use the regular products in (12) converge absolutely and locally uniformly even on \(\Re s,\Re w'\ge7/16,\ \Re z\ge3/4\). At a generic prime the first numerator differs from its denominator by
\(xZ-x^2y-xy^2+x^2y^2\); every term has real exponent greater than one. For the second product the difference after cancelling \(1-x\) is \(u(y-Z)\). The exceptional local denominators are bounded away from zero, and their joint cost is \(O_\epsilon(g^\epsilon)\) with the probe fixed. Indeed they are individually \(O(1)\), and \(C^{\omega(g)}\ll_{\epsilon,C}g^\epsilon\). The \(g,d\) sum converges absolutely since \(\Re(s+z)\ge19/16\). On RH, \(1/\zeta(s+w')\) is regular here including its zero at 1. These facts justify the two-variable continuation across the critical lines individually, without crossing a pole at \(s+w'=1\).


## 4. The residue polynomial and the lower-bound criterion

Put \(\lambda=3/2-(v+\beta)/2\). The following applies separately to \(V_0\) and to each fixed-probe scalar combination in §2. Write \(V_J\) for that combination and \(F_{j,N}\) for its signed kernels, \(j\in J\). Fix a real nonnegative mass-one \(C_c^\infty(-1,1)\) function \(\psi\) and \(K_h(z)=\int\psi(u)e^{huz}\,du\). Use \(h=Y^{-4}, T=Y^5\) and
\[
 U_0=\lfloor N^v\rfloor+1/2,\quad L_0=\lceil N^\beta\rceil-1/2,\quad
 A_0=\lfloor Y^2\rfloor+1/2.
\]
A zero \(a_1=1/2+i\gamma_1\) or \(a_2=1/2+i\gamma_2\) has weight
\[
 b(a)=((1-a)\zeta'(a))^{-1}.
\]

**Theorem 3 (sharp physical cuts, under Z).** With any fixed
\[
 0<\delta<\min\{v/16,\ \beta/16,\ (1/2-\beta)/4,\ \rho/2,\ (2-v)/2\},
\]
the following pointwise asymptotic holds uniformly for \(N\in\mathcal I_Y\):
\[
\begin{split}
 V_J(N)={}&\frac{c_*NQ}{\sqrt{U_0L_0}}
 \sum_{\substack{|\gamma_1|,|\gamma_2|\le T}}
 b(a_1)b(a_2) K_h(a_1-1)K_h(a_2-1)U_0^{i\gamma_1} L_0^{i\gamma_2}\\
 &\qquad\times\sum_{j\in J}\widetilde F_{j,N}(1)\,
                    \mathcal H_j(a_1,a_2,1)
       +O_{\delta}(Y^{\lambda-\delta}).
\end{split}                                                            \tag{13}
\]
The polynomial contains no long Möbius sums in \(a\) or \(\ell\). Its coefficients are the absolutely convergent regular Euler products and \(g\) sum in (12), times the indicated reciprocal zeta value. In particular, \(\mathcal H_j(a,\bar a,1)\) contains only the negative flat product. The power error in (13) is measured relative to \(Y^\lambda\). At the AM5 benchmark it need not be \(o(Y)\).

*Proof.* Smooth each Perron threshold multiplicatively by \(e^{hu}\) against \(\psi(u)\). The thresholds \(U_0,L_0,A_0\) stay inside their integer gaps on \([Y,2Y]\). Thus smoothing preserves all integer selections exactly. For the \(j\)-th term start with three upward Mellin lines \((s,w',z)=(5/4,5/4,2)+i\mathbb R^3\), with measure \((2\pi i)^{-3}ds\,dw'\,dz\). After removal of \(c_*N\), the integrand is
\[
 \widetilde F_{j,N}(z) Q^z
 K_h(s-1)\frac{A_0^{s-1}-U_0^{s-1}}{s-1}\,
 K_h(w'-z)\frac{L_0^{w'-z}}{z-w'}\,
 \frac{\zeta(z)\,\mathcal H_{j,G}(s,w',z)}{\zeta(s)\zeta(w')}.        \tag{14}
\]
To see the level sign, use the upper-half-line Perron selector \((\ell/L_0)^t/t\) with \(\Re t>0\), then put \(w'=z-t\). The cofactor series and both Möbius sums converge absolutely on the initial lines. All source integrals are absolutely convergent after smoothing. The apparent pole at \(s=1\) in the cutoff kernel is removable.

First move \(s,w'\) to \(1/2+\eta\) for arbitrarily small fixed \(\eta>0\), keeping \(z=2+i\mathbb R\). The reciprocal zetas are regular on this move. Move \(z\) to \(3/4+i\mathbb R\); only the pole of \(\zeta(z)\) at 1 is crossed. In particular \(z=w'\) is not crossed. For bounded real parts, the cutoff transforms are \(O_j((1+h|\Im z|)^{-j})\) at argument \(z\), while the physical transform decays faster than any fixed power in \(|\Im z|\) up to polylogarithmic factors in \(Y\). On fixed lines right of \(1/2\), RH gives \(1/\zeta(\sigma+it)\ll_{\sigma,\epsilon}(2+|t|)^\epsilon\); the functional equation gives the same sufficient bound on \(7/16+i\mathbb R\). On the zeta pole contour the harmless polynomial growth of \(\zeta(z)\) is paid by the physical transform. The two Möbius integrals with the Perron denominators cost \(O_\epsilon(Y^\epsilon)\) in absolute vertical integration on the new lines: split at heights \(h^{-2}\), use the \(1/(1+|t|)\) bounds (translated by \(\Im z\) for \(w'\)), then rapid decay. Here and below use a sufficiently small interior epsilon. [Simonič, conditional reciprocal estimates](https://arxiv.org/abs/2201.10771) The \(z=3/4\) integral is therefore
\[
 O_\epsilon(N Q^{3/4} U_0^{-1/2} L_0^{-1/4}Y^\epsilon).
\]
This is the saving \((Q/L_0)^{-1/4}\) against the main scale. It estimates the smooth cofactor remainder *after* the two Möbius summations.

In the residue at \(z=1\), move the two remaining lines in turn to \(7/16+i\mathbb R\). The pole of the level kernel at \(w'=1\) is to the right throughout this move. Formula (12) is regular on the crossed rectangles. Only zeros of the two separate zeta denominators contribute poles. For the shifts take heights tending to infinity with \(|1/\zeta(\sigma+iT_n)|\ll_\epsilon T_n^\epsilon\) simultaneously across the fixed strip. Such good ordinates and the needed functional-equation bounds are given in Ng, Lemma 3. The local zero count is \(O(\log(2+T))\) per unit interval. Cauchy's inequality and Z imply \(\sum_{T<|\gamma|\le2T}|b(1/2+i\gamma)|\ll_\epsilon T^\epsilon\). Thus each remaining vertical integral or each one-dimensional residue sum with a cutoff transform costs \(O_\epsilon(Y^\epsilon)\) after extracting the real powers. Cross factors \(1/\zeta(s+w')\) cost the same small height power, uniformly on a previously extracted zero. These bounds permit sequential shifts and the absolutely convergent iterated residues at each fixed \(h\). [Ng, *The distribution of the summatory function of the Möbius function*, §§2–3](https://arxiv.org/pdf/math/0310381)

Each remaining \(s=7/16\) or \(w'=7/16\) line saves \(U_0^{-1/16}\) or \(L_0^{-1/16}\). In the double residue, discarding the \(A_0\) endpoint saves \((U_0/A_0)^{1/2}\). At \(z=1,\Re s=1/2\), extending \(g\) to infinity costs \(O_\epsilon(G^{-1/2+\epsilon}Y^\epsilon)\) relative to the main scale by the absolute \(g^{-3/2+\epsilon}\) majorant. Finally \(hT=Y\), so truncating either residue sum costs \(O_J(Y^{-J})\) relatively for each fixed \(J\). The two positive factors \(1/(1-a_i)\) come respectively from the lower \(a\) endpoint and the upper-half-line \(\ell\) selector. These estimates prove (13). Leaving both Möbius lines at \(1/2+\eta\) instead gives the upper bound \(V_J\ll_\epsilon Y^{\lambda+\epsilon}\) under ordinary RH alone. This upper bound also holds pointwise for \(V^*\) and \(O\): keep \(T_t(N)\ll_\epsilon Y^\epsilon\) in the finite \(g,d\) sum. One extra exceptional local factor in (12) is uniformly bounded for every forced prime \(P\), by the same geometric-series majorant. The sum of its external absolute weights is \(O(\log(2N))\), since \(c_P(N)=-1\) for \(P\nmid N\) and \(\sum_{P\mid N}\log P\le\log N\). Only finitely many \(P\ll Q\) occur before Mellin inversion. Thus this operation does not need signed cancellation in the prime columns. \(\square\)

The dyadic mean admits a frequency-by-frequency test without microscopic smoothing. Let \(\mathcal K_j\) be the value of \(\widetilde F_{j,N}(1)\) with the critical cutoff removed. Define
\[
 \nu=v\gamma_1+\beta\gamma_2,\quad
 B(a_1,a_2)=b(a_1)b(a_2)\sum_{j\in J}\mathcal K_j\mathcal H_j(a_1,a_2,1),
 \qquad M_\chi(\nu)=\int_1^2\chi(y)y^{\lambda+i\nu}\,dy .            \tag{15}
\]

**Theorem 4 (grouped residue criterion).** Under Z,
\[
 \frac{2}{Y^{1+\lambda}}\sum_{\mathcal I_Y}\chi(N/Y)V_J(N)
 =\sum_{\gamma_1,\gamma_2} B(a_1,a_2) M_\chi(\nu)e^{i\nu\log Y}+o(1).
 \tag{16}
\]
This series converges absolutely and uniformly in \(\log Y\). If for one \(\nu_0\) the sum of \(B(a_1,a_2)\) over **all** pairs with \(\nu=\nu_0\) is nonzero, there is a smooth \(\chi\) and an unbounded sequence of blocks on which the unnormalized mean has magnitude \(\gg Y^{1+\lambda}\). Equations (7) and Cauchy's inequality apply the same criterion to an array having this scalar probe. In particular its energy is \(\gg Y^{1+2\lambda}=Y^{4-v-\beta}\) on that sequence. No nonvanishing is inferred merely from the size of a single coefficient at a frequency that can have other representations.

*Proof.* Extend \(N\) to a real variable in the scalar formula (4), with the same hard inequalities. Replacing the even sum by half the integral costs \(O(Y^{3/2+\epsilon})\) by bounded variation, using the fixed-coordinate estimate after (7) and the mesh 2. Now use unrounded cuts \(N^v,N^\beta\) smoothed by \(e^{hu}\) in the continuous integral, with the same \(h=Y^{-4}\). For each fixed exterior tuple either moving threshold changes its indicator on a set of length \(O_{v,\beta}(hY)\). With \(a\le Y^2\) the absolute sum of coefficient suprema is \(O(Y^{3/2+\epsilon})\). Thus the integrated smoothing error is \(O(hY^{5/2+\epsilon})\). The upper \(a\) endpoint still uses \(A_0\). On this smoothed integral repeat (14) and its contour estimates. The pointwise error is uniform and the main term now has the exact phases \(N^{iv\gamma_1+i\beta\gamma_2}\). This step avoids approximating a large-height phase at a rounded endpoint.

Poisson summation on the fixed bump gives \(c_*=1+O_J(Q^{-J})\). On restoring the modulus partition, \(W_N(x)\) removes only \(x\ll\log^{-4}(2N)\). The integrated physical kernel before this cutoff is uniformly bounded by the stated \(L^1\) bound in \(s\). Consequently \(\widetilde F_{j,N}(1)-\mathcal K_j\), and each fixed scaled derivative in \(N/Y\) on the averaging block, is \(O_j(\log^{-4}(2Y))\). For a derivative of positive order use the compact collar of \(\eta\); all other normalized factors in (3) are independent of \(N\). Repeated integration by parts in the averaging weight gives decay \(O_m((1+|\nu|)^{-m})\) both for the main transform and, with the logarithmic gain, for the difference.

For clarity, this decay makes the double sum absolutely convergent despite the opposite-sign pairs near \(v\gamma_1=-\beta\gamma_2\). When the magnitudes are not comparable up to constants depending on \(v,\beta\), \(|\nu|\gg\max(|\gamma_1|,|\gamma_2|)\). Sum the dyadic \(T^\epsilon\) bounds used in Theorem 3 with the resulting rapid decay. For comparable magnitudes \(\asymp T\), group ordinates in unit intervals and let \(a_j\) be the sum of \(|b|\) in interval \(j\). Then \(\sum a_j^2\ll_\epsilon T^{-1+\epsilon}\) by the unit zero count and Z. On a strip \(m\le v\gamma_1+\beta\gamma_2<m+1\), each interval meets \(O_{v,\beta}(1)\) partner intervals and conversely. Cauchy's inequality bounds the sum of products by \(O_\epsilon(T^{-1+\epsilon})\) per strip. The Euler factors in (12) cost at most \(O_\epsilon(T^\epsilon)\). Summing the strip weights and dyads proves absolute convergence. Dominated convergence removes both \(K_h\)'s and the finite height truncations and permits replacing the two kernels by their limits. This proves (16).

Choose a nonnegative bump supported on a sufficiently narrow interval inside \((1,2)\), so \(M_\chi(\nu_0)\ne0\). Test the right side of (16) against \(e^{-i\nu_0 y}\) with \(y=\log Y\) and take its Cesàro mean on long \(y\)-intervals. Absolute convergence permits termwise integration, which preserves exactly the grouped coefficient at \(\nu_0\). The bounded function therefore has positive limsup in magnitude. Integer block origins are also possible by uniform continuity of the trigonometric series and the vanishing log mesh. Cauchy's inequality uses \(\sum_{\mathcal I_Y}|\chi(N/Y)c_P(N)|^2\ll_{\chi,P}Y\), also with the constant probe. This proves the criterion. \(\square\)

## 5. Evaluating a conjugate pair

The two kernel constants \(\mathcal K_0,\mathcal K_H\) are real and satisfy
\[
                     \mathcal K_H>0,\qquad \mathcal K_0+(\log2)\mathcal K_H>0 .
 \tag{17}
\]
Indeed for \(s\ne0,\ |s|<1/4\) the Mellin transform in \(x\) of \(H(x,s)\) on \(\Re z>1\) is
\[
 \zeta(z)\int_{1/2}^1\frac{\omega(t)}{t}
       \big[t^{z-1}-|s|^{z-1}t^{1-z}\big]dt .
\]
Use \(t=xj\) in the first term and \(t=|s|/(xj)\) in the second. Do this first on the open half-plane of absolute convergence. As \(z\downarrow1\) on the real axis after integrating over the smooth physical variables, the result is integration against the density \(\int (\omega(t)/t)\log(t^2/|s|)dt>0\). The limit inside the \(s\) integral is dominated by \(C(1+|\log|s||)\); on the original \(x\) side the physical \(L^1\) bound suffices. Both \(w\) factors are positive on an open subset. For the second sign in (17) the remaining multiplier is \(\gamma_E+\log(8y/3)>0\) throughout the support. This evaluation respects the cancellation at the pole of \(\zeta(z)\).

At \(s=a=1/2+i\gamma,\ w'=\bar a,\ z=1\), the first product in (12) is multiplied by \(1/\zeta(1)=0\), interpreted by holomorphic continuation. In the flat part of the second product sum the squarefree \(g,d\) locally, which is justified by absolute convergence. Put \(x=p_0^{-a}, y=\bar x, u=1/p_0,\ C_p=1-u^2-(1-u)y\). All the following local numerators are before division by \((1-x)(1-y)\). At any ordinary odd prime the \(g\)-divisible terms with and without \(p_0\mid d\) cancel. The numerator is \((1-x)C_p\); the resulting normalized factor is \(C_p/(1-y)\), nonzero because \(C_p=(1-u)(1+u-y)\). The infinite product over such primes is nonzero by absolute convergence.

At \(p_0=2\) the condition \(t\) odd permits \(G_p=0\) or \(G_p=D_p=1\). For the unforced row and the forced 2-row the resulting numerators, respectively, are
\[
 A_2=(1-x/2)(3/4-y/2),\qquad D_2=(1-x/2-y)/4.
\]
For example the forced numerator is \((1-x)(1-y)/4+(x/2)(1/4-y/2)\), since an even \(d\) also permits an even \(\ell\). Writing \(\mathcal K_2=(\log2)\mathcal K_H\), the combined numerator of \(V_0\) is \(\mathcal K_0 A_2+\mathcal K_2 D_2\). Its imaginary part is
\[
                 (\mathcal K_0+\mathcal K_2)\Im(2^{-a})/8.             \tag{18}
\]
At least one positive zero has \(\Im(2^{-a})\ne0\): otherwise all positive ordinates lie in \((\pi/\log 2)\mathbb Z\), which has \(O(T)\) points below \(T\), contrary to simplicity and the Riemann–von Mangoldt zero count. Thus the individual double residue is nonzero for the actual physical bump.

For the odd array \(O\) probed by \(c_P\) at a fixed odd prime \(P\), the 2-factor is \(A_2\). At \(p_0=P\) the allowed choices have \(G_p=0\) or \(G_p=D_p=1\), with the forced test \(j\ge1\) or \(D_p E=1\). Formula (10) gives
\[
 D_P=u(1-u)\big[(1-x)(1-y)+x(u-y)\big]
     =u(1-u)[1-(1-u)x-y].
\]
Its magnitude is nonzero for \(P\ge5\) since \((2-1/P)/\sqrt P<1\). All other local factors and \(\mathcal K_H A_2\log P/(P-1)\) are nonzero. For the probe of \(V^*-V_0\), the extra minus rows from (7) force \(P\mid t\). This means \(G_p=1,D_p=0\); their extra minus sign cancels \(M(P)\). Up to the common nonzero factors the combined numerator is
\[
 x u C_P(\mathcal K_0 A_2+\mathcal K_2D_2)
   +D_P\,\mathcal K_H A_2\,\log P/(P-1).
 \tag{19}
\]
At the zero selected in (18) the first term has magnitude \(\asymp P^{-3/2}\), the second \(O((\log P)/P^2)\). Fix any sufficiently large prime \(P\) before letting \(Y\) tend to infinity. This proves nonvanishing for the difference array as well.

At \(v=15/64,\beta=3/8\), the frequency of this conjugate pair is \((v-\beta)\gamma\). Under LI, equality of another frequency would give a rational relation with coefficients \(5,8,-(5-8)\) among positive ordinates with signs. An ordinate different from \(\gamma\) cannot occur just once, and the two unequal coefficients cannot cancel each other at a different common ordinate. At \(\gamma\) only the signs \(+,-\) give \(5-8\). Thus this grouped coefficient consists of precisely the chosen pair. The same reasoning works for rationally proportional distinct positive \(v,\beta\). Without LI one may test the grouped sum in (15) directly.

Applying Theorem 4 with the constant probe, then AM5's pointwise comparisons and its two-way energy comparison, proves (1) and the claimed low-spectral transfer. Here \(1+2\lambda=4-15/64-3/8=217/64\). The triangle inequality absorbs the AM5 errors because their energy exponents \(183/64\) and \(3-\beta\) are strictly smaller. Equations (7), (18) and (19), with separately chosen block sequences if necessary, give the same lower exponent for \(O\) and \(V^*-V_0\) under Z and LI. This exhibits the obstruction to a subcubic odd-column reduction in the actual volume. For the \(Y\)-independent arrays \(\mathcal V_\ge,D_\ge,R_{\rm low}\), one can also take \(Y\) to be a power of two: each detected interval is covered by two adjacent such blocks and squared mass is nonnegative. The result concerns an unbounded sequence; it requires no sign on the unsmoothed mean or prime-pair conclusion at each target.


## 6. Joint optimization of the physical ledger

Let \(p\) now be the **speed exponent**, and \(k>0\) the common saving for all power-priced rows. Use \(0<\rho<v,\ 0<\sigma,\ 2v<1/2,\ \rho+\sigma<p<v/2\), \(U=V=\lfloor N^v\rfloor,\ G=N^\rho,\ D_0\asymp Q\) up to logarithms. The fixed positive Type I gap yields arbitrary integration by parts. The old cutoff \(|s|db/Q\le N^\sigma\) lies inside the slow speed prefix because \(P_{\rm speed}\ll N^{\rho+\sigma}\log^4(2N)\) there. On its complement the old lower bound supplies a fixed power separation for the padded nonstationary transforms; the integration order may depend on \(\sigma>0\). AH4 prices the **whole** slow prefix on an arbitrary true-level interval. Hence this ledger uses no separate AF2 high/low estimate for the old slow cut. The proofs of these steps use positivity of the gaps and allow \(\sigma\) to vary among fixed positive exponents. [AF2 §§3–5](../wave12_1plus1_grand_kuznetsov_reduction/THEOREMS.md) · [AH4 §§2–4 and revised power budgets](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md)

| Signed physical row | Price or power saving | Analytic input |
|---|---|---|
| \(E_{\rm loc}\) | local saving \(1/2\), sharp collar \(O(N/\log^2 N)\) | local unconditional, collar Dirichlet GRH |
| \(-\sum Z_1\) | \(o(\mathfrak S(N)I_w N)\) | unconditional |
| \(-\sum\psi Z_1\) | \(O(N/\log^3 N)\) | Dirichlet GRH |
| \(+\sum\psi Z_2\) | \(O(N/\log^2 N)\) | Dirichlet GRH |
| \(I_c\) | rapid for \(2v<1/2\) | unconditional |
| \(C_F\) | savings \(\rho/2,v/4,(v-\rho)/2,(1/2-v)/4\) | Dirichlet GRH |
| \(E_{\rm pp}\) | \(v/4\) | unconditional |
| \(E_{\rm short}\) | rapid, fixed short-product gap | unconditional |
| \(E_0\) | \((v-\rho)/2\) | ordinary RH |
| \(E_{\rm slow}\) | \(v/2-p\) | ordinary RH |
| \(E_{\rm off}\) | rapid, padded stationary complement | unconditional |
| \(R^{\rm ret}_{k_{\rm ret}\ge2}\) | \((v-\rho)/2,\ v/2-p\) | ordinary RH |

On the remaining outer tag one, put \(0<\beta\le3/8,\ 0\le\mu\le1/2-\beta\). In a high dyad let \(z=\log_N L_{\rm dyad}\), \(\alpha=\log_N A_{\rm dyad}\), \(b_m=\log_N M_{\rm dyad}\), \(x=\log_N H_0\). The four relevant fixed-target upper exponents are
\[
 1-z/2,\quad 1+\min(\rho,x-z)/2-(\alpha+z)/2,\quad
 3/2-2b_m-(\alpha+z)/2,\quad 1+p-v/2 .
\]
Here \(z\ge\beta,\ \alpha\ge v,\ z\le x\le1/2,\ 0\le b_m\le1/2-z\). The third bound is paid only for omitted \(m>N^\mu\); the fourth is needed on the high band only in speed overlap. The second bound is at most the first since \(v>\rho\). For a proper cap the worst exponent of the third is \(3/2-2\mu-(v+\beta)/2\), approached from the discarded side at \(x=1/2,\ \alpha=v,\ z=\beta,\ b_m=\mu\). At \(\mu=1/2-\beta\) the exact \(\ell t m\le Q\) makes that band empty. These are AM5 Theorem 1's inequalities before inserting its former fixed constants. The all-row slow price already pays the overlap. [AM5 equations (5)–(8)](../wave19_1plus1_lowlevel_gamma0_push/THEOREMS.md)

**Theorem 5.** Impose in addition \(\mu<1/2-\rho\) for the exact low arithmetic complement. A positive joint saving \(k\) is feasible for this envelope if and only if
\[
                       k\le\beta/2,\qquad k<1/24 .
 \tag{20}
\]
The least-upper-bound statement concerns these analytic prices. It assigns no polynomial rate to the first four logarithmic or qualitative errors.

*Proof.* Besides the domain conditions, all necessary inequalities for paying the listed upper bounds are
\[
 \begin{split}
 k&\le \rho/2,\ v/4,\ (v-\rho)/2,\ (1/2-v)/4,\ v/2-p,\ \beta/2,\\
 &\mu=1/2-\beta\quad\text{or}\quad
             k\le2\mu-(1-v-\beta)/2.
 \end{split}                                                          \tag{21}
\]
They also imply the local and stripping saving \(1/2\). A dual upper certificate is
\[
 \tfrac14-6k=(\tfrac14-v)+2(v/2-p-k)+2(p-\rho-\sigma)
                       +2\sigma+4(\rho/2-k)>0 .
\]
The other dual bound is the high row itself. Conversely for every \(k\) in (20) take
\[
 v=1/8+3k,\quad \rho=2k,\quad \sigma=(1/24-k)/2,\quad p=k+1/24,\quad
 \mu=\min((1-v)/4,\,1/2-\beta).                                      \tag{22}
\]
The Type I and speed gaps are positive. In particular \(v/2-p-k=1/48-k/2>0\). The terms \(v/4,(v-\rho)/2,(1/2-v)/4\) all exceed \(k\). The cap is at most \((1-v)/4<1/4<1/2-\rho\). At a proper truncation the omitted-band saving equals \(\beta/2\). At the geometric cap it is vacuous. These substitutions verify every inequality, including the high-band slow price in the overlap. If a clean speed gap \(p<\beta\) is additionally required, \(\rho\ge2k\) forces \(2k<\beta\). Conversely for \(k<\min(1/24,\beta/2)\) take \(6k<v<1/4\) sufficiently near \(1/4\), \(\rho=2k\), and \(2k<p<\min(\beta,v/2-k)\), then \(0<\sigma<p-2k\) and the same cap. Thus the infimum of the positive cut is zero even on the clean branch, while maximizing \(k=\beta/2\) uses speed overlap. \(\square\)

For an explicit primal vertex in the closure of each fixed-\(\beta\) proper-cap slice let \(k_*=\min(\beta/2,1/24)\). The six independent active equations are
\[
 \sigma=0,\quad p=\rho+\sigma,\quad k=\rho/2,\quad k=v/2-p,\quad
 4\mu=1-v-\beta+2k,\quad
 2k=\beta\ \text{or}\ v=1/4 .
\]
Their unique solution has \(v=6k_*,\ \rho=p=2k_*\). These vertices are feasible in the closure for all \(0<\beta\le3/8\). To approach one with proper cap, take \(k=k_*\) if \(k_*<1/24\), otherwise \(k=k_*-h\), then \(v=6k+h,\rho=2k,\sigma=h/8,p=2k+h/4,\mu=(1-v-\beta+2k)/4\). At every fixed positive cut all strict conditions hold for sufficiently small \(h>0\). The omitted-band equality and the dual certificates prove optimality without assuming that an open face contains its limiting point.

| \(\beta\) | \(k_*\) | \(\mu\) at closure vertex | Actual tuple \((v,\rho,\sigma,p,\mu)\) | Actual \(k\) |
|---|---:|---:|---|---:|
| \(3/16\) | \(1/24\), supremum | \(31/192\) | \((49/200,2/25,1/1200,49/600,151/800)\) | \(1/25\) |
| \(1/8\) | \(1/24\), supremum | \(17/96\) | same tuple | \(1/25\) |
| \(1/16\) | \(1/32\), maximum | \(13/64\) | \((7/32,1/16,1/192,7/96,25/128)\) | \(1/32\) |
| \(1/32\) | \(1/64\), maximum | \(29/128\) | \((11/64,1/32,5/384,11/192,53/256)\) | \(1/64\) |

The last row uses (22); in the vertex \(v=3/32,\mu=(1-v)/4\). Each point uses its own \(\beta\), the sixth coordinate of the parameter tuple. On the \(1/16\) row the high remainder is \(O_\epsilon(N^{31/32+\epsilon})\) and includes the slow overlap. At \(1/32\) the bound is \(O_\epsilon(N^{63/64+\epsilon})\).

**Theorem 6 (low true-level two-prime implication).** Assume the matched physical ledger and Dirichlet GRH. Use any fixed parameters of (21) with positive saving and exact low complement, for example (22). Put \(I_w=\int w(y)w(1-y)dy>0\) and
\[
 \mathfrak S(N)=2C_2\prod_{P\mid N,\ P>2}(P-1)/(P-2),\qquad
 C_2=\prod_{P>2,\ P\ \rm prime}(1-(P-1)^{-2})>0 ,
\]
where the finite product also runs over primes. If there is a fixed \(0<\xi<1\) such that every sufficiently large even \(N\) satisfies
\[
 R_{\ell<N^\beta}(N)-D_{\ell<N^\beta,\,m\le N^\mu}(N)
                       \ \ge\ -(1-\xi)\mathfrak S(N)I_wN,             \tag{23}
\]
then every sufficiently large even \(N\) is \(p_1+p_2\) with \(p_1,p_2\) prime. Both terms in (23) use the low true level only. In particular at \(\beta=1/16\) the integer tests are \(\ell^{16}<N,\ m^{128}\le N^{25}\).

*Proof.* In the AM5 completed arithmetic row write \(r=lm\). The all-level selector is \(\sum_{\ell\mid l(d,m)}M(\ell)=\mathbf1_{l(d,m)=1}\). Since \(r\gg QN^{-\rho}/\log^4(2N)\) and \(\mu<1/2-\rho\), retained moduli have \(l>1\) eventually. Thus \(D^{\rm tr}_{\ge}=-D^{\rm tr}_{<}\) exactly. The signed twelve-row identity writes the weighted von Mangoldt convolution as \(\mathfrak S(N)I_wN+R_{\ell<N^\beta}+R_{\ell\ge N^\beta}+o(N)\) after the common physical prices (or \(o(\mathfrak S I_wN)\) for its qualitative row). The pointwise high remainder differs from \(D^{\rm tr}_{\ge}\) by \(O_\epsilon(N^{1-k+\epsilon})\); take \(\epsilon<k\). Substituting (23) leaves at least \((\xi-o(1))\mathfrak S(N)I_wN\).

All endpoint pairs containing a proper prime power have total weight at most \(2\|w\|_\infty^2\lfloor\sqrt N\rfloor\log^2N\). Indeed for each prime base \(P\le\sqrt N\), the sum of \(\log P\) over exponents \(j\ge2\) with \(P^j\le N\) is at most \(\log N\), and the unique partner contributes at most \(\log N\). Summing both endpoint positions gives the bound. Since \(\mathfrak S(N)I_wN\gg_w N\), the strict excess forces two prime endpoints. Neither the signed moment lower bound nor Dirichlet GRH alone proves (23). \(\square\)

## 7. Reproducible checks and formal scope

The exact [laboratory](loglevel_gamma0_lab.py) solves active rational systems, gives their nonzero determinants, verifies every priced inequality and the dual certificate, and checks interior witnesses on both sides of \(1/12\). The [recorded certificates](results.json) include five slices, 2,304 interval Gram comparisons, 1,152 complete-period comparisons, 2,808 cofactor lattice comparisons, and 960 totient identities. Direct finite valuation enumeration checks 192 local identities. Six finite Euler products are compared with an independent sum over the literal \(g,d,b,\ell,k\) tuples, including the forced powers of 2 and 3. A finite prime-divisor test covers all 511 even targets from 4 to 1,024. The laboratory uses exact integers and rational numbers throughout. Its finite checks have no hypothesis about zeta zero ordinates.

The standalone Lean 4.36.0 library has no external package dependencies. It includes the dependency closure of the AM5 finite physical, divisor, and matching interfaces. The new [Gram proofs](../../lean/LogLevelGamma0Moment1Plus1/LogLevelGamma0Moment1Plus1/Gram.lean) prove the floor formula, full-period diagonal and distinct-prime rule with cross divisors in the literal normalized rational columns at even targets, including their correlation with the unit column. The [cofactor proof](../../lean/LogLevelGamma0Moment1Plus1/LogLevelGamma0Moment1Plus1/Cofactor.lean) proves the exact finite dilation formula for arbitrary samples, including the original totient ratio. The [residue algebra and energy proofs](../../lean/LogLevelGamma0Moment1Plus1/LogLevelGamma0Moment1Plus1/Residues.lean) prove the local polynomial identities, conjugate-coefficient sign test, Gram determinant and transfer from a signed probe. The [optimization](../../lean/LogLevelGamma0Moment1Plus1/LogLevelGamma0Moment1Plus1/LedgerOpt.lean) proves (20) in both directions over rational parameters, the active equations, the high-row prices and the strictly feasible certificates. The affine proof in §6 applies over all real exponents.

The [prime-pair implication](../../lean/LogLevelGamma0Moment1Plus1/LogLevelGamma0Moment1Plus1/PrimePairs.lean) computes the level and denominator selectors by integer powers. It proves the arithmetic complement and derives two natural primes from the actual finite physical ledger, the high error bound, the outer allowance, the strict stripping reserve and the one-sided margin. Named specializations use exactly the low selectors at \(1/16\) and \(1/32\). The local definition of \(\mathrm{Nat.Prime}\) is \(2\le p\) and every divisor equals 1 or \(p\), with a kernel-checked equivalence to the physical stripping predicate. The Mellin transforms, contour shifts, almost-periodic limit, zero hypotheses, analytic pricing and spectral matching remain in the mathematical argument and its identified inputs. The Lean lower-transfer theorem uses an explicit finite probe budget. The transitive audit covered 42 source modules and 1,920 declarations, including 1,343 theorems. It found zero primitive package assumptions and allowed only propext, Classical.choice and Quot.sound in dependencies.

From the track directory and then the package directory run:

~~~sh
scope=(systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
"${scope[@]}" python3 loglevel_gamma0_lab.py --verify
cd ../../lean/LogLevelGamma0Moment1Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh LogLevelGamma0Moment1Plus1
~~~


All four commands above exited with status 0 under the stated cgroup limit. The fresh checker rechecked the library root. A separate source scan found zero proof placeholders, zero custom axioms and zero native decision shortcuts in the Lean package.
