# AM5 · Moving the true level cut and isolating the arithmetic second moment

Fix the physical binary von Mangoldt convolution of AF2 and the matched stationary trace of AH4. On Dirichlet GRH, at the outer tag one, the parameters
\[
 (\beta,p,\mu)=(3/16,1/64,49/256)
 \quad\text{give}\quad
 R_{\ge N^{3/16}}(N)
 =D_{\ge N^{3/16},\,m\le N^{49/256}}(N)+O_\epsilon(N^{29/32+\epsilon}).
 \tag{1}
\]
Here \(\ell\) is the **congruence level** of the Kuznetsov formula, \(p\) in the triple is the speed exponent, and \(m\) is the reduced left modulus. The exponent \(3/32\) is the largest high-row saving at this cut in the specified AI2 envelope. The open infimum of \(\beta\) for a positive saving is **zero**. If one insists on a power gap separating every selected level from slow speeds, the infimum is \(1/128\). A one-sided margin on the low true spectra plus the explicit term in (1) implies a sum of two primes at each sufficiently large even target.

There are two different moment thresholds. At the original cut \(3/8\), the sharp \(Y^{5/2+\epsilon}\) estimate for the pure low spectrum is equivalent to that estimate for the **right principal projection \(P_\ge\)**. At the weaker threshold of *some exponent strictly below three*, it is equivalent to such an estimate for the **double principal projection \(D_\ge\)**. We prove the two equivalences, isolate a simpler arithmetic expression at the weaker threshold, and give unconditional lower bounds for each of two opposite-sign subcollections of \(D_\ge\). The complete signed \(D_\ge\) still has neither a subcubic upper bound nor a cubic-up-to-logarithms lower bound here. In particular, the standalone sharp moment remains open.

## 1. Objects and analytical inputs

Write \(e_r(y)=\exp(2\pi i y/r)\), with the one-element unit group at \(r=1\). Let \(w\ge0\) be fixed and smooth with compact support in \((3/8,5/8)\) and \(w(1/2)>0\). For even \(N\) let
\[
 R_\Lambda(N)=\sum_{j+n=N}\Lambda(j)\Lambda(n)w(j/N)w(n/N),\qquad
 M(N)=\mathfrak S(N)I_w N,\quad I_w=\int w(y)w(1-y)\,dy.
\]
Here \(\mathfrak S(N)=2C_2\prod_{p'\mid N,\,p'>2}(p'-1)/(p'-2)\) and \(C_2=\prod_{p'>2}(1-(p'-1)^{-2})>0\). Thus \(M(N)\ge c_w N\) with \(c_w=2C_2 I_w>0\). We use the dyadic energy \(\mathcal E_Y(F)=\sum_{N\in\mathcal I_Y}|F(N)|^2\), \(\mathcal I_Y=[Y,2Y]\cap 2\mathbb Z\), and write \(\|F\|_Y=(\mathcal E_Y(F)/|\mathcal I_Y|)^{1/2}\).

Our analytical inputs are the AF2 physical ledger, AH1's physical target large sieve and the spectral/geometric matching, AH4's true-level and speed decomposition, and AI2's coefficient estimates. We state exactly which bounds are used. All trace sums include the real cuspidal and Eisenstein stationary parts, with both frequency signs, oldforms and the supplied rapidly decreasing matching error. A trace at level \(\ell\) can contain forms of smaller primitive conductor. Ordinary RH concerns \(\zeta\). Dirichlet GRH concerns all primitive Dirichlet \(L\)-functions and includes ordinary RH. [AF2 §§2–5](../wave12_1plus1_grand_kuznetsov_reduction/THEOREMS.md) · [AH1 §§1, 3, 6–7](../wave14_1plus1_retained_level_reduction/THEOREMS.md) · [AH4 §§1–6](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md) · [AI2 §§2–7](../wave15_1plus1_double_principal_cancellation/THEOREMS.md)

Keep \(v=15/64,\ \rho=\sigma=1/256,\ U=V=\lfloor N^v\rfloor,\ G=N^\rho,\ Q=\sqrt N\). The admissible speed interval is
\[
                  \rho+\sigma<p<v/2.                                  \tag{2}
\]
In a critical modulus block \(q=gr\asymp D_0,\ Q/\log^4(2N)\ll D_0\ll Q,\ q\le Q,\ r>1\). Keep \(g\le G,\ d\mid g,\ t=g/d\), the actual active interval on \(b=u/g\), and \(u=ap_0\) with \(a>U\), \(p_0>V\) **prime** and coefficient \(\mu_{\mathrm{Möb}}(a)\log p_0\). Throughout, \(\mu\) in a cut denotes the real exponent. We write \(\mu_{\!M}\) for the Möbius function in arithmetic formulas. A subscript \(\ge\) means \(\ell\ge N^\beta\) at outer tag one. \(R_{\rm low}\) uses the complementary \(\ell<N^\beta\) fast stationary spectra. The symbol \(D_\ge^{\rm tr}\) always denotes a *high-level* arithmetic correction retained at small \(m\). It is different from the projection formed using \(\ell<N^\beta\).

For \(h\ne0\) write \(l=(|h|,r),\ r=lm,\ h=lh_1,\ (h_1,m)=1\). The selector is \(\ell\mid(hd,r)=l(d,m)\) with sign \(\mu_{\!M}(\ell)\). At a unit \(c\bmod m\) the exact fiber is
\[
 \sum_{\substack{v_0(lm)^*\\v_0=c\bmod m}} e_{lm}(s v_0)
 =\sum_{\substack{j\mid l,\ (j,m)=1\\l/j\mid s}}
        \mu_{\!M}(j)(l/j)e_m((s/(l/j))\bar j c).
 \tag{3}
\]
For a nonunit the left side is empty. Insert the Möbius mask on \(v_0\) and sum the \(l/j\) translates after writing \(v_0=jv'\). For \(e=(\ell,d)\), \(f=\ell/e\) divides \(l\), so \(\ell t m\le q\). The outer tag \(k_{\rm ret}\ge2\) has already been priced by summing its **entire** complement in speed. It has no such unpriced inner cut.

Set \(I=\mathbf1_{(db,r)=1}\), \(B_r=\phi(r)/r\), \(T_t(s)=t\,\mathbf1_{(s,t)=1}/\phi(t)\), and define
\[
 A_{t,m}(s)=\sum_{\substack{w_0\mid t\\(w_0,m)=1}}
 \frac{\mu_{\!M}(tm/w_0)}{\phi(tm/w_0)} c_{tm/w_0}(s),\qquad
 c_m(k)=\sum_{j\mid(m,k)}j\mu_{\!M}(m/j).
\]
Sorting the lifted numerators by their gcd gives \(A=0\) when \((t,m)>1\). Otherwise \(A=T_t(s)\mu_{\!M}(m)c_m(s)/\phi(m)\). For instance the numerator sum at a prime dividing \(t\) yields \(1-c_{p'}(s)/(p'-1)\). Let \(\Phi(y)=Nw(y)\int w(1+s-y)\mathcal H(gr/Q,s)\,ds\), \(J_k=(u/N)\Phi(uk/N)\), and set
\[
 \mathcal H_m(\Phi;u)=\sum_{k\ge1}J_k c_m(k)-\mathbf1_{m=1}\widehat\Phi(0).
\]
This is the Poisson sum on the nonzero unit modes, \(\sum_{h_1\ne0,(h_1,m)=1}\widehat\Phi(Nh_1/(um))\), with Fourier convention \(e(-xy)\). Inserting the Möbius unit mask and applying ordinary Poisson summation on each sublattice proves the formula. Only \(3N/8<uk<5N/8\) contributes to the samples. The puncture survives when the physical lattice is empty.

Apart from the common exterior scalar
\[
 c_*(N)\mu_{\!M}(d)W_{D_0}(gr)\frac{\mu_{\!M}(a)\log p_0}{u}
 \sum_{\substack{\ell\mid l(d,m)\\\ell\ge N^\beta}}\mu_{\!M}(\ell),
\]
the double mean and its nonconstant right-principal companion \(\Delta=P-D\) are exactly
\[
 D_{l,m}=\frac{I-B_r}{\phi(m)} A_{t,m}(N)\,\mathcal H_m(\Phi;u),\qquad
 \Delta_{l,m}= I\sum_k J_k\left(A_{t,m}(N-uk)-A_{t,m}(N)c_m(k)/\phi(m)\right). \tag{4}
\]
Indeed the complete speed sum tests the unit lift of \(db\). Subtracting speed zero gives its flat density. The unit-numerator mean of the indicator is \(I/\phi(m)\), and the flat subtraction is \(B_r/\phi(m)\). Periodizing a single numerator gives the shifted argument \(N-uk\). These are AI2 (2), (6)–(8), applied to the complete nonzero-speed geometry. The slow correction to the fast spectrum is accounted for below.

**The low arithmetic projection and the all-level remainder.** Define \(D_<\) by replacing the level test in (4) with \(\ell<N^\beta\), on exactly the same complete nonzero-speed geometry. Uniformly in the split,
\[
 |D_<+D_\ge|\ll_\epsilon N^{1/2+\rho+\epsilon}\quad\text{unconditionally},
 \qquad |D_<+D_\ge|\ll_\epsilon N^{1/2+3\rho/2-v/2+\epsilon}
       \quad\text{on ordinary RH}.                                      \tag{4a}
\]
Indeed summing the two masks gives \(\sum_{\ell\mid l(d,m)}\mu_{\!M}(\ell)=\mathbf1_{l(d,m)=1}\). Only \(l=1,\ m=r,\ (d,r)=1\) survive. On these rows \(\mathcal H_r\ll N^{1+\epsilon}\) by \(\sum_{k\le K}(k,r)\le K\tau(r)\), and the normalized right factor \(|A_{t,r}(N)|/\phi(r)\ll N^\epsilon(r,N)/r^2\). On an active dyad the absolute multiplier sum costs \(N^\epsilon/g\), before the factor \(N\) from \(\Phi\). Also \(\sum_{r\asymp D_0/g}(r,N)/r^2\ll N^\epsilon g/D_0\), by counting multiples of each divisor of \(N\). Summing \(g\le G,\ d\mid g\) proves the unconditional inequality. For the signed version the scalar costs \(N^\epsilon/\sqrt{gA}\), by AH4 §2 with the extra unit test on \(b\) for \(I\). The flat part has no such test. The compact scaled derivatives of the resummed comb satisfy the same divisor bound, so it can be separated before this signed sum as in AI2 §5. The sum of \(\sqrt g\) over \(g\le G\) is \(O(G^{3/2})\). This proves (4a).

There is an **exact** identity at the small-denominator cap. If \(\mu<1/2-\rho\), then \(r\gg N^{1/2-\rho}/\log^4 N>N^\mu\) for all sufficiently large \(N\). Every retained \(m\) therefore has \(l>1\), and on every such row the complete divisor sum is zero. Hence
\[
                    D_{\ge,\,m\le N^\mu}=-D_{<,\,m\le N^\mu}.           \tag{4b}
\]
Equation (4a) controls the *sum* of the signed arrays even if their individual energies are large. Equation (4b) lets the pointwise margin use arithmetic evaluated solely on the low true levels.

## 2. Pointwise prices and the moving cut

On a factor dyad put \(A\asymp a,\ B\asymp p_0,\ X\asymp AB,\ H_0=\max(1,X/Q)\), and use \(x=\log_N H_0,\ \alpha=\log_N A,\ z=\log_N L,\ b_m=\log_N M_0\) for \(\ell\asymp L,\ m\asymp M_0\). The closed exponent constraints, after arbitrarily small support buffers, are
\[
 \beta\le z\le x\le\tfrac12,\qquad v\le\alpha\le\tfrac12+x-v,\qquad
 \tfrac12-x\le b_m\le\tfrac12-z .                                      \tag{5}
\]
We sum signed intervals in \(\ell\) with their original Möbius weights. AI2 (12) uses the effective mode length \(J=M_0X/N\). Its nonprincipal vector has norm \(\ll_\epsilon N^\epsilon/(g^{3/2}\sqrt{L/e})\) under Dirichlet GRH. The unit-mean coefficient has supremum \(\ll_\epsilon N^\epsilon T/(M_0\sqrt{gA L/e})\) on ordinary RH, where \(l\asymp T\asymp D_0/(gM_0)\). The two independent Möbius interval savings there are in the free part of \(a\) and in the free part of \(f=\ell/e\). The unrestricted cofactor \(l/f\) carries no third Möbius saving.

Here are the resulting exponents. \(S\) denotes the actual right prime polynomial, \(D_x\) its continuous principal part at the lifted fraction, and \(E_x=S-D_x\). The symbol \(x\) in \(D_x,E_x\) labels a fraction only in these subscripts. The two \(C\)'s are the mean and mean-zero coefficient vectors on the reduced units. Each entry allows an arbitrarily small positive epsilon.

| Pairing | Fixed target | Normalized RMS | Input |
|---|---:|---:|---|
| \(C^\perp S\), before lifting | \(1-z/2\) | split in the next two lines | Dirichlet GRH |
| \(C^\perp D_x=\Delta\) | \(1-z/2\) | \(1-b_m-z/2\) | Dirichlet GRH |
| \(C^\perp E_x\) | \(5/4-2z\) | \(3/4-z\) | Dirichlet GRH |
| \(C^\parallel E_x\) | \(1+\min(\rho,x-z)/2-(\alpha+z)/2\) | \(1-b_m-(\alpha+z)/2\) | Dirichlet GRH |
| \(C^\parallel D_x=D\) | \(d(\alpha,z,b_m)=3/2-2b_m-(\alpha+z)/2\) | same | ordinary RH |

In particular \(\sum_{m\asymp M_0}(m,N)/m\ll\tau(N)\) prices the lifted mean after the signed \(a\)- and level-sums. Pairing \(C^\perp\) with the entire right progression costs \(N^{1+\epsilon}\) before lifting. This is why the potentially large standalone \(5/4-2z\) does not constrain (1). For the two RMS rows involving \(E_x\), the lifted right estimate comes from GRH for the nonprincipal Dirichlet characters. These applications and the separation of moving integer cuts are AI2 §5. All target estimates first use the sieve on a common block of integers and then restrict to even targets.

For slow nonzero speeds the geometric support has \(\ell\le |h|d\ll N^\eta P/(g|s|)\) at velocity \(P=|s|du/D_0\). Thus \(\beta>p\) gives a rapid matching error on the entire high band. If \(\beta\le p\), subtract the slow sum *on that band*. AH4 (11)–(12) give \(N^{1+p-v/2+\epsilon}\) pointwise on ordinary RH and \(Y^{1/2+p+\epsilon}\) in RMS unconditionally. This includes the boundary \(\beta=p\). The zero speed has already been removed in (4). The completed transform includes both speed signs and the entire range \(P>Q\). The physical speed cut at \(\sigma\) is contained in the \(p\)-cut for large \(N\) by (2). [AH4 §4](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md)

**Theorem 1 (parameter polytope).** Let \(\kappa_H>0\) denote the high-remainder saving. It suffices that
\[
\begin{gathered}
 0<\beta\le3/8,\quad \rho+\sigma<p<v/2,\quad 0\le\mu\le1/2-\beta,\quad
 \kappa_H\le\beta/2,\\
 \mu=1/2-\beta\quad\hbox{or}\quad \kappa_H\le 2\mu-(1-v-\beta)/2,\\
 p<\beta\quad\hbox{or}\quad \kappa_H\le v/2-p .
 \tag{6}
\end{gathered}
\]
Then \(|R_\ge-D^{\rm tr}_\ge|\ll_\epsilon N^{1-\kappa_H+\epsilon}\) on Dirichlet GRH. For any fixed \(\beta\) in (6), the largest saving in this envelope is exactly \(\beta/2\). The global open level infimum is zero. On the branch \(p<\beta\) alone it is \(1/128\).

*Proof.* On (5), \(C^\parallel E_x\) costs at most \(1-z/2\) since \(\alpha\ge v>\rho\). The \(C^\perp S\) row has exactly that exponent. For a nonempty omitted range \(m>N^\mu\), the supremum of \(d\) is
\[
                     3/2-2\mu-(v+\beta)/2.                             \tag{7}
\]
Monotonicity proves the upper bound. The closed vertex \(x=1/2,\alpha=v,z=\beta,b_m=\mu\) realizes equality in the exponent calculation. One can take all the \(g,d,e\) exponents zero and \(\log_N T=1/2-\mu\) there. If \(\mu<1/2-\beta\), approach the vertex from the discarded side. At the geometric cap \(\ell t m\le Q\) makes the omitted range empty, including its endpoint. Summing dyads with the actual tests introduces only epsilon losses. Combining the pointwise rows and the slow price proves (6). These are sharp statements about the indicated *upper envelope*. They supply no lower bound for a spectral sum.

Take \(p=1/64\) and \(\mu=\min(49/256,1/2-\beta)\). When the truncation is proper, (7) equals \(1-\beta/2\). In the overlap \(\beta\le p\), the slow saving \(v/2-p=13/128\) exceeds \(\beta/2\). This realizes the maximum for every fixed cut and permits arbitrarily small positive \(\beta\). At \(\beta=0\) the affine nonconstant bound reaches one. A clean speed gap requires \(\beta>p>1/128\). Take \(p=1/128+h,\ \beta=1/128+2h\) for arbitrarily small fixed \(h>0\). Constants and buffer widths in these results may depend on the fixed parameters. The infimum concerns fixed positive exponents. \(\square\)

For a **proper** denominator truncation, (6) implies \(\kappa_H<(1+v-3\beta)/2\) as well as \(\kappa_H\le\beta/2\). Their intersection gives supremum \(79/512\) at the limiting cut \(79/256\). Take \(\beta=79/256-h,\ \mu=49/256,\ p=1/64,\ \kappa_H=\beta/2\) to approach it from inside. With an independently stipulated reduced cap \(\mu\le1/8\), positivity requires \(\beta>17/64\). With the additional sufficient lifted-denominator budget \(\mu+\rho\le1/8\), it requires \(\beta>9/32\). Both boundaries can be approached from above by fixing the largest permitted \(\mu\). These last statements describe the cost of preserving the older small-denominator budget. Condition (1) allows it to grow.

| \(\beta\) | \(p\) | \(\mu\) | High saving | Upper exponent of retained lifted denominators |
|---:|---:|---:|---:|---:|
| \(1/4\) | \(1/64\) | \(49/256\) | \(1/8\) | \(25/128\) |
| \(7/32\) | \(1/64\) | \(49/256\) | \(7/64\) | \(25/128\) |
| \(3/16\) | \(1/64\) | \(49/256\) | \(3/32\) | \(25/128\) |
| \(3/16\) | \(1/64\) | \(19/128\) | \(1/128\) | \(39/256\) |
| \(1/256\) | \(1/64\) | \(49/256\) | \(1/512\) | \(25/128\) |

The lifted bound uses \(q_x\mid tm\) and \(q_x\le\min(N^{\rho+\mu},Q/N^\beta)\). At the original cut \(3/8\) above the original \(p=7/64\), the table of rows gives \(13/16\) pointwise for \(R_\ge-D_\ge\), \(357/512\) pointwise for \(R_\ge-P_\ge\), and \(89/128\) in RMS for \(R_\ge-P_\ge\).

## 3. A harmonic primitive for the free-prime integral

AI2 (12b) replaces the *free* multiplier prime in the double mean by its continuous principal measure. A forced prime has no continuous term. Denote the resulting signed expression by \(\Pi_\ge\). Its pointwise error on the reduced modulus dyad satisfies, on ordinary RH,
\[
 |D-\Pi|\ll_\epsilon N^{3/2+\epsilon}/(M_0^2\sqrt{XL})
          \ll_\epsilon N^{1-b_m-z/2+\epsilon}.
 \tag{8}
\]
The last inequality follows from \(b_m\ge1/2-x\), \(X=N^{1/2+x+o(1)}\) on nonrapid boxes. In particular the complete error has a power saving for every fixed positive cut. This estimate concerns an arithmetic difference and does not use GRH at nontrivial conductor.

**Lemma 2 (exact integrated comb).** Let \(H_j=\sum_{1\le n\le j}1/n\), \(H_0=0\) in this lemma, and
\[
 B_m(X)=\sum_{j\mid m}\mu_{\!M}(m/j)H_{\lfloor X/j\rfloor}.
\]
For every \(X\ge0\), \(B_m(X)=\sum_{k\le X}c_m(k)/k\), where the latter sum starts at 1. For \(0<U_-<U_+\) one has
\[
 \int_{U_-}^{U_+}\mathcal H_m(\Phi;u)\frac{du}{u}
 =\int\Phi(y)\big[B_m(Ny/U_-)-B_m(Ny/U_+)\big]\,dy
       -\mathbf1_{m=1}\widehat\Phi(0)\log(U_+/U_-).
 \tag{9}
\]
The floor convention at the finitely many endpoints in the integral is immaterial.

*Proof.* Expand \(c_m(k)\), write \(k=jn\), and cancel \(j\) against its occurrence in \(k\). For (9), the \(k\)-th physical integral is \(\int_{kU_-/N}^{kU_+/N}\Phi(y)\,dy/k\) times \(c_m(k)\). Interchange the finite sum and integral. This preserves the sign of the puncture. \(\square\)

Suppose \(C=U_+\ge5N/8\). The complete lower-end integral is
\[
 V_m(\Phi;C):=\int_{0}^{C}\mathcal H_m(\Phi;u)\frac{du}{u}
 =\begin{cases}
 \displaystyle\int \Phi(y)[\gamma+\log(Ny/C)]\,dy,&m=1,\\
 -\Lambda(m)\widehat\Phi(0),&m>1.
 \end{cases}                                                           \tag{10}
\]
Indeed \(B_m(Ny/C)=0\) on the open support. For fixed \(m\), \(H_{\lfloor X/j\rfloor}=\log X-\log j+\gamma+O(j/X)\) as \(X\to\infty\). The coefficient of the common logarithm is \(\mathbf1_{m=1}\), and the remaining divisor derivative is \(-\sum_{j\mid m}\mu_{\!M}(m/j)\log j=-\Lambda(m)\). At \(m=1\) the puncture cancels the divergent lower logarithm. The expression in (10) gives the limit for each finite set of exterior parameters. For a uniform lower-end error, return to the original nonzero Fourier series. When \(mU_-/N\le N^{-\eta}\), smoothness and repeated integration by parts give \(O_J(N^{-J})\) for the integral from zero to \(U_-\), for each fixed \(J,\eta>0\). The critical test seminorms grow only polylogarithmically after removing the factor \(N\). This avoids extrapolating a fixed-\(m\) harmonic asymptotic to moving moduli. [Möbius inversion of the natural logarithm](https://dlmf.nist.gov/27.5.E5)

**Theorem 3 (unit and prime reduced moduli for the completed volume).** Use the whole physical multiplier interval, summing back its factor dyads, with upper product cut \(u\le C\asymp N,\ C\ge5N/8\). For instance the AF2 cutoff \(u\le\lfloor3N/4\rfloor\) admits the continuous endpoint \(C=\lfloor3N/4\rfloor+1/2\). For an individual prime interval use (9). [AF2 physical multiplier range](../wave12_1plus1_grand_kuznetsov_reduction/grand_kuznetsov_lab.py)

Let \(\mathcal V_\ge\) be the signed sum
\[
\begin{split}
c_*\sum_{\substack{g\le G,\ d\mid g,\ g\mid a,\ a>U,\ a V_c<C\\
                   r>1,\ gr\ \mathrm{critical}}}
 &\frac{\mu_{\!M}(d)\mu_{\!M}(a)}a W_{D_0}(gr)
 \left(\mathbf1_{(d a/g,r)=1}-B_r\right)T_t(N)\\[-2pt]
 {}\times\sum_{\substack{\ell\mid r\\ \ell\ge N^\beta}}\mu_{\!M}(\ell)
 &\left[V_1(\Phi;C)+\widehat\Phi(0)
      \sum_{\substack{p'\mid r/f,\ p'\nmid t\\p'\ {\rm prime}}}
         \frac{c_{p'}(N)\log p'}{(p'-1)^2}\right],
 \qquad f=\ell/(\ell,d).
\end{split}                                                             \tag{11}
\]
Sum over the original modulus partition. \(V_c\asymp N^v\) is the continuous lower endpoint for the free prime (use the same half-integer extension as in AI2). For \(\beta>v\), ordinary RH gives
\[
 |D_\ge-\mathcal V_\ge|\ll_\epsilon N^{1-(\beta-v)/2+\epsilon}.
 \tag{12}
\]
The same upper bound holds for the sum of all double-mean rows at **composite** \(m\). At \(\beta=3/8\) its energy is \(O_\epsilon(Y^{183/64+\epsilon})\). For \(\beta=31/128\) its pointwise exponent is \(255/256\). Equation (11) itself still has a unit-modulus column.

For \(\rho<\beta\le v\), a restriction on the composite moduli gives a saving at the new cut as well. If \(b_0\ge0\), the signed composite contribution with \(m>N^{b_0}\) has pointwise exponent at most
\[
 \max\{1-b_0-\beta/2,\ 1+(v-\beta)/2-3b_0/2\}.                       \tag{12a}
\]
In particular \(b_0>(v-\beta)/3\) yields subcubic energy. At \(\beta=3/16\) this requires \(b_0>1/64\). Taking \(b_0=1/32\) gives pointwise exponent \(125/128\) and energy \(O_\epsilon(Y^{189/64+\epsilon})\).

*Proof.* In the free-prime part \(g\mid a\). In the opened first selector \(g j_*\mid a\) with \(j_*=j/(j,d)\), which is exactly \(j\mid d a/g\) when \(g\mid a\). The finitely many excluded prime values have zero continuous measure. Equation (8) prices the discrete forced sectors. Summing the unit and flat selectors now gives \((\mathbf1_{(d a/g,r)=1}-B_r)/\phi(m)\). The free integration has the exterior \(1/a\) and measure \(du/u\). Its physical lower bound is the larger of \(a V_c\) and the active short-product cut on \(u\). Only nonempty intervals contribute. Summing the factorization dyads first restores their partition of unity. On critical \(q\), the short lower bound is \(O(GQ N^{-\xi_0}+G)\), strictly smaller than \(C\) for large \(N\).

Replace this integral by (10). When \(m U_-/N\le N^{-\eta}\) the total error is rapid, including polynomially many indices. Since \(m\le Q/N^\beta\), the short lower bound cannot violate this test for sufficiently small fixed \(\eta\) if \(\beta>v>\rho\). A remaining dyad satisfies
\[
                  \alpha\ge 1-v-b_m-O(\eta).
\]
For the original integral in this range, sum AI2's mean-row price over the free-prime dyads (equivalently use \(D\) and (8)). The extra split on \(maV_c\) is an interval in \(a\) at fixed \(m\). For the completed integral the same mean-row price follows directly. Its test (10) has size \(O_\epsilon(N^{1+\epsilon})\) with bounded scaled derivatives after division by this size. In the first selector the signed \(a\)-sum over \(g j_*\mid a\), divided by \(a\), costs \(O_\epsilon(N^\epsilon/\sqrt{g j_* A})\) on ordinary RH. On nonempty Möbius support write \(a=g j_*a'\) with \((a',g j_*)=1\). Additional unit conditions delete Euler factors. The flat term has the \(g\mid a\) sum and weight \(1/j\). At \(l\asymp T,\ f\asymp F\), the independent signed \(i=f/j_f\) interval and the \(n_0,j_n,j_f\) count are precisely those in AH4 (10). The modulus test separates in \(g i j_f n_0 m/D_0\), and (10) has no residual \(i\)-phase. This gives \(T/(M_0\sqrt{gAF})\) before the right scalar, just as in AI2 (12). The bound on the absolute \(m\)-sum of the right divisor majorants is \(N^\epsilon\). Substituting \(T\asymp D_0/(gM_0)\) and summing in \(g,d,e\) yields the same \(d(\alpha,z,b_m)\) for the completed expression. In both calculations one can restrict \(m\) to composites because neither independent signed interval is an \(m\)-sum. Sharp dyadic endpoints or the upper cut on \(a\) are single intervals with the same estimates.

Consequently the endpoint error exponent is at most
\[
 d(\alpha,z,b_m)\le 1+(v-\beta)/2-3b_m/2+O(\eta).
\]
Take the buffer smaller than the requested epsilon. The discrete-to-integral error (8) costs at most \(1-\beta/2\). Finally sum over \(m\mid r/f\) after taking (10). Non-squarefree \(m\) have zero right factor, while \(\Lambda(m)\) vanishes on squarefree composites. At a prime, \(\mu_{\!M}(p')=-1\) changes the sign of \(-\log p'\), and the two totient factors supply \((p'-1)^{-2}\). This proves (11)–(12). For (12a) the short lower endpoint is rapid because \(mGQ/N\ll N^{\rho-\beta}\). Keep \(b_m\ge b_0\) in both (8) and the endpoint estimate just proved. The completed composite integral vanishes, leaving exactly the two exponents in (12a). \(\square\)

**First moment on even targets.** There is a further distinction between the signed mean and the energy. On \([Y,2Y]\) extend the upper \(a\)-cut in (11) to \(a\le Y^2\), keeping \(a>U\), and use \(C=3N/4\) in its logarithm. Call this expression \(\mathcal V_Y^*\). The extension costs \(O_\epsilon(Y^{1+(v-\beta)/2+\epsilon})\) at each target on ordinary RH when \(\beta>v\). In the newly added dyads \(\alpha\ge1-v-O(\epsilon)\), so the completed-integral estimate in the proof applies. Moving \(C\) by \(O(1)\) inside the logarithm costs \(O_\epsilon(Y^{1/2+\epsilon})\) even by absolute summation. Define \(\mathcal V_{0,Y}\) from \(\mathcal V_Y^*\) by retaining odd \(t\), replacing \(T_t(N)\) by 1, and keeping just \(p'=2\) in the prime sum. Then
\[
 \left|\sum_{N\in\mathcal I_Y}(\mathcal V_Y^*(N)-\mathcal V_{0,Y}(N))\right|
                  \ll_\epsilon Y^{3/2+\epsilon}.                       \tag{13}
\]
For even \(t\) every summand already vanishes. For odd \(t\), write \(N=2n\) and expand \(\mathbf1_{(n,t)=1}\) over divisors of \(t\). The discrepancy of \(T_t(2n)-1\) on any interval is \(O_\epsilon(Y^\epsilon)\). For odd \(p'\nmid t\) the discrepancy of \(T_t(2n)c_{p'}(2n)\) is \(O_\epsilon(p'Y^\epsilon)\), with mean zero. For a prefix and \(d'\mid t\), this follows directly from \(p'\lfloor K/(d'p')\rfloor-\lfloor K/d'\rfloor\). At \(p'=2\) the Ramanujan factor is 1. The divisor and logarithmic factors in (11) absorb the price \(p'/(p'-1)^2\). At fixed exterior coordinates the remaining smooth coefficient has supremum plus total variation \(O_\epsilon(Y^{1+\epsilon})\), by the critical modulus seminorms, the derivative in \(N/Y\), and the smooth formula for \(c_*\). The moving tests on \(g,a,\ell,q\) are intervals or the stated smooth critical weights. The extension of the upper \(a\)-cut removes the moving free-prime floor. Abel summation now applies. Finally \(\sum_{a\le Y^2:g\mid a}1/a\ll\log Y/g\), the \(r\)-count is \(O(Q/g)\), and the exterior divisor counts cost \(Y^\epsilon\). This proves (13). Thus a large signed dyadic mean of \(\mathcal V_{0,Y}\) could give a mean-square lower bound by Cauchy. The oscillatory prime columns can still contribute to the energy.

## 4. What the pure low-level second moment requires

**Theorem 4 (coupling at two different scales).** Assume Dirichlet GRH and the stated analytical inputs. Fix parameters satisfying (2) and \(0<\beta\le3/8\).

1. \(\mathcal E_Y(R_{\rm low}+D_\ge)\ll_\epsilon Y^{3-\beta+\epsilon}\). Consequently \(\mathcal E_Y(R_{\rm low})\) has some exponent strictly below 3 if and only if \(\mathcal E_Y(D_\ge)\) does. Either may be compared to \(\mathcal E_Y(\Pi_\ge)\) at this same subcubic threshold. For \(\beta>v\) the same equivalence holds with (11).
2. If \(\mathcal E_Y(D_\ge)\ll_\epsilon Y^{\theta_D+\epsilon}\), the direct deduction is
\[
 \mathcal E_Y(R_{\rm low})\ll_\epsilon Y^{\max(3-\beta,\theta_D)+\epsilon}.       \tag{14}
\]
In both directions the quantitative comparison is
\[
 \left|\sqrt{\mathcal E_Y(R_{\rm low})}-\sqrt{\mathcal E_Y(D_\ge)}\right|
       \ll_\epsilon Y^{(3-\beta)/2+\epsilon}.
\]
Thus if \(\mathcal E_Y(D_\ge)\gg Y^3/(\log Y)^C\) along a sequence of blocks, the same lower order transfers to \(R_{\rm low}\) on those blocks under the stated hypotheses.
3. At the canonical cut \(3/8\), \(\mathcal E_Y(R_{\rm low})\ll_\epsilon Y^{5/2+\epsilon}\) if and only if \(\mathcal E_Y(P_\ge)\ll_\epsilon Y^{5/2+\epsilon}\). One may use \(D_\ge+\Delta_{\ge,\,m\le N^{1/16+\delta}}\) in this equivalence for any fixed \(\delta>0\). At a general cut, the same sharp equivalence holds for the sum of \(D_\ge\), the rows of \(\Delta\) with \(b_m\le1/4-z/2+\delta\), and the rows of \(C^\parallel E_x\) with \(b_m\le1/4-(\alpha+z)/2+\delta\). The last group need not be included when \(\beta\ge17/64\).

*Proof.* Write \(R_1=R_{\rm low}+R_\ge\) for the matched outer tag one. AH4 (6) gives \(\|R_1\|_Y\ll Y^{3/4+\epsilon}\). The estimate permits (2) because the excluded prefixes cost \(Y^{1/2+p+\epsilon}\). By §2, after subtracting the double mean, the RMS exponents in the completed row are \(1-b_m-z/2,\ 3/4-z,\ 1-b_m-(\alpha+z)/2\). All are at most \(1-\beta/2\). The slow subtraction, when present, has exponent \(1/2+p<3/4\). Hence \(\|R_{\rm low}+D_\ge\|_Y\ll Y^{1-\beta/2+\epsilon}\). The triangle inequality in both directions proves statements 1 and 2. Equations (8) and (12) give the two volume comparisons. For the lower transfer, the norm of the corrected array is \(o(Y/(\log Y)^{C/2})\) after choosing epsilon sufficiently small. An unconditional arithmetic lower bound would therefore rule out the sharp spectral bound under Dirichlet GRH.

For statement 3 at \(3/8\) use \(\|R_\ge-P_\ge\|_Y\ll Y^{89/128+\epsilon}\) and \(R_1\). The price for \(\Delta\) at \(b_m>1/16+\delta\) is at most \(3/4-\delta\), up to buffers. At the moving cut keep exactly the potentially larger rows indicated in statement 3 and apply the same two-way norm comparison. For \(\beta\ge1/2-v=17/64\), \(1-b_m-(\alpha+z)/2\le3/4\) uniformly, including equality at this big-oh threshold. At \(3/16\) the untrimmed uniform value is \(101/128>3/4\). \(\square\)

In particular the sharp corrected energy asserted in AI2 (18) retains a **nonconstant** projection as well as a double mean. The pointwise truncation in AI2 (17) has a different purpose. At \(3/8,\ x=1/2,\ \alpha=v,\ b_m=0\), the double-mean envelope is \(153/128\) pointwise and in RMS, giving only the energy upper exponent \(217/64>3\). The \(\Delta\) RMS envelope there is \(13/16\). The original inputs do not give \(Y^{\max(5/2,\theta_D)+\epsilon}\) by simply estimating \(D\) alone.

For an exact counterexample to that *inference between upper bounds*, take \(Y=s^{16}\) with \(6\mid s\). On the even target interval set \(D=0,\ \Delta=P=R_\ge=s^{13}\chi_3(N)\), \(R_{\rm low}=-P,\ R_1=0\), where \(\chi_3\) takes \(0,1,-1\) on the three residues. The two independently priced arrays \(R_1,R_\ge-P\) vanish. All these scalar prices at \(b_m=0,\ z=3/8\) hold. Exactly \(Y/3\) even targets have nonzero character, so \(\mathcal E_Y(R_{\rm low})=Y^{21/8}/3\). Separately, putting \(\Delta=0,\ P=D=R_\ge=Y,\ R_{\rm low}=-Y,\ R_1=0\) is consistent with the *upper exponents* \(153/128,13/16,89/128\) and gives cubic energy. The zero array also satisfies them. These examples test the logical strength of the scalar estimates. The question for (4) depends on its actual arithmetic coefficients. The two proposed rates also leave room for intermediate growth. For example, \(Y^3\exp(-\sqrt{\log Y})\) eventually exceeds every fixed subcubic power and is smaller than \(Y^3/(\log Y)^C\) for every fixed \(C\).

**Theorem 5 (opposite-sign arithmetic subcollections, unconditional).** In the actual opened arithmetic sum (4), at every fixed \(0<\beta\le3/8\) and all sufficiently large even \(N\), there are two explicit disjoint collections of \(m=1,\ g=d=t=1\) rows. After summing **all** high true divisors at each row, their signed masses \(D^+,D^-\) satisfy
\[
          D^+(N)\gg_w \frac{N^{3/2}}{\log^3 N},\qquad
         -D^-(N)\gg_w \frac{N^{3/2}}{\log^3 N}.                         \tag{15}
\]
Constants may also depend on the fixed kernel and \(\beta\). This obstructs estimates using absolute values across multiplier assignments. Large opposite-sign pieces supply no positive lower bound for \(\mathcal E_Y(D_\ge)\).

*Proof.* Sum back the modulus partition on a compact subinterval of \(q/Q\in(1/2,1)\) where the mass bump \(\omega\) is positive. There \(\mathcal H(q/Q,s)=\omega(q/Q)/(q/Q)\) on the support of the physical weights because \(|s|<1/4\). Thus \(\Phi\) is a positive factor \(\asymp N\) times \(w\). Choose a compact interval inside \((3/8,5/8)\) where \(y w(y)-\int w\) is bounded below by a positive constant. Such an interval exists by taking \(y\) near a maximum of \(w\), since \(\int w\le\|w\|_\infty/4\) and \(y>3/8\). Keep \(u/N\) there. The only sample is \(k=1\), and \(\mathcal H_1(\Phi;u)\gg N\), including its puncture. The delta normalization \(c_*\) is positive and bounded away from zero on these scales.

Put \(L=N^\beta,\ r=2h's'\), where \(h',s'\) are distinct odd primes, \(L/2<h'<L,\ h's'\ge L\), and either \(2s'<L\) or \(s'\ge L\). The full signed high selector at \(l=r\) is \(+1\). The divisors \(h's',2h's'\) cancel. The divisor \(2h'\) contributes \(+1\). The pair \(s',2s'\) either both enter or both stay out. For a fixed point \(x_0\in(1/2,1)\) of positivity of \(\omega\), choose \(h'\) near \(h_0 L\) with \(\max(1/2,x_0)<h_0<1\) and \(s'\) near \(x_0 Q/(2h_0L)\), using sufficiently narrow intervals of fixed relative widths. Then \(r/Q\) is in the chosen compact range. If \(\beta<1/4\), \(s'\ge L\) for large \(N\). If \(\beta>1/4\), \(2s'<L\). At \(\beta=1/4\) the strict choice \(h_0>x_0\) also gives \(2s'<L\). The prime number theorem gives \(\gg Q/\log^2 N\) moduli, with multiplicity at most two. [Prime number theorem](https://dlmf.nist.gov/27.12.E5)

Take \(a=a'\) on the negative side and \(a=3a'\) on the positive side, with \(a'\) prime in a fixed relative interval of size \(\asymp N^v\) ensuring \(a>U\). Delete \(a'\in\{2,3,h',s'\}\). Both modulus primes exceed 3 for large \(N\). For each \(a\), the admissible compact interval in \(u/N\) supplies \(\gg N^{1-v}/\log N\) primes \(p_0\), all larger than \(Q\) eventually. The PNT lower bound is uniform for these fixed relative intervals. Thus there are \(\gg N/\log^2 N\) multiplier assignments per modulus, with \((ap_0,r)=1\), the original active lower and upper product tests, and \(I-B_r=1-\phi(r)/r\ge1/2\). The modulus-one right factor is 1. Each row has sign \(\mu_{\!M}(a)\), and absolute size \(\gg \log N\) after multiplication by \(\log p_0/u\). Multiplication of the counts proves (15). Squaring each separate mass would give \(\gg Y^4/\log^6Y\) on a dyadic block. In the full square their cross term has the opposite sign. \(\square\)

Two finite instances at \(\beta=3/16\) have \((N,a,p_0,h',s')=(17782,17,523,5,7)\) and \((21966,21,523,5,11)\). For the compact quartic test in §6 their normalized row masses are \(-253/525\) and \(7/15\), respectively. The discrete examples verify the sign mechanism with the full level selector. Neither their existence nor (15) decides how closely the two signs and the remaining arithmetic sectors cancel.

## 5. The twelve-row ledger and the genuine-prime implication

Let \(L_0=\log(2N)\). For clarity, the common and outer signed rows of the matched ledger are listed below. Absolute power estimates permit \(N^\epsilon\). These bounds attach to their physical rows before the true-level selection in this paper.

| Signed row | Price | Hypothesis |
|---|---|---|
| \(E_{\rm loc}\) | \(N^{1/2+\epsilon}\), plus \(N/L_0^2\) for the sharp collar | unconditional local term, Dirichlet GRH for the collar |
| \(-\sum Z_1\) | \(o(M)\) for the unweighted sum | unconditional AF2 |
| \(-\sum\psi Z_1\) | \(N/L_0^3\) | Dirichlet GRH |
| \(+\sum\psi Z_2\) | \(N/L_0^2\) | Dirichlet GRH |
| \(I_c\) | rapidly decreasing since \(2v<1/2\) | unconditional |
| \(C_F\) | \(N(G^{-1/2}+V^{-1/4}+\sqrt{G/U}+(U/D_0)^{1/4})\) | Dirichlet GRH |
| \(E_{\rm pp}\) | \(NV^{-1/4}\) | unconditional |
| \(E_{\rm short}\) | rapidly decreasing on the fixed short-product gap | unconditional |
| \(E_0\) | \(N\sqrt{G/U}\) | ordinary RH |
| \(E_{\rm slow}\) | \(N^{1+p}/\sqrt U\) | ordinary RH |
| \(E_{\rm off}\) | rapidly decreasing on the padded stationary complement | unconditional |
| \(R^{\rm ret}_{k_{\rm ret}\ge2}\) | \(N(\sqrt{G/U}+N^p/\sqrt U)\) | ordinary RH |

At the benchmark the last row and the nonzero slow row cost \(N^{115/128+\epsilon}\). The smallest saving among the *power-priced* rows and (1) is \(1/512\) from \(G^{-1/2}\). The logarithmic rows still have their stated \(o(M)\) prices. Ordinary RH gives the double-mean estimate, the comparison to its free-prime integral, and the velocity and outer-prefix prices. The uniform high-remainder theorem also uses Dirichlet GRH for the two nonprincipal multiplier estimates and the right-prime \(E_x\) estimate. AH4's ordinary-RH whole-interval pointwise alternative \(N H_0/\sqrt L\) fails to give a sublinear bound at \(x=1/2\).

**Theorem 6 (pointwise binary reduction).** Under Dirichlet GRH and the stated ledger inputs, fix \(0<\kappa<1\). If at every sufficiently large even \(N\)
\[
 R_{\rm low}(N)+D^{\rm tr}_\ge(N)\ge -(1-\kappa)\mathfrak S(N)I_wN,
 \quad \ell_{\rm low}<N^{3/16},\quad m_{\rm retained}\le N^{49/256},      \tag{16}
\]
then at every sufficiently large even \(N\) there exist primes \(p_1,p_2\) with \(p_1+p_2=N\). By (4b) the left side of (16) is exactly
\[
     R_{\ell<N^{3/16}}(N)-D_{\ell<N^{3/16},\,m\le N^{49/256}}(N).
\]
Thus both summands can use the low true-level selector. Every feasible triple in (6) gives the high-correction implication with its own cuts.

*Proof.* With the signs displayed in the table, the exact matched partition gives \(R_\Lambda=M+R_1+o(M)\). Apply (1) to \(R_1=R_{\rm low}+R_\ge\), choosing epsilon smaller than the saving. From (16) one obtains \(R_\Lambda\ge(\kappa-o(1))M\). All weighted pairs with a proper prime power at one or both endpoints have total mass at most
\[
 C_{\rm end}=2\|w\|_\infty^2\lfloor\sqrt N\rfloor\log^2 N=o(M).
\]
For each possible base \(p'\le\sqrt N\), the sum of \(\log p'\) over exponents \(j\ge2,\ p'^j\le N\) is at most \(\log N\). Each partner is fixed and costs at most \(\log N\). Sum the two orientations. Strict excess over \(C_{\rm end}\) forces a pair of primes. Establishing (16) at every even target remains open. \(\square\)

For exceptional targets the imported \(\mathcal E_Y(R_1)\ll_\epsilon Y^{5/2+\epsilon}\) and a linear failure threshold already give \(O_\epsilon(Y^{1/2+\epsilon})\) missing pairs. At any fixed cut a separately proved subcubic bound on \(D_\ge\) would put its own linear-size exceptions in \(o(Y)\), and (14) would give the same qualitative statement for \(R_{\rm low}\). The presently missing arithmetic estimate cannot be removed from the sharp standalone calculation by the exceptional count for \(R_1\).

## 6. Certificates and scope of verification

The exact verifier enumerates vertices of four bounded rational polytopes in \((\beta,p,\mu,\kappa_H)\) by intersecting all independent sets of four bounding hyperplanes and testing every inequality. The clean/full, clean/proper, overlap/full, and overlap/proper closures have respectively 8, 16, 6, and 12 vertices. Strictness is certified separately by the interior families in Theorem 1. A second enumeration in \((x,\alpha,z,b_m)\) checks both affine cells of the mean-error minimum, all seven endpoint entries, the omitted boundary and the canonical exponents. No sampled grid is used to prove an optimum. [Exact verifier](lowlevel_gamma0_lab.py) · [Rational vertices, recorded witnesses and Gram matrices](results.json)

The lattice verifier enumerates the physical unit fibers and reduces both sides of (3) in integer cyclotomic quotient rings. It compares 20,415 fibers, including nonunits and signed frequencies. On all 129 even targets in \([256,512]\), nine frozen multiplier/lift tuples supply 10,449 exact channel/band identities. One construction uses the direct unit vector at each period class of \(h\) and every lifted numerator. The other uses Ramanujan sums, the two formulas (4), and the physical right detector \(t\mid N-n\) with a genuine prime \(n\) in the physical window. The three channels are the completed geometric row, its right principal projection, and its double mean. Each is partitioned into low levels, high levels with retained \(m\), and high levels with omitted \(m\), using the exact integer-power comparisons for (1). The toy tests use \(w_0=[(8y-3)(5-8y)]^2\) on the open window, zero elsewhere, \(\widehat w_0(0)=2/15\), and divided-out common prime weights. Larger \(g\) in the frozen tuples exercises nontrivial lifts. The Gram comparison keeps the signed cross terms. The corresponding infinite Maaß moment is the analytical question in §4.

The 1,161 multiplier/target instances each verify the exact small-modulus complement (4b) and the complete divisor selector in (4a). There are also 6,144 exact harmonic-primitive comparisons, 102 prime-log coefficient tests, 60 integrated quartic comparisons and 444 signed tail selectors for (15). The even-period tests check 178 complete periods and 71,888 prefix differences in (13). A separate ordinary divisor test finds two primes for all 511 even targets from 4 through 1,024.

The standalone Lean package uses local copies of the finite AI2, AH4, AH1 and AF2 interfaces and their proofs. The new modules prove the LP inequalities, vertex and infimum certificates, exact truncated harmonic identity, logarithmic divisor derivative, squarefree-composite vanishing, complete sign selectors, finite energy transfer in both directions and the eventual two-prime implication. The benchmark high-level test is \(N^3\le\ell^{16}\). The retained denominator test is \(m^{256}\le N^{49}\). The finite physical ledger, outer prefix, high-minus-arithmetic allowance and strict reserve are explicit arguments of the implication. The continuous Poisson and partial summation estimates, the PNT, GRH estimates and spectral matching lie in the analytic proof. The new moment theorems state equivalences and identify their independent budget hypotheses. The final predicate is the usual natural-number divisor definition of primality, with a checked bridge to the physical stripping theorem. [Power certificates](../../lean/SubQuarterLowLevelGamma01Plus1/SubQuarterLowLevelGamma01Plus1/PowerCut.lean) · [Harmonic comb](../../lean/SubQuarterLowLevelGamma01Plus1/SubQuarterLowLevelGamma01Plus1/Harmonic.lean) · [Signed divisor tails](../../lean/SubQuarterLowLevelGamma01Plus1/SubQuarterLowLevelGamma01Plus1/SignRows.lean) · [Moment equivalences](../../lean/SubQuarterLowLevelGamma01Plus1/SubQuarterLowLevelGamma01Plus1/Moments.lean) · [Genuine-prime implication](../../lean/SubQuarterLowLevelGamma01Plus1/SubQuarterLowLevelGamma01Plus1/PrimePairs.lean)

The manifest has an empty package list. The audit checked 41 source modules and 1,748 declarations, including 1,195 theorems. It computes the transitive axioms of each declaration, including declarations whose names lie outside the package namespace. Its allow-list consists of propext, Classical.choice and Quot.sound. The independent fresh checker rechecks the library from its root. [Manifest](../../lean/SubQuarterLowLevelGamma01Plus1/lake-manifest.json) · [Axiom audit](../../lean/SubQuarterLowLevelGamma01Plus1/VerifyAxioms.lean)

From the workspace root, run the following commands in a shell supporting arrays.

~~~sh
scope=(systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
"${scope[@]}" python3 -B tracks/wave19_1plus1_lowlevel_gamma0_push/lowlevel_gamma0_lab.py --verify
cd lean/SubQuarterLowLevelGamma01Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh SubQuarterLowLevelGamma01Plus1
~~~
