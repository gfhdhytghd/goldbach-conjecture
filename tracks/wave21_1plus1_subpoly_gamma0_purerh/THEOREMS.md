# AO5 · Subpolynomial congruence levels and a double-zero obstruction for binary Goldbach

Let \(\mathcal I_Y=[Y,2Y]\cap2\mathbb Z\) and \(\mathcal E_Y(H)=\sum_{N\in\mathcal I_Y}|H(N)|^2\). Two results here have different hypotheses.

* Under Dirichlet GRH and the AH4/AI2 physical and spectral matching inputs, a one-sided margin using only true levels \(\ell<\exp(A_0\log N/\log\log N)\) implies a sum of **two primes** at every sufficiently large even target. The uniform loss in the critical high row is quantified below. For the centered low array we obtain \(o_A(Y^3/\log^{2A}Y)\) for every fixed \(A\).
* Under ordinary zeta-RH, an explicit **nonnegative, fixed-width smoothing of the two boundary cuts** gives \(\mathcal E_Y(D^{\rm sm}_\ge),\mathcal E_Y(\mathcal V^{\rm sm}_\ge)\gg Y^{4-v-\beta}\) along the same unbounded sequence. This holds for **every** \(0<v<\beta\le3/8\) in the physical comparison range, including \((15/64,3/8)\) and exponent \(217/64\). The transform is a Gaussian times an entire factor made from Riemann's \(\xi\). It removes all but two poles in each variable exactly. There is no hypothesis on the multiplicities or spacings of the other zeros or on reciprocal derivatives.
* For the **ordinary Gaussian itself**, §6 gives the lower bound for Lebesgue-almost every slope with an admissible Gevrey critical collar. It distinguishes finite noncollision, quantitative separation and a uniform tail bound. At the particular rational slope our enclosure checks every pair through height 51. It does not settle the infinite ordinary-Gaussian or nominal hard-cut assertion there. Section 7 gives a hard-cut consequence with explicitly bounded boundary displacements.

The low margin is an assumption. A signed oscillation in an auxiliary arithmetic projection does not prove that margin.

## 1. Physical data and the fixed exponents

Use the AN5 normalization. The fixed smooth weight \(w\ge0\) is supported in \((3/8,5/8)\) with \(w(1/2)>0\), \(Q=\sqrt N\), \(I_w=\int w(y)w(1-y)\,dy>0\), and \(M(N)=\mathfrak S(N)I_w N\ge c_w N\) on even targets. Here \(\mathfrak S=2C_2\prod_{p\mid N,\,p>2}(p-1)/(p-2)\). The observable is the weighted binary von Mangoldt convolution. The matched outer tag one is \(R_1=R_{<}+R_\ge\). The inner divisor \(\ell\) specifies the trace formula for \(\Gamma_0(\ell)\), with oldforms, real cuspidal spectrum, both signs and the Eisenstein contribution. A trace level need not be a newform conductor. Ordinary RH is the assertion about the nontrivial zeros of \(\zeta\) only. Dirichlet GRH includes all primitive Dirichlet characters. [AH4 §§1–5](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md) · [AI2 §§2–5](../wave15_1plus1_double_principal_cancellation/THEOREMS.md) · [AM5 §§1–5](../wave19_1plus1_lowlevel_gamma0_push/THEOREMS.md) · [AN5 §§1, 6](../wave20_1plus1_loglevel_gamma0_moment/THEOREMS.md)

**Theorem 1 (uniform noncritical prices).** Fix the exponents
\[
 (v,\rho,\sigma,p,\mu)=(3/16,1/16,1/128,5/64,5/16).
\]
Write \(U=V=\lfloor N^v\rfloor,\ G=N^\rho\). For the moving cut it suffices to work eventually with \(0\le\beta\le3/16\), so \(\mu\le1/2-\beta\). The following prices refer to the actual signed rows. Fixed power prices allow an arbitrarily small **fixed** exponent loss.

| Row | Uniform price or gap | Input |
|---|---|---|
| \(E_{\rm loc}\) | \(N^{1/2+\epsilon}\) and sharp collar \(N/\log^2N\) | local identity, Dirichlet GRH for collar |
| \(-\sum Z_1\) | \(o(M)\) | unconditional full mixed sum |
| \(-\sum\psi Z_1\) | \(N/\log^3N\) | Dirichlet GRH |
| \(+\sum\psi Z_2\) | \(N/\log^2N\) | Dirichlet GRH |
| \(I_c\) | rapid, \(1/2-2v=1/8\) | physical transform |
| \(C_F\) | savings \(1/32,3/64,1/16,5/64\) | Dirichlet GRH |
| \(E_{\rm pp}\) | saving \(3/64\) | multiplier proper powers |
| \(E_{\rm short}\) | rapid on the fixed short-product gap of the input | physical transform |
| \(E_0\) | saving \((v-\rho)/2=1/16\) | ordinary RH |
| \(E_{\rm slow}\) | saving \(v/2-p=1/64\) | ordinary RH |
| \(E_{\rm off}\) | rapid on padded stationary complement | fixed \(\sigma>0\) and matching |
| \(R^{\rm ret}_{k_{\rm ret}\ge2}\) | savings \(1/16,1/64\) | ordinary RH |

Indeed the four terms of \(C_F\) have savings \(\rho/2,v/4,(v-\rho)/2,(1/2-v)/4\). The former velocity cutoff lies inside the slow prefix since \(p-\rho-\sigma=1/128\). The number of integrations by parts for any prescribed error power is fixed independently of the level cut. In the speed overlap subtract the slow prefix **on the selected band**. It has the same fixed saving.

Use \(H\) for a level dyad (intersected with the selected interval), \(z=\log_N H\), \(\alpha=\log_N A\) for the Möbius multiplier dyad and \(b=\log_N M_0\) for the reduced left modulus. Constant dyad endpoint factors can be restored without changing an estimate. The mean against the right prime error has exponent
\[
 1+\tfrac12\min(\rho,x-z)-(\alpha+z)/2 \le 15/16-z/2.
\]
The omitted mean for \(m>N^{5/16}\) has exponent at most \(3/2-2\mu-(v+z)/2=25/32-z/2\). The geometric support at this cap has \(r\gg N^{1/2-\rho}/\log^4N\), hence \(r>m\) eventually with exponent gap \(1/8\). Fixed buffers can be paid from these strict margins. The only fixed-target **power-priced** row left with a vanishing saving is \(C^\perp S\), the mean-zero left vector paired with the whole right prime polynomial *before lifting*. Pairing separately against the right error would give the unsuitable price \(5/4-2z\). The logarithmic and qualitative ledger rows already lacked a fixed power saving at positive \(\beta\).

## 2. The uniform loss in the critical row

Put \(u_N=\log N/\log\log N\) for \(N\) sufficiently large. A bound with an unspecified \(O_\epsilon(N^\epsilon)\) does not suffice here. For example \(\exp(\log N/\sqrt{\log\log N})\) meets all such bounds and exceeds \(\exp(Cu_N)\) for every fixed \(C\).

**Lemma 2 (polynomial-height twisted intervals).** Fix a polynomial upper bound on all lengths, deleted moduli, conductors and twist heights. Under Dirichlet GRH there are finite \(c_\mu,c_P\), depending on this fixed bound, such that an interval in \([D,2D]\), \(D\ge1/2\), has the following estimates:
\[
 \left|\sum \mu_{\!M}(n)\chi(n)n^{it}\mathbf1_{(n,k)=1}\right|
 \ll \sqrt D\, e^{c_\mu u_N},\qquad
 \left|\sum_{p}\chi(p)p^{it}\log p\right|
 \ll \sqrt D\,e^{c_P u_N}\quad(\chi\ne\chi_0).
 \tag{1}
\]
The Möbius estimate for the principal character uses only ordinary RH. The second estimate also allows deletion of primes dividing a polynomial-size integer. The constants are uniform in the interval endpoints.

*Proof.* Here is one way to obtain the necessary **reciprocal** estimate without evaluating a reciprocal on the critical line. Set \(X=\log N\), \(d=4/\log X\), \(s=1/2+a+it\), \(a\ge d\), \(\Re s\le3/2\). For a primitive character put \(F(s)=\sum_\gamma a/(a^2+(t-\gamma)^2)\), counting multiplicity. The logarithmic derivative of the completed Hadamard product gives \(F(s)\le |L'/L(s)|+O(\log(q(3+|t|)))\). For conductor one use this at \(|t|\ge1\). On the remaining compact region \(1/\zeta\) is bounded on this strip, including its zero at 1, since there are no low nontrivial zeros there. The Selberg smoothed logarithmic derivative formula with the two endpoints \(X,X^2\) has a prime polynomial supported on \(n\le X^2\), coefficients bounded by \(\Lambda(n)\), and a nontrivial-zero remainder bounded by
\[
  \frac{X^{-a}+X^{-2a}}{a\log X}F(s).
\]
Indeed the individual zero kernels have denominator \((s-\rho)^2\log X\). The trivial-zero tail is \(O(1)\) here. For zeta there is in addition the pole kernel, of size at most \((X^{1-\Re s}+X^{2(1-\Re s)})/(|s-1|^2\log X)\) at \(|t|\ge1\). The coefficient of \(F\) is less than \(1/2\), uniformly. Chebyshev's estimate gives \(\sum_{n\le X^2}\Lambda(n)/\sqrt n\ll X\). Absorption therefore gives both \(F(s)\ll_D X\) and \(|L'/L(s)|\ll_D X\) if the height and conductor have at most the fixed polynomial exponent \(D\). These formulae and their conductor dependence follow directly from the smoothed explicit formula and the gamma factor of the primitive function. [Chirre, Simonič and Hagen, §2](https://arxiv.org/abs/2206.00819)

Integrate the same formula horizontally from \(\Re s\) to \(3/2\). The integral of the absolute prime majorant is \(\ll\sum_{2\le n\le X^2}\Lambda(n)/(\sqrt n\log n)\ll X/\log X\), by partial summation, splitting off \(n\le X\) if desired. The integrated zero majorant is \(O_D(X/\log X)\) by the substitution \(u=a\log X\), \(u\ge4\). The pole majorant integrates to \(O(1+X/(\log X)^2)\). The Euler product at \(3/2\) is bounded above and below uniformly. Consequently
\[
  |1/L(s,\chi^*)|\ll \exp(C_{\rm rec}(D)u_N),\qquad
             \Re s\ge1/2+4/\log\log N
 \tag{2}
\]
in the required polynomial range. Missing Euler factors or a coprimality restriction cost at most \(\exp(O_D(\sqrt{\log N}))\): sum \(O(p^{-1/2})\) over the distinct deleted primes, bounding the \(j\)-th by \(p_j\ge j+1\), with \(O_D(\log N)\) terms. A polynomial-height upper bound for \(|L(1/2+it)|\) of Littlewood type by itself gives no bound for its reciprocal at a zero.

Use half-integer endpoints in truncated Perron at a fixed sufficiently large polynomial height. On the original line \(1+1/\log N\), the endpoint error summed over coefficients of absolute size at most \(\log(2n)\) is \(O(N^{-2})\) upon taking that height larger than a fixed power of the maximum length. This follows by splitting the Perron minimum at \(n\asymp D\) and summing the reciprocal distances to the half-integer. Shifting to (2) costs a logarithm from the vertical denominator and \(D^{4/\log\log N}\) from the real part. The horizontal pieces are negligible with the same polynomial choice, enlarged once if necessary. For a nonprincipal prime interval use \(-L'/L\) and remove higher prime powers at cost \(O(\sqrt D\log^2(2D))\). A nonprincipal imprimitive character induces a nonprincipal primitive character. If the length bound is \(N^{d_1}\), any \(c_\mu>C_{\rm rec}(D)+4d_1\), \(c_P>4d_1\) suffice after increasing the starting target. Here \(D\) includes all endpoint-separation and Perron heights. No limiting choice of an epsilon-dependent implicit constant enters (1). ∎

**Theorem 3 (subpolynomial high replacement).** For the AH4/AI2 matched critical kernels, one admissible accounting of the loss is
\[
    C_*=2c_\mu+c_P+4c_\tau+1,\qquad
    \max_{n\le N}\tau(n)\le \exp(c_\tau u_N).
 \tag{3}
\]
One may use \(c_\tau=2\) eventually: primes at most \(\sqrt{\log N}\) cost \(O(\sqrt{\log N}\log\log N)\) in \(\log\tau\), and larger primes cost at most \(2(\log 2)u_N\) by \(a+1\le2^a\). Formula (3) parametrizes the subexponential constant. It is not an optimized numerical value for an unspecified choice of the matching tests.

Here are the details of the critical-row count. In AI2 (12) write \(l\asymp T,\ m\asymp M_0,\ f=\ell/e\asymp F=H/e,\ J=M_0X_1/N\), with multiplier product \(ap_0\asymp X_1\). Write \(j_*=j/(j,d)\). At one \(l,j,m\), (1) for the free part of \(a\) and the free prime gives the normalized character coefficient
\[
 \ll \frac{\tau(gj_*)\exp((c_\mu+c_P)u_N)}{\sqrt{g j_* X_1}} .
\]
Indeed one sorts by \(c=(a,gj_*)\). Either \(c=gj_*\) or the quotient is the fixed prime \(p_0\) and \(B c/(g j_*)\asymp1\) on its dyad. In the fixed case a prime logarithm is harmless. Take the normalized character second moment of the signed \(h_1\)-transform **including its whole nonzero tail**. For a common Schwartz envelope \(W\), orthogonality and the sum of absolute values per residue give
\[
 \phi(m)^{-1}\sum_\chi\Big|\sum_{h\ne0}\chi(h)W(h/J)\Big|^2
       \ll J(1+J/m)\ll J .
\]
The total nonzero mass is \(O(J)\) even when \(J<1\), by fixed-order Schwartz decay. Thus there is **no** \(N^\eta\) support enlargement in this critical price. A Mellin estimate for \(L(s,\chi)\) on the mode sum is unnecessary.

For completeness, the remaining independent Möbius interval in \(i=f/j_f\), \((i,dj_fj_n)=1\), costs \(\sqrt{F/J_f}\exp(c_\mu u_N)\) with \(j_f\asymp J_f\). The number of \(n_0,j_n,j_f\) is \(\ll (T/F)J_f\max\tau(n_0)\) since \(j_n\mid n_0\), \(l=f n_0\); nonempty dyads have the indicated scales bounded below up to constants. Now \(j_f\mid j_*\). Combining the counts gives the unlifted norm before the right endpoint
\[
 \ll (\log N)^{O(1)}\,e^{(2c_\mu+c_P+2c_\tau)u_N}\,
 T\sqrt J\sqrt{\frac{M_0}{g X_1 F}}
 \ll (\log N)^{O(1)}\frac{e^{(2c_\mu+c_P+2c_\tau)u_N}}{g^{3/2}\sqrt F}.
\]
Here \(T M_0\ll Q/g\). The unlifted progression large sieve costs \(O(N\log N)\) after the exterior \(t=g/d\): the length is \(O(N/t)\), the inverse spacing parameter for the reduced fractions in the usual large-sieve bound is \(O(M_0^2)\le O(N/t)\), and the sum of squared prime weights is \(O((N/t)\log^2 N)\). Summing \(g,d,e\) costs at most \(\sum_{g\le G}g^{-1}\tau(g)^2\) after extracting \(H^{-1/2}\), since \(e\mid d\mid g\). All four divisor arguments in this accounting are at most \(N\).

The remaining costs are uniform. Freeze the factor dyads. The normalized compact coordinates of AI2 §5 have, at each fixed derivative order, seminorms bounded by a fixed power of \(\log N\) on the critical modulus support. In their Fourier expansion keep \(h/J\) as a parameter. By differentiation and integration by parts the coefficients have majorants \((\log N)^B(1+|h|/J)^{-3}(1+|k|)^{-b}\) for any *fixed* required separation order \(b\). Here \(k\) is the joint separation frequency. This follows by differentiating the defining Fourier integral for the left physical test before integrating by parts in its compact physical variable. This is the common-test version of AI2 (11a). The compact modulus coordinate is a product and is separated in its logarithm. Sharp integer product tests, including an interval intersected with the moving level cut, have the same polynomial-height half-integer Perron separation as above, at logarithmic total weight. Rounding takes place at each actual endpoint. Fourier tails beyond polynomial height are negligible by choosing sufficiently many *fixed* derivatives against the raw polynomial count. There are only polylogarithmically many dyads. These fixed powers and absolute constants fit the last unit in (3). The other rows can keep their original fixed buffers since Theorem 1 gives a fixed power surplus for each of them. This audit uses the stated critical-kernel seminorms and trace matching. Merely postulating the published fixed-\(\epsilon\) output table would not justify (3).

Put \(L_*(N)=e^{A_0 u_N}\) with \(A_0>2C_*\). Sum the critical price \(N e^{C_*u_N}/\sqrt H\) over the high dyads, allowing their endpoints to be cut short. Set \(c_0=(A_0/2-C_*)/2>0\). With Theorem 1 this yields
\[
   |R_{\ge L_*}(N)-D_{\ge L_*,\,m^{16}\le N^5}(N)|
       \ll N e^{-c_0u_N}\ll_A N/\log^A N.                     \tag{4}
\]
The polynomially saved errors are smaller than the right side. Since \(u_N/\log\log N\to\infty\), the last bound holds for every fixed \(A\). The fixed logarithmic rows of the *physical* ledger were never included in (4).

## 3. The low-level identity, the margin and exceptions

Write \(h=l h_1,\ r=lm,\ l=(|h|,r)\), \((h_1,m)=1\), \(t=g/d\). In the completed nonzero-speed geometric fiber let \(a_1\) run over the units modulo \(m\). Opening the unit lifts gives the multiplier from AH4 (9). After summing the divisors \(j\mid l,(j,m)=1\), it is
\[
 I\,\mathbf1_{a_1db=h_1\bmod m}-B_r/\phi(m),\qquad
 I=\mathbf1_{(db,r)=1},\quad B_r=\phi(r)/r.
\]
Indeed the first selector contributes exactly the unit mask on the remaining primes of \(l\), and the flat coefficient is \(m^{-1}\prod_{p\mid l,\,p\nmid m}(1-1/p)=B_r/\phi(m)\). Averaging over \(a_1\) gives \((I-B_r)/\phi(m)\). For the right principal projection one replaces the prime polynomial at the reduced fraction \(u/q_x\) by its continuous integral times \(\mu_{\!M}(q_x)/\phi(q_x)\). Sorting the lifted numerators by their gcd gives
\[
 A_{t,m}(N)=\sum_{j\mid t,\,(j,m)=1}\frac{\mu_{\!M}(tm/j)}{\phi(tm/j)}c_{tm/j}(N).
\]
The remaining mode sum is the Poisson comb
\[
 H_m(\Phi)=\sum_{k\ge1}(u/N)\Phi(uk/N)c_m(k)-\mathbf1_{m=1}\widehat\Phi(0).
\]
These two operations are Dirichlet principal projections on the completed arithmetic endpoints. Kuznetsov matching identifies the fast spectral mass after the requisite zero, slow and off-window bookkeeping. There is no assertion of an exact spectral projector onto an Eisenstein component.

**Theorem 4 (centering at each true level).** For a level weight \(w_0(\ell)\) set \(U_{w_0}(q)=\sum_{\ell\mid q}\mu_{\!M}(\ell)w_0(\ell)\). With the exact AN5 exterior weights \(E=c_*\mu_{\!M}(d)W_D(gr)\alpha_u/u\), the retained projection is
\[
 D^{\rm tr}_{w_0}(N)=\sum_{m^{16}\le N^5} E\,
 U_{w_0}(l(d,m))\,\frac{I-B_r}{\phi(m)}A_{t,m}(N)H_m(\Phi).
 \tag{5}
\]
The sum abbreviates all original exterior indices. The equality \((hd,r)=l(d,m)\) puts precisely the *same* true level in the geometric and arithmetic sums. Since \(r>m\) on retained rows, \(l>1\) and \(U_1(l(d,m))=0\) term by term. For **any complementary smooth or sharp weights** this proves \(D^{\rm tr}_{1-w_0}=-D^{\rm tr}_{w_0}\). Write \(D^{\rm tr}_\ell\) for (5) at a singleton. At a sharp low cutoff \(B=\lceil L\rceil>1\),
\[
 \begin{split}
 \widetilde R_{<L}
  &=(R_{\Gamma_0(1)}-D^{\rm tr}_1)
        +\sum_{2\le\ell<B}(R_{\Gamma_0(\ell)}-D^{\rm tr}_\ell),\\
  &= R_1^{\rm outer}-(R_{\ge L}-D^{\rm tr}_{\ge L}).
 \end{split}                                                     \tag{6}
\]
Here \(R_1^{\rm outer}=R_1\) denotes the **whole outer tag one**, whereas \(R_{\Gamma_0(1)}\) denotes only \(\ell=1\), with group \(SL_2(\mathbb Z)\). At \(\ell=1\) the Möbius weight equals one and all retained reduced moduli occur subject to the original support. For \(2\le\ell<B\) there is the additional signed selector \(\mu_{\!M}(\ell)\mathbf1_{\ell\mid l(d,m)}\). At the completed endpoints the residual at each level consists of \(C^\perp S+C^\parallel E_x\) and the omitted \(C^\parallel D_x\); the spectral expression also accounts for slow removal and matching. Neither \(m=1\) nor an individual level is assumed to have small uncentered energy. Formula (6) removes the retained boundary row with its full sign before taking an energy. A soft partition satisfies the same linear identity. A size bound for a soft partition requires corresponding uniform interval estimates, for instance by partial summation for monotone weights.

**Corollary 5 (two genuine primes).** Assume the matched ledger and Dirichlet GRH. If for a fixed \(0<\xi<1\) every sufficiently large even \(N\) satisfies
\[
  R_{\ell<L_*(N)}(N)-D_{\ell<L_*(N),\,m^{16}\le N^5}(N)
       \ge -(1-\xi)M(N),
 \tag{7}
\]
then for every such sufficiently large target there exist natural primes \(p_1,p_2\) such that \(p_1+p_2=N\). Indeed the signed physical identity is \(R_\Lambda=M+R_1+o(M)\). Equations (4), (6), (7) give \(R_\Lambda\ge(\xi-o(1))M\). Both orientations of pairs with a proper prime power at an endpoint weigh at most \(2\|w\|_\infty^2\lfloor\sqrt N\rfloor\log^2 N\). For a given prime base \(p\le\sqrt N\), the sum of \(\log p\) over exponents \(j\ge2\) with \(p^j\le N\) is at most \(\log N\), and the unique partner has weight at most \(\log N\). The strict excess supplies the genuine pair. Since \(\log L_*/\log N=A_0/\log\log N\to0\), a single such cutoff eventually lies below \(N^b\) for each fixed \(b>0\).

For the energy use AH4 (6), \(\mathcal E_Y(R_1)\ll_\epsilon Y^{5/2+\epsilon}\), with the independently priced slow and outer rows at the new fixed tuple. By (4) and (6), for either \(L_*(N)\) or the common block cut \(L_*(Y)\),
\[
 \mathcal E_Y(\widetilde R)\ll_\epsilon
       Y^{5/2+\epsilon}+Y^3 e^{-2c_0u_Y}=o_A(Y^3/\log^{2A}Y).
 \tag{8}
\]
The difference \(u_N-u_Y\) on this block is \(O(1/\log\log Y)\), by differentiation. The estimate does not give the fixed exponent \(5/2\) for the centered array by itself. Chebyshev at a fixed linear threshold gives \(O_\epsilon(Y^{1/2+\epsilon}+Y e^{-2c_0u_Y})\) exceptions. In fact, at threshold \(bY/\log^A Y\), \(b>0\) fixed, (4) is eventually smaller than half the threshold. Exceptional centered targets then have \(|R_1|\ge bY/(2\log^A Y)\), hence number \(O_{b,A,\epsilon}(Y^{1/2+\epsilon})\) after absorbing logarithms. At the linear threshold this includes failures of (7) and, by stripping, targets missing two primes.

## 4. A positive smoothing with exactly two surviving poles

This section returns to **fixed** exponents \(0<\rho<v<\beta\le3/8\) in the physical AN5/AM5 regime. In particular one may fix \(v=15/64,\rho=1/256\). Keep the free-prime lower cut \(V_c\asymp N^v\). Average the lower boundary \(a>N^v\) and the true-level boundary \(\ell\ge N^\beta\) independently over thresholds \(N^v e^u,N^\beta e^t\). Use a common probability density with bilateral transform \(K(z)=\int k(u)e^{zu}\,du\). Thus the high selector becomes a smooth monotone transition in \(\log(\ell/N^\beta)\), and similarly for \(a\). This smooths actual arithmetic cuts. All weights in the averages are nonnegative. A fixed log width means a multiplicative scale independent of \(N\); the densities used here have tails beyond a single dyad.

Let \(a_1=1/2+i\gamma_1\) be the first positive zero. Section 8 independently certifies its simplicity and \(\Im(2^{-a_1})\in[1/4,27/100]\). Write \(\xi_\zeta(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2\), and put
\[
 P(s)=(s-a_1)(s-\bar a_1),\qquad
 B(s)=\xi_\zeta(s)(1+1/P(s)),\qquad
 K_*(z)=e^{z^2/(4c)}B(1+z)/B(1),\quad c>0.                   \tag{9}
\]
All apparent singularities of \(B\) are removable. No table of the other zeros is used in (9).

**Lemma 6 (positivity).** \(K_*\) is the transform of a strictly positive probability density with all exponential moments.

*Proof.* The theta transformation and twice integrating by parts give \(\xi_\zeta(s)=\int_{\mathbb R}\Phi_0(x)e^{(s-1/2)x}\,dx\), with even kernel
\[
 \Phi_0(x)=e^{x/2}\sum_{n\ge1}(4u_n^2-6u_n)e^{-u_n},\qquad
                          u_n=\pi n^2e^{2x}\quad(x\ge0).
\]
For example one starts with the Mellin transform of \(\sum e^{-\pi n^2e^{2x}}\) at \(\Re s>1\). Its second derivative plus first derivative gives the displayed polynomial. The theta transformation makes the transformed kernel even and supplies superexponential tails. In particular \(\Phi_0>0\). For \(x,t\ge0\),
\[
   \Phi_0(x+t)\le 2e^{-(2\pi-9/2)t}\Phi_0(x)
                   \le 2e^{-3t/2}\Phi_0(x).
\]
This is termwise: \(1-3/(2u_n)>1/2\) and \(e^{2t}-1\ge2t\). Define the even extension of
\[
  g(x)=\int_0^\infty \Phi_0(x+t)\sin(\gamma_1 t)\,dt/\gamma_1
                           \quad(x\ge0).
\]
Differentiating in the form with lower endpoint \(x\) gives \(g''+\gamma_1^2g=\Phi_0\) and \(g'(0)=-\int_0^\infty\Phi_0(t)\cos(\gamma_1t)dt=0\). The even extension solves the equation on the whole line and is smooth by this equation. Its bilateral transform is \(\xi_\zeta(s)/P(s)\), including the removable endpoints, by integration by parts with the superexponential tails. Also \(|g(x)|\le4\Phi_0(x)/(3\gamma_1)<\Phi_0(x)\). Thus \(e^{x/2}(\Phi_0+g)(x)/B(1)\) is strictly positive with integral one. Convolve with \(\sqrt{c/\pi}\,e^{-cx^2}\) to get (9). In particular \(K_*(0)=1\). ∎

The infinite support in Lemma 6 is relevant to this particular pole cancellation. A probability density supported in \([-C,C]\) has a transform \(K(0)=1\), \(\max_{|z|=R}|K(z)|\le e^{CR}\). Jensen's formula then bounds the number of its zeros in \(|z|\le R/2\), counting multiplicity, by \(CR/\log 2\). The Riemann–von Mangoldt count grows on the order of \(R\log R\). A fixed compactly supported density therefore cannot annul all but two reciprocal poles with their full multiplicities by this construction.

**Theorem 7 (ordinary RH, all fixed slopes in range).** Use \(K_*\) in both cuts. Put \(\lambda=3/2-(v+\beta)/2\). Then
\[
 \mathcal E_Y(\mathcal V^{\rm sm}_\ge),\quad
 \mathcal E_Y(D^{\rm sm}_\ge)\ \gg_{w,c,v,\beta}\ Y^{1+2\lambda}
                  =Y^{4-v-\beta}                                    \tag{10}
\]
on an unbounded sequence. The bound holds also for the AN5 scalar probe volume. At the benchmark, \(\lambda=153/128\) and \(1+2\lambda=217/64\).

*Proof.* Use AN5 (4) for the extended scalar arithmetic volume \(V_0\). It retains odd \(t=g/d\), replaces its normalized coprimality detector by 1, and keeps the unit and forced-2 columns. Their limiting physical kernel integrals are \(\mathcal K_0,\mathcal K_2=(\log2)\mathcal K_H\). Explicitly AN5 uses \(F_{0,N}(x)=W_N(x)\int f_x(y)[\gamma_E+\log(4y/3)]dy\), \(F_{2,N}(x)=(\log2)W_N(x)\int f_x\), where \(W_N(x)=1-\eta(x\log^4(2N))\) and \(f_x\) is the physical delta-kernel integral. Put \(A_j(y)=\widetilde F_{j,e^y}(1)=\mathcal K_j+O(y^{-4})\). Keep these two coefficients separate.

The Mellin integrand after removing \(c_*N\) is, for each column,
\[
 \widetilde F_{j,N}(z)Q^z
 K(s-1)\frac{A^{s-1}-U^{s-1}}{s-1}
 K(w'-z)\frac{L^{w'-z}}{z-w'}
 \frac{\zeta(z)\mathcal H_{j,G}(s,w',z)}{\zeta(s)\zeta(w')}.
 \tag{11}
\]
Here \(U=N^v,L=N^\beta\), \(A=N^2\) is an auxiliary upper endpoint shifted by the **same** \(e^u\) as \(U\), and \(G=N^\rho\). The physical upper product cutoff in \(D\) itself is unchanged. Equation (11) follows by Mellin inversion from the initial lines \((5/4,5/4,2)\); equality conventions at a smoothed threshold have measure zero. For \(|u|,|t|\le\delta\log Y\), AM5 (8)–(13) compare the physical arithmetic row, completed volume and this extension with the same estimates allowing an \(O(\delta)\) exponent buffer. More explicitly \(z_{\rm level}\ge\beta-\delta\), the bad lower integration endpoint still forces \(\alpha\ge 1-v-b_m-O(\delta+\epsilon)\), and the added upper dyads have \(\alpha\ge1-v-O(\epsilon)\). Dyadic interval estimates are uniform in their endpoints. Thus the pointwise costs are \(O(Y^{1-(\beta-v)/2+O(\delta)+\epsilon})\). The scalar-to-full signed mean discrepancy on a dyadic test is \(O(Y^{3/2+O(\delta)+\epsilon})\) by AM5 (13) or AN5 (7): the remaining odd columns have zero mean on a period, and the unit detector has mean one. Partial summation retains the original moving cuts. These errors are smaller than \(Y^\lambda\) pointwise or \(Y^{1+\lambda}\) in signed mean for sufficiently small fixed \(\delta,\epsilon\). Outside the displacement box the probability is \(O_J(Y^{-J})\) for every fixed \(J\), by the exponential moments. Absolute physical sums are polynomially bounded uniformly in both lower cuts. The auxiliary sum up to \(Ae^u\) costs at most an extra \(O(1+|u|+\log Y)\) from the harmonic multiplier sum. These facts justify the integrations and the replacement of \(Y^2\) by \(N^2\) in the extended array.

The regular Euler products and absolutely convergent \(g,d\) sum in AN5 (12) continue to \(\Re s,\Re w'\ge7/16,\Re z\ge3/4\) except for the displayed reciprocal \(1/\zeta(s+w')\) in the first product. On ordinary RH the latter is regular with polynomial vertical bounds since \(\Re(s+w')\ge7/8\). Under the same hypothesis move \(s,w'\) to \(1/2+\eta_0\), then \(z\) to \(3/4\), with \(\eta_0>0\) sufficiently small. Only \(z=1\) is crossed. Gaussian decay, Stirling on fixed strips and the smooth physical transform justify absolute integration, also when the height of \(w'\) is translated by \(\Im z\). If the upper endpoint is dropped from the bound by \(A\ge U\), the new \(z\)-line costs
\[
 \ll_\epsilon N Q^{3/4}U^{-1/2+\eta_0}L^{-1/4+\eta_0}N^\epsilon.
\]
Relative to \(N^\lambda\) the basic saving is \((Q/L)^{-1/4}\). The zero of \(1/\zeta\) at 1 causes no pole on these moves.

On the residue \(z=1\), the decisive exact identity is
\[
 \frac{K_*(s-1)}{\zeta(s)}
  = \frac{e^{(s-1)^2/(4c)}}{2B(1)}
       s(s-1)\pi^{-s/2}\Gamma(s/2)\left(1+\frac1{P(s)}\right).
 \tag{12}
\]
The same identity holds in \(w'\). Thus in the entire crossed strip there are only two simple poles in each variable. Every other zeta zero drops out with its full multiplicity. At the two selected ordinates the simple pole on the right of (12) comes from the quadratic denominator and would persist even for a multiple zeta zero. Neither a good-height estimate for reciprocal derivatives nor an infinite residue interchange is needed. Shift both lines to \(7/16\). A remaining vertical line saves \(U^{-1/16}\) or \(L^{-1/16}\) against the double-residue scale (for the mixed terms one can first shift the other variable fully). The upper endpoint in the polar part saves \((U/A)^{1/2}\); it is retained as a difference in (11) on the source lines. At the four poles extending the \(g,d\) sum costs \(O_\epsilon(G^{-1/2+\epsilon})\) relatively by its \(g^{-3/2+\epsilon}\) majorant. Finally \(c_*=1+O_J(Q^{-J})\) by Poisson on the fixed mass bump. These estimates yield the pointwise scalar formula
\[
 N^{-\lambda} V_0^{\rm sm}(N)=
  \sum_{a,b\in\{a_1,\bar a_1\}} e^{i(v\Im a+\beta\Im b)\log N}
  d(a)d(b)\sum_{j=0,2} A_j(\log N)\mathcal H_j(a,b,1)+O(N^{-\delta_1}),
 \tag{13}
\]
for some \(\delta_1>0\), where \(d(a)=(1-a)^{-1}\operatorname{Res}_{s=a}K_*(s-1)/\zeta(s)\ne0\). This proof used ordinary RH on the cofactor remainder and the coupled Euler factor, even though (12) is an unconditional meromorphic identity.

The four frequencies are \(\pm(v+\beta)\gamma_1,\ \pm(v-\beta)\gamma_1\), all distinct. At \((a_1,\bar a_1)\) the first Euler product vanishes by \(1/\zeta(1)=0\). The ordinary odd-prime factors of the flat product are \((1-u)(1+u-p^{-\bar a_1})/(1-p^{-\bar a_1})\), \(u=1/p\); their absolutely convergent product is nonzero. Before the common nonzero denominator the numerator at 2 is
\[
 \mathcal K_0(1-x/2)(3/4-\bar x/2)
       +\mathcal K_2(1-x/2-\bar x)/4,\qquad x=2^{-a_1}.
\]
Its imaginary part is \((\mathcal K_0+\mathcal K_2)\Im x/8\ne0\). Positivity of the kernel sum follows from the AN5 §5 integral against \(\int (\omega(t)/t)\log(t^2/|s|)dt>0\) and \(\gamma_E+\log(8y/3)>0\) on the physical support.

Choose a smooth test \(\chi\) inside \((1,2)\) with \(\int\chi(y)y^{\lambda+i(v-\beta)\gamma_1}dy\ne0\). Summing (13) over even targets with this test is a Riemann sum for each of four fixed phases. After normalization by \(2/Y^{1+\lambda}\) we have a finite exponential polynomial in \(\log Y\) with a nonzero coefficient, plus \(o(1)\). Its Cesàro coefficient at that frequency proves a positive limsup of its modulus. The signed comparisons after (11) transfer this signal to both physical arrays on the same sequence. Cauchy's inequality uses \(\sum_{\mathcal I_Y}|\chi(N/Y)|^2\ll Y\), giving (10). The nonnegative energies can also be detected on an unbounded sequence of power-of-two blocks (a successful interval is covered by two adjacent blocks; the physical pointwise comparison transfers the lower bound on the selected block). ∎

## 5. Collision arithmetic and the limitation of good-height rectangles

Let \(\Gamma\) be the set of distinct signed zero ordinates on RH. At a fixed \(v>0\) the resonance equation is
\[
    v(\gamma-\gamma_1)+\beta(\gamma'+\gamma_1)=0 .
 \tag{14}
\]
For \(\gamma'=-\gamma_1\) this forces \(\gamma=\gamma_1\); otherwise each ordered pair excludes at most one slope. Thus outside a countable set the conjugate pair is the only representation. The complement is dense and has full measure in the indicated interval. This elementary argument concerns **exact equality**. It neither bounds an infinite sum of individual residues nor precludes extremely close approximate equalities. Theorem 7 avoids both issues for its positive smooth cut.

For \((v,\beta)=(15/64,3/8)\) the integer coefficients of (14) are \(5,8,3\). Section 8 checks all \(20^2\) pairs with both heights at most 51, including both signs. In units of the actual ordinates, the minimum certified distance from zero for the other 399 intervals is \(897315231/1250000000\). There is no claim about pairs with either height above 51 in this computation.

For the literal Gaussian \(K_c(z)=e^{z^2/(4c)}\), a fixed good-height rectangle around critical zeros bounds a **sum of residues on that rectangle**. Before extracting a frequency, the normalized integrand still contains
\[
     e^{[v(s-1/2)+\beta(w'-1/2)]y},\qquad y=\log N .
\]
On the two right sides at \(9/16\) its modulus is \(e^{(v+\beta)y/16}\). Checking a numerical inequality between \(T^{2C_0}e^{-T^2/(4c)}\) and the first coefficient at \(y=0\) omits this factor. Even an arbitrarily accurate bound for \(C_0\) would not justify the proposed uniform-in-\(y\) quarter-coefficient bound. Shrinking the rectangles charges reciprocal zeta values closer to the zeros. A second-order pole contributes a term proportional to \(y\); two poles spaced \(h\) apart can produce \((e^{ihy}-1)/h\). The example \(((s-iT)(s-iT-ih))^{-1}\) is uniformly bounded on a fixed enclosing perimeter while either individual residue has magnitude \(1/h\). Thus a perimeter bound for a cluster cannot bound an arbitrary resonant **subset** of that cluster. This is an obstruction to that argument, not a counterexample for zeta. [Ng, good ordinates and the separate reciprocal-moment hypothesis](https://arxiv.org/abs/math/0310381)

## 6. A literal Gaussian theorem at metrically separated slopes

There is a useful intermediate result which keeps the Gaussian exactly as specified. One can choose the fixed AH4 collar \(\eta\) Gevrey of order 2, meaning \(\|\eta^{(k)}\|_\infty\le D^{k+1}(k!)^2\). A smooth step made by integrating and normalizing \(\exp(-1/(x(1-x)))\) on \((0,1)\) has this property, by the Cauchy estimate on disks of radius comparable to the distance to an endpoint and the exponential decay there. No analyticity of the prime weight \(w\) is required. Theorem 7 works for the original arbitrary smooth collar as well.

**Theorem 8 (unmodified Gaussian).** Make this choice of collar, assume ordinary RH, and use any fixed \(c>0\). If there are constants \(b,d>0\) such that, for every pair other than \((\gamma_1,-\gamma_1)\),
\[
 |v(\gamma-\gamma_1)+\beta(\gamma'+\gamma_1)|
       \ge b(2+|\gamma|+|\gamma'|)^{-d},                              \tag{15}
\]
then (10) holds with the *pure* Gaussian \(K_c\) at both boundaries. For fixed \(v\), (15) holds for Lebesgue-almost every \(\beta\in(v,3/8]\). The metric conclusion introduces no zero-statistics hypothesis. Countability of the exceptional set for (15) is not proved.

*Metric argument.* There are \(O(T^2\log^2 T)\) pairs up to height \(2T\) by the zero count with multiplicity. When nonzero, \(|\gamma'+\gamma_1|\) is bounded away from zero by discreteness at the first zero. On a dyadic height block the union of the intervals failing separation \(T^{-4}\) therefore has measure \(O(T^{-2}\log^2 T)\). The case \(\gamma'=-\gamma_1\) causes no near misses at large heights. Sum over dyadic \(T\) and apply Borel–Cantelli. Remove also the countable exact resonances. Decreasing \(b\) treats the finitely many remaining pairs. This proves (15) with \(d=4\) almost everywhere.

*Analytic argument.* We give the details because individual residue estimates would reintroduce the inverse-derivative or simplicity assumptions. Let \(X\to\infty\) now denote a **logarithmic target scale**. On \(y=\log N\in[X,2X]\) test \(N^{-\lambda}V_0^{\rm sm}(N)\) against \(X^{-1}\varphi(y/X)e^{-i\nu_0y}\,dy\), where \(\nu_0=(v-\beta)\gamma_1\) and \(\varphi\) is a nonnegative mass-one Gevrey-2 bump in \((1,2)\). Move the cofactor line as in (11). The error is exponentially small in \(X\) on this log window. In the \(z=1\) residue use clusters of *all* zeros counted with their pole orders.

Here is a concrete contour construction. Around each distinct ordinate \(\gamma\) on the imaginary axis of \(s-1/2\), take an interval of radius \(r_\gamma=X^{-1}(2+|\gamma|)^{-d-3}\). Merge overlapping intervals. For \(X\) large, each component near height \(T\) lies in a unit interval up to a constant enlargement, since any unit interval contains \(O(\log(2+T))\) zeros and their total inflated length there is \(o(1)\). Each component has length \(O(r_T\log(2+T))\) with comparable radii, \(r_T=X^{-1}(2+T)^{-d-3}\). Enclose it in a rectangle with those imaginary endpoints and real half-width the largest component radius. Its perimeter stays a distance \(\gg r_T\) from every zero. Touching endpoints may be merged.

At distance \(r\le1/4\) from all zeros, on the fixed local strip around \(1/2\) at height \(T\), the Hadamard local product gives
\[
   |1/\zeta(s)|\le \exp\{C\log(2+|T|)(1+|\log r|)\}.
 \tag{16}
\]
For clarity, subtract the logarithmic derivative at \(2+iT\) from that in the strip. Terms with \(|T-\gamma|>1\) have differences summable against \((T-\gamma)^{-2}\), of total \(O(\log(2+|T|))\) by the unit-interval zero count. The gamma derivative and reference value obey the same bound at large height. Integrate horizontally after removing the finitely many local linear factors with their multiplicities. The logarithm of each local reciprocal factor costs \(O(1+|\log r|)\); compact low heights are handled separately. Equivalently choose the reference height to be the imaginary part of the point on the perimeter. This gives (16) without a separation assumption between zeros in a cluster.

Shift both Möbius lines to \(7/16\), retaining the positively oriented cluster perimeters in each crossed strip. This can first be done in finite rectangles with horizontal ends between the components and at distance \(\gg1/\log(2+T)\) from all local zeros (choose an ordinate in a unit interval by deleting small neighborhoods). Formula (16) and the Gaussian justify the limit for each fixed \(X\). On the new left lines use RH and the functional equation. On the perimeters the normalized real exponential is \(O(1)\) for \(X\le y\le2X\). Thus a pair with maximum height \(T\) costs, before the log-window test, at most
\[
    \exp\{-b_c T^2+C_d\log(2+T)[\log X+\log(2+T)]\},\qquad b_c>0,
 \tag{17}
\]
with polynomial factors absorbed by enlarging \(C_d\). This includes the regular Euler products, Perron denominators and perimeter lengths. The number of perimeters up to height \(T\) is \(O((2+T)\log(2+T))\) in each variable. Pairs with \(T\ge\log X\) have total \(o(1)\). With one remaining left line there is a fixed \(e^{-\delta X}\) saving; the other variable's entire clustered price is at most \(\exp(O((\log X)^2))\) by (17). The extension \(g>G\) is similarly negligible by absolute convergence in \(\Re(s+1)>1\), with a fixed power of \(G\) to spare. The upper endpoint \(A=N^2\) has a fixed exponential saving relative to \(U\), and the rapid error in \(c_*\) can be discarded at these prices. In particular this argument never bounds the absolute values of the individual residues from a multiple or very close group.

For the remaining pairs \(T<\log X\), all but the rectangle of the selected conjugate pair have frequency difference \(\gg_{v,\beta,b,d}(2+\log X)^{-d}\) **throughout the two perimeters**. Moving inside the imaginary span of either rectangle costs at most \(O(1/X)\); if a sufficiently large \(X\) is fixed the two selected low zeros each have their own rectangle. Apply the log-window test inside the two contour integrals. On \(u=y/X\in[1,2]\) the derivatives of \(A_j(Xu)\) of order \(k\) are bounded by \(D_1^{k+1}(k!)^2\), uniformly in \(X\). Indeed the only moving factor is \(1-\eta(x(Xu+\log2)^4)\). On its derivative support the polynomial argument and its first four derivatives are bounded independently of \(X,x\); the other derivatives vanish. The chain rule gives the stated Gevrey bound after integration against the uniformly integrable physical kernel. The real exponential on the perimeters has scaled derivatives of size \(O(D_2^{k+1})\). Multiply by \(\varphi\), and integrate by parts \(k=\lceil(\log X)^2\rceil\) times in \(u\). The resulting bound is
\[
 D_3^{k+1}(k!)^2 (C(2+\log X)^d/X)^k
       \le \exp(-\tfrac12(\log X)^3)
\]
eventually. This dominates the total low-height contour price in (17). For the selected two perimeters use the simple first-zero residues directly. Since \(A_j(y)=\mathcal K_j+O(X^{-4})\), the tested integral tends to the **nonzero** conjugate coefficient of §4 with ordinary Gaussian multipliers. The exponent of the Gaussian on a zero can be very small in magnitude as a multiplier; it is fixed in \(X\) and never zero.

Finally pass from this continuous log-window test to even arithmetic targets. On each of the \(O(X)\) dyadic blocks, its weight in the variable \(N\), apart from the factor \(1/X\), is \(N^{-1-\lambda-i\nu_0}\varphi(\log N/X)\). After multiplication by \(Y^{1+\lambda}\) it has bounded scaled first derivative and supremum. Rectangle summation and the even-target residue discrepancy from AN5 (7), applied to the displaced cuts as after (11), have error \(O(Y^{3/2+O(\delta)+\epsilon}/Y^{1+\lambda})\) on each block. The pointwise volume comparison also has a fixed power surplus. Summing with \(1/X\) gives \(o(1)\), with the factor 2 for the even mesh. If every sufficiently large dyadic block had energy \(o(Y^{1+2\lambda})\), Cauchy's inequality on the blocks would make this same test \(o(1)\). The nonzero limit proves the required unbounded sequence. ∎

This proof supplies a quantitative condition under which even the hard issue of arbitrarily large multiplicities causes no problem for the ordinary Gaussian. The 399 finite comparisons do not certify (15) at \(\beta/v=8/5\).

## 7. Transfer of smoothing and the alternative to RH

**What transfers to hard cuts.** For either arithmetic array write \(H_{u,t}\) for the original hard sums with the independent multiplicative boundary shifts of §4. Jensen gives
\[
 \mathcal E_Y\!\left(\iint k(u)k(t) H_{u,t}\,du\,dt\right)
       \le\iint k(u)k(t)\mathcal E_Y(H_{u,t})\,du\,dt .
 \tag{18}
\]
Consequently (10) also forces hard-cut energy of this order for *some* pair of displacements on each successful block. They can be taken of size \(O(\sqrt{\log Y})\) for (9): the first density in Lemma 6 has doubly exponential tails, and its convolution with a Gaussian has tails \(O(e^{-b Z^2})\), by splitting at \(Z/2\). The raw finite physical sums admit a polynomial absolute bound, so a sufficiently large constant in \(Z=C\sqrt{\log Y}\) makes the omitted energy negligible. The same argument, now convolving the independently displaced **ordinary Gaussians** with just the first density of Lemma 6, proves a displaced ordinary-Gaussian conclusion (even \(O(\log\log Y)\) shifts suffice there). These are \(Y^{o(1)}\) multiplicative changes. Neither Jensen's inequality nor small *relative exponent* displacement selects the fixed pair \(u=t=0\). In particular the finite hard Perron smoothing of AN5, which stays inside each integer gap, cannot simply be replaced by (9) while asserting equality of the arithmetic arrays.

**Centered and uncentered spectra at the benchmark.** Assume additionally Dirichlet GRH and the AH4/AI2 spectral matching, and average both sides with exactly the same boundary displacements as in (9). At \((v,\beta)=(15/64,3/8)\) one has
\[
  \mathcal E_Y(\widetilde R^{\rm sm}_{<})\ll_\epsilon
       Y^{5/2+\epsilon}+Y^{3-3/8+\epsilon},
  \qquad \mathcal E_Y(R^{\rm sm}_{<})\gg Y^{217/64}
\]
for the second inequality on the blocks in (10). To see the first estimate, restrict both displacements to \(|u|,|t|\le\delta\log Y\). Each high dyad then has \(z\ge3/8-O(\delta)\) and \(\alpha\ge15/64-O(\delta)\). Keep the AM5 speed \(p=7/64\). There is a fixed gap to the slow overlap. Since \(\ell tm\le Q\) on a high packet (with \(t=g/d\) in this geometric inequality), every high \(m\) is below \(N^{5/16}\). The unlifted nonprincipal row therefore costs \(O_\epsilon(Y^{1-3/16+O(\delta)+\epsilon})\), and the mean against the right error has the same upper bound. In AH4 (6) the restored left polynomial has divisor-bounded coefficients for every multiplier interval, and its length and the reduced-fraction spacing are independent of its lower endpoint. The prefix RMS estimate there uses the absolute multiplier bound. A moving integer endpoint in the target variable has the same half-integer Perron separation and bounded imaginary twist as the original one, also after multiplication by \(e^u\). These facts give \(O_\epsilon(Y^{5/2+\epsilon})\) for the unpartitioned outer-tag energy uniformly on the displacement box. Equations (5)–(6), the triangle inequality in the block norm, and \(\delta\) sufficiently small compared with \(\epsilon\) give the first estimate. Equivalently one may apply Jensen to these uniform squared-norm bounds. Outside the box the defining matched geometric sums have a polynomial absolute bound uniform in the two interval selectors, and the smoothing mass beats any given inverse power of \(Y\). Finally \(\widetilde R^{\rm sm}_{<}=R^{\rm sm}_{<}+D^{\rm sm}_\ge\). The reverse triangle inequality and (10) give the second result. Only the arithmetic conclusion (10) uses ordinary zeta-RH alone.

**If RH fails.** Put \(\Theta=\sup_\rho\Re\rho\). For an undeflated cutoff a conjugate pair at \(\rho=\theta+i\gamma\) formally has scale \(N^{\lambda_\theta}\), where \(\lambda_\theta=3/2-(v+\beta)(1-\theta)\). At \(s+w'=2\theta>1\) the factor \(1/\zeta(2\theta)\) is nonzero. The first and second Euler products in AN5 (12) must now be combined. The imaginary-part evaluation that killed the first product at \(2\theta=1\) gives no nonvanishing statement about their difference. At a multiple zero one must inspect the full Laurent principal part, including the numerator's vanishing order. In addition the crossed hypersurfaces \(s+w'=\rho'\) can contribute, and a supremum of real parts need not be attained. In (12) above the tailored filter actually removes the separate off-line poles as well, so a rightward gain cannot be predicted from their abscissae for that filter.

One precise sufficient test uses the *physical* smoothed dyadic mean \(M_\chi(Y)=\sum_{N\in\mathcal I_Y}\chi(N/Y)D(N)\). If
\[
   \mathscr L(u)=\int_1^\infty M_\chi(Y)Y^{-2-u}\,dY
 \tag{19}
\]
has a nonremovable singularity at some \(u\) with \(\Re u>\lambda_\Theta-\epsilon\), then \(\mathcal E_Y(D)\gg Y^{1+2(\lambda_\Theta-\epsilon)}\) along a sequence. In fact a global big-oh energy bound with that exponent would give absolute, locally uniform holomorphy of (19) on this half-plane by Cauchy, even after taking log derivatives in the parameter. A proof from off-line zeros would have to identify a nonzero grouped principal part or another genuine obstruction to holomorphy of (19), with the remaining integrals regular there. Computing an individual two-variable residue is insufficient. Transfer from a simpler scalar mean would also require the comparison now independently of RH. For the **nominal hard** and **ordinary Gaussian rational-cut** means these inputs are absent here. The physical theorem with (9) is a pure ordinary-RH theorem; this dichotomy supplies no unconditional \(217/64-\epsilon\) theorem.

## 8. Numerical certificates, kernel boundary and reproduction

The laboratory uses only Python's standard library. Its ordinates are candidate centers. Neither a table of zeros nor a floating-point special-function library supplies the count. All arithmetic uses integers, fractions or outward dyadic rounding. The Lean implementation independently evaluates the finite enclosures on a different grid. [Laboratory](subpoly_gamma0_purerh_lab.py) · [Recorded rational data](results.json) · [Lean interval replay](../../lean/SubPolyGamma0PureRH1Plus1/SubPolyGamma0PureRH1Plus1/Numerics.lean)

**Proposition 9 (unconditional finite certificate).** In \(0<\Im s\le51\) there are exactly ten nontrivial zeta zeros, all simple, on the critical line. For the first,
\[
  14.1347250417\le\gamma_1\le14.1347252417,\qquad
  -67/100\le\Re(2^{-a_1})\le-64/100,\quad
   1/4\le\Im(2^{-a_1})\le27/100 .
\]

*Evaluation.* For \(K=64\), \(j_0=12\) use
\[
 \zeta(s)=\sum_{1\le n<K}n^{-s}+K^{-s}\left(\frac K{s-1}+\frac12+
     \sum_{j=1}^{12}\frac{B_{2j}(s)_{2j-1}}{(2j)! K^{2j-1}}\right)+R .
\]
For \(\Re s\ge1/4,\ |s|\le60\), the periodic Bernoulli remainder satisfies
\[
 |R|\le (4K/23)(84/(6K))^{24}<10^{-13}.
\]
Indeed the Fourier series of the order-24 periodic Bernoulli polynomial divided by \(24!\) is bounded in modulus by \(4/(2\pi)^{24}\), the rising factorial costs at most \(84^{24}\), and integration from \(K\) supplies \(K^{1-\Re s-24}/(\Re s+23)\). These estimates apply to every box used below. [Johansson, Euler–Maclaurin with a complex argument](https://arxiv.org/abs/1309.2877)

At each center \(s_0=1/2+it_j\) evaluate both \(\zeta(s_0)\) and the forward difference at \(s_0+h\), \(h=10^{-6}\). On \(|s-s_0|\le R_0=1/4\) the absolute bound \(M=1000\) follows by adding \(64+64/10+1+|R|+\sum_{j\le12}4(84/64)^{2j-1}/6^{2j}\); all ten disks stay above height 10. Cauchy's inequalities bound the error in the derivative estimated by the secant by \(Mh/[R_0(R_0-h)]\). The linearization remainder at radius \(r=10^{-7}\) is at most \(Mr^2/[R_0(R_0-r)]\). The kernel checks that the sum of the absolute center components is below \(10^{-9}\) and one secant component in absolute value exceeds \(0.60\) after division by \(h\). Thus the derivative modulus exceeds \(1/2\) and the sum of the center and linearization errors is less than \(r/2\). Rouché against \(\zeta'(s_0)(s-s_0)\) counts one zero including multiplicity in each of the ten disjoint disks. Reflection \(s\mapsto1-\bar s\) preserves each disk, so its unique zero lies on the line.

*Completeness.* The real part of \(\zeta(2+it)\) is positive since \(\sum_{n\ge2}n^{-2}\le3/4\). At height 51 the interval test covers \([1/2,2]\) by the eight consecutive intervals with numerators \(32,35,38,44,50,56,68,80,128\) over 64. Each has positive real part throughout. Python's common certified lower bound is \(53/500\). Hence the unwrapped argument along the vertical-then-horizontal path is between \(-\pi/2\) and \(\pi/2\). The argument-principle identity for the number of zeros is
\[
 N(T)=1+\vartheta(T)/\pi+\arg\zeta(1/2+iT)/\pi .
\]
For \(T=51\), writing \(b=T/2\), Stirling gives
\(\left|\vartheta(T)-b\log(b/\pi)+b+\pi/8\right|<1/16\).
For a direct error estimate at \(z=1/4+ib\), retain the first Stirling correction with the integral remainder bounded by \(\frac1{12}\int_0^\infty |z+x|^{-2}\,dx\le\pi/(24b)\), in addition to \(1/(12b)\). Replacing \(b\log|z|\) by \(b\log b\) costs at most \(1/(32b)\) and replacing \(\arg z/4\) by \(\pi/8\) costs at most \(1/(16b)\). The resulting interval for \(N(51)\) lies strictly between 9 and 11, proving completeness independently of RH. [Brent, Platt and Trudgian, zero-count formula](https://maths-people.anu.edu.au/brent/pd/rpb276-MC-preprint.pdf)

*Elementary functions.* Evaluate \(\log n\) by binary range reduction and \(2\operatorname{atanh}((x-1)/(x+1))\) for \(1\le x\le2\). The positive omitted tail after \(m\) terms costs at most \(3r^{2m+1}/(2m+1)\), \(r\le1/3\). Machin's formula for \(\pi\) uses two alternating arctangent series. Reduce trigonometric arguments by an integer multiple of \(\pi/2\). The Taylor bound on the reduced interval is the absolute Lagrange remainder. Use Taylor at a reduced argument of modulus at most \(1/2\) for the exponential, then square. Python uses a \(2^{-96}\) grid, with exact rational tails. Lean uses \(2^{-78}\), a degree-28 cosine polynomial, a degree-29 sine polynomial and sub-tick remainder bounds. In complex inversion all denominators of interval reciprocals in these evaluations are positive (the imaginary part of \(s-1\) exceeds 10). The phase bound covers the complete first-ordinate interval, including the square-root enclosure for \(2^{-1/2}\).

For the integer collision certificate a center is stored in units of \(10^{-10}\) and each interval has radius 1000 units. The maximum error in the linear form is \((5+8+3)1000\) such units. The exact tests cover all 399 other pairs. The finite arithmetic experiments also compare 3,840 opened left unit means with their densities, 297 lifted right sums, and 7,200 sharp or smooth partitions including the separate level-one contribution. The independent right counts use the actual lifted residue classes and group them by reduced denominator.

**Formal scope.** This is a standalone Lean 4.36.0 Init/Std package with no external packages. It contains the local dependency closure of physical stripping and finite Fourier inversion. The new theorems prove the fixed ledger inequalities, a moving-cut spectral/arithmetic partition for arbitrary complementary level weights, its singleton recursion, the exponential ratio limit from elementary ordered-field exponential laws and divergence of the scale, and the all-large-even implication with the precise conclusion

~~~lean
∃ p₁ p₂ : Nat, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁+p₂=n
~~~

The primality definition is the ordinary divisor criterion with a checked bridge to physical prime-power stripping. The mask compares the integer trace level directly to \(E(Ah(n))\). Its analytic instantiation is \(E=\exp,\ h(n)=u_n\). The separate computable integer version \(H(n)=\lfloor\log_2 n\rfloor\mathbin{\mathrm{div}}\lfloor\log_2\lfloor\log_2 n\rfloor\rfloor\) proves eventual domination of every logarithmic power at positive surplus and strict inclusion below every positive rational power. Since \(H(n)\sim u_n\), \(2^{aH(n)}\) corresponds to a leading constant \(a\log 2\).

The numeric module replays the finite Euler–Maclaurin, secant, horizontal-line and theta enclosures with kernel reduction. Other declarations prove the finite box noncollision and the phase sign, the at-most-one-slope mechanism, and the passage from a signed probe on unbounded blocks to the exact \(217/64\) energy exponent. The last theorem uses a positive field element with \(\mathrm{root}^{128}=Y\), so its conclusion does not restrict the target to perfect powers. The analytic interpretation of the enclosures via the complex zeta function, the contour and metric proofs, GRH estimates, physical spectral matching, and nonzero asymptotic probe signal are mathematical arguments outside the kernel. [Ledger and integer limits](../../lean/SubPolyGamma0PureRH1Plus1/SubPolyGamma0PureRH1Plus1/Ledger.lean) · [Centered fibers](../../lean/SubPolyGamma0PureRH1Plus1/SubPolyGamma0PureRH1Plus1/Centered.lean) · [Exponential limit and prime transfer](../../lean/SubPolyGamma0PureRH1Plus1/SubPolyGamma0PureRH1Plus1/Transfer.lean) · [Finite collision certificate](../../lean/SubPolyGamma0PureRH1Plus1/SubPolyGamma0PureRH1Plus1/ZeroBoxes.lean) · [Probe and phase conclusions](../../lean/SubPolyGamma0PureRH1Plus1/SubPolyGamma0PureRH1Plus1/Conclusions.lean)

The transitive axiom audit covered 42 source modules and 1,893 declarations, including 1,262 theorems. Its allow-list contains only propext, Classical.choice and Quot.sound. It also rejects primitive package axioms. From the workspace root run

~~~zsh
scope=(systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
"${scope[@]}" python3 -B tracks/wave21_1plus1_subpoly_gamma0_purerh/subpoly_gamma0_purerh_lab.py --verify
cd lean/SubPolyGamma0PureRH1Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh SubPolyGamma0PureRH1Plus1
~~~

All four commands exited successfully under the 10 GiB limit. The final build completed 86 jobs. The fresh kernel replay took 5 minutes 12 seconds and systemd reported a 1.9 GiB peak. Each Rouché disk and horizontal interval is a separate kernel computation, and the aggregate theorems combine their checked conclusions.
