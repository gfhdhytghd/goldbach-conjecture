# AB1 · A low-frequency saving and the regular spectral ridge for binary Goldbach

On the top critical block, the signed low-frequency part of (M19) with \(g\le N^{1/256}\) is \(O_\epsilon(N^{231/256+\epsilon})\) under ordinary RH. The large trace levels satisfy this bound unconditionally. At high frequency the two real Maaß kernels select different heights, both of order \(P\). The holomorphic kernel has no stationary point there. The signed sum along the ridge and the global allowance for nonunits and degeneracies are still analytic inputs to the two-prime implication in §6.

## 1. Physical sum and cutoffs

Throughout \(N\ge4\) is even, \(Q=\sqrt N\), \(e(z)=\exp(2\pi i z)\), and \(w\) is a fixed smooth nonnegative function compactly supported in \((3/8,5/8)\) with \(w(1/2)>0\). Use the fixed smooth DFI bump \(\omega\) of AA1 and its bounded normalization \(c_*\) for large \(N\). Put \(U=V=\lfloor N^v\rfloor,\ v=1/4-\delta_0/2\). The signed left endpoint has multiplier
\[
 u=av',\qquad \alpha_u=\sum_{av'=u,\ a>U,\ v'>V}\mu(a)\Lambda(v').
\]
The other endpoint has the actual coefficient \(\Lambda(n)w(n/N)\). Put \(L=N-n,\ \lambda=L/N,\ q=gr,\ b=u/g,\ d\mid g,\ t=g/d,\ t\mid L,\ T=hL/t\). We use \(t\) for the lift and \(\tau_f\) for spectral height.

For \(r\ge2\), \(sh\ne0\), the terms in question are
\[
 c_*\,\frac{\alpha_u}{u}\Lambda(n)w(n/N)\mu(d)t\,\mu(k)
 \sum_{k\mid r}\frac{S(s,T;r)}r\,W(gr)\,V_{u,g}(r,h,n)
            \xi(s/r)e(-sdb/r),\qquad k\mid |h|db.                     \tag{1}
\]
Here the sum runs over positive moduli \(r\) divisible by \(k=b_1\). The exterior sums run over the indices of (M19), including \(g\mid u\). On \(Q/2\le q\le Q\) the support gives
\(V_{u,g}=h_+(gr/Q)\widehat w(Nh/(ur))\).
On this closed top block \(h_+(x)=\omega(x)/x\), with all derivatives zero at its endpoints. Thus extending this expression by zero gives the exact top-block weight even if the outer block was specified by a hard indicator. We use the partition-of-unity completion \(\sum_{j\in\mathbb Z}\xi(z+j)=1,\ \xi\in C_c^\infty((-1,1))\). [Track M, (M3)–(M6), (M18)–(M21a)](../wave3_kloosterman_gl2_attack/THEOREMS.md) · [AA1, §§1 and 4](../wave7_1plus1_kuznetsov_kloosterman/THEOREMS.md)

Write \(G=N^\gamma,\ B=N^\sigma,\ K_0=N^\delta\), with \(\gamma=\eta_g,\ \sigma=\eta_s\). The low slice has \(g\le G,\ |s|db/Q\le B\). One can impose \(|h|\le (b/Q)N^\rho\) for arbitrarily small fixed \(\rho>0\). Larger \(|h|\) cost \(O_A(N^{-A})\) by (M6), also on either selected \(s\)-slice: the geometric side has \(|s|<r\), polynomially many other terms, \(|S|\le r\), and arbitrarily rapid decay in \(Q|h|/b\). The conclusion holds for an originally specified larger positive buffer by discarding its excess in this way. Powers \(O(\rho)\) below can therefore be absorbed in the final \(\epsilon\). Split \(u\) into \(O(\log N)\) dyadic intervals \(X\le u<2X\). At fixed \(g,d,h,s\), the two frequency cuts, the dyadic range, and the upper support bound on \(u\) intersect in **one interval**. We retain its sharp endpoints in the arithmetic sums.

**Theorem AB1.1.** Let \(0<\delta_0<1/2,\ 0<\delta<1/2,\ 0<2(\gamma+\sigma)<1/2\), with \(\gamma,\sigma>0\). For (1), summed with the physical weights on the low slice, the following bounds hold:
\[
\begin{array}{ll}
 k\ge K_0: & O_\epsilon(N^{\,1-\delta/2+3\gamma/2+3\sigma+\epsilon})\quad\text{unconditionally},\\
 k<K_0: & O_\epsilon(N^{\,1-v/2+2\gamma+3\sigma+\epsilon})\quad\text{under }\zeta\text{-RH}.
\end{array}                                                           \tag{2}
\]
These are bounds for the signed physical Vaughan coefficient. A supremum over arbitrary replacements for \(\mu(a)\) would remove the input to the second line. Both signs of \(sT\), the Eisenstein series, all oldforms, and the exceptional forms are included. The proof below also covers a smooth critical partition in \(Q/\log^4(2N)\ll D\ll Q,\ q\asymp D\), with the original (M6) weight when (A1) does not apply. No estimate with bounded seminorms is assigned to a general sharp interior modulus cutoff.

## 2. Exact arithmetic separation and the RH estimate

At fixed \(g\mid u\), the definition \(g=(u,q)\) is exactly \((b,r)=1\). The Poisson class enforces \((h,r)=1\), and (M5) enforces \((d,r)=1\). The single sum
\[
 \sum_{k\mid |h|db,\ k\mid r}\mu(k)
 ={\bf1}_{(h,r)=(d,r)=(b,r)=1}                                      \tag{3}
\]
follows by summing \(\mu\) over divisors of \((|h|db,r)\). Fourier completion makes \(S(s,T;r)\) meaningful for every \(r\), so (3) can be expanded *after* completion without defining an inverse at a nonunit. There is no condition \((g,r)=1\). Fixing \(k,g,d,h\), put \(H=|h|d,\ j=k/(k,H),\ m=gj\). Then
\[
 g\mid u,\quad k\mid H(u/g)\quad\Longleftrightarrow\quad m\mid u.      \tag{4}
\]
Indeed \(k\mid Hb\) iff \(j\mid b\) by cancellation of the gcd. For example \(g=2,\ h=3,\ d=1,\ k=3,\ u=10\) is allowed by (4). The level remains 3 even though 3 does not divide \(u\). The modulus in the trace runs through multiples of \(k\), independently of the free quotient of \(u\). The factors \(\xi(s/r)\), the completion phase, \(S(s,T;r)\), and the geometric factor \(1/r\) still depend on \(r\). The dependence involving both \(r\) and \(u\) in the weight is smooth. There is no Dirichlet character modulo \(r\) in the separated scalar.

For \(m\mid av'\) put \(c=(a,m)\). Then \(m/c\mid v'\). On the support of \(\mu(a)\) one has \(a=ca'\), \((a',m)=1\) and \(\mu(a)=\mu(c)\mu(a')\). Conversely \(c\mid m,\ (a',m)=1,\ a=ca',\ m/c\mid v'\) reconstruct the unique \(c\). If \(v'=p^e,\ e\ge1\), then \(m/c=p^i,\ 0\le i\le e\). A prime can divide both \(c\) and \(m/c\) when \(m\) is not squarefree. The restriction on \(a'\) removes primes of the **whole** \(m\). The divisor-sum identity, including the terms vanishing at nonsquarefree \(a\), is formalized in [Arithmetic.lean](../../lean/LowFreqKuznetsovRH1Plus1/LowFreqKuznetsovRH1Plus1/Arithmetic.lean).

For an arbitrary subinterval \(I\subset[X,2X]\), \(m\le N^{O(1)}\), and \(|\nu|\le N^{O(1)}\), RH gives
\[
 \left|\sum_{u\in I,\ m\mid u}\frac{\alpha_u}{u}(u/X)^{i\nu}\right|
 \ll_\epsilon \frac{N^\epsilon}{m}
       \sum_{c\mid m}\min\{1,\sqrt{c/U}\}
 \ll_\epsilon \frac{N^\epsilon}{\sqrt{mU}}.                            \tag{5}
\]
One can restrict the divisor sum to contributing \(c\). Constants in height-uniform estimates can depend on the fixed polynomial ranges. For the proof, split \(a\asymp A,\ v'\asymp Y\) dyadically with \(AY\asymp X,\ A\gg U\). At fixed \(v'\), the conditions on \(a'\asymp A/c\) still give an interval. The number of \(v'\asymp Y\) divisible by \(m/c\) is \(O(Yc/m)\) on a nonempty packet, and \(\Lambda(v')\le\log(2N)\). Partial summation of the slowly varying \(1/a'\) suffices once the oscillatory twist is incorporated into the Möbius sum. Its interval norm is
\(\ll_\epsilon N^\epsilon (A/c)^{1/2}\); the trivial norm is \(O(A/c)\). Here \(A/c\gg1\) on a nonempty dyad. Multiplying by \(O(1/X)\) and summing \(c,A,Y\) proves (5). The level-free \(L^1\) estimate used below is \(\sum_{u\asymp X,g\mid u}|\alpha_u|/u\ll N^\epsilon/g\), since \(|\alpha_u|\le\log u\).

**Contour and pole.** The Dirichlet series for the twisted free Möbius sum, initially on \(\Re z>1\), is
\[
 \frac{1}{\zeta(z-i\nu)}
 \prod_{p\mid m}(1-p^{-z+i\nu})^{-1}.
\]
On \(\Re z\ge1/2+\epsilon'\), RH gives the reciprocal bound
\(O_{\epsilon',\epsilon''}((2+|\Im z-\nu|)^{\epsilon''})\).
The finite product is \(O_{\epsilon',\epsilon''}(m^{\epsilon''})\), by bounding each sufficiently large prime factor by \(p^{\epsilon''}\). Use truncated Perron at the half-integer \(z_0=\lfloor x\rfloor+1/2\), on \(\Re z=1+1/\log(2N)\) with height \(N^C\) larger than \(N^3(2+x+|\nu|+m)^3\). The error is \(O((1+x)\log^2(2N)/N^C)\): split the Perron error sum at \(z_0/2,2z_0\) and sum the reciprocal distances to the half-integer on the middle interval. Shift to \(1/2+\epsilon'\). The inverse zeta has a zero at \(1+i\nu\) and no poles in the rectangle. The horizontal integrals are \(O((1+x)N^{-C+O(C\epsilon'')})\); the vertical integral is \(O((1+x)^{1/2+\epsilon'}N^{O(C\epsilon'')}\log N)\). Choose the two internal epsilons after \(C\). Taking differences gives the asserted uniform interval norm. [Carneiro and Chandee, lower bound for \(\log|\zeta|\)](https://www.sciencedirect.com/science/article/pii/S0022314X10002258) · [Littlewood bounds in Titchmarsh, §14](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf)

The proof of (5) keeps the Mangoldt end finite. One can also inspect the pole of the unwindowed multiplier series in \(\Re z>1/2\), locally away from the boundary. Its terms indexed by \(c\mid m\) factor as
\[
 \mu(c)c^{-z}
 \sum_{\substack{a'>U/c\\(a',m)=1}}\frac{\mu(a')}{a'^z}
 \sum_{\substack{v'>V\\m/c\mid v'}}\frac{\Lambda(v')}{v'^z}.         \tag{6}
\]
For \(m/c=1\) the last factor is \(-\zeta'/\zeta\) minus a finite polynomial. For \(m/c=p^i,\ i>0\), it is \((\log p)p^{-ez}/(1-p^{-z})\) where \(e\ge i\) is least with \(p^e>V\). Otherwise it vanishes. Only \(c=m\) can give a residue at 1. Its value is \(\mu(m)m^{-1}\sum_{a'>U/m,(a',m)=1}\mu(a')/a'\). By partial summation it is \(O_\epsilon(m^{-1}N^\epsilon\max(1,U/m)^{-1/2+\epsilon})\). For this *infinite* tail one uses the same Perron bound at scale \(2+x+m\) and integrates \(x^{-3/2+O(\epsilon)}m^{O(\epsilon)}\) from \(\max(1,U/m)\) to infinity. At \(U/m<1\) the whole Möbius series has value zero at 1. A common multiplier twist translates the pole with both factors together. The ordinary zeta pole therefore does not restore an \(L^1\)-sized Möbius coefficient.

## 3. Separation cost, Bessel tails and both level ranges

Put \(y=D/(gr)\), where \(D=Q\) is convenient on the top block. In a smooth critical partition choose the dyads so \(1/2\le y\le2\). Put \(z=u/X\), \(Z_0=4\pi g\sqrt{|sh|N/t}/D,\ Z=Z_0\sqrt\lambda\). The actual Bessel variable is \(x=Zy\). At fixed \(u\) the completion phase has frequency
\[
 P=|s|dbg/D,\qquad
 Z^2/P=16\pi^2|h|L/(Db).
                                                                    \tag{7}
\]
In particular the cut \(|s|db/Q\le B\) bounds \(P\) by \(gB\,Q/D\). Write \(C_1=GB\). On the low slice, \(|sh|d\le BN^\rho\), \(|s|\le BN^\rho\), and \(Z_0\ll (GB)^{1/2}N^{\rho/2}Q/D\). For the first inequality multiply the two cuts; for the second use \(|h|,d\ge1\). Also \(r\le Q/g\) gives \(x\ge 4\pi\sqrt{(3/8)g|sh|}\). Fixed compact enlargements of the \(x/Z_0\) support stay away from zero uniformly.

**Derivative and Mellin accounting.** Before the substitution \(y=x/(Z_0\sqrt\lambda)\), the large oscillation is exactly \(\exp(-i\beta_0 zy)\), \(\beta_0=2\pi s d X/D\). A nonempty low packet has \(|\beta_0|\ll C_1 Q/D\). For \(D_v=v\partial_v\),
\[
 |D_z^i D_y^j e^{-i\beta_0zy}|\ll_{i,j}(1+|\beta_0|)^{i+j}.
\]
Indeed each differentiation differentiates a polynomial or multiplies it by \(-i\beta_0zy\). Separating \(z\) and \(y\) as two independent expensive variables would overcount the loss. Take the Fourier transform of \(\chi(v)\exp(-i\beta_0 e^v)\) in the **single** variable \(v=\log z+\log y\), with \(\chi=1\) on the needed compact interval. For \(C'=1+|\beta_0|\), its \(j\)th derivative has \(L^2\) norm \(O_j((C')^j)\). Plancherel and Cauchy with weight \(1+(\nu/C')^2\) give an \(L^1(d\nu)\) norm \(O((C')^{1/2})\). For \(|\nu|>C'N^\xi\), \(j\) integrations by parts give \(O_j((C')^j|\nu|^{-j})\), hence any stipulated power saving after increasing \(j\), for any fixed \(\xi>0\). This transform contributes the joint twist \(z^{i\nu}y^{i\nu}\). All compact-coordinate Mellin inversions here are ordinary Fourier inversions on \(\Re z_{\rm Mellin}=0\) in logarithmic variables.

The residual amplitude on the top block is a product of smooth cutoffs, \(h_+(D/(Qy))\), \(\xi(sgy/D)\), and \(\widehat w(Nhgy/(DXz))\). The scaled derivatives of \(\xi\) cost fixed constants on its support, since each term is \(v^j\xi^{(j)}(v)\). Every such derivative of \(\widehat w\) is rapidly decreasing by integration by parts in its compact defining integral. The compact extensions in \(\log z,\log y,\log\lambda\) thus have bounded mixed seminorms. On a lower critical block replace (A1) by
\[
 \int w(v')\,K(D/(Qy),v'-\lambda)
             e(-Nhgyv'/(DXz))\,dv'.
\]
At \(x_0=D/(Qy)\gg\log^{-4}(2N)\) every fixed mixed derivative of \(K(x_0,v'-\lambda)\) costs at most a fixed power of \(\log(2N)\). This follows directly from its defining divisor series: only \(j\ll1/x_0\) occur, each nonzero derivative of \(\omega(|v'-\lambda|/(jx_0))\) is supported where \(|v'-\lambda|\asymp jx_0\), and differentiation costs fixed powers of \(1/x_0\). It is smooth across \(v'=\lambda\). When \(z,y\) derivatives hit the exponential, integrate by parts in \(v'\) at least as many additional times as the number of resulting frequency factors. This proves the claimed polylogarithmic mixed seminorms also for the original coupled weight. Fourier inversion of this remaining compact amplitude costs \(N^\epsilon\) in total variation, with rapidly decreasing tails in all three variables. Sharp cutoffs in \(u\) remain in \(I\) in (5).

The result is an integral of products of a single scalar \(u\)-sum, a coefficient at \(T\) multiplied by a bounded power \(\lambda^{i\nu'}\) of modulus one, and an \(n,u\)-independent Bessel test
\(\chi_1(x/Z_0)(x/Z_0)^{i\omega}\).
In fact \(y^{i\omega}=(x/Z_0)^{i\omega}\lambda^{-i\omega/2}\). Insert \(\chi_1=1\) on the full original support; after the Fourier reconstruction the outer part of this cutoff contributes zero. The total separation price is **\(C_1^{1/2}N^\epsilon\)**, and \(|\omega|\ll C_1N^\epsilon\). This equally permits fixing \(u\) on the high levels.

**Uniform kernels and shell truncation.** Use Pascadi's normalizations (3.18). For \(x\ge c>0\) all three normalized kernels are \(O_c(1)\), uniformly in real spectral height or integer order. Here is a proof also covering the exceptional spectrum. The real Maaß kernels, up to their fixed constants, are
\(\int_0^\infty\cos(xF(v))\cos(2\tau_f v)\,dv\), with \(F=\cosh\) or \(\sinh\); the exact constants are given in §4. Bound \([0,1]\) directly. On \([j,j+1]\), \(j\ge1\), the second derivative of each real exponential phase \(\pm xF(v)\pm2\tau_f v\) is \(\asymp xe^j\) in absolute value. The second-derivative estimate costs \(O((xe^j)^{-1/2})\). For \(\tau_f=i\theta,\ |\theta|\le7/64\), put the growing factor in the amplitude, including its first derivative. The series of interval bounds converges since \(2|\theta|\le7/32<1/2\). This proves uniformity including the \(J\) difference quotient at zero. Integer \(J_{k_f-1}\) is bounded by its circle integral. [Pascadi, Theorem C and (3.18)](https://arxiv.org/html/2404.04239v3#S3)

With \(D_x=x\partial_x\), the respective equations are \((D_x^2+x^2)J_\nu=\nu^2J_\nu\) and \((D_x^2-x^2)K_\nu=\nu^2K_\nu\). These operators are symmetric under integration by parts in \(dx/x\). Moving the operator \(j\) times onto the separated cutoff gives
\[
 |\mathcal B|\ll_j
    \min\left(1,\left[\frac{1+|\omega|+Z_0}{|\nu|}\right]^{2j}\right),
 \quad |\nu|=2|\tau_f|\ \hbox{or}\ k_f-1.                            \tag{8}
\]
Indeed its iterates consist of terms \(x^{2a}D_x^b\) with \(2a+b\le2j\); the compact support has bounded logarithmic length. Exceptional parameters use the first bound. Thus a sufficient height cutoff is \(U_f=C_1N^\epsilon\); the term from this cutoff in **each squared large sieve is \(C_1^2N^\epsilon\)**. More explicitly, nested buffers \(C_1 N^\xi,C_1N^{3\xi}\) for transform variables and spectrum absorb logs and the \(Z_0\) buffer (choose \(\rho<\xi\)). Above them sum dyadic shells using (8) and the polynomial growth in (9) below. Fourier tails can first be bounded on the geometric side using \(|S|\le r\) and the bounded physical ranges. Replacing \(\xi,\rho\) by sufficiently small constants accounts for any prescribed outer \(\epsilon\).

At the cusp \(\infty\) of \(\Gamma_0(k)\) the length coefficient is \(1/k\). The two large sieves see respectively a singleton at \(|s|\) and the injectively indexed sequence at \(|T|=|h|(N-n)/t\). Its squared norm is \(O_\epsilon((N/t)N^\epsilon)\), since \(t\mid N-n,\ t\le G\); its dyadic length is \(\asymp |h|N/t\), irrespective of sparsity. Spectral Cauchy and the normalized measures consequently give the separated spectral factor at height \(H_f\ge1\):
\[
 \ll_\epsilon N^\epsilon
  \sqrt{\big(H_f^2+|s|/k\big)
        \big(H_f^2+|h|N/(tk)\big)N/t}.                              \tag{9}
\]
This includes the continuous spectrum with the \(n^{i\tau_f}\) in the standard spectral coefficients and includes the exceptional forms at height 1. The sieve uses dyadic **index values**, not the number of distinct nonzeros as its length. [Pascadi, (3.7), (3.13), Proposition E and Lemma H](https://arxiv.org/html/2404.04239v3#S3)

The original geometric sum vanishes if \(k>Q/g\), so discard those \(k\) before separating variables. Since \(t\le g\), the second length term in (9) is at least a constant times \(N^{1/2}\). The assumption \(2(\gamma+\sigma)<1/2\) absorbs \(U_f^2\) in this length. Also \(|s|/k\ll C_1^2N^\rho\). Including separation, and **multiplying back the lift \(t\)**, gives per exterior packet the factor
\[
             N^{1+\epsilon} C_1^{3/2}\sqrt{|h|/k}.                  \tag{10}
\]

On high levels fix \(u\). There are \(\ll N^\epsilon\) divisors \(k\mid |h|db\); \(k^{-1/2}\le K_0^{-1/2}\). Use the \(L^1\) bound \(N^\epsilon/g\) on \(u\). On low levels separate \(u\) before spectral Cauchy and use (4)–(5). Write \(k=k_0 j,\ k_0=(k,|h|d)\). Then
\[
 \sum_{k<K_0}\frac{1}{\sqrt{k}}\frac{1}{\sqrt{g j U}}
 \le \frac{1}{\sqrt{gU}}\sum_{k_0\mid |h|d}k_0^{-1/2}
                       \sum_{j\le K_0/k_0}\frac1j
 \ll_\epsilon \frac{N^\epsilon}{\sqrt{gU}} .                         \tag{11}
\]
This step retains the divisor density and the individual large-sieve gain even on low levels. Summing \(\sqrt{|h|}\) over \(|sh|\le BN^\rho/d\) costs \(O((BN^\rho/d)^{3/2})\): sum \(\lfloor BN^\rho/(d|h|)\rfloor\sqrt{|h|}\) first, including both signs. Sum \(d^{-3/2}\) over \(d\mid g\). The remaining \(g\)-sums cost \(O(\log(2G))\) at high levels and \(O(\sqrt G)\) at low levels. This proves (2).

For a concrete certificate take \(\delta_0=1/32,\ v=15/64,\ \gamma=\sigma=1/256\). The low-level bound is independent of \(\delta\) in (11). Choosing the smallest splitting exponent which balances the two displayed powers gives \(\delta=v-\gamma=59/256\). Both exponents are \(231/256\); thus \(\kappa=25/256\). This optimizes the split for the stated positive block widths. If the widths and \(\delta_0\) may shrink as *choices of fixed constants*, the savings from these two formulas have supremum \(1/8\) as all three tend to zero. The limit is not an attained fixed-width estimate. [Exponent certificate](../../lean/LowFreqKuznetsovRH1Plus1/LowFreqKuznetsovRH1Plus1/Exponents.lean)

## 4. The high-frequency stationary point for each kernel

**Theorem AB1.2.** Put \(\beta=2\pi P>0\) and put the sign \({\rm sgn}(s)\) on the linear twist. In the variable of (M18) its phase is exactly
\[
 e\left(-\frac{{\rm sgn}(s)\sqrt{|s|}\,db}{4\pi\sqrt{|h|L/t}}\,x\right).
 \qquad
 \frac{P^2}{Z^2}=\frac{|s|gd(b/Q)^2}{16\pi^2|h|(L/N)} .             \tag{12}
\]
For \(b\asymp Q,\ g=d=|h|=1\) this ratio of squares is \(\asymp |s|\). The factor \(g\) in \(P=|s|dbg/D\) comes from \(r=D/(gy)\). From (7) and the natural \(h\)-truncation, \(Z^2/P\ll N^\rho Q/D\) **throughout** the active range. Consequently the entire high slice \(|s|db/Q>B\), not only this example, has \(P\gg N^\sigma\) and \(Z/P\ll N^{-(\sigma-\rho)/2}\) up to fixed logarithms. The angular threshold for a phase transition is \(\beta/Z=1\).

Let the remaining amplitude, including the \(dy/y\) Jacobian, be \(a(y)\,dy\) supported in \([l,r_0]\subset(0,\infty)\) with bounded fixed-order seminorms (fixed powers of logs are allowed). For the positive sign of the twist write the integral with \(\exp(-i\beta y)\). The stationary conditions are:
 
| spectrum and sign of \(sT\) | real critical frequency | spectral coordinate at the stationary point |
|---|---|---|
| real Maaß or Eisenstein, same sign | \(\beta>Z,\ v_0=\operatorname{arcosh}(\beta/Z)\) | \(2|\tau_f|=y\sqrt{\beta^2-Z^2}\) |
| real Maaß or Eisenstein, opposite signs | \(v_0=\operatorname{arsinh}(\beta/Z)\) | \(2|\tau_f|=y\sqrt{\beta^2+Z^2}\) |
| holomorphic, same sign | \(0<\beta<Z,\ \sin v_0=\beta/Z,\ \cos v_0>0\) | \(k_f-1=y\sqrt{Z^2-\beta^2}\) |

The first and third rows have a degenerate boundary at \(\beta=Z\). In the power-separated high slice only the first two rows survive. In each row \(y\) must belong to the support of the **actual** amplitude. With \(A_J=\sqrt{\beta^2-Z^2}\), \(A_K=\sqrt{\beta^2+Z^2}\), the stationary intervals are \([l A_J/2,r_0 A_J/2]\) and \([l A_K/2,r_0 A_K/2]\). These are support windows for the transform, not an assertion that each group has an eigenvalue at a prescribed point.

Here are the leading terms with the normalizations used in (9). For \(\beta\ge 2 Z,\ Z\gg1,\ 0\le|\tau_f|\ll\beta\),
\[
 \begin{split}
 \widehat{\mathcal B}(\tau_f)
   &=-\frac{\pi}{A_J}\,a(2|\tau_f|/A_J)
            \exp(-2i|\tau_f|\operatorname{arcosh}(\beta/Z))+O_a(\beta^{-2}),\\
 \check{\mathcal B}(\tau_f)
   &= \frac{2}{A_K}\,a(2|\tau_f|/A_K)
            \exp(-2i|\tau_f|\operatorname{arsinh}(\beta/Z))+O_a(\beta^{-2}).
 \end{split}                                                          \tag{13}
\]
The exponentially written factors use radians. With the opposite linear twist, conjugate those factors and keep the original possibly complex \(a\), by linearity and reality of the kernels. The second line here uses the cosine integral with coefficient \(4/\pi\). At fixed interior \(y_*\) with \(a(y_*)\ne0\), (13) gives actual size \(\asymp P^{-1}\) for that transform. A dyadic \(q\)-window of fixed relative width gives a spectral window of width \(\asymp P\), centered at height \(\asymp P\). The two center heights differ by order \(Z^2/P\) at the same \(y\). No \(\sqrt{PZ}\)-height saddle occurs when \(P/Z\) grows by a power.

**Proof.** For the physical normalized kernels the relevant identities are
\[
 \frac{\pi(J_{2i\tau}(x)-J_{-2i\tau}(x))}{2i\sinh(\pi\tau)}
   =-2\int_0^\infty\cos(x\cosh v)\cos(2\tau v)\,dv,\qquad
 \frac4\pi\cosh(\pi\tau)K_{2i\tau}(x)
   =\frac4\pi\int_0^\infty\cos(x\sinh v)\cos(2\tau v)\,dv.            \tag{14}
\]
For the first identity take the average of the two boundary values \(K_\nu(\pm ix)\) in the integral for \(K_\nu\); the Hankel connection formula gives
\(-\pi(J_\nu-J_{-\nu})/(4\sin(\pi\nu/2))\) for that average. At \(\tau=0\) the left side of the first identity tends to \(\pi Y_0(x)\), fixing its sign. For the second identity use the real \(\sinh v\) integral for \(K_\nu\). Truncation in \(v\) followed by the dyadic estimate in §3, or Abel regularization, justifies integration against the compact \(y\)-test. This derives the phase from exact integrals, including the imaginary-order normalizations. [Pascadi, (3.18)](https://arxiv.org/html/2404.04239v3#S3) · [Steiner, §4, oscillatory test estimates](https://arxiv.org/pdf/1707.02113) · [DLMF 10.27.8](https://dlmf.nist.gov/10.27.E8) · [DLMF 10.32.7](https://dlmf.nist.gov/10.32.E7)

Expanding the cosines gives phases
\(y(\pm ZF(v)-\beta)\pm2|\tau_f|v\), with \(F=\cosh\) or \(\sinh\).
A simultaneous critical point requires \(ZF(v_0)=\beta\) and \(yZF'(v_0)=2|\tau_f|\). At the high saddle the Hessian determinant is \(-[ZF'(v_0)]^2=-A^2\), with signature zero. On \(v\ge0\) and \(y>0\), exactly one of the four exponentials has this point. Its factor \(1/4\) times \(2\pi/A\) times the corresponding constant in (14) yields (13).

For a uniform remainder, partition \(v\) at fixed distance from \(v_0\). Away from a small fixed neighborhood, \(|\pm ZF(v)-\beta|\gg\beta\), increasing exponentially for \(v>v_0+1\). Integration by parts in \(y\) costs \(O_{j,a}((1+\log(2\beta/Z))\beta^{-j})\). Near \(v_0\) change variables to \(z=ZF(v)-\beta\). The inner integral is \(\int a(y)e^{iyz}dy\), a Schwartz function. The inverse has \(v(0)=v_0,\ v'(0)=1/A,\ v^{(j)}=O_j(\beta^{-j})\) on \(|z|\le c\beta\). These bounds follow by differentiating \(\operatorname{arcosh}((\beta+z)/Z)\) or \(\operatorname{arsinh}((\beta+z)/Z)\). Taylor expand \(v'(z)e^{\pm 2i|\tau_f|(v(z)-v_0-z/A)}\). For the leading term the integrated error is \(O_a(\beta^{-2})\), using \(|\tau_f|\ll\beta\) and the first two absolute moments of the Schwartz function. At any desired order, restrict first to \(|z|\le\beta^{1/4}\); outside, rapid decay gives arbitrary powers. Taylor's formula there gives after finitely many terms an error \(O_{M,a}(\beta^{-M})\): a degree \(j\ge2\) phase term is \(O(\beta^{1-j}|z|^j)\), and each Taylor remainder is integrated against finite moments. Fourier inversion evaluates the polynomial terms as derivatives of \(a\) at \(\mp2|\tau_f|/A\). All vanish when these points lie outside its support. This proves rapid decay off the stated windows, uniformly for \(|\tau_f|\ll\beta\). For \(|\tau_f|\) a sufficiently large multiple of \(\beta\), the \(v\)-derivative on the localized patch has size \(\gg|\tau_f|\). Repeated integration by parts there yields arbitrary powers; (8), applied to the original test with derivative scale \(1+P+Z\), sums the infinite far tail. For imaginary \(\tau_f\), expand the amplitude \(e^{\pm2|\Im\tau_f|v(z)}v'(z)\) instead. Each moment is now a derivative of \(a\) at zero and vanishes. The harmless prefactor \(e^{2|\Im\tau_f|v_0}\ll (2\beta/Z)^{7/32}\) is absorbed by increasing the order. These arguments give \(O_A(N^{-A})\) off a fixed enlargement of the ridge after polynomially many arithmetic terms and the polynomial spectral masses from (9). For that last assertion one can use singleton estimates at both indices; separation in \(n\) is unnecessary for a rapid error.

For integer \(m_f=k_f-1>0\), use \(J_{m_f}(x)=(2\pi)^{-1}\int_{-\pi}^\pi\exp(i x\sin v-i m_f v)dv\). It gives the third row in the table. For \(\beta\ge2Z\), the \(y\)-derivative has magnitude at least \(\beta-Z\) for **every** \(v,m_f\). Integration by parts in \(y\) is uniform in \(m_f\); the differential equation deals with the infinite order tail. At the exact transition \(\beta=Z\), the same-sign integral has a quadratic frequency mismatch \(Z(\cosh v-1)\) near zero; the holomorphic integral has \(Z(\sin v-1)\) near \(\pi/2\). The natural angular width there is \(Z^{-1/2}\), giving the transition height/order scale \(Z^{1/2}\) for bounded smooth amplitudes. This boundary is outside the power-separated high-slice proof. [DLMF 10.9.2](https://dlmf.nist.gov/10.9.E2)

## 5. What the large sieve gives along the ridge

The shell length in Lemma H is \(P^2+|T|/k\) at the long index and \(P^2+|s|/k\) at the first index. For \(b\asymp Q,\ g=d=t=|h|=1,\ |s|\asymp Q\), one has \(P\asymp N^{1/2},\, Z\asymp N^{1/4}\). Thus both **squared** sieve factors are of order \(N\) up to \(N^\epsilon\) at every allowed level; sending \(k\) to a large divisor cannot lower the \(P^2\) floor. The surviving transform has magnitude of order \(N^{-1/2}\) at an interior nonvanishing saddle. There is a further dependence in a physical use of (9): \(Z=Z_0\sqrt\lambda\) puts \(\lambda=L/N\) in the phase of (13).

Here is an explicit shell bound for the actual \(n\)-sum at fixed \(u,g,d,h,s,k\), before the exterior lift \(t\), \(u\)-weight, or frequency sums:
\[
 \ll_\epsilon N^\epsilon P^{-1/2}
      \sqrt{(P^2+|s|/k)(P^2+|h|N/(tk))N/t}.                         \tag{15}
\]
It applies for power-separated \(P/Z\), with the smooth weights above. To prove it, restrict first to a common dyadic height range \(|\tau_f|\asymp P\) large enough to cover the supports for **all** contributing \(n\); its complement is a rapid error as in §4. On this shell the full transform \(W_f(\lambda)\), extended with a fixed smooth cutoff in \(\log\lambda\), has supremum \(O(N^\epsilon/P)\) by (13). Its order \(j\) log-derivative is \(O_j(N^\epsilon(1+P)^j)\). For the latter, keep \(x/Z_0\) fixed under the integral and differentiate \(y=x/(Z_0\sqrt\lambda)\) in the test rather than the kernel. Truncate its Fourier variable \(\nu\) at \(PN^\epsilon\) by integration by parts. Plancherel gives \(\int|\widehat W_f(\nu)|^2d\nu\ll N^\epsilon/P^2\), uniformly in \(f\). For each \(f\), Cauchy in \(\nu\) leaves the square integral of the second-index polynomial with its common twist \(\lambda^{i\nu}\). Cauchy over \(f\) takes the first-index norm out. At each \(\nu\), apply Lemma H on the entire shell to the second index. The square root of the integration length is \(P^{1/2}N^\epsilon\). This proves (15) with \(N^\epsilon\) absorbing all logarithms; continuous and discrete measures obey the same argument. A *sharp*, \(n\)-dependent spectral window need not have these derivatives. The estimate applies to the smooth transform on the common shell, which differs from its padded-ridge contribution by a rapid error.

At the unit top edge (15) gives exponent \(5/4\) **per \(s\)**; summing a full dyad of such \(s\) by absolute values gives \(7/4\) for that application of the sieve. Here \(t=1\) and \(\sum_{u\asymp Q}|\alpha_u|/u\ll N^\epsilon\); the divisors per fixed \(u\) also cost \(N^\epsilon\). With a separable, \(n\)-independent shell weight of size \(P^{-1}\), the corresponding bound would instead have \(P^{-1}\) in (15) and give exponent 1 per \(s\). A pointwise transform bound alone cannot justify that substitution. These powers describe specified inequalities, not a lower bound or an optimal exponent for the signed Goldbach error. For example, at fixed \(s,u,k\) in this same unit packet, opening the Kloosterman sum on the geometric side and applying the additive large sieve to \(\{\bar v/r\}\) gives \(O_\epsilon(N^{1+\epsilon}/\sqrt{k})\). Indeed the coefficient norm squared is \(\ll\sum_{r\asymp Q,k\mid r}\varphi(r)/r^2\ll1/k\), and the other squared norm is \(\ll_\epsilon(N+Q^2)N^{1+\epsilon}\). The fractions are reduced and separated by \(\gg Q^{-2}\). This argument uses the decoupled geometric weight from (A1). [Montgomery and Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

The Mellin identity itself still holds at high \(P\). Its joint twist now has Mellin bandwidth \(\asymp P\) and \(L^1\) cost \(O(\sqrt P)\). The cost has that order for a fixed nonvanishing inner cutoff: at \(\nu=-\beta_0 e^v\) the second derivative has size \(\asymp P\), and stationary phase gives size \(\asymp P^{-1/2}\) on a frequency interval of length \(\asymp P\). At \(P\asymp Q\), this \(N^{1/4}\) cost alone exceeds the available level-one \(U^{1/2}=N^{15/128+o(1)}\) gain. Ordinary RH still bounds the individual scalar twists. The difficulty is summing them together with the signed spectrum and the other physical indices.

**A scalar saving inside the saddle.** There is a useful difference between separation before and after the trace formula. At fixed \(s,h,n,g,d,k,\tau_f\) with \(u\asymp X,\ \beta=\beta_X(u/X)\gg Z,\ |\tau_f|\asymp \beta_X\), write exactly
\[
 v_0=\log(2\beta/Z)+
       \log\!\left(\frac{1+\sqrt{1\mp(Z/\beta)^2}}{2}\right).         \tag{15a}
\]
The second summand is analytic in \((Z/\beta)^2\) at zero and vanishes there. The leading oscillation in \(u\) is the **single** twist \((u/X)^{-2i\,{\rm sgn}(s)|\tau_f|}\). The residual phase and its fixed-order \(\log u\) derivatives are \(O_j(Z^2/P)\), which is \(O(N^\rho Q/D)\) by (7). After this twist is removed, each fixed term of the expansion in §4 has size \(O(N^\epsilon/P_X)\), including its first log-\(u\) derivative (\(P_X=\beta_X/(2\pi)\)). Indeed the coefficients are built from \(v^{(j)}(0)\), powers of \(\tau_f\), and derivatives of \(a\) at \(2|\tau_f|/A\). Scaled differentiation of the inverse functions at \(\beta\asymp\beta_X\) preserves their powers of \(\beta_X^{-1}\); scaled differentiation of the smooth amplitude obeys §3. The remainder can first be made \(O_A(N^{-A})\) uniformly, using \(P_X\gg N^\sigma\), and then summed trivially. Sharp arithmetic cuts stay in the \(u\)-interval. Partial summation and (5) therefore give, for the fixed-level sum of either regular transform,
\[
  \left|\sum_{u\in I,\ m\mid u}\frac{\alpha_u}{u}\,
              \mathcal B_{u,n}(\tau_f)\right|
       \ll_\epsilon \frac{N^\epsilon}{P_X\sqrt{mU}}+O_A(N^{-A}).       \tag{15b}
\]
The sign of the spectral twist reverses for the conjugate linear phase. Thus a large \(P\) obstructs cheap *direct* Mellin separation. It does not destroy the RH scalar estimate on a fixed saddle. The spectral coefficients at \(|s|\) and \(|T|\), the shell of size \(P\), and the height-dependent twists in the two indices still have to be averaged for the full ridge.

**Recombination at the unit top edge.** For \(g=d=t=1,\ h=1,\ X\asymp Q\), the physical sum of a selected *dyad* of \(s\), over all trace levels, admits the stronger unconditional bound \(O_\epsilon(N^{1+\epsilon})\). This also applies to its padded high ridge when \(S\asymp Q\). At each \(u,q\) allow an interval in \(s\), including either sign of the high cutoff, or a fixed smooth dyadic weight with bounded variation. Expanding \(S(s,T;q)\) and restoring all levels imposes \((u,q)=1\). Partial summation against \(\xi(s/q)\) and the elementary geometric series bound give
\[
 \frac1q\left|\sum_{s\in I(u,q)}\xi(s/q)e_q(s(v-u))\right|
    \ll \frac{1}{1+\operatorname{dist}(v-u,q\mathbb Z)} .
\]
Its \(u\)-sum in \([X,2X]\) is \(O(\log(2q))\) for every fixed \(v\bmod q\), as \(X\asymp q\). The actual coefficients \(\alpha_u/u\) have magnitude \(O(\log N/Q)\), and the (A1) weights are bounded independently of \(n\). Thus the coefficient of each reduced fraction \(\bar v/q\) seen by the \(\Lambda(n)\) polynomial has size \(O_\epsilon(N^\epsilon/Q)\). Their squared norm is \(O_\epsilon(N^\epsilon)\). The additive large sieve gives the asserted exponent one, including the sum over \(s\). Equation (13) and the rapid complements identify this dyad with its signed ridge up to \(O_A(N^{-A})\) when \(S\asymp Q\). Thus \(P^{-1}\) is a sharp transform scale, \(5/4\) and \(7/4\) are powers of the specified separated spectral estimate, and \(1\) is a better upper exponent on this physical edge. None is a lower bound for the aggregate ridge.

Geometrically, for \(v=db\bmod r\) a unit, periodize \(\xi\). The sum over *all* \(s\) of \(\xi(s/r)e_r(s(a-v))\) is \(r{\bf1}_{a=v\bmod r}\). Hence all Kloosterman frequencies including zero reassemble \(e_r(T\bar v)\), exactly. The zero frequency separately contributes \(c_r(T)/r\). A selected high-frequency ridge does not have this orthogonality by itself. Residues with \(r\mid T\) and \(s\ne0\) are already included in (1)–(15); no independent unit assumption on \(T\) was made.

## 6. Degeneracies, other critical blocks and the all-even implication

There is an additional bound for the zero completion frequency which uses the sign in the whole \(h\)-sum. At \(r\ge2\), (M20) contains \(c_r(hL/t)/r=c_r(L/t)/r\) for \((h,r)=1\). Write \(F(v')=w(v')K(q/Q,v'-\lambda)\), where \(K\) is independent of its second argument on the top-block support, and \(a_0=N/(ur)>0\). Exactly,
\[
 \sum_{(h,r)=1}\widehat F(a_0 h)
   =\sum_{\ell\mid r}\mu(\ell)\frac1{\ell a_0}
                \sum_{j\in\mathbb Z}F(j/(\ell a_0)).                 \tag{16}
\]
For \(r>1\) the unit restriction already omits \(h=0\). In the inner sum the support is a fixed compact subset of \((0,1)\). It vanishes if \(\ell a_0\) is sufficiently small and otherwise has \(O(\ell a_0)\) terms. The value and its first scaled \(u\)-derivative are \(O(N^\epsilon)\) after summing divisors, uniformly in \(q,n\) on critical blocks. This uses the kernel seminorms in §3. Furthermore
\(\sum_{n:t\mid L}|\Lambda(n)c_r(L/t)|\ll (N/t)N^\epsilon\):
use \(|c_r(b)|\le\sum_{e\mid(r,b)}e\), \(r\ll N/t\), and count multiples of \(e\).
At fixed \(g,d,r,n\), the remaining exact restrictions on \(u\) are \(g\mid u,\ (u/g,r)=1\). In (5) with \(m=g\), these simply add \((a',r)=1\) and \((v'/(g/c),r)=1\). Use the finite Euler factors for \(gr\) on \(a'\) and retain the explicit restriction on \(v'\). Partial summation absorbs (16). Summing \(1/r\) over a dyadic \(r\asymp D/g\) costs \(O(1)\). The lift \(t\) cancels the \(1/t\) from the \(n\)-sum. Consequently
\[
 |(M20)_{r\ge2,\ g\le G}|
       \ll_\epsilon N^{1+\epsilon}\sqrt{G/U}\quad(\zeta\text{-RH}).    \tag{17}
\]
For all \(g\), the independent trivial scalar bound \(N^\epsilon/g\) gives \(O_\epsilon(N^{1+\epsilon})\) for the entire \(s=0,\ r\ge2\) part. At \(r=1\) the unrestricted \(h\)-sum has the same uniform bound by Poisson with \(\ell=1\); sum \(|c_q(L)|\) over \(n\) and \(|\alpha_u|/u\) over \(q\mid u\) to get \(O_\epsilon(N^{1+\epsilon})\) over \(q\asymp D\). Here \(g=q>G\) for sufficiently large \(N\). These exponent-one bounds alone do not provide the needed effective positive margin.

A top block alone leaves other critical moduli. To cover them, use a smooth small-modulus cutoff equal to 1 below \(L_0/2\), supported up to \(L_0=Q/\log^4(2N)\), between 0 and 1. Use its exact complement on the physical critical side and a smooth dyadic partition with \(D\gg L_0,\ q/D\in[1/2,2]\). The small-modulus estimates in Track E (9)–(10) are pointwise in \(q\), so multiplying by this cutoff preserves their summed \(O_w(N/\log^2 N)\) bound under the small-modulus Dirichlet GRH input; the local and trivial-zero corrections have the upstream absolute bounds. The pole is the original global pole. For the short and Type I parts \(u\le UV\le QN^{-\delta_0}\); their critical nonzero \(h\) terms are rapidly small by (M6), and \(q\mid u\) is impossible there for large \(N\). Critical pole costs are \(O_\epsilon(N^{1/2+\epsilon})\) by (M7). Apply §§2–4 with the polylogarithmic seminorm proof to all the critical weights. The number of blocks is at most \(O(\log N)\). Only the top block uses (A1); this construction does not extrapolate it below \(Q/2\). [Track E, (1), (5), (9)–(12)](../frontier_attack/THEOREMS.md) · [Track M, (M6), (M7), (M20)–(M22)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

Let \(H,L_{\rm sm}\) be the two low-frequency contributions from (2), \(R_{\rm ridge}\) the signed real Maaß and continuous ridge with \(g\le G,\ |s|db/Q>B\), and \(E_{\rm off}\) its off-ridge complement on those tuples. The latter includes *all* applicable holomorphic and exceptional terms. The padded ridge uses \(2|\tau_f|/A\in[1/4,4]\), with \(A=A_J\) or \(A_K\), so its complement has a fixed support margin. In the formal interface the interval is in the variable \(\tau_f^2\); the endpoints are \(1/16,16\) times
\[
 (\pi g/D)^2\big((|s|db)^2\mp4|sT|\big).
\]
Let \(E_g\) contain the full \(g>G\) part of (M19), and \(E_0\) both lines of (M20). Let \(E_{\rm cut}\) account for a finite \(h\)-truncation when used. All quantities refer to physical weights, including \(c_*,\alpha_u/u,\Lambda(n)w(n/N)\) and the lift. They can be taken as real parts after summing conjugate terms. Denote by \({\cal P}\) the full pole, by \(S_{\rm small}\) the centered small-modulus contribution, by \(I_c\) the critical short and Type I terms and by \({\cal P}_c\) the critical pole. Then
\[
 R_w={\cal P}+S_{\rm small}+(I_c-{\cal P}_c)+H+L_{\rm sm}
       +R_{\rm ridge}+E_{\rm off}+E_g+E_0+E_{\rm cut}.               \tag{18}
\]
The only unestimated signed large-\(N\) contributions at sublinear scale in this accounting are \(R_{\rm ridge}\) and the remaining large-nonunit/degenerate budget. In particular (17) can be charged explicitly to that budget. A bound on \(g>G\) has not been inferred by summing a single fixed-g estimate. On active \(g>G\) even some tuples with \(|s|db/Q\le B\) have a large actual \(P\), which explains their explicit separate location.

**Effective two-prime criterion.** For each even target above \(4\cdot 10^{18}\) suppose the effective upstream estimates bound the full pole from below by \(2C_2 N I_w-c_P\), the small centered term by \(-c_S\), and \(I_c-{\cal P}_c\) by \(-c_I\). Here \(C_2\) is the twin-prime product, and the singular series is at least \(2C_2\) on even \(N\). Let \(|H+L_{\rm sm}|\le c_L(N)\) from §3, \(E_{\rm off}+E_{\rm cut}\ge-c_O\), and \(E_g+E_0\ge-c_D\). A sufficient one-sided ridge estimate at **each such \(N\)** is
\[
  2C_2N I_w+R_{\rm ridge}>
     2\|w\|_\infty^2\lfloor\sqrt N\rfloor\log^2 N
                      +c_P+c_S+c_I+c_L(N)+c_O+c_D .                  \tag{19}
\]
For each endpoint \(p^j,\ j\ge2\), the log-weight summed over \(j\) at fixed \(p\) is at most \(\log N\), and the other prime-power endpoint has weight at most \(\log N\). The first term on the right of (19) pays for either endpoint being a proper power. Equations (18)–(19) therefore leave two genuine primes \(p+q=N\). The finite branch supplies the remaining even \(N\ge4\). Under small-modulus GRH principal conductor 1 includes ordinary RH. An unspecified asymptotic constant in (2), or a ridge estimate holding only beyond an unspecified threshold, does not establish overlap with the finite computation. The alternative is to certify the intervening range separately. [Oliveira e Silva, Herzog and Pardi, finite verification](https://sweet.ua.pt/tos/bib/4.12.html)

The [Lean bridge](../../lean/LowFreqKuznetsovRH1Plus1/LowFreqKuznetsovRH1Plus1/Goldbach.lean) proves the finite physical split using the sampled delta identity and Vaughan's identity, sums the packet partition, and proves (19) implies the all-even conclusion with exact stripping. Its small-modulus premise exposes the mixed, double-zero and local terms. Its analytic interface takes the geometric/spectral matching, spectral masses and effective numerical estimates as hypotheses. It does not formalize the analytic trace formula or prove the open budgets. The signed input in (19) concerns the selected regular window, with the nonunit/degenerate price stated separately. The elementary mask, allocation, prime-power restriction, exponent arithmetic and the conditional implication are kernel theorems.

## 7. Reproduction and numerical evidence

The [lab](lowfreq_kuznetsov_lab.py) and [certificate](results.json) check 137,088 simultaneous masks, 881,361 multiplier restrictions, 271,040 Vaughan divisor allocations, and 1,026 complete Fourier inversions. The last check uses the literal sums and integer reduction modulo the cyclotomic polynomial of the modulus. The exponent records use exact fractions.

For the scalar samples, \(X=Q,\ N=X^2,\ U=V=\lfloor N^{15/64}\rfloor\), and the smooth bump is \(\exp(1-1/(1-(2u/X-3)^2))\) on \(X<u<2X\). All 48 samples record the complex signed sum, the matched weighted \(L^1\) envelope, and the unweighted envelope. At \(X=32768,\ \nu=0\), the ratios to the weighted envelope at \(k=1,2,6,15\) are respectively \(0.002896,0.095791,0.650405,0.433509\). The observations include weak cancellation on some divisor classes. No asymptotic exponent is fitted to these finite samples.

The 35 complex Bessel integrals use Pascadi's exact normalized kernels, \(dy\), \(Z=16\), and \(a(y)=\exp(3-3/(1-4(y-1)^2))\) on \(1/2<y<3/2\). The four angular regimes use \(P=1/2,\ 16/(2\pi),\ 16,\ 64\). At \(P=64\) the samples are:

| kernel | predicted center at \(y=1\) | magnitude there | magnitude at \(\sqrt{PZ}=32\) | relative complex error of (13) at the center |
|---|---:|---:|---:|---:|
| same-sign \(J\) | 200.902712 | 0.00781985 | \(4.09\cdot10^{-11}\) | 0.02993 or less |
| opposite-sign \(K\) | 201.221022 | 0.00497039 | \(2.46\cdot10^{-11}\) or less | 0.02983 or less |

The numerical enclosures use Arb complex ball quadrature on \(|2(y-1)|\le127/128\). The analytic callback excludes domains crossing the argument branch cut. For the omitted flat tails, at every real height tested \(|\tau_f|\ge1\), \(1/|\Gamma(1+2i\tau_f)\sinh(\pi\tau_f)|^2=\coth(\pi|\tau_f|)/(\pi|\tau_f|)\le1\). The \(J\) and \(I\) series are bounded after this normalization by \(I_0(x)\le e^x\), since \(|(1+2i\tau_f)_j|\ge j!\); the connection formula expresses normalized \(K\) as \(-2\Im I_{2i\tau_f}/\sinh(\pi\tau_f)\). Integer \(J_m\) is bounded by 1. Thus \(4e^{3Z/2}\) bounds the kernels at either edge. Multiply by the maximum omitted bump value and by a total omitted length at most 1. The program adds that absolute error to both components before outward rounding on a \(10^{-22}\) grid. Verification increases precision from 176 to 208 bits. Arithmetic identities and complex enclosures are verified separately from double-precision scalar diagnostics. [Arb integration algorithm](https://arxiv.org/abs/1802.07942)

The standalone package uses Lean 4.36.0 and has no package dependencies. Its Foundation modules reuse the arithmetic, sampled DFI and stripping proofs from AA1, and the square-factor lemma from Track Q, with local imports. Run the commands in the indicated directories. The Python script uses python-flint 0.8.0; if the current interpreter lacks it and uv is available, it uses the script environment in uv's cache.

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
cd /home/wilf/.t3/projects/math/tracks/wave8_1plus1_lowfreq_kuznetsov_rh
systemd-run --user --scope -p MemoryMax=12G python3 -B lowfreq_kuznetsov_lab.py --verify
cd /home/wilf/.t3/projects/math/lean/LowFreqKuznetsovRH1Plus1
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean -DwarningAsError=true VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh LowFreqKuznetsovRH1Plus1
~~~
