# AQ5 · One moving boundary, the primorial obstruction, and the level-one target moment

Write \(E_Y(F)=\sum_{Y\le N\le2Y,\;2\mid N}|F(N)|^2\).

* **One moving boundary.** At \(v=15/64,\ \beta=3/8,\ \rho=1/256\), there are \(c,C>0\) and arbitrarily large \(Y\) for which
  \[
       \sup_{|u|\le C\sqrt{\log Y}} E_Y(D_{u,0})\ \ge cY^{217/64}.                 \tag{1}
  \]
  The level threshold is exactly \(N^\beta\) throughout. This is unconditional. The multiplier-prime threshold also stays fixed. The proof uses fixed odd-prime probes and first moments on varying target scales. Literal \(D_{0,0}\) remains open. A four-mode analytic model below cancels identically under every common dilation.
* **Cutoff.** For every fixed \(b>5/2\), including \(b=3\), put \(S_b(X)=\sqrt X(\log X)^b\). In the AP5 physical reduction on Dirichlet GRH, replacement above \(\exp(A S_b(\log N))\) costs \(O(N\exp(-cS_b(\log N)))\) for sufficiently large fixed \(A\). A cumulative zero-count test gives the improvement. Unconditionally, the primorial divisor majorant itself is at least \(\exp(c\sqrt{\log N}/\log\log N)\) on \(N=2\prod_{p\le z}p\). The Lean proof includes an elementary prime-count estimate.
* **Level one.** The cuspidal gap of the full modular group and its spectral large sieve are unconditional. For the centered physical level-one array, we reduce the \(Y^{5/2+\epsilon}\) target bound to three arithmetic residuals under the matched Dirichlet-GRH inputs. The standalone target bound is **unproved**. The two-tier, all-large-even implication requires pointwise hypotheses.

## 1. Physical array and a test on the target scale

Let \(\Theta\) be the supremum of the real parts of the nontrivial zeros of \(\zeta\). Put \(Q=\sqrt N,\ G=N^\rho,\ U=N^v,\ L=N^\beta,\ B_r=\phi(r)/r,\ c_m(k)=\sum_{j\mid(m,k)}j\mu(m/j),\ T_t(N)={\bf1}_{(t,N)=1}t/\phi(t)\). Use the fixed smooth nonnegative bump \(w\) supported in \((3/8,5/8)\), positive at \(1/2\), the mass-one bump \(\omega\) on \([1/2,1]\), and the fixed smooth cutoff \(\eta\) equal to one near zero. With \(x=gr/Q,\ W_N(x)=1-\eta(x\log^4(2N))\), define
\[
 H(x,s)=\sum_{j\ge1}\frac{\omega(xj)-\omega(|s|/(xj))}{xj},\quad
 f_x(h)=w(h)\int w(1+s-h)H(x,s)\,ds,\quad
 C_m(x;y)=y\sum_{k\ge1} f_x(yk)c_m(k)-{\bf1}_{m=1}\int f_x .
\]
Set \(c_*=Q/\sum_j\omega(j/Q)\). Sum over \(a,p_0,g,d,r,m,\ell\) with \(p_0>N^v\) prime, \(g\mid ap_0,\ g\le G,\ d\mid g,\ t_0=g/d,\ b'=ap_0/g>2QN^{-\xi_0}\) (the fixed short-product cut), \(ap_0\le\lfloor3N/4\rfloor,\ gr\le Q,\ m\mid r,\ (m,t_0)=1,\ \ell\mid(r/m)(d,m)\). The summand of \(D_{u,t}(N)\) is
\[
 c_*N W_N(x)\frac{\mu(d)\mu(a)\log p_0}{ap_0}\mu(\ell)
  ({\bf1}_{(db',r)=1}-B_r)T_{t_0}(N)
  \frac{\mu(m)c_m(N)}{\phi(m)^2}\,C_m(x;ap_0/N)
  {\bf1}_{a>Ue^u}{\bf1}_{\ell\ge Le^t}.                              \tag{2}
\]
The denominator cap \(m^{16}\le N^5\) belongs to the separate spectral problem in §6. [AP5, §§4–6](../wave22_1plus1_sqrtlog_gamma0_uncond_moment/THEOREMS.md)

For bounded tests on the even block and any complex displacement density bounded by a common envelope of mass \(O(1)\), Cauchy and Fubini bound the absolute tested sum by
\[
 O\!\left(Y^{1/2}\sup_{|u|\le Z} E_Y(D_{u,0})^{1/2}\right).          \tag{3}
\]
Target-dependent masks are allowed inside this envelope. A fixed Ramanujan probe only changes the constant. Below \(Z=C\sqrt{\log Y}\) for the Gaussian-tail test. Formula (2) admits a polynomial absolute bound uniform in the selectors. For the prime-jump test \(Z=O(1)\).

We need absolute first moments of step functions in the real scale \(x=N^\beta\). The block measure is \(dx/x\), with ratio \(b_0=2^\beta\). For functions vanishing on \(0<x\le1\) use
\[
 \|H\|_{\sigma,T}=\sup_{0<X\le T}X^{1-\sigma}
            \int_X^{b_0X}|H(x)|\,dx/x .
\]
The dilation corresponding to \(n^{-w}\) is \(H(x/n)/n\), of operator norm at most \(n^{-\sigma}\), uniformly in \(T\). Thus a Dirichlet series \(\sum d_n n^{-w}\) costs at most \(\sum |d_n|n^{-\sigma}\). This coefficient norm is submultiplicative by absolute convolution. Bounded functions of \(N=x^{1/\beta}\) can multiply the output of an operator.

If two observations have the form \(O=AH+BH\), where \(H=(H_1,H_2)\), \(A\) is a constant invertible matrix, and the row-sum operator norm of \(A^{-1}B\) is less than \(1/2\), bounded observed norms imply bounded norms for both unknowns. Apply the inequality at finite \(T\) and absorb. An additional \(o(1)\) times a fixed bounded convolution on the unknowns is allowed at large \(x\), while the initial interval adds a constant. If normalized observed block integrals tend to zero, those of both unknowns tend to zero by applying the same inequality to the limsup after proving boundedness. For an infinite convolution first truncate its summable tail. Each fixed dilation sends \(X\to\infty\).

For \(H(x)=\sum_{n<x}a_n/n\), with \(A(w)=\sum a_n n^{-w}\) absolutely convergent on \(\Re w>1\), Fubini gives
\[
             \int_1^\infty H(x)x^{-w}\,dx=A(w)/(w-1).                \tag{4}
\]
Bounded \(\sigma\)-norms continue the left side holomorphically to \(\Re w>\sigma\), by geometric summation on blocks. If normalized integrals tend to zero, then for \(\Re w_0=\sigma\), \(h\int_1^\infty H(x)x^{-w_0-h}dx\to0\) as \(h\downarrow0\). Split off finitely many blocks and use \(h/(1-b_0^{-h})=O(1)\) on the rest. This excludes a meromorphic pole of any positive order, including a simple boundary pole. This argument also covers multiple poles.

## 2. One moving multiplier for \(\tfrac12\le\Theta\le13/16\)

Select a zero \(a\) with \(\theta=\Re a\) close to \(\Theta\). On RH use any critical zero and \(\sigma=1/2\). Off RH choose \(\theta,\sigma\) sufficiently close to \(\Theta\), with \(1/2<\sigma<\Theta\) and a zero strictly to the right of \(\sigma\). Write \(X_L=N^\beta\). Filter only the multiplier with the log band of transform \(K_a(s-1)=e^{(s-1)^2}\xi(s)/(s-a)\), where \(\xi(s)=s(s-1)\pi^{-s/2}\Gamma(s/2)\zeta(s)/2\). Its inverse \(B_a(\log(a_{\rm int}/N^v))\) results from integrating the actual hard multiplier cutoff against \(B_a'(u)du\). To check decay, divide the tilted theta-kernel transform \(\xi(s)\) by \(s-a\) using an integral from the point to infinity. The identity \(\xi(a)=0\) also gives the integral from minus infinity. Both tails decay doubly exponentially before Gaussian convolution. After a negligible tail \(a_{\rm int}=N^{v+o(1)}\). At the cofactor residue \(K_a(s-1)/\zeta(s)\) has exactly one simple pole, with nonzero residue \(d_a\), even if \(a\) is multiple. [AO5, §4](../wave21_1plus1_subpoly_gamma0_purerh/THEOREMS.md) · [AP5, §§4–5](../wave22_1plus1_sqrtlog_gamma0_uncond_moment/THEOREMS.md)

**Scalar reduction with a hard level.** Use probe \(1\) or \(c_P\) for a fixed odd prime. After even-mesh averaging, the continuous scalar, apart from \(d_a N^{3/2+v(a-1)}\), is a finite sum of terms
\[
            - A_{j,N}\sum_{n<X_L}\frac{h_j(n)}n,\qquad
   \sum h_j(n)n^{-w}=\mathcal H_j(a,w,1)/\zeta(w).                    \tag{5}
\]
The indicator and flat products have opposite signs. Write \(A_{0,N}\) for the unforced logarithmic kernel, \(A_{H,N}\) for the mass kernel, and \(A_{2,N}=(\log2)A_{H,N}\). They integrate \(W_N f_x(h)\) against \(dx\,dh\) on \(0<x<1\) with factors \(\gamma_E+\log(4h/3)\), 1 and \(\log2\), respectively. They tend to \(\mathcal K_0,\mathcal K_H,\mathcal K_2\) at cost \(O(\log^{-4}N)\), with \(\mathcal K_H>0\) because the limiting residue has density \(\int(\omega(t)/t)\log(t^2/|s|)dt>0\) on \(0<|s|<1/4\), integrated against overlapping nonnegative bumps.

Here are the estimates for (5). Put \(\lambda_*=3/2+v(\theta-1)+\beta(\sigma-1)\). For level, reduced-modulus and multiplier-product dyads \(H_0,M_0,X_1\), the prime-in-multiplier comparison costs
\[
 N^{3/2+\epsilon}(X_1 H_0)^{-(1-\Theta-\delta)}/M_0^2 .
\]
This is the AP5 (10) interval estimate, uniform in both level endpoints. The free multiplier, free prime error and free level variable each cost length to the power \(\Theta+\delta\) on the intervals shortened by the gcd divisors. The right divisor factor costs \(N^{1+\epsilon}\). Here \(X_1\gg N^{2v-o(1)}\), \(H_0\gg N^\beta\). Since \(m\le Q/L\), the missing lower prime integral has \(m ap_0/N\) bounded by a fixed negative power at the unwanted endpoints (exponents \(2v-1/2-\beta\) and \(\rho-\beta\)). Poisson decay removes it. The integrated comb gives the logarithmic kernel for \(m=1\) and \(-\Lambda(m)\int f_x\) otherwise, by expanding \(c_m\) and integrating harmonic sums. The constant probe leaves the unit and forced-2 columns. The \(c_P\) probe leaves the forced-\(P\) column with weight \(\log P/(P-1)\), and subtracts the constant columns restricted to \(P\mid g/d\). The even-mesh floor discrepancy on an interval is \(O_{P,\epsilon}(Y^{3/2+\epsilon})\). To obtain this bound count \(r\ll\sqrt Y/g\), use harmonic multiplier mass, and absorb the moving prime in its squared totient denominator. These inputs are interval estimates before any zero expansion. [AM5, §§2–4](../wave19_1plus1_lowlevel_gamma0_push/THEOREMS.md) · [AP5, §5](../wave22_1plus1_sqrtlog_gamma0_uncond_moment/THEOREMS.md)

For scalar Mellin inversion use \(s,w,z\) for multiplier, level and cofactor. On the source lines with real parts \(5/4,5/4,2\), the integrand is
\[
 c_*N\,\widetilde F_{j,N}(z)Q^z U^{s-1}K_a(s-1)
 \frac{L_0^{w-z}}{z-w}\widehat\psi_h(w-z)
 \frac{\zeta(z)\mathcal H_{j,G}(s,w,z)}{\zeta(s)\zeta(w)} .           \tag{6}
\]
Here \(L_0=\lceil N^\beta\rceil-1/2\) and \(\widehat\psi_h\) smooths inside the integer gap with log width \(h=Y^{-4}\). The ordinary indicator and flat numerators for \(p\nmid 2gP\) are \(1-p^{-s}-p^{-w}+p^{-s-z}\) and \((1-p^{-s})(1-p^{-1-z}-(1-p^{-1})p^{-w})\). Divide by \((1-p^{-s})(1-p^{-w})\), extracting \(1/\zeta(s+w)\) in the indicator product. The remaining products converge absolutely for \(\Re s,\Re w\ge7/16,\ \Re z\ge3/4\), from the monomials \(p^{-s-z},p^{-2s-w},p^{-s-2w},p^{-2s-2w}\), or \(p^{-1}(p^{-w}-p^{-z})\). The \(g,d\) sum has majorant \(g^{-\Re(s+z)+\epsilon}\) after summing \(d\mid g\). Exceptional factors are kept as numerators. [AN5, (10)–(12)](../wave20_1plus1_loglevel_gamma0_moment/THEOREMS.md)

In (6), \(\widetilde F_{j,N}(z)=\int_0^1 W_N(x)x^{z-1}\int f_x(h)\kappa_j(h)\,dh\,dx\), with \(\kappa_j\) the logarithmic or constant test specified above. Its value at 1 gives precisely the finite-\(N\) kernel. The smooth bump and its derivatives vanish at the endpoints of its support. In particular the extension at \(x=1\) has no boundary jump, and the cutoff at the lower end gives fixed-derivative bounds polynomial in \(\log N\).

Move \(s,w\) to \(\Theta+\delta\), then \(z\) to **\(7/8>\Theta+\delta\)**. Only \(z=1\) is crossed. Staying to the right of \(w\) matters with the hard Perron denominator. The new line saves \((1/2-\beta)/8\) in the exponent before losses of \(v(\Theta+\delta-\theta)+\beta(\Theta+\delta-\sigma)+\epsilon\). On the residue move \(s\) to \(\theta-\eta\), keeping \(w=\Theta+\delta\). Choose \(\eta>0\) fixed depending on \(\Theta\). On RH keep \(\Re s\ge7/16\) and \(\Re(s+w)>7/8\). Off RH keep \(\Re(s+w)>1\). This line saves \(v\eta-\beta(\Theta+\delta-\sigma)\). Extending \(g\le G\) on the \(s=a\) residue saves \(\rho\theta-\beta(\Theta+\delta-\sigma)-\epsilon\). The prime comparison has limiting surplus \(v(1-\Theta)>0\) as \(\theta,\sigma\to\Theta,\ \delta,\epsilon\to0\). All remainders therefore save a fixed power against \(N^{\lambda_*}\). On \(\Re w=\Theta+\delta\), \(1/\zeta(w)\ll_{\delta,\epsilon}(2+|\Im w|)^\epsilon\) by the zero-free-half-plane log bound, likewise for the coupled factor where needed. The single Perron denominator costs \(Y^{O(\epsilon)}\) up to polynomial height. Beyond it the gap bump decays to arbitrary order, and the other variables have Gaussian or smooth Mellin decay. On the \(s=a,z=1\) residue move \(w\) back to \(>1\). The zero of \(1/\zeta(w)\) cancels the pole of \(1/(1-w)\) at 1. Inverting the negative lower-prefix integral gives (5) exactly, including its strict endpoint.

A target sign constant between consecutive integer values of \(N^\beta\) increases the mesh discrepancy to \(O_{P,\epsilon}(Y^{3/2+\beta+\epsilon})=o(Y^{1+\lambda_*})\), with a power surplus. One may also multiply by a bounded smooth factor in \(N/Y\) and the demodulation \(N^{-iv\Im a}\). Thus (3) bounds the \(dx/x\) block integral of the absolute value of each observation with the **limiting** coefficients in (5), up to those errors and an \(o(1)\) times finite-norm operators on its two underlying partial sums. Indeed choose the conjugate complex sign of the limiting-coefficient step function, apply the mesh estimate, then charge \(A_{j,N}-\mathcal K_j\) as described below. The smooth factor cancels the bounded normalized power of \(N/Y\) from the change of variables. This avoids any regularity assumption on the sign of an infinite zero sum.

**Separating the two physical products.** Define \(I_0,F_0\) to be the prefix sums in (5) for the unforced-at-two indicator and flat products, without a kernel factor or sign. At an odd prime \(P\) put \(u_p=1/P,\ x_p=P^{-a}\), and use \(y=P^{-w}\) as a dilation operator. Write \(u=u_p,\ x=x_p\) temporarily. The undivided ordinary local numerators, after summing \(P\nmid g,P\mid g/d,P\mid d\), are
\[
 I_p=1-x-y+xu(1+y-u),\qquad F_p=(1-x)(1-u)(1+u-y).
\]
The common normalization is \((1-x)(1-y)\). The forced factors are \(i_p=u(1-y),\ f_p=u(1-u)[1-(1-u)x-y]\). Including the minus sign on \(P\mid g/d\), the restricted factors are \(xu(1-y),xu(1-u)(1+u-y)\). These identities follow by summing squarefree exponents in \(a_{\rm int}/g,\ell\) and the geometric cofactor series. At 2, \(g/d\) is odd. The unforced numerators are \(I_2^0=1-y-x_2/4,\ F_2^0=(1-x_2/2)(3/4-y/2)\). The forced numerators are \(i_2,f_2\) given by the forced formulas. Both quotients of forced by unforced define bounded dilation operators when \(\sigma\ge1/2\) because \(1-|x_2|/4>2^{-\sigma}\) and \(3/4>2^{-\sigma}/2\). Thus the two constituents \(A,B\) of the limiting constant probe \(A-B\) are bounded operators on \(I_0,F_0\), with \(A=(\mathcal K_0+\mathcal K_2 i_2/I_2^0)I_0\). Replacing the limiting kernels by their finite-\(N\) versions introduces the claimed \(o(1)\) times bounded convolutions. Absorb the common sign of (5).

At sufficiently large fixed \(P\), subtract \(xu/(1-x)\) times the constant probe from the \(c_P\) probe. This coefficient is independent of \(w,N\). From the local factors what remains is
\[
 \frac{x^2u(1-u)(y-u)}{(1-x)I_p}\, A+
 \frac{\log P}{P-1}\mathcal K_H
    \left(\frac{i_p}{I_p}I_0-\frac{f_p}{F_p}F_0\right).             \tag{7}
\]
Normalize by \((P-1)/(u\log P\,\mathcal K_H)\). The result is
\[
          O_P=I_0-F_0+x_p I_0+E_{P,1}I_0+E_{P,2}F_0,\qquad
             \|E_{P,1}\|+\|E_{P,2}\|=o_{P\to\infty}(|x_p|).          \tag{8}
\]
Indeed \(\|y\|\le P^{-\sigma}\). All large-prime denominators are invertible by geometric series with bounded norm. The forced quotients divided by \(u\) are \(1+x+O(|x|^2+|x|(P^{-\sigma}+u))\) and \(1+O(u+|x|P^{-\sigma})\), respectively. Subtract \((1+x)I_p\) from \(1-y\) for the first, and \((1-x)(1+u-y)\) from \(1-(1-u)x-y\) for the second. The first term of (7), after normalization and division by \(|x|\), costs \(O((P^{1-\theta-\sigma}+P^{-\theta})/\log P)\). This tends to zero **also at \(\theta=\sigma=1/2\)**. The operator defining \(A\) is fixed independently of \(P\).

Fix \(P\) sufficiently large, then fix \(P'\) so large that \(|x_{p'}|\le |x_p|/4\). Divide \(O_P-O_{P'}\) by \(x_p-x_{p'}\) to recover \(I_0\) up to arbitrarily small operator norm on both unknowns. Subtracting the appropriate multiple from \(O_{P'}\) recovers \(-F_0\) with the same property. This is the invertible system of §1. The three physical probes are fixed before taking \(Y\to\infty\).

The flat Dirichlet function of \(F_0\) is
\[
 \frac1{\zeta(w)}
 \frac{(1-2^{-a}/2)(3/4-2^{-w}/2)}{(1-2^{-a})(1-2^{-w})}
 \prod_{p>2}\frac{(1-1/p)(1+1/p-p^{-w})}{1-p^{-w}} .               \tag{9}
\]
The regular factors are nonzero for \(\Re w>0\). The odd product converges there by the local error \(O_\sigma(p^{-1-\sigma}+p^{-2})\). Under RH suppose the supremum in (1) is \(o(Y^{217/64})\). Equations (3), (5)–(8) give vanishing normalized block integrals for the observations at \(\sigma=1/2\), up to the absorbable kernel error, since \((217/64-1)/2=\lambda_*=153/128\). Hence the normalized integrals of \(F_0\) vanish. Its boundary pole at a critical zero contradicts (4), proving the exact limsup. Off RH we have \(\lambda_*>153/128\). Even \(O(Y^{217/64})\) for the supremum would bound the two \(\sigma\)-norms, contradicting the pole of (9) strictly to the right of \(\sigma\).

## 3. The branch \(\Theta>13/16\), including \(\Theta=1\)

Choose \(13/16<\sigma<\Theta\) with a zero to its right. This proof uses neither a power-saving prime number theorem nor the contour (6). Set \(U_0=\lceil Y^v\rceil,\ h=\log(1+1/(10U_0))\). For each prime \(a\in[U_0,2U_0]\), integrate \(D_{u,0}-D_{u+h,0}\) on \([\log(a/N^v)-h,\log(a/N^v))\). The disjoint intervals enclose exactly the integer \(a\), up to null endpoints. Their union and its translate have bounded support and density, so (3) applies with bounded \(Z\). The result sums the terms with this prime multiplier, with common sign \(-1\) and exterior weight \(h/a\). Write \(H_Y=h\sum_{a\ {\rm selected}}1/a\asymp Y^{-v}/\log Y\).

Here \(G<\min(a,p_0)\), hence \(g=d=t_0=1\). Test by \(c_P\) on even targets. The complete-period mean of \(c_P(N)c_m(N)\) for squarefree \(m\) is zero except at \(P,2P\), where it is \(P-1\). The floor error is \(O_P(m\tau(m))\) per interval, absorbed by the squared totient denominator up to a divisor loss. Counting the \(O(\sqrt Y)\) moduli and the harmonic multiplier-prime mass gives discrepancy \(O_{P,\epsilon}(Y^{3/2-v+\epsilon})\). Against a piecewise constant sign with \(O(Y^\beta)\) intervals it costs \(O(Y^{3/2-v+\beta+\epsilon})\). For the surviving fixed \(m\), Poisson gives \(C_m(x;y)\ll_{m,j}y^j\) uniformly as \(y\downarrow0\). Thus one may restrict \(y=ap_0/N\ge N^{-\eta}\) for small fixed \(\eta>0\), where \(p_0>r\). Removing the \(a\mid r\) exception costs \(O(Y^{3/2-2v+\epsilon})\) pointwise in the scalar by counting multiples of \(a\) before summing \(h/a\). These are the AP5 §6 bounds with the level kept hard.

The moving level band in AP5 must now be replaced by a different argument. On the critical collar \(r\gg\sqrt N/\log^4 N\), so \(r/m>1\) for the two fixed moduli. Therefore the **exact high divisor sum** is the negative of its low complement by \(\sum_{\ell\mid r/m}\mu(\ell)=0\). Now only \(\ell<N^\beta\) are charged when costing the cofactor error. At \(r=m\ell k\) the main term from the \(k\)-sum is
\[
 \frac{Q}{m\ell}G_{m,N}(y)
 \left[1-\zeta(2)^{-1}\prod_{p\mid m\ell}(1+1/p)^{-1}\right],
 \qquad G_{m,N}(y)=\int_0^1 W_N(x)C_m(x;y)\,dx.                     \tag{10}
\]
Indeed expand \(B_{Dk}=B_D\sum_{j\mid k,(j,D)=1}\mu(j)/j\), \(D=m\ell\), and sum the smooth test on the lattice of spacing \(jD/Q\). Its variation is polylogarithmic, giving \(O_{P,\epsilon}(Y^\epsilon)\) per \(\ell\), including the tail of the \(j^{-2}\) integral main term. The total pointwise price is \(O(Y^{1+\beta-v+\epsilon})\). Here \(3/2-2v=33/32,\ 1+\beta-v=73/64<153/128\).

For \(m=P,2P\), the normalized remaining \(h/a\) and prime average of \(G_{m,N}(ap_0/N)\log p_0/p_0\), divided by \(H_Y\), converges uniformly on the block to \(-\Lambda(m)\mathcal K_H\). On \(y\ge\delta>0\) this is ordinary PNT by partial summation with uniformly bounded first derivatives. At smaller \(y\) use Chebyshev and the Poisson bound, then let \(\delta\downarrow0\). Integrating the comb to \(3/4\) gives \(-\Lambda(m)\int f_x\) by the harmonic-sum calculation. The approximation multiplies the **same hard level prefixes**, and the composite column is retained in the error estimate.

Let \(U_1(x)=\sum_{n<x}\mu(n)/n\) and let \(V_1(x)\) have Dirichlet function
\[
 \frac{F(w)}{\zeta(w)},\qquad F(w)=\prod_p
 \frac{(1-1/p)(1+1/p-p^{-w})}{1-p^{-w}}.
\]
For squarefree \(m\) let \(R_m=\prod_{p\mid m}(1-p^{-w})/(1+1/p-p^{-w})\), acting by dilation as in §1. Multiplying Euler factors shows that the prefix of the bracket in (10), with the exterior \(\mu(\ell)/\ell\), is exactly \(U_1-R_m V_1\). Indeed the constant term of \(F R_m\) is \(\zeta(2)^{-1}\prod_{p\mid m}(1+1/p)^{-1}\). After dividing by \(N^{3/2}H_Y\) and a nonzero constant depending on \(P\), the limiting \(c_P\) observation is
\[
                           U_1-R_P V_1 .                              \tag{11}
\]
The constant includes \((P-1)\mu(P)(-\log P)\mathcal K_H/(P\phi(P)^2)\). The finite-\(N\) error is \(o(1)\) times bounded operators on \(U_1,V_1\), since \(R_P\) and \(R_{2P}\) have finite coefficient norm for every fixed \(\sigma>0\). Use the sign of (11), constant between integer endpoints, in the preceding discrepancy estimate.

In that norm \(R_P=(1+1/P)^{-1}+O(P^{-1-\sigma})\) by subtracting the constant term and expanding geometrically. Two fixed sufficiently large primes \(P,P'\) with \(P'\gg P^2\) give distinct constants separated by \(\asymp1/P\). Differences recover \(V_1\) with error \(O(P^{-\sigma})\) times the unknowns, then recover \(U_1\) by (11). A bound \(O(Y^{217/64})\) for the supremum in (1) would give bounded observed \(\sigma\)-norms, since
\[
             3/2-v+\beta(\sigma-1)-153/128=\beta(\sigma-13/16)>0 .
\]
This pays the logarithm in \(H_Y\), both pointwise errors, and the mesh discrepancy after the extra signs. By §1 the \(\sigma\)-norms of \(U_1\) are then uniformly bounded. Formula (4) would continue \(1/((w-1)\zeta(w))\) through a zero to the right of \(\sigma\), a contradiction. Together §§2–3 give (1) with one common multiplier shift per successful block.

### Why the literal cutoff is different

For a signed smooth probe \(\chi\) on \((1,2)\) set \(M(Y)=\sum_{N\ {\rm even}}\chi(N/Y)D_{0,0}(N)\). If \(E_Y(D_{0,0})=O(Y^{1+2\lambda'})\), Cauchy implies holomorphy of \(\int_1^\infty M(Y)Y^{-2-s}dY\) for \(\Re s>\lambda'\). A nonremovable singularity there would disprove that bound. On the common scale the double residues carry only \(v(\rho_1-1)+\beta(\rho_2-1)\). Plancherel or a long log-scale mean square squares **the sum of coefficients on each frequency fiber**. The fact that the physical cutoffs cross integers is already present in this transform.

For an explicit real-analytic model put \(x=v\log N+u,\ y=\beta\log N+t\), \(\gamma>0,\ \theta=1/2\), and take
\[
 N^{3/2} e^{(\theta-1)(x+y)}
 \,2\Re\{e^{i\gamma(x-y)}-e^{i\gamma(9x-6y)}\}.                   \tag{12}
\]
Each of the four signed two-variable modes has a nonzero coefficient. At \(u=t=0\) all values vanish because \(5-8=45-48\). The same holds on the whole common-shift line \((u,t)=(v h,\beta h)\), at every \(N,h\). Its one-sided Laplace transform in log scale is identically zero because the two residues at each projected frequency sum to zero. At \(t=0,\ u=\pi/(8\gamma)\) the opposite phases instead add. The block energy is then \(\asymp Y^{217/64}\) because the log frequency is nonzero and the integral of the square of a cosine on a fixed positive-length interval has a positive minimum over its phase. Riemann summation on even integers has error \(O(1/Y)\) after normalization. This model uses a common set of signed ordinates for both factors. Its ordinates are model parameters. It exhibits the precise loss of information in an attempted inference from separate poles or common dilation alone. Equations (7)–(11) use the extra transverse multiplier direction. For the literal physical array a nonzero grouped singularity or a different lower-bound argument is still required.

## 4. Primorials, including the actual small-modulus dyads

Let \(N_z=2P_z,\ P_z=\prod_{p\le z}p\). For \(z\ge2\), the exact divisor sum at exponent \(1/2\) is
\[
       (1+2^{-1/2}+1/2)\prod_{3\le p\le z}(1+p^{-1/2}).
\]
In particular its logarithm is at least \(\pi(z)/(2\sqrt z)\), from \(\log(1+t)\ge t/2\) on \([0,1]\). Chebyshev's bounds \(\pi(z)\gg z/\log z,\ \log N_z\asymp z\) give the claimed \(\exp(c\sqrt{\log N_z}/\log\log N_z)\) lower bound. The factor at 2 includes the extra copy of 2 in the target.

Here is an independent elementary proof in the form checked by Lean. Let \(k=\pi(z)\) and \(M\) be the product over primes through \(z\) of the largest power of each prime at most \(z\). Every positive \(j\le z\) divides \(M\), and \(M\le z^k\). For \(n=\lfloor(z-1)/2\rfloor\), form the \(n\)-th backward-signed forward difference in \(s\), with zeroth term \(M/s\) and recursion \(T_{r+1}(s)=T_r(s)-T_r(s+1)\). For \(s=n+1\), all base entries through \(s+n\) are integers. The identity
\[
     T_n(s)\,s(s+1)\cdots(s+n)=M n!
\]
follows by induction and shows \(T_n(s)\) is positive. Since \(s+i\ge2i\) for \(1\le i\le n\), \(M\ge2^n\). Hence \(z\le4k h\), \(h=\lfloor\log_2 z\rfloor+1\). No prime-density theorem is a formal premise.

Write \(K=\lceil\sqrt z\rceil,\ X=\lfloor\log_2 N_z\rfloor,\ j=\lfloor k/K\rfloor\). Enumerating the squarefree divisors of \(P_z\) gives
\[
 \sum_{d\mid N_z}\frac1{\lceil\sqrt d\rceil}
       \ \ge (1+1/K)^k \ \ge 2^j .
\]
Indeed \(\lceil\sqrt{de}\rceil\le\lceil\sqrt d\rceil\lceil\sqrt e\rceil\), and \((1+1/K)^K\ge2\). The kernel proves \(k\le X\le1+kh,\ h^2\le16z,\ K^2\le4z\). Thus \(h\le64k\), \(z\le256k^2\), and \(h\le2(\lfloor\log_2 X\rfloor+6)\). Multiplying the bounds for \(X,K^2\) gives \(XK^2\le(8kh)^2\). Since \(k\le(j+1)K\), the explicit result is
\[
 \boxed{\ \sum_{d\mid N_z}d^{-1/2}\ \ge\
   \sum_{d\mid N_z}\lceil\sqrt d\rceil^{-1}\ \ge\
   2^{\,\max(0,\lfloor\lfloor\sqrt X\rfloor/[16(\lfloor\log_2 X\rfloor+6)]\rfloor-1)}.\ }       \tag{13}
\]
This proves the exponential lower bound for all sufficiently large \(z\), with absolute constants. The formal proof uses submultiplicativity of the rounded square root. [Integer common multiple and prime count](../../lean/ModularGroupAndUndisplacedMoment1Plus1/ModularGroupAndUndisplacedMoment1Plus1/PrimeCount.lean) · [Rational divisor sum and ordered-field half-power comparison](../../lean/ModularGroupAndUndisplacedMoment1Plus1/ModularGroupAndUndisplacedMoment1Plus1/Primorial.lean)

There is also an eventual, fully discrete formulation. For every pair of natural numbers \(B,C\), the kernel proves \(C\lfloor\log_2N_z\rfloor^B\le\sum_{d\mid N_z}1/\lceil\sqrt d\rceil\) for all sufficiently large \(z\). To see the growth explicitly put \(H=\lfloor\log_2 X\rfloor,\ k=\lfloor H/8\rfloor,\ n=k+1\). Then \(n^6\le2^{6k}\le X\). Once \(n\ge224(8B+C+1)\), one has \((B(H+1)+C+1)\,16(H+6)\le n^3\le\sqrt X\). The exponent in (13) then absorbs \(C X^B\), since \(C\le2^C\) and \(X<2^{H+1}\). The bound \(z\le256X^2\) proved above supplies the threshold in \(z\).

The prime number theorem also gives the leading constant for the worst-character obstruction on an actual small-modulus dyad. Write \(W_z=\prod_{p\le z}(1+p^{-1/2})\). Partial summation gives
\[
 \sum_{p\le z}p^{-1/2}
 =\frac{\pi(z)}{\sqrt z}+\frac12\int_2^z\frac{\pi(s)}{s^{3/2}}\,ds
 \sim\frac{2\sqrt z}{\log z}.
\]
Expanding the logarithm costs \(O(\sum_{n\le z}1/n)=O(\log z)\), and \(\log N_z\sim z\). Thus both \(\log W_z\) and the logarithm of the exact divisor sum in (13) are asymptotic to \(2\sqrt{\log N_z}/\log\log N_z\).

Put \(M_0=N_z^{1/32}\). Give each squarefree divisor \(d\mid P_z\) probability \(d^{-1/2}/W_z\). Its expected \(\log d\) is \(\sum_{p\le z}\log p/(1+\sqrt p)=O(\sqrt z\log z)\), even on replacing the primes by integers. By Markov, the divisors \(d\le N_z^{1/100}\) therefore carry proportion \(1-o(1)\) of \(W_z\). For each such \(d\), choose primes \(q\in[M_0/d,2M_0/d)\). Their number is uniformly \(\gg M_0/(d\log M_0)\) by ordinary PNT, since \(M_0/d\ge N_z^{1/32-1/100}\). Each \(m=dq\) is squarefree, has \(q>z\) as its unique large prime and satisfies \((m,N_z)=d\). The entire dyad lies below \(N_z^{1/16}\) eventually.

Induce a nonprincipal primitive character of \(q\) to \(dq\). The additive phase at \(d\) is trivial and that at \(q\) is primitive. CRT gives \(|G(\chi,N_z)|=\sqrt q\,\phi(d)\). For \(d=\prod_{i=1}^k p_i\) in increasing prime order, \(p_i\ge i+1\) gives \(\phi(d)/d\ge1/(k+1)\ge1/(z+1)\). Let \(W_{\rm char}\) denote \(M_0^{-1}\sum_{M_0\le m<2M_0,\ m\ {\rm squarefree}}\max_{\chi\ne\chi_0}|G(\chi,N_z)|/\sqrt m\), with an empty maximum counted as zero. Let \(W_{\rm gcd}\) be the same mean with summand \(\sqrt{(m,N_z)}\). The construction, the absolute Gauss estimate and a count of multiples give
\[
 \frac{(1-o(1))W_z}{C(z+1)\log M_0}\ \le W_{\rm char}\le W_{\rm gcd}
 \le \frac1{M_0}\sum_{d\mid N_z}\sqrt d\,\lfloor2M_0/d\rfloor
 \le 2\sum_{d\mid N_z}d^{-1/2}.
\]
Consequently both logarithms are asymptotic to \(2\sqrt{\log N_z}/\log\log N_z\). This rules out every fixed power of \(\log N_z\) in the uniform absolute or worst-character dyadic accounting. An estimate for the weighted character average would require information about the left coefficient.

## 5. Cumulative counts remove the intermediate-radius loss

Change to the cutoff tuple \((v,\rho,\sigma_{\rm slow},p_*,b_m^{\max})=(3/16,1/16,1/128,5/64,5/16)\). This section assumes Dirichlet GRH and the matched AH4/AI2 kernels. Write \(X=\log N\), \(X'\asymp X\) upper bounding the fixed polynomial log ranges, and \(d_0=\log(m(3+T))\) on the absolute-height dyad \(T\). We prove the AP5 hybrid estimate with \(b=5/2+\eta\) for each fixed \(0<\eta\le1/2\). Larger \(b\) follow too. Fix \(\alpha=3/2+\eta,\ V_0=\lceil\sqrt X(\log X)^\alpha\rceil\). For each interval \(I\subset[D,2D]\) use \(A_\chi(t)=\sum_{n\in I}\mu(n)\chi(n){\bf1}_{(n,k)=1}n^{it}\), all moduli and integer masks polynomially bounded. With \(d\nu={\bf1}_{|t|\le N^{D_0}}dt/(1+|t|)\) (any fixed height exponent, also an atom at 0), the estimate is
\[
 \int\frac1{\phi(m)}\sum_{\chi\ne\chi_0}|A_\chi(t)/\sqrt D|^p\,d\nu
       \ll \exp(C_\eta S_{\alpha+1}(X)).                              \tag{14}
\]
Here \(p=4\) if \(m\ge N^\kappa\), fixed \(\kappa>0\). For arbitrary \(m\) use \(1+1/\max(2,\lfloor c\log X\rfloor)\), \(c>0\) sufficiently small. Below we give the modification to the typical-ordinate proof, including its exceptional probability and the price of joining contours. [Soundararajan, §§2–4](https://arxiv.org/pdf/0705.0723) · [Ye, §§2–5](https://arxiv.org/pdf/1406.7326) · [AP5, §2](../wave22_1plus1_sqrtlog_gamma0_uncond_moment/THEOREMS.md)

If \(d_0\le200 V_0\), the local zero count on the line \(1/2+1/X'\) costs \(O(d_0\log(2X'))\) in the reciprocal logarithm. Otherwise use integer \(V_0\le V\le\lceil d_0/100\rceil\), \(a=V/d_0,\ r_0=a/\log V\). Keep the AP5 prime-polynomial test of length \(\le e^{d_0/V}\) with threshold \(V\), and require, at every relevant center in the unit cell enlarged by 3,
\[
 n(r_0)\le V,\qquad n(r_j)\le V+4d_0 r_j,\quad r_j=2^j r_0,\quad
 1\le j\le\lceil\log_2(8a/r_0)\rceil .                              \tag{15}
\]
Here \(n(r)\) counts all ordinates of the primitive inducing character within \(r\), including multiplicity. These tests imply \(n(r)\le V\) below \(r_0\), and \(n(r)\le V+8d_0r\) between \(r_0\) and \(8a\). The single base charge \(V\) matters. A count \(O(d_0r_0)\) with no such base term does not follow from the bandwidth used for the rare-cell estimate.

For clarity, take \(2\pi\Delta=d_0/[(1-10/\log V)V]\). The Beurling–Selberg majorant of \([-r,r]\) has mass at most \(2r+1/\Delta\). In the primitive nonprincipal explicit formula its nonoscillating upper term is
\[
               rd_0/\pi+(1-10/\log V)V+O(1+\log X).
\]
This is uniform through the last test radius \(\le16a\) because the real part of the gamma logarithmic derivative is \(\ll\log(3+|t|)\) and the majorant has integrable inverse-square tails outside the enlarged interval. The oscillatory prime coefficients before \(p^{-1/2-it}\) are \(O(1)\), by the transform estimate \(\widehat F(\xi)=\sin(2\pi r\xi)/(\pi\xi)+O(1/\Delta)\). Prime powers cost \(O(1+\log X)\), and replacement by the imprimitive coefficients costs \(O(\sqrt X)\). In logarithmic derivative terms the bounded factor arises after multiplication by \(\log p\). Since \(V_0/\log V_0\gg\sqrt X\), each failed test produces a polynomial of length at most \(e^{2\pi\Delta}\) above \(c_1 V/\log V\). This also holds for the first test because \(r_0d_0=V/\log V\). At the final \(V=\lceil d_0/100\rceil\) all polynomials have bounded length so a good integer exists.

With \(j=\lfloor(1-10/\log V)V\rfloor\), the powered polynomial has length \(\le m(3+T)\) and squared coefficient norm at most \(j!(C\log X)^j\), by prime multiset matching. The hybrid mean square here is \(\ll\phi(m)(1+T)\log(2m(3+T))\) times that norm. Character orthogonality leaves pairs in a residue class, and their off-diagonal integral costs \(2K/|n-n'|\) at length \(K\), whose harmonic sum is \(O((K/m)\log(2K))\). Unit-cell suprema cost powers of \(1+X\) by Sobolev applied to the powered polynomial, also in the real-part parameter for the retained prime-polynomial test. Derivatives cost at most powers of \(\log K\) in coefficient norm. The union over (15) adds only \(O(1+\log\log V)\) tests. Markov and Stirling now bound the bad proportion by
\[
 X^{O(1)}\exp[-V\log V+3V\log\log X+O(V)] .                        \tag{16}
\]
The coefficient 3 includes the prime harmonic sum and the two threshold powers of \(\log V\). The additive bandwidth term in (15) is what permits \(j=V-O(V/\log V)\) at every tested radius.

On a good cell the wide count \(n(a)\ll V\) yields the positive zero kernel \(F(b')=\sum_\gamma b'/((b')^2+(t-\gamma)^2)\ll d_0\) for \(8a\le b'\le1\), by tiling to distance one and the ordinary unit count beyond. Integrating the smoothed logarithmic derivative with \(Z=e^{d_0/(2V)}\) gives reciprocal logarithm \(O(V)\) down to \(b'=8a\) because the zero error before integration is at most \((Z^{-b'}+Z^{-2b'})F(b')/(b'\log Z)\), and \(d_0/\log Z=2V\). The retained prime test bounds its polynomial part. From \(8a\) down to \(\delta\ge V/X'\) the near-zero contribution is at most
\[
 O(V)+\int_{\min(\delta,8a)}^{8a}n(r)\,dr/r
       \le V\log^+(8a/\delta)+O(V).                                 \tag{17}
\]
Indeed for each nearby zero the exact log increment is half the log ratio of the two squared distances plus squared horizontal displacements. Replacing it by the truncated log costs \(O(1)\) per nearby zero. In (17) the excess \(8d_0 r\) integrates to \(O(d_0a)=O(V)\). The exterior zeros contribute \(O(V\sum_{j\ge1}j^{-2}+d_0a^2)\) by intervals of width \(a\) and then unit intervals. The gamma contribution is \(O(d_0a)\). This estimates cumulative counts before charging individual zeros. In particular the term \(10V\log\log V\) is absent. Changing or deleting Euler factors costs \(O(\sqrt X)\) in the logarithm.

Choose the smallest good \(V\) in each cell. Each cell with \(V>V_0\) failed at \(V-1\), with the same bound (16) up to polynomial factors. The square-root-normalized Perron cell price is
\(\exp(V\log(X'/d_0)+O(V+\sqrt X))\), including the endpoint power \(e^{O(V)}\). At horizontal joins the smaller displacement bounds the reciprocal from that line to the adjacent one, and the larger endpoint power costs \(e^{O(V_{\rm large})}\). Since \(\log(X'/d_0)\ge0\), the combined price is bounded by the larger cell's majorant with an increased \(O(V)\) constant. At a small-height join use its uniform reciprocal estimate and charge the larger endpoint power separately. At this transition the adjacent values of the log conductor differ by at most a constant, so the largest admissible displacement parameter is of order the first good-cell threshold. Equivalently, use the sum of the two majorants with doubled \(O(V)\) constants. Half-integer gap smoothing permits polynomial truncation as in AP5. Each outer unit interval contains an ordinate where the local sum of \(\log^+(1/|t-\gamma|)\) is \(O(d_0)\). Indeed its unit-interval mean satisfies this bound by the unit zero count and integrability of the logarithm. GRH and integration of the local logarithmic derivative give \(\log^+|1/L|=O(d_0)\) uniformly on the closing horizontal from \(1/2+1/X'\) to 2. Take the outer height a sufficiently large fixed polynomial above the twist and inverse gap width. Integrating the Perron bump by parts to sufficiently high fixed order then dominates this polynomial reciprocal cost. A twisted denominator on absolute cell \(n\) gives \((1+|n-t|)^{-1}\). Weighted Jensen and convolution against \(d\nu\) give \(O((1+X)^{O(1)}/(1+|n|))\). The atom has the same dyadic majorant. These steps use average prices and retain the entire hard interval.

For \(m\ge N^\kappa\), \(p\log(X'/d_0)=O_\kappa(1)\). Otherwise \(d_0>200V_0\) gives
\[
 p\log(X'/d_0)\le\tfrac12\log X-\alpha\log\log X+O_c(1),
 \qquad \log V\ge\tfrac12\log X+\alpha\log\log X .
\]
Thus (16) times the \(p\)-th power of the good-cell price has exponent at most \((3-2\alpha)V\log\log X+O_c(V+\log X)\). This is negative with a fixed reserve. The first admissible cell, for which there is no bad-event gain, costs \(O(V_0\log X)\) in the logarithm, as do the small-\(d_0\) blocks. There are polynomially many dyadic blocks and integer \(V\)'s in \(X\). This proves (14).

The independent untwisted Möbius interval in the level variable costs \(\sqrt D\exp(O_\eta(S_{5/2+\eta}(X)))\) under RH by Balazard–de Roton. Its deleted Euler factors cost \(e^{O(\sqrt X)}\). Compact twists there use partial summation. In the AP5 assembly use (14) and the smooth-mode \(L^r\) norm \(\ll\sqrt J e^{C\sqrt X}\) for \(r\le c_2\log X\). For \(m\ge N^{1/16}\) use fourth moments before the unlifted right large sieve. For smaller \(m\) use conjugate orders \(1+1/k,k+1\) before the absolute Gauss bound. The log-prime GRH estimate, the gcd product and the divisor-prefix counts are unchanged. For precision, at \(H\asymp\ell,\ e\mid d\mid g,\ F=H/e,\ l\asymp T,\ m\asymp M_0,\ J=M_0 X_1/N\), the coefficient after summing the free level, multiplier and smooth mode costs \(e^{CS_b}T\sqrt J\sqrt{M_0/(g X_1 F)}\le e^{CS_b}/(g^{3/2}\sqrt F)\). The endpoint costs \(N\) up to fixed log powers. The remaining divisor cost is bounded by \(\sum_{g\le G}\tau(g)^3/g\le(1+\log G)^8\). Thus every critical dyad costs \(N\exp(C_*S_b)/\sqrt H\), uniformly on interval endpoints. With \(A>2C_*\), sum the dyads above \(L_{***}=\exp(A S_b(\log N))\). The other replacement rows have fixed power gaps at the displayed tuple. The result is
\[
 |R_{\ge L_{***}}-D^{\rm tr}_{\ge L_{***}}|\ll N e^{-c S_b(\log N)}. \tag{18}
\]
The constants may depend on \(b\). The estimate holds for every \(b>5/2\). [Balazard–de Roton, opening theorem](https://arxiv.org/pdf/0810.3587) · [AP5, §§1–3](../wave22_1plus1_sqrtlog_gamma0_uncond_moment/THEOREMS.md)

## 6. What the modular-group sieve proves

Let \(S_1=R_{SL_2(\mathbb Z)}-D_1^{\rm tr}\) at the cutoff tuple of §5. The trace is the matched weight-zero, fast stationary trace at infinity with both signs of the Bessel transform. The subtraction is the retained arithmetic double-principal row with the unit level selector, taken before the target norm. In the Deshouillers–Iwaniec normalization the level-one spectral part per index pair \(i,j>0\) is
\[
 \sum_f \frac{\mathcal B_\pm(t_f)}{\cosh(\pi t_f)}
       \rho_f(i)^{[\pm]}\rho_f(j)
  +\frac1\pi\int_{\mathbb R}\mathcal B_\pm(r)b_i(r)^{[\pm]}b_j(r)\,dr,\quad
 b_j(r)=j^{ir}\sigma_{-2ir}(j)/\zeta(1+2ir).
\]
Here \([+]\) conjugates, \([-]\) is the identity. Sum the actual packet-dependent tests and exterior weights. There is one cusp. The constant eigenfunction contributes only at index zero.

**Unconditional cuspidal gap.** A direct Rayleigh-quotient proof gives \(\lambda_f\ge3\pi^2/2\). Write \(\mathcal F\) for the standard fundamental domain and \(S=\{|x|\le1/2,\ y\ge\sqrt3/2\}\). A cuspidal eigenfunction has zero horizontal average for every \(y\), so the periodic Poincaré inequality gives
\[
 \int_{\mathcal F}|f|^2\,dx\,dy/y^2
 \le \tfrac43\int_S |f|^2\,dx\,dy
 \le (3\pi^2)^{-1}\int_S|f_x|^2\,dx\,dy
 \le 2(3\pi^2)^{-1}\int_{\mathcal F}|\nabla f|^2\,dx\,dy .
\]
In the last step \(z\mapsto-1/z\) injects \(S\setminus\mathcal F\) into \(\mathcal F\) because \(|z|<1\) and \(|x|/(x^2+y^2)\le1/2\) since \(x^2-2|x|+3/4\ge0\). Conformal invariance preserves the Euclidean Dirichlet integral. Integration by parts gives the quotient, with vanishing cusp boundary term. Thus all nonconstant discrete cuspidal parameters are real. The continuous spectrum starts at \(1/4\). One cannot transplant the geometric strip argument unchanged to higher levels and their multiple cusps.

**Spectral sieve versus target norm.** At level one, for fixed coefficients \(a_n\) supported at \(n\asymp M\), \(T\ge1\), the sum over \(|t_f|\le T\) of \(|\sum a_n\rho_f(n)|^2/\cosh(\pi t_f)\), together with the correspondingly normalized positive continuous measure, is \(\ll_\epsilon(T^2+M^{1+\epsilon})\sum|a_n|^2\). In particular two separated factors of lengths \(M,J\) and a bounded test on this shell cost at most
\[
 \|\mathcal B\|_\infty
 (T^2+M^{1+\epsilon})^{1/2}(T^2+J^{1+\epsilon})^{1/2}
 \|a\|_2\|b\|_2
\]
up to a constant by Cauchy, unconditionally. In (2)'s matched spectral problem the indices include \(|s|\) and \(|h(N-n)/t_0|\), and the tests, cuts, and centering depend on the same \(N\). This inequality by itself gives neither a saving in the sum over targets nor control of the subtracted arithmetic term. Even a unit-norm analysis operator and a single real spectral coordinate can send identical coefficient vectors for all \(N\) to identical outputs. Their target energy is the number of targets times the square of that output. This observation does not contradict the sieve. [Deshouillers–Iwaniec, Theorem 2](https://www.researchwithrutgers.org/en/publications/kloosterman-sums-and-fourier-coefficients-of-cusp-forms/) · [Pascadi, Lemma H and (3.26)–(3.27)](https://arxiv.org/html/2404.04239v3#S3)

**An equivalent smaller arithmetic target bound.** In the completed nonzero speeds, let \(C^\parallel\) be the mean of the left coefficient on units of the reduced modulus \(m\), and \(C^\perp\) its difference from that mean. At each lifted fraction \(x\), write \(D_x\) for the continuous Dirichlet principal approximation to the right prime polynomial \(S(-x)\), and \(E_x=S(-x)-D_x\). Explicitly the principal factor is \(\mu(q_x)/\phi(q_x)\) times the continuous integral of the same smooth right test, with \(q_x\) the reduced denominator. At true level one the arithmetic selector is 1 on every tuple, including tuples with \((hd,r)>1\). Its uncentered double mean is \(D=C^\parallel D_x\) with the original lifts, signs and exterior weights. Only \(D{\bf1}_{m^{16}\le N^5}\) is subtracted.

Put \(r_m=\log_Y M_0,\ \alpha=\log_Y A\) on modulus and free multiplier dyads, absorbing the bounded difference between \(Y\) and \(N\) into \(\epsilon\). At level one, the AI2 table with \(z=0\) gives the following RMS exponents. RMS denotes the square root of the mean over even targets. [AI2, (12)–(14)](../wave15_1plus1_double_principal_cancellation/THEOREMS.md)

| Term | Upper RMS exponent | Part to retain in \(\mathscr B_1\) |
|---|---:|---|
| \(C^\perp E_x\) | \(3/4\) | none |
| \(C^\perp D_x\) | \(1-r_m\) | \(r_m<1/4\) |
| \(C^\parallel E_x\) | \(1-r_m-\alpha/2\) | \(r_m<1/4-\alpha/2\) |
| \(D{\bf1}_{m^{16}>N^5}\) | \(3/2-2r_m-\alpha/2\) | the omitted portion with \(r_m<3/8-\alpha/4\) |

Here \(\mathscr B_1\) sums the indicated parts *with their signs*. The first estimate pairs the normalized nonprincipal coefficient norm with the lifted GRH right prime error, the second uses the continuous endpoint and dual target sieve, and the third uses the left mean against that error. The last bound uses the Ramanujan divisor estimate in the mean at a fixed target. At a split dyad keep its actual \(m\) selector. Smooth separation and the moving endpoint estimates of AI2 are uniform on truncated dyads. The slow-speed subtraction for this fixed level has RMS \(O_\epsilon(Y^{1/2+p_*+\epsilon})\) at \(\ell=1\) by the fixed-level bound in AH4 §4 (in particular it is below \(3/4\)). Matching adds the rapid off-window error. Summing the polylogarithmic number of dyads proves
\[
  E_Y(S_1-\mathscr B_1)\ll_\epsilon Y^{5/2+\epsilon},\qquad
  E_Y(S_1)\ll_\epsilon Y^{5/2+\epsilon}
  \ \Longleftrightarrow\ E_Y(\mathscr B_1)\ll_\epsilon Y^{5/2+\epsilon}.       \tag{19}
\]
The equivalence uses the triangle inequality in each direction, with no orthogonality of the residuals. This is a conditional localization under matching and Dirichlet GRH, alongside the unconditional spectral-side inequalities. It proves the target price on the complementary dyads. In particular all rows with \(r_m\ge21/64\) meet the target since \(\alpha\ge3/16\). On the longest multiplier boxes \(r_m=0\) is allowed. The nonconstant vector vanishes at \(m=1\), but a small fixed \(m>2\) can have a nonzero such vector. At \(m=1,t_0=1\) the target phase is constant, and \(C^\parallel E_x\) is still present. At \(\alpha=3/16,\ r_m\) just above \(5/16\), the last envelope approaches \(25/32>3/4\). Those exponents measure the remaining gap in the upper estimate. Establishing the right inequality of (19), or an independent target-aspect estimate bypassing it, remains open here. [AH4, §§3–5](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md)

There are quantitative bounds before the last three residuals are settled. Write \(B_1,B_2,B_3\) for their signed sums in table order. The bounds on \(S_1,\ S_1-B_1,\ S_1-B_1-B_2\) are respectively
\[
        E_Y(S_1)\ll_\epsilon Y^{3+\epsilon},\qquad
        E_Y(S_1-B_1)\ll_\epsilon Y^{45/16+\epsilon},\qquad
        E_Y(S_1-B_1-B_2)\ll_\epsilon Y^{41/16+\epsilon}.
\]
Indeed \(r_m\ge0,\ \alpha\ge3/16\), and the omitted double mean has \(r_m\ge5/16-O(1/\log Y)\). The three RMS ceilings are \(1,29/32,25/32\). Moreover \(B_3\) can use the continuous free-prime integral \(\Pi\) in place of \(D\). The discrete-prime replacement error on the omitted dyads has pointwise exponent at most \(1-r_m\le11/16+O(1/\log Y)\) by AI2 (12b). This gives an explicit residual involving a signed Möbius sum and an elementary integral. All these bounds use the matching and zero hypotheses of (19). [AI2, (12a)–(13)](../wave15_1plus1_double_principal_cancellation/THEOREMS.md) · [Formal exponent comparisons](../../lean/ModularGroupAndUndisplacedMoment1Plus1/ModularGroupAndUndisplacedMoment1Plus1/Projection.lean)

**Pointwise two-tier reduction.** For \(B=\lceil L_{***}(N)\rceil\), let \(S_{2:B}\) be the sum of \(R_{\Gamma_0(\ell)}-D_\ell^{\rm tr}\) over \(2\le\ell<B\), including oldforms. The true level satisfies \(\ell\mid l(d,m)\) where \(l=r/m\). On retained tuples \(l>1\), so \(\sum_{\ell\mid l(d,m)}\mu(\ell)=0\) exactly. At the same targets,
\[
       R_1^{\rm outer}=S_1+S_{2:B}+(R_{\ge B}-D^{\rm tr}_{\ge B}).
\]
The physical count \(R_\Lambda=\sum_{j+n=N}w(j/N)w(n/N)\Lambda(j)\Lambda(n)\) equals \(M+R_1^{\rm outer}+o(M)\) in the matched ledger on Dirichlet GRH, with \(M=\mathfrak S(N)N\int w(y)w(1-y)dy\gg_w N\) on even targets. Fix \(0<\xi<1\). Supply at each sufficiently large even target a real allowance \(a_N\) satisfying
\[
           S_1(N)\ge-a_N,\qquad
           S_{2:B}(N)\ge-(1-\xi)M(N)+a_N .
\]
By (18) the count is at least \((\xi-o(1))M\). The total weight with a proper prime power at either endpoint is \(\le2\|w\|_\infty^2\sqrt N\log^2 N\). For each prime base \(p\le\sqrt N\) its proper exponents carry total log weight \(\le\log N\), and each has a unique partner. Strict excess gives, for each such sufficiently large even \(N\),
\[
            \exists p_1,p_2\in\mathbb N,\quad
          {\rm Prime}(p_1)\ \land\ {\rm Prime}(p_2)\ \land\ p_1+p_2=N .
\]
Even if the desired standalone moment held, a fixed linear singleton allowance would be guaranteed by it only outside \(O_\epsilon(Y^{1/2+\epsilon})\) targets per block. The all-target implication retains both pointwise margins. [Formal two-tier theorem](../../lean/ModularGroupAndUndisplacedMoment1Plus1/ModularGroupAndUndisplacedMoment1Plus1/TwoTier.lean)

## 7. Reproduction and proof scope

The [deterministic verifier](modular_undisplaced_lab.py) uses Python's standard library and compares the recomputed data byte for byte with the [recorded certificates](results.json). It checks 1,120 exact flat-prefix comparisons, 156 complete even-period means, 288 local valuation expansions, 18 finite Gauss norms, 5,984 integer difference identities, and 4,059 singleton cutoff tests. It checks both Fourier projections of (12) and the three separate bounds preceding the two-tier reduction. At \(z=2^{20}\) it constructs the primorial with 82,025 distinct prime factors. Here \(X=1{,}510{,}928\), the squarefree-subset bound is \(2^{80}\), and the uniform rounded exponent in (13) is positive. These are finite checks.

The [Lean package](../../lean/ModularGroupAndUndisplacedMoment1Plus1/ModularGroupAndUndisplacedMoment1Plus1.lean) proves the explicit primorial inequality, its eventual domination of every fixed log power, its ordered-field interpretation for positive inverse square roots, the local algebra, the projected frequency collision, the finite energy comparison, and the conditional pointwise two-tier implication. Its natural-number primality predicate has the usual divisor definition. The all-large-even conclusion supplies two such primes with their sum equal to the given target. The contour arguments, the zero and prime estimates, the spectral inequality and the physical analytic bounds in §§1–6 are manuscript arguments. The pointwise margins remain hypotheses of the Lean theorem.

Run the first command from this manuscript's directory and the last three from the Lean package directory.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 modular_undisplaced_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh ModularGroupAndUndisplacedMoment1Plus1
~~~

Lean 4.36.0 built the package. Its manifest contains zero external packages. The [axiom audit](../../lean/ModularGroupAndUndisplacedMoment1Plus1/VerifyAxioms.lean) covered 36 package modules, 1,558 declarations and 1,063 theorem declarations. The transitive whitelist consists of \(\mathtt{propext}\), \(\mathtt{Classical.choice}\) and \(\mathtt{Quot.sound}\). Fresh kernel replay exited successfully in 65.73 seconds. Maximum resident memory was 387,428 KiB, and the scope's recorded peak charge was 97,153,024 bytes.
