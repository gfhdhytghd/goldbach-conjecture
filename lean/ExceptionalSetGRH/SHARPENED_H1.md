# Track K — an all-cutoff Goldbach exceptional-set bound

**Theorem.** Let \(E_{\mathbb P}(X)\) count the even integers in \([4,X]\) with no representation as a sum of two primes. Under Dirichlet GRH, including the conductor-one case, and the published verification through \(Y_*=4\cdot10^{18}\),
\[
 \boxed{E_{\mathbb P}(X)\le \frac{4859}{1000}\sqrt X(\log X)^3
        \quad\text{for every real }X\ge4.}
\]
All logarithms are natural. The segment constant is \(0.8502741\). The all-cutoff constant improves the Track H1 value \(2\,183\,995\) by a factor greater than \(449\,000\). For the selected window, \(\alpha=1600/1089\) uniquely minimizes the unrounded bound over all geometric ratios. Joint optimality over all windows remains open. [Track H1, §§1–5a](../../tracks/wave2_explicit_grh_bounds/THEOREMS.md) · [Oliveira e Silva, Herzog and Pardi](https://sweet.ua.pt/tos/bib/4.12.html)

The largest reduction comes from using the positive Poisson kernel in the explicit formula directly, then using narrower core arcs than the rational approximations used outside them. The squared-error budget on the core is only \(0.0636549^2\), against \(0.4898509^2\) outside. Keeping the two contributions separate lets the final mean-square factor stay close to \(\int w^2\).

## 1. The window and the segment

Work at real \(Y>Y_*\). Set \(L=\log Y,\ L_*=\log Y_*\), and \(e(t)=\exp(2\pi i t)\). One weight covers \(\rho^2Y<k\le Y\). The parameter values are

| Quantity | Exact value | Use |
|---|---:|---|
| \(\rho,\alpha\) | \(33/40,\ 1600/1089\) | \(Y/\alpha=\rho^2Y\) |
| \(a,b\) | \(31/80,\ 1449/3200\) | plateau |
| \(r\) | \(129/400\) | width of each linear ramp |
| \(h,u\) | \(1/100,\ 2/125\) | denominator cutoff and arc radius |
| \(\sigma\) | \(3/2\) | line in the logarithmic derivative |
| \(c,p_0\) | \(289357/640000,\ 467337/1280000\) | logarithmic centre and phase pivot |

Put \(x_0=a-r,\ x_1=b+r\). The trapezoid \(w\) is zero off \([x_0,x_1]\), equals one on \([a,b]\), and interpolates linearly on the ramps. With \(f(x)=w(x/Y)\),
\[
 \ell_1=\int w=b-a+r,\qquad m=\int w^2=b-a+2r/3=897/3200,\qquad
 \|f\|_2^2=mY.
\]
Define \(S(t)=\sum_n\Lambda(n)f(n)e(nt)\) and \(V(\beta)=\int f(x)e(\beta x)\,dx\). Integration by parts gives \(|V(\beta)|\le1/(\pi|\beta|)\), since the variation of \(w\) is 2.

For the convolution lower bound, write \(w\) as the indicator of \([a-r/2,b+r/2]\) convolved with the uniform probability density on \([-r/2,r/2]\). If \(Z\) is the sum of two such independent uniforms, then \((w*w)(t)=\mathbb E(\ell_1-|t-a-b-Z|)_+\). This convolution decreases with distance from \(a+b\). Indeed, the triangular functions being convolved are mixtures of centred interval indicators, and interval intersection lengths decrease with distance. Both segment endpoints are at distance \(d=(1-\rho^2)/2\) from \(a+b\). Integrating the triangular density \((r-|z|)_+/r^2\), with \(0\le d\le\ell_1\), gives the exact minimum
\[
 \ell=\ell_1-d-\frac{(r-d)_+^3}{3r^2}
       +\frac{(r-\ell_1+d)_+^3+(r-\ell_1-d)_+^3}{6r^2}
     =\frac{2204753603}{10224230400}.
 \tag{1}
\]
Thus \((f*f)(k)\ge \ell Y\) throughout the segment, including its upper endpoint.

## 2. A Mellin bound from the Poisson kernel

Let \(\chi\) be primitive of conductor \(d_\chi\), of parity \(\epsilon\), and let \(\delta_\chi=1\) for conductor one and zero otherwise. Write \(\eta=\sigma-1/2=1\). Under GRH the zeros are \(1/2+i\gamma\), with multiplicity. The real part of the logarithmic derivative of the completed function gives
\[
 Z(t)=\sum_\gamma\frac{\eta}{\eta^2+(t-\gamma)^2}
 =\delta_\chi\Re\!\left(\frac1s+\frac1{s-1}\right)
    +\tfrac12\log(d_\chi/\pi)+\tfrac12\Re\psi((s+\epsilon)/2)
    +\Re(L'/L)(s,\chi),\qquad s=\sigma+it .
 \tag{2}
\]
Track H1 §2 derives this identity for complex as well as real characters. Its untruncated explicit formula applies to our trapezoid by convolution with a smooth approximate identity. For fixed \(Y,\beta\), the supports stay in a compact subinterval of \((1,\infty)\). Two integrations by parts in log coordinates give a uniform \(O_{Y,\beta}((1+|\gamma|)^{-2})\) bound, since the second distributional derivatives have uniformly bounded total variation. The unit-interval zero count in H1 (2) gives summable domination. The prime sums converge term by term and the trivial-zero sums converge geometrically. Their combined remainder after the conductor-one cancellation is at most \(\int_{x_0Y}^Y dx/(x-1)\le 2\log128<32\). [Track H1, equations (1)–(3)](../../tracks/wave2_explicit_grh_bounds/THEOREMS.md)

Here is an elementary bound for the gamma term. For \(z=x+iv,\ x\ge1/2\), apply the trapezoid rule to \(1/(z+t)\) on each unit interval. Its error in absolute value is at most \(1/8\) times the integral of the absolute second derivative, by the kernel \(t(1-t)/2\) on \([0,1]\). Taking the limit in the digamma series gives
\[
 \left|\psi(z)-\log z+\frac1{2z}\right|
 \le\tfrac14\int_0^\infty |z+t|^{-3}dt
 =\frac1{4|z|(|z|+x)}\le\frac1{4|z|^2}.
\]
Since \(\Re(1/(2z))=x/(2|z|^2)\), this yields \(\Re\psi(z)\le\log|z|\). [Digamma series, DLMF 5.7.6](https://dlmf.nist.gov/5.7.E6)

The Euler product gives \(|L'/L(\sigma+it,\chi)|\le-\zeta'(\sigma)/\zeta(\sigma)\le J=1.5176338\). To certify the last inequality, sum \(\log n/n^{3/2}\) and \(n^{-3/2}\) through 16. Add \((2\log16+4)/4\) to the numerator and \(2/\sqrt{17}\) to the denominator. The integral comparisons have the required directions because the two tails decrease.

Put \(v=\log(z/c)\), where now \(z=x/Y\). Define
\[
 F(v)=\sqrt z\,w(z)e(\beta Y z),\quad
 G(t)=\int F(v)e^{itv}dv,\quad R(v)=e^{\eta|v|},\quad
 \tau=2\pi\beta Yp_0 .
\]
The critical-line Mellin transform has modulus \(\sqrt Y|G(\gamma)|\). Let \(\widetilde G\) be the same Fourier transform of \(R(v)F(v)e^{-i\tau v}\). The normalized Poisson kernel \(\eta/(\pi(\eta^2+t^2))\) has Fourier multiplier \(e^{-\eta|v|}\), as follows by Fourier inversion of the elementary integral of \(e^{-\eta|v|}\). Therefore
\[
 \sum_\gamma |G(\gamma)|
 \le \frac1\pi\int_\mathbb R Z(t)\,|\widetilde G(t+\tau)|\,dt .
 \tag{3}
\]
The exchange after taking absolute values uses Tonelli. The bound below proves finiteness.

Here \(R^2=(c/z)^2\) on the left of \(c\) and \(R^2=(z/c)^2\) on the right. The three integrals required for Plancherel are
\[
 \int R^2w^2\,dz\le I_0,\quad
 \int R^2(sw+zw')^2\,dz\le I_1,\quad
 \int R^2(z-p_0)^2w^2\,dz\le I_2,
 \tag{4}
\]
where \(s=1-\sigma\) on the left and \(s=\sigma\) on the right. The rational upper bounds are \(I_0=0.5117945,\ I_1=1.7531828,\ I_2=0.0105017\). Split at \(x_0,a,c,b,x_1\). Each integral is a sum of monomial integrals, with \(\log(v/u)\) for exponent \(-1\). Both programs integrate the squared affine amplitudes with signed coefficients and outward log bounds. In the derivative of the complex amplitude the real amplitude derivative and the imaginary phase derivative are orthogonal. Continuity at the corners gives the ordinary weak first derivative with no point masses.

Choose \(b_1=1.8508269,\ b_2=0.9000423\). Their squares dominate \(I_1/I_0\) and \(4\pi^2I_2/I_0\), respectively. With \(B^2=b_1^2+b_2^2(\beta Y)^2\), the \(2\pi\)-normalized Plancherel identity gives
\[
 \int(1+t^2/B^2)|\widetilde G(t)|^2dt\le4\pi I_0,\qquad P_s=4I_0/\pi_- .
 \tag{5}
\]

## 3. Rational approximations and the two amplitude bounds

Set \(T=\lfloor h\sqrt Y\rfloor\). For each reduced \(a'/q,\ q\le T\), take the core \(|\beta|\le u/(q\sqrt Y)\). Distinct cores have disjoint interiors since \(2hu<1\). Put \(H(a'/q+\beta)=\mu(q)V(\beta)/\varphi(q)\) there and set \(H=0\) outside. On a core \(qB\le Q_c\sqrt Y\), where \(Q_c=0.0234508\).

At every circle point \(\xi\), consider the planar lattice
\[
 (b_1 q,\ b_2 Y(q\xi-a')),\qquad q,a'\in\mathbb Z .
\]
For determinant \(\Delta\) its shortest length \(l\) satisfies \(l^2\le2\Delta/\sqrt3\). Indeed a shortest vector is primitive, hence extends to a basis by Bézout. Subtract an integer multiple of it from the second vector to make the parallel component at most \(l/2\). The perpendicular component has magnitude at least \(\sqrt3\,l/2\). Taking the determinant proves the inequality. In our lattice \(\Delta=b_1b_2Y\). Since \(Q^4\ge4b_1^2b_2^2/3\), \(Q=1.3869125\), and \(Q<b_2\sqrt{Y_*}\), a shortest vector has \(q\ne0\). Change its sign to take \(q>0\). Thus \((q,a')=1,\ qB\le Q\sqrt Y,\ q\le(Q/b_1)\sqrt Y\le\sqrt Y\). On a core use the core's own rational. Outside use the lattice rational, which can have \(q>T\).

To bound (2), set
\[
 K=\max\{1,\ Q(1+\max((\sigma+1)/b_1,2\pi_+p_0/b_2)),
                 \ Q_c+(\sigma+1)h+2\pi_+p_0u\}.
\]
If \(t=Bv-\tau\), then
\[
 q\sqrt{(\sigma+\epsilon)^2+t^2}\le K\sqrt Y\,\max(1,|v|).
\]
Indeed the triangle inequality first removes \(Bv\). For the lattice rational the remaining norm is bounded by \(qB\max((\sigma+1)/b_1,2\pi_+p_0/b_2)\). The defining core inequalities give the third entry of \(K\).

For the conductor-one pole and \(|t|\ge16\), its real part is at most \((2\sigma-1)/256\le3/256\). For conductor one and \(|t|<16\), its real part plus \(\frac12\log\sqrt{(\sigma+\epsilon)^2+t^2}\) is at most \(1/\sigma+1/(\sigma-1)+\frac12\log19<L_*/4\). Using \(d_\chi\le q\), \(\ell_0=42.83<L_*\) and \(\frac12\log(2\pi)>0.918\), put
\[
 j_0=\tfrac14+(J+3/256-0.918+\tfrac12\overline{\log K})/\ell_0,\qquad
 j_1=1/(2\ell_0).
\]
Here \(\overline{\log K}\) denotes the computed upper endpoint for \(\log K\), and \(K\ge1\). Equations (2)–(3) use \(Z(Bv-\tau)\le L(j_0+j_1\log^+|v|)\). With \(\pi_-=3.14159,\ \pi_+=3.14160\), set
\[
 P_z=\pi_+j_0^2+4j_0j_1+4j_1^2.
\]
This bounds the integral of \((j_0+j_1\log^+|v|)^2/(1+v^2)\). For the tail terms use \(\int_1^\infty (\log v)^j v^{-2}dv=j!\) for \(j=1,2\). Weighted Cauchy–Schwarz in (3) now gives \(\sum_\gamma|G(\gamma)|\le L\sqrt{P_sP_zB}\).

In the character expansion of \(e(a'n/q)\) on the units, the absolute coefficients sum to at most \(\sqrt{\varphi(q)}\). The principal coefficient is \(\mu(q)/\varphi(q)\). Removing the imprimitive Euler factors and adding back nonunits costs at most \(2L^2\) each before their respective coefficient factors, since \(\omega(q)L\le L^2/\log2\). Including the trivial-zero remainder, the normalized error beyond the zero sum is at most
\[
 \frac{\sqrt q(32+2L^2)+2L^2}{Y^{3/4}L}
 \le\frac{32+4L^2}{\sqrt Y L}\le10^{-6}.
\]
All decreasing endpoint estimates here use \(L\ge L_*>42.83\) and \(L_*<43\).

One more term occurs outside the cores. For \(q\le T\), \(|\beta|>u/(q\sqrt Y)\) gives \(|V|/\varphi(q)\le\sqrt Y(q/\varphi(q))/(\pi u)\). For \(q>T\), \(q>h\sqrt Y\) gives the bound \(\sqrt Y(q/\varphi(q))\ell_1/h\). For \(q\ge2\) with \(k\) distinct prime factors, order them increasingly. The first is at least 2 and the \(i\)-th is at least \(2i-1\) for \(i\ge2\). Since \(((2i-1)/(2i-2))^2\le(2i-1)/(2i-3)\),
\[
 (q/\varphi(q))^2\le4(2k-1)\le8\log q/\log2.
\]
Consequently \((q/\varphi(q))/L\le0.38\) for \(q\le\sqrt Y\), including \(q=1\) separately. Write
\[
 e_c=10^{-6},\qquad e_o=e_c+\frac{0.38}{44721}
              \max\{1/(\pi_-u),\ell_1/h\}.
\]
The integer 44721 is below \(Y_*^{1/4}\). We have proved the two bounds for \(|S-H|/(Y^{3/4}L)\),
\[
 U_c=0.0636549\ \text{on the core},\qquad U=0.4898509\ \text{outside}.
 \tag{6}
\]
The certificate checks \(P_sP_zQ_c\le(U_c-e_c)^2\) and \(P_sP_zQ\le(U-e_o)^2\), with both right-hand bases positive.

## 4. The squarefree sum and the energy

For \(x\ge32^4\) we use the elementary estimate
\[
 \sum_{q\le x}\frac{\mu^2(q)}{\varphi(q)}\le\log x+3. \tag{7}
\]
Convolve \(n\mapsto1/n\) with a multiplicative function \(v\) with local values \(v(p)=1/[p(p-1)]\), \(v(p^2)=-v(p)\), and \(v(p^j)=0\) for \(j>2\). The resulting Euler factors are exactly those of \(\mu^2/\varphi\). Furthermore
\[
 \sum v(d)=1,\quad \sum v(d)\log d=-\sum_p\frac{\log p}{p(p-1)},\quad
 \sum |v(d)|d^{1/4}=\prod_p\left(1+\frac{p^{1/4}+p^{1/2}}{p(p-1)}\right)<16.
\]
For the last inequality the factors at 2 and 3 are at most 2.31 and 1.52. For \(p\ge5\) the increment is at most \(\frac52p^{-3/2}\). The sum over all odd integers from 5 is at most \(1/\sqrt3\), by integration from 3 with density \(1/2\). The remaining product is below \(\exp(1.45)<9/2\). This also justifies differentiating the absolutely convergent product near zero. For the logarithmic sum use the first two primes and, from 5, integrate the decreasing function \(\log t/t^2\) over the odd-integer majorant. This gives
\[
 \sum_p\frac{\log p}{p(p-1)}
 \le \tfrac12\log2+\tfrac16\log3+\tfrac5{24}(\log3+1)<1 .
\]
For \(t\ge1\), harmonic-sum integral comparison gives
\(\log n\le H_n-\gamma_{\rm E}\le\log(n+1)\), \(n=\lfloor t\rfloor\). Thus \(|H_{\lfloor t\rfloor}-\log t-\gamma_{\rm E}|\le2t^{-1/4}\). For \(0<t<1\), the same bound follows from \(0\le\gamma_{\rm E}\le1\) and \(\sup_{v\ge0}v e^{-v/4}=4/e<2\). Apply this approximation to \(H_{\lfloor x/d\rfloor}\) for **all** \(d\), including \(d>x\). The error in the convolution is at most \(32x^{-1/4}\le1\), proving (7).

The unweighted real-line transform has \(\int|V|^2=mY\). Using disjoint cores, (7), \(T\ge32^4\) and \(e^3h<1\) gives \(\|H\|_2^2/(YL)\le m/2\). For \(S\), Parseval and \(\Lambda(n)^2\le L\Lambda(n)\) reduce the bound to integration of \(w(x/Y)^2\) against \(d\psi(x)\). Its total variation is 2. Throughout the support \(x\ge73.2\). Schoenfeld's RH estimate \(|\psi(x)-x|\le\sqrt x\log^2 x/(8\pi)\) and partial summation give \(\|S\|_2^2/(YL)\le m+L^2/(4\pi\sqrt Y)\le m+10^{-6}\). [Schoenfeld, Theorem 10](https://doi.org/10.1090/S0025-5718-1976-0457374-X)

Let \(A\) be the outside squared norm of \(S\) divided by \(YL\), and \(p,q\) the core norms of \(S,H\) divided by \(\sqrt{YL}\). Bessel and (6) bound the sum of squared differences of Fourier coefficients, divided by \(Y^2\sqrt Y L^3\), by
\[
 U^2 A + U_c^2(p+q)^2
 \le U^2(A+p^2)+\frac{U^2 U_c^2}{U^2-U_c^2}\,q^2
 \le U^2M,\qquad M=0.2827209. \tag{8}
\]
The middle inequality is the square \(((U^2-U_c^2)p-U_c^2q)^2\ge0\), after multiplication by \(U^2-U_c^2>0\). The last step uses \(A+p^2\le m+10^{-6}\) and \(q^2\le m/2\).

## 5. The Fourier gap

For even \(k\) put \(A_q=\mu^2(q)c_q(k)/\varphi(q)^2\), where \(c_q\) is the Ramanujan sum, and \(\mathfrak S=\sum_q A_q\). The usual local factors (H1 §4) give
\[
 \mathfrak S\ge 2\prod_{p>2}(1-(p-1)^{-2})\ge 1.316,\qquad
 \sum_q q^{3/4}|A_q|\le60\, k^{1/16}\mathfrak S . \tag{9}
\]
For the lower product, multiply the odd-prime factors through 127. The remaining product is at least \(1-1/252\) by \(\sum_{j\ge64}(2j)^{-2}\le1/252\).

For the moment, divide each Euler factor by the corresponding factor of \(\mathfrak S\). If \(p\mid k\), reserve \(p^{1/16}\) from \(k^{1/16}\). The remaining factor is
\([1+(p^{3/4}-1)/p]/p^{1/16}\). If \(p\nmid k\), the factor is \(1+(p^{3/4}+1)/(p(p-2))\). At 2 use only the first alternative. Multiply the larger allowed factors through 127. Above 127 the divisor factor is at most one because \(p^{1/4}>3\) and \((4/3)^{16}<128\). The nondivisor increment is bounded by \(1.1p^{-5/4}\). Its sum over odd integers from 129 is at most \(2.2/127^{1/4}<11/15\). The remaining product is below \(\exp(11/15)<9/4\). The finite product times \(9/4\) is below 60, as verified with integer fourth and sixteenth root brackets. This argument proves absolute convergence as well.

Set \(h_-=h-1/(2\cdot10^9)\), so \(h_-\sqrt Y\le T\le h\sqrt Y\). The relative truncation error from \(q>T\) is at most
\[
 60Y_*^{-5/16}/h_-^{3/4}\le t_0=0.0029175 .
\]
In extending the Fourier integral for \(H^2\), first sum over the reduced numerators. The integral multiplying \(c_q(k)\) is independent of the numerator. Its omitted tails have total absolute value at most \(2q\sqrt Y/(\pi^2u)\). Since \(q\le T^{1/4}q^{3/4}\) for \(q\le T\), (9) bounds the extension error by \(Y\mathfrak S\,a_0\), with
\[
 a_0\ge \frac{2\cdot60\,h^{1/4}Y_*^{-5/16}}{\pi_-^2u},\qquad a_0=0.0003696 .
\]
Fourier inversion of \(V^2\), (1) and positivity of \(1-t_0\) give
\[
 \Re\widehat{H^2}(k)/Y
 \ge \mathfrak S\,[\ell(1-t_0)-a_0]\ge1.316[\ell(1-t_0)-a_0].
\]
The bracket is positive. At an exceptional even \(k\), at least one addend in each nonzero term of \(\widehat{S^2}(k)\) is a proper prime power. There are at most \(\sqrt Y+(L/\log2)Y^{1/3}\le2\sqrt Y\) such powers. The last inequality follows at \(Y_*\) and then by monotonicity of \(e^{L/6}/L\). Count both possible positions and bound each weight by \(L^2\). Thus
\[
 0\le\widehat{S^2}(k)/Y\le 4L^2/\sqrt Y\le D=0.000003698.
\]
The normalized gap at every exceptional frequency is at least \(g=0.2824642\).

## 6. From one segment to all real cutoffs

Each exceptional \(k\) contributes at least \(g^2\) to the sum of squared differences of the normalized coefficients. Equations (8)–(9) give
\[
 E_{\mathbb P}(Y)-E_{\mathbb P}(\rho^2Y)
 \le C_{\rm seg}\sqrt Y L^3,\qquad U^2M\le C_{\rm seg}g^2,\quad C_{\rm seg}=0.8502741.
\]
Descend from \(X\) to \(\rho^2X,\rho^4X,\ldots\), stopping at the first cutoff at most \(Y_*\). The finite verification covers that cutoff and every smaller one. On the remaining blocks \((\log Y)^3\le(\log X)^3\) and the square roots decrease by the factor \(\rho\). The certificate checks \(C_{\rm seg}\le(4859/1000)(1-\rho)\). This proves the stated theorem, including \(4\le X\le Y_*\).

In Lean, K1 sums \((\Re H-\Re S)^2+(\Im H-\Im S)^2\) over a finite frequency list. Its exceptional subset is a Boolean filter. K2 proves the descent by induction on an integer upper bound for \((X-Y_*)/((1-\rho^2)Y_*)\). It uses the monotonicity of a counting function to infer the entire base interval from \(E(Y_*)=0\). The exceptional predicate in K3 explicitly quantifies over both prime addends. Floor endpoints give the exact block count. No geometric-grid restriction on \(X\) is needed.

### Optimal geometric ratio for this window

Hold \(a,b,r,h,u,\sigma,c,p_0\) fixed. Write \(A=w*w\) and temporarily vary \(\lambda=\alpha^{-1/2}\) over \((0,1)\). For \(\lambda\ge\rho\), the right endpoint \(t=1\) gives the minimum of \(A\) on \([\lambda^2,1]\). The gap is constant in this range and \(1/(1-\lambda)\) increases strictly. For \(\lambda<\rho\), the minimum occurs at the left endpoint. The available gap there is \(g(\lambda)=sA(\lambda^2)-d_0\), with \(s=1.316(1-t_0)>0\) and \(d_0=1.316a_0+D>0\). On the feasible range \(g(\lambda)>0\), it suffices to show
\[
 4\lambda(1-\lambda)A'(\lambda^2)-A(\lambda^2)\ge0 .
 \tag{10}
\]
Indeed the derivative of \((1-\lambda)g(\lambda)^2\) then exceeds zero. Its unique maximum gives the minimum of the continuous bound \(U^2M/[(1-\lambda)g(\lambda)^2]\).

Use the knots \((z_i,s_i)=(x_0,1),(a,-1),(b,-1),(x_1,1)\). Convolving the integrated steps gives
\[
 A(t)=\frac1{6r^2}\sum_{i,j}s_i s_j(t-z_i-z_j)_+^3,\qquad
 A'(t)=\frac1{2r^2}\sum_{i,j}s_i s_j(t-z_i-z_j)_+^2.
\]
There is no positive gap below \(2x_0\) in the variable \(t\). For \(2x_0\le\lambda^2\le(2/3)^2\le x_0+a\), only the first knot pair contributes. Then (10) follows from \(12\lambda(1-\lambda)\ge\lambda^2\), since \(\rho<12/13\). Divide \([2/3,\rho]\) into eight equal rational cells \([l,h']\). For a lower bound on \(A'\), evaluate the positive terms at \(l^2\) and the negative terms at \((h')^2\). Reverse the endpoints for an upper bound on \(A\). Every cell has \(A'_{\rm lo}>0\) and \(4l(1-h')A'_{\rm lo}-A_{\rm hi}>1/16\). Both implementations check these inequalities. This proves the asserted optimal ratio at the fixed window, before the final decimal rounding.

## 7. Certificate and verification boundary

The rational bounds for the elementary functions use these convergent series.

- Machin's identity gives \(\pi=16\arctan(1/5)-4\arctan(1/239)\). The tangent addition formula gives \(\tan(4\arctan(1/5))=120/119\) and \(\tan(4\arctan(1/5)-\arctan(1/239))=1\), with the angle in \((0,\pi/2)\). Consecutive alternating sums enclose each arctangent.
- For \(x\ge1\), remove a power of 2 to leave \(1\le v\le2\). For \(t=(v-1)/(v+1)\), \(0\le t\le1/3\), the first 12 terms of \(2\sum_{j\ge0}t^{2j+1}/(2j+1)\) give a lower bound for \(\log v\). The remaining sum is at most \(2t^{25}/[25(1-t^2)]\). The same enclosure applies to the removed copies of \(\log2\). Round the resulting endpoints outwards.
- The first 16 exponential terms at \(0\le x\le3\) leave a positive tail at most \(x^{16}/[16!(1-x/17)]\). Negative cutoff exponentials use integer powers directly, including \(e^{-L_*/2}=1/(2\cdot10^9)\). Every nonintegral root used for certification is bounded by raising rationals to an integer power.

The kernel proves the enclosures for every later partial sum and for their limits in an ordered field. The elementary identification of those limits with Machin’s formula, the dyadically reduced logarithm and the exponential gives the stated real-function interpretation. The kernel also checks the rational quadratures, finite prime tables, elementary-function endpoints, the two Poisson budgets, the singular-series estimates, and the final arithmetic using ordinary kernel reduction. The ordered-field proofs of K1, K2 and the assembly are independent of floating point. The optional NumPy coordinate search varies the segment ratio, plateau, ramp, arc parameters, Mellin line, centre and phase pivot. Its output is exploratory. Python recomputes the selected witness using exact fractions and analytic monomial integrals.

**Formal interface.** Pure Lean Std supplies ordered-field algebra. The type `RealScale` supplies floor, square root and natural log with the elementary laws used by the descent. `ExplicitCircleInputs` supplies the published finite result and a `CircleBlock` at each \(Y>Y_*\). Its fields specify the Poisson and lattice estimates before numerical rounding, the Bessel and Plancherel estimates, and the separate terms in the exceptional Fourier gap from §§2–5. For example, the outside zero bound is supplied in eighth-power form. The kernel converts its raw monomial quadratures and lattice factors to \(P_sP_zQ\) and then to \(U\). GRH, the analytic identities and the published finite computation enter through that interface. The Lean conclusion contains the actual counting function and the literal factor \(4859/1000\).

Run from this package directory with Lean 4.36.0.

```sh
python3 -B optimize_h1.py --check
export PATH="$HOME/.elan/bin:$PATH"
lake build
lake env lean ExceptionalSetGRH/VerifyAxioms.lean
```

The axiom audit reports only `propext`, `Classical.choice` and `Quot.sound`. Exact endpoints, the parameter record and the finite checks are in [results.json](results.json). The Lean entry point is [ExplicitConstantCert.lean](ExceptionalSetGRH/ExplicitConstantCert.lean).

A separate kernel replay succeeded for each of the ten modules below the library root, using one `lake env leanchecker ExceptionalSetGRH.ModuleName` invocation per module. A single replay of the entire module prefix exited with status 139 on this installation. The ordinary cold Lake build and the explicit axiom audit both passed.
