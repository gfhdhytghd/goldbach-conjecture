# The Li–Liu operator in physical space and a finite spectral certificate at 32,768

## Results and conventions

For the operator and scale of Li and Liu, a compactly supported, integer-valued step function at $N=32768$ satisfies
$$
 1.093483788\le
 \frac{\langle T_N U_H\psi,U_H\psi\rangle}{\delta_N\|U_H\psi\|^2}
 \le 1.109708702 .
$$
Consequently, assuming $\mathrm{GRH}(32768)$, the *original* determinant has a real zero in $(0,0.3)$ and its reflected zero in $(0.7,1)$. A second certificate at $33646$ uses six nonzero steps, all below $4N$, and places the roots in $(0,1/4)$ and $(3/4,1)$. The enclosures refer to the stated vector in each case. They give lower bounds on the full norm. Section 3 gives the vectors, directed arithmetic and independent small-certificate checks.

The physical kernel vanishes on the **open** triangle $x+y<N$. The half-interval $0<x\le N/2$ gives a zero compression. Its vectors need not belong to the nullspace. Section 2 gives an open rectangle on which the kernel is strictly positive with $x<1$. Section 4 proves
$$
 \|\mathbf D_N\|_{\rm op}\asymp \log N,\qquad
 \|\mathbf D_N\|_{\rm HS}\asymp (\log N)^{3/2},\qquad
 \|\mathbf K_N\|_{\rm op}\ll\log N,\qquad
 \|\mathbf K_N\|_{\rm HS}\ll(\log N)^{3/2}.
$$
The two component estimates are unconditional. The bound for the full residual under GRH alone is still limited here by the odd-character component. Section 5 proves a per-modulus centered-prime implication and a GRH dyadic second-moment bound with log exponent **3**.

We use $L=\log N$, $\alpha=1/L$, $\beta=1/8$, $\sigma_*=1/9$, $N>e^{10}$ even, and
$$
 \mathfrak S(h)=2C_2\prod_{p\mid h,\ p>2}\frac{p-1}{p-2},\quad
 C_2=\prod_{p>2}\left(1-\frac1{(p-1)^2}\right),\quad
 \delta_N^2=\mathfrak S(N)L^3/N.
$$
The Hardy inner product is linear in its first argument. Both boundary lines carry positive arc length, with $\langle h,g\rangle=\int_{\Gamma_N} h(s)\overline{g(s)}\,|ds|$. There is no normalization factor in this integral. Bold letters denote operators. $P_N^{\rm Eul}(w)$ below is a scalar Euler product. GRH here only concerns the primitive Dirichlet characters of conductors dividing the target unless a target average is stated. Alpöge's announced Dirichlet GRH supplies this analytic input if invoked. The standalone Lean package does not import his development. [Li and Liu, §§2–7 and Appendix A](https://mrc.sdu.edu.cn/english/info/1018/1514.htm) · [Alpöge, original announcement](https://alpo.ge/remark.pdf)

**Priority and quantifiers.** Meng's Theorem 1.4 already gives the cumulative physical kernel, and his Theorem 1.1 reports a certified norm ratio of at least 1.19094 at $32768$ using interior reproducing vectors. The large-box step certificate below is an independent construction with finite arithmetic and a different vector. A fixed target refutes $R(N)$ at that target. Yilin Liu's preprint, Theorem 1.1, states under local GRH that $\sqrt N\|T_N\|>L^D$ on a set meeting every sufficiently large dyadic interval, for each fixed $D>0$. Taking $D=2$ and using $\mathfrak S(N)\ll\log\log N$ rules out an eventual upper bound $C\delta_N$ for *any fixed* $C$ under global Dirichlet GRH, on the strength of that theorem. This implication does not rule out Hypothesis S. We use neither preprint to validate the finite physical certificates. [Meng, Theorems 1.1 and 1.4](https://hexagonmath.org/pdf/2611.00966v1) · [Y. Liu, Theorem 1.1](https://hexagonmath.org/pdf/2611.00788v1)

Fix a nonzero $\phi\in C_c^\infty(\mathbb R)$ supported in $[1/3,2/3]$, with $0\le\phi\le1$ and $\phi(u)=\phi(1-u)$. The target correlation, main coefficient and original determinant are
$$
 G_\phi(N)=\frac1N\sum_{\substack{n,m\ge1,\ n+m=N\\(nm,N)=1}}
 \Lambda(n)\Lambda(m)\phi(n/N)\phi(m/N),\qquad
 c_\phi=\int_0^1\phi(u)^2\,du,
$$
$$
 X_N(q)=\prod_j\bigl(1-4\mu_j(N)^2\delta_N^{-2}q(1-q)\bigr).
$$
Here the sum counts ordered pairs, $\Lambda(p^j)=\log p$ for every $j\ge1$ and $\Lambda$ vanishes at all other positive integers. The product counts nonzero eigenvalues with multiplicity. Li and Liu's exact identity is $c_\phi\mathfrak S(N)-G_\phi(N)=\langle T_Nv_N,v_N\rangle_{H_N}$.

## 1. Unitary coordinates and the finite projection

Put $x=e^{-\tau}$, $W(x)=x^{-2\alpha}+x^{-2\beta}$, $d\mu(x)=W(x)dx/x$. Lemma 5.2 of Li–Liu reads
$$
 (U_H f)(s)=(2\pi)^{-1/2}\int_0^\infty f(x)x^{-s}\,dx/x,
 \qquad \|U_H f\|^2=\int_0^\infty |f|^2\,d\mu.
$$
For $d_n(s)=n^{-s}/(1+s)$ its inverse is $\sqrt{2\pi}(n/x)\mathbf1_{x\ge n}$. Direct integration against $x^{-s}dx/x$ gives the claimed transform. Integration of its squared absolute value gives
$$
 \|d_n\|^2=\pi\left(\frac{n^{-2\alpha}}{1+\alpha}
                   +\frac{n^{-2\beta}}{1+\beta}\right).
$$
For odd $\chi$, $g_\chi(s)=(L'/L)(1/2+s,\chi)$, $u_\chi=g_\chi/(1+s)$,
$$
 U_H^{-1}u_\chi(x)=-\frac{\sqrt{2\pi}}x
       \sum_{n\le x}\Lambda(n)\chi(n)\sqrt n.
$$
The empty sum vanishes on $x<1$. On $\Re s>1/2$ this follows by absolute convergence. Under local GRH the nonprincipal character sum $\sum_{n\le x}\Lambda(n)\chi(n)\ll_N \sqrt x\log^2(2x)$ follows from the standard GRH explicit formula, including the finitely many removed Euler factors. Partial summation bounds the displayed inverse by $O_N(\log^2(2x))$ on $x\ge1$. Its transform is holomorphic for $\Re s>0$, and it belongs to the asserted weighted space. Uniqueness of analytic continuation and Lemma 5.2 identify the vector.

On units, insert $1-\chi(-1)$ into the full orthogonality sum. The two resulting unrestricted sums detect $n\equiv m$ and $n\equiv-m\pmod N$, respectively. Off the units every character vanishes. Thus
$$
 \frac2{\varphi(N)}\sum_{\chi(-1)=-1}\chi(n)\overline{\chi(m)}
 =\mathbf1_{(nm,N)=1}(\mathbf1_{N\mid n-m}-\mathbf1_{N\mid n+m}).
$$
For completeness, decompose the finite abelian unit group into cyclic factors. The sum over all frequency tuples is a product of geometric sums. Each factor is its period when the tested coordinate is trivial and zero otherwise. Multiplication of the tested unit by $-1$ gives the twisted second product. On $N/3\le n,m\le 2N/3$ the only possible difference multiple is zero and the only possible sum multiple is $N$. Weighting by $\Lambda(n)\Lambda(m)\phi(n/N)\phi(m/N)/N$ gives $G=D-P$ with the ordered-pair and coprimality conventions of Li–Liu.

## 2. Physical kernel, boundary values and a nonzero cross term

Write $h=kN$. For positive $x,y$ define
$$
 A_h^+(x,y)=\sum_{\substack{n\le x,\ m=n+h\le y\\n\ge1,\ (nm,N)=1}}
      \Lambda(n)\Lambda(m)\sqrt{nm},
 \quad I_h^+(x,y)=\int_0^{\max(0,\min(x,y-h))}\sqrt{a(a+h)}\,da ,
$$
$$
 A_h^-(x,y)=\sum_{\substack{1\le n\le x,\ 1\le m\le y\\n+m=h,\ (nm,N)=1}}
      \Lambda(n)\Lambda(m)\sqrt{nm},
 \quad I_h^-(x,y)=\int_{\max(0,h-y)}^{\min(x,h)}\sqrt{a(h-a)}\,da .
$$
An integral with upper endpoint at or below the lower endpoint is zero. Put $\Delta_h^\pm=A_h^\pm-\mathfrak S(h)I_h^\pm$.

**Kernel theorem.** A locally defined representative of the Hilbert–Schmidt kernel of $U_H^{-1}T_N U_H$, relative to $d\mu$ on both coordinates, is
$$
 E(x,y)=\frac{2\pi}{xy}\sum_{k\ge1}
  \big[\Delta_{kN}^+(x,y)+\Delta_{kN}^+(y,x)-\Delta_{kN}^-(x,y)\big]. \tag{1}
$$
There are only finitely many terms on each bounded box. The equal-index term of $\mathbf P_N$ is exactly the kernel of $\mathbf D_N$ at every $x,y$. Its value is $2\pi(xy)^{-1}\sum_{n\le\min(x,y),\, (n,N)=1}n\Lambda(n)^2$. An equal-index term cannot also satisfy $N\mid 2n$ for a unit and $N\ge4$.

Here is a justification for the continuous part, where a termwise inversion on the Hardy strip would be invalid. For compactly supported real tests $f,g$ set
$$
 F(a)=\sqrt a\int_a^\infty f(x)W(x)dx/x^2,\qquad
 J(a)=\sqrt a\int_a^\infty g(x)W(x)dx/x^2 .
$$
The arithmetic vectors just computed pair with $f$ by giving these weights, with the common factor $\sqrt{2\pi}$. First take smooth $F,J$ compactly supported away from zero. Their preimages are $f(x)=-x^2(F(x)/\sqrt x)'/W(x)$ and the same expression for $g,J$. In Li–Liu's Mellin functional, use the companion $\Phi(a)=\sqrt a F(a)$ at scale one. Integration by parts gives $\Phi-a\Phi'=\sqrt a(F/2-aF')=Wf$. Proposition 7.4 and its proof identify its Riesz vector with $U_H f/\sqrt{2\pi}$. Thus the polarized Mellin form acquires exactly $2\pi$.

Define $H(h)=\int_0^\infty [F(a)J(a+h)+J(a)F(a+h)]da-\int_0^h F(a)J(h-a)da$. The Mellin convolution computation of Lemma 7.2 applies to these two tests separately. At $w=1$, $\widetilde H(1)=0$ because the integrals of the two positive terms partition the product integral and the negative term integrates to that same product. Consequently the pole of $S_N(w)=\sum_k\mathfrak S(kN)k^{-w}$ is removable in $N^{-w}S_N(w)\widetilde H(w)$. The compact upper support and smoothness of $H$ up to zero give arbitrary inverse powers of height on closed positive strips by Mellin integration by parts. Shift to $\Re w=3/2$, expand the absolutely convergent density series there, and invert. The result is $2\pi\sum_k\mathfrak S(kN)H(kN)$. Fubini on each bounded family gives the three continuous integrals in (1). The pole cancellation is essential: the density series itself is not absolutely convergent on the original contour.

For smooth compactly supported $f,g$, their transformed weights may equal constants times $\sqrt a$ near zero. Cut these weights off below $\varepsilon$ with a smooth transition on $[\varepsilon,2\varepsilon]$. The change to the physical preimage there has size $O(\varepsilon/W(x))$ since $F/\sqrt a$ is constant there. Its squared norm tends to zero. The weighted family integrals converge by dominated convergence on a common compact box. Approximation on each compact physical rectangle now extends the identity to bounded-interval step tests. Local uniqueness of $L^2$ kernels identifies (1) almost everywhere with the kernel of the given Hilbert–Schmidt operator. Complex tests follow by polarization. This argument does not exchange the unsigned infinite period sums on the Hardy boundary.

**Support consequences.**

1. For $x+y<N$, the three continuous intervals have zero length and the three arithmetic relations are impossible. On $[N/3,2N/3]^2$ only the $k=1$ sum family can contribute. It need not contribute everywhere in that square.
2. With the specified right-continuous arithmetic convention, $x+y=N$ can carry a lattice atom in the cumulative sum. For $N=32768$, take $x=19,y=32749$, both primes. Then $E(x,y)=-2\pi\log(19)\log(32749)/\sqrt{19\cdot32749}<0$. The boundary has product measure zero, so an almost-everywhere representative can be redefined there.
3. On $1/2<x<3/4$, $N-1/3<y<N-1/4$, the discrete terms and the positive difference integrals vanish. The sign in (1) leaves $+2\pi\mathfrak S(N)(xy)^{-1}\int_{N-y}^x\sqrt{a(N-a)}da>0$. The integration interval contains $[1/3,1/2]$. For $N\ge4$ the integrand exceeds one there, so the integral is at least $1/6$ throughout the rectangle. Pairing the two interval indicators gives a strictly positive matrix element. This disproves both the proposed axis-strip vanishing and the proposed inclusion of the whole low-support space in the nullspace.
4. If $Q$ denotes multiplication by $\mathbf1_{(0,N/2]}$, then $Q\widetilde T_N Q=0$, including the integer corner in the stated representative since $N/2$ is a nonunit. The low-support space is infinite-dimensional and its image lies in its orthogonal complement. The preceding positive cross term shows why one cannot drop the left $Q$.

## 3. Finite spectral certificates

For a real step function of heights $c_i$ on $[l_i,r_i)$, define
$$
 M=\sum_i c_i^2\sum_{t\in\{2\alpha,2\beta\}}(l_i^{-t}-r_i^{-t})/t,\quad
 F(a)=\sqrt a\sum_{i:\ a<r_i} c_i\sum_t
   \frac{\max(a,l_i)^{-1-t}-r_i^{-1-t}}{1+t}.
$$
Let $B=\max r_i$, $z_n=\mathbf1_{(n,N)=1}\Lambda(n)F(n)$ and $Z_r=\sum_{n\le B,n\equiv r(N)}z_n$. Equation (1) and odd orthogonality give the three forms, all expressed in the original norm,
$$
 P=\pi\sum_{r\bmod N}(Z_r-Z_{-r})^2,\quad D=2\pi\sum_{n\le B}z_n^2,\quad
 K=2\pi\sum_{1\le k\le2B/N}\mathfrak S(kN)
 \left(2\int_0^\infty F(a)F(a+kN)da-\int_0^{kN}F(a)F(kN-a)da\right).
 \tag{2}
$$
The Rayleigh quotient is $(P-D-K)/M$. Prime powers enter (2) with weight $\log p$, including both squares and all higher powers. The sums are local to the support of the test.

**The vector at 32768.** Both certified moduli satisfy the strict size assumption. Indeed the positive series for $\log 2$ at $z=1/3$ gives $\log 2>2/3$, so $\log(2^{15})>10$, and $33646>2^{15}$. The endpoints in increasing order are
$$
 3,12,30,65,120,240,340,500,900,2200,6000,
 N,2N,4N,8N,16N,32N,48N,64N,80N,96N,120N,160N,200N,256N .
$$
The successive integer heights are
$$
 1,2,5,7,10,5,1,2,5,7,2,1,14,14,2,-5,0,-10,-26,-25,-32,-36,-26,-17 .
$$
Extend the test by zero. The largest arithmetic index is $8{,}388{,}608$, and $k\le512$. The smaller vector at $N=33646$ has heights $1,2,3$ on $[5,17),[17,32),[32,128)$ and heights $-8,-8,-5$ on $[jN+128,(j+1)N-128)$, $1\le j\le3$. It is zero elsewhere.

| Quantity | $32768$, outward interval | $33646$, outward interval |
|---|---:|---:|
| $M$ | [254.488037192, 254.488037193] | [28.267549457, 28.267549458] |
| $P$ | [1876.784962703, 1876.919060074] | [195.421751903, 195.426031939] |
| $D$ | [2019.708030233, 2019.758305403] | [205.173981658, 205.177991114] |
| $K$ | [−202.885180790, −202.193855471] | [−16.675249634, −16.672100362] |
| $P-D-K$ | [59.220512772, 60.096210630] | [6.915861152, 6.927299913] |
| $\delta_N$ | [0.212799559, 0.212810202] | [0.210812567, 0.210823110] |
| $(P-D-K)/(M\delta_N)$ | [1.093483788, 1.109708702] | [1.160485957, 1.162463520] |

**Enclosure proof.** The verifier uses binary64 as dyadic rational storage with an outward adjacent representable number after each elementary operation. It checks the squared endpoints of square roots. It uses exact integer sieving and keeps the signed folded accumulators as bounded fixed-point integers. For a logarithm write $x=2^e m$, $1\le m\le2$, and $z=(m-1)/(m+1)$. After 17 terms of $2\sum_{j\ge0}z^{2j+1}/(2j+1)$, the positive remainder is at most $2(1/3)^{35}/(35(1-1/9))<2^{-53}$. The same series encloses $\log2$. To evaluate powers divide the exponent times the logarithm by 32, check absolute value at most $1/2$, take the degree-16 Taylor polynomial with error at most $2(1/2)^{17}/17!<2^{-62}$, and square five times. Machin's formula with alternating rational arctangents encloses $\pi$. Multiplying the twin factors up to $P_0=10000$ and multiplying the lower endpoint additionally by $1-1/(P_0-1)$ bounds the infinite product, by the integral test on all integers. Repeated reductions add or multiply intervals in pairs.

For the model integrals let $J(x)=F(x)/\sqrt x$. It is monotone on each constant-height step. A mesh containing the actual knots uses exact dyadic ticks of size $2^{-18}$ and positive-index increments $\max(1,\lfloor j/d\rfloor)$, with $d=180,200$ respectively. On a cell $[l,r]$ with $l>0$,
$$
 F''(x)=-\frac{J(x)}{4x^{3/2}}
       +c\sum_t(1+t)x^{-5/2-t}.
$$
The maximum of the two absolute endpoint bounds controls $|J|$. With $x=l$ in the remaining positive factors this gives a rigorous second derivative majorant $D_2$. Linear interpolation errs by at most $D_2(r-l)^2/8$. On the first cell $J$ is constant and the error is bounded by $|J|\sqrt r$. Split each family additionally at every translated or reflected mesh knot. If $I_0,I_1$ and $J_0,J_1$ enclose the two linear interpolants at the endpoints, enlarged by their *respective cell errors*, their product integral divided by the subinterval length is enclosed by
$$
 (2I_0J_0+I_0J_1+I_1J_0+2I_1J_1)/6 .
$$
Indeed the linear Bernstein coefficients are nonnegative, and their pair products have integrals $1/3,1/6,1/6,1/3$. This reasoning includes functions that change sign. It also applies the interpolation bounds at each actual integer before folding. No convergence tolerance from a floating eigensolver or quadrature controls a certified endpoint. [Directed verifier](physical_certificate.py) · [Integer endpoints and step data](results.json)

**Independent small mixed certificate.** At $33646$ write the second vector as $f-g$ with low and high components nonnegative. Put $J_e(l,r)=\int_l^r W(x)x^{-1-e}dx$, and $F_f(a)=\sqrt a\sum_i c_i J_1(\max(a,l_i),r_i)$, with empty intervals zero. Over the $j$-th high band every $k\le j$ contributes both full low-offset ranges. The signed model, before subtraction, is nonnegative since $\sqrt{h+a}-\sqrt{h-a}\ge0$. Thus
$$
 -\langle Tf,g\rangle \ge 2\pi\sum_{j=1}^3 g_j J_1(jN+128,(j+1)N-128)
 \sum_{k\le j}\sum_{a<128}^{*}\Lambda(a) F_f(a)
 [\Lambda(kN-a)\sqrt{kN-a}-\Lambda(kN+a)\sqrt{kN+a}],
$$
where the star restricts to units. The Lean kernel checks a strict lower bound $3.14$ on the right, $M_f+M_g<28.5$, and $\delta_N<0.212$. It uses the integer divisor test and pure-power filter, six rational atanh terms, $196/1024\le 2/\log N\le197/1024$, integer square roots and a table of rational power bounds checked by raising to powers 1024 or 4. Bounding each full positive moment at its two exponent endpoints avoids cancellation of numerical enclosures for nearby exponents. The singular series upper bound uses the partial product through 31 and $33646=2\cdot16823$. As $2(3.14)>28.5(0.212)$, at least one of $f+g,f-g$ has absolute Rayleigh quotient above the scale, independently of the high-high form. The full interval computation above certifies the specified minus sign. [Small rational certificate](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Certificate.lean)

**Zeros and rescaling.** For a nonzero eigenvalue set $m=(\mu/\delta_N)^2$. Write $q=(1+u+Iv)/2$ on any complex slice. Its factor vanishes exactly when $m(1-u^2+v^2)=1$ and $uv=0$. For $m<1$ the zeros form the imaginary-direction sphere $u=0,v^2=1/m-1$. For $m=1$ there is a double central zero on a slice. For $m>1$ the two zeros are real:
$$
 q_\pm=\tfrac12(1\pm\sqrt{1-1/m}).
$$
Since $\sum_j\mu_j^2<\infty$, the product converges locally uniformly, and tails of nonzero factors have modulus bounded below by a positive infinite product. There are no extra zeros. Compactness attains the top modulus if the operator is nonzero. Applying this to the preceding quotients gives the root intervals in the abstract. The quotient of a trial vector is generally not an eigenvalue and cannot be substituted as an exact value for $\mu$.

In the open half-space $\Re q>1-\eta$, $0<\eta<1/2$, exclusion is exactly $4\eta(1-\eta)\|T_N\|^2\le\delta_N^2$. An upper bound $M>\delta_N$ gives width
$$
 \eta(M)=\frac{\delta_N^2/M^2}{2(1+\sqrt{1-\delta_N^2/M^2})}.
$$
The zero operator has constant determinant one. Replacing the scale by $C\delta_N$, $C>0$, gives the critical-line condition exactly when $\|T_N\|\le C\delta_N$. In terms of the *original* determinant and $C\ge1$, the equivalent restriction on real exceptional zeros is $|2q-1|\le\sqrt{1-C^{-2}}$. A Rayleigh lower bound does not certify a rescaled upper bound. The lab supplies direct two-boundary Nyström diagnostics and separately the extremal eigenvalues of finite physical step compressions. Only the interval witnesses enter the proof. $2^{12},2^{13},2^{14}\le e^{10}$ lie outside the stated standing assumption. A five-target experiment cannot justify an asymptotic rate or all-even Hypothesis S.

At $32768$ the two-boundary quadrature with 29 nodes per line and $|t|\le1.75$ gives extremal normalized eigenvalues $-0.9798034,0.9947561$. With 97 nodes per line, $|t|\le4$ and a doubled prime cutoff they become $-1.2287958,1.2305364$. Both grids and their component spectra summaries appear in the saved results. The first grid misses even the rigorously detected threshold crossing. No error bound on either quadrature or on the omitted boundary heights is used in the certificate.

For Li–Liu's prescribed $h(N)\to\infty$, insert $\eta_N=h(N)^2 L^3/(N\mathfrak S(N))\le1/4$ into the half-space equivalence. Hypothesis S is exactly the eventual norm bound $\|T_N\|\le\mathfrak S(N)/(2h(N)\sqrt{1-\eta_N})$. The finite exceptional pairs established here do not test that eventual inequality. Their significance is that even a target satisfying every standing size and parity assumption can already fail the literal pointwise $R(N)$.

## 4. Two operator bounds and the remaining positive spectrum

All implied constants in the component estimates are absolute. Put $\ell=1+\log\log N$. We prove the estimates as $N$ tends to infinity through even integers.

**The diagonal.** Put $t=\log x$, $s=\log y$, $u=\min(t,s)$, and conjugate by multiplication by $\sqrt{W(e^t)}$ to Lebesgue measure $dt$. For $u\ge0$ the diagonal kernel becomes
$$
 2\pi e^{-t-s}\sqrt{W(e^t)W(e^s)}
  \sum_{\substack{n\le e^u\\(n,N)=1}} n\Lambda(n)^2. \tag{3}
$$
It vanishes for $u<0$. Chebyshev's bound gives $\sum_{n\le X}n\Lambda(n)^2\ll X^2(1+\log X)$. Since $W(e^t)\le2e^{-2\alpha t}$ for $t\ge0$, (3) is bounded above by
$$
 C(1+u)e^{-\alpha(t+s)}e^{-|t-s|}.
$$
The supremum of $(1+u)e^{-2\alpha u}$ is $O(1/\alpha)$. Schur's test against the integrable convolution kernel $e^{-|t-s|}$ gives $\|\mathbf D_N\|_{\rm op}\ll1/\alpha$. Squaring and integrating first in $|t-s|$ gives $\|\mathbf D_N\|_{\rm HS}^2\ll\int_0^\infty (1+u)^2e^{-4\alpha u}du\ll\alpha^{-3}$.

For a matching lower bound use just primes $e^{u-1}<p\le e^u$. The prime number theorem on this fixed-ratio interval gives $\sum\log p\gg e^u$ uniformly for all sufficiently large $u$. The removed divisors of $N$ cost at most $L$ in this sum. Thus for $L\le u\le 2L$, the arithmetic sum in (3) is $\gg e^{2u}u$. On the part of $[L,2L]^2$ with $|t-s|\le1$, (3) is $\gg L$. A unit-length indicator there gives $\|\mathbf D_N\|_{\rm op}\gg L$, and the area of the diagonal band gives $\|\mathbf D_N\|_{\rm HS}^2\gg L^3$. Integrating the diagonal gives trace $\asymp L^2$ by the same two bounds or the positive rank-one trace formula. This calculation proves the distinct orders of all three norms without GRH.

**Euler factors at the pole.** Set
$$
 H_N(w)=\frac{\mathfrak S(N)P_N^{\rm Eul}(w)}{\zeta(1+w)},\quad
 P_N^{\rm Eul}(w)=\prod_{\substack{p>2\\p\nmid N}}(1+p^{-w}/(p-2)).
$$
For $p\nmid N$ the local product in $H_N/\mathfrak S(N)$ equals
$$
  (1+p^{-w}/(p-2))(1-p^{-1-w})
  =1+\frac{2p^{-w}-p^{-2w}}{p(p-2)} .
$$
It converges normally near zero for $\Re w>-1/2$ on compact substrips. For $p\mid N$ the factor is $1-p^{-1-w}$, including $p=2$. At zero the factor for $p\nmid N$ cancels the twin factor at $p$. For odd $p\mid N$, the twin factor times $(p-1)/(p-2)$ is $p/(p-1)$ and cancels $1-1/p$. The factor $2$ cancels $1-1/2$. In particular $H_N(0)=1$ for **every** even $N\ge4$.

Here are uniform estimates for later use.
$$
 |H_N(w)|\ll\ell^2\quad(\Re w\ge0),\qquad
 H_N(w)=1+O(\ell |w|)\quad(\Re w\ge0,\ |w|\le c/\ell). \tag{4}
$$
For the first bound use the absolutely bounded unremoved local product, $\mathfrak S(N)\ll\ell$, and $\prod_{p\mid N}(1+1/p)\ll\ell$ by Mertens' bound up to $L$ and the trivial estimate beyond $L$. For the second divide each local factor by its value at zero. The unremoved factors change by a total $O(|w|\sum_p(\log p)/p^2)$. The removed factors change by at most $|w|\log p/(p-1)$ each, using $|p^{-w}-1|\le |w|\log p$. The sum over $p\mid N$ is $O(\ell)$ by partial summation with Chebyshev up to $L$, and $\sum_{p\mid N}\log p\le L$ beyond $L$. Multiplying the perturbations gives (4).

For bounded $s$ in a compact subset avoiding Gamma poles, let $z=w-s$ and $\Re w\ge0$ tend to zero. The identity $X_1(s)X_1(-s)=1$ gives $X_1(s)X_1(w-s)=1+O(|w|)$ there. Li–Liu's continued model is
$$
 K_N(s,z)=N^{-w}\pi^w H_N(w)\zeta(1+w)\zeta(1-w)X_1(s)X_1(z).
$$
The product of the two zeta factors has principal part $-w^{-2}$. For the diagonal, $(\zeta'/\zeta)'(1+w)$ has principal part $w^{-2}$. To recover $D_N(w)$ subtract the extra coefficient $(j-1)\log^2p$ at $p^j$, $j\ge2$, and the geometric prime-power sums for $p\mid N$ with coefficient $\log^2p$. The first correction is absolutely bounded; the second is $O(\sum_{p\mid N}(\log p)^2/(p-1))=O(\ell^2)$. For large divisors use $(\log p)/p\ll(\log L)/L$ and $\sum_{p\mid N}\log p\le L$. For small divisors use Chebyshev and partial summation. Consequently, uniformly on $0<|w|\le c/\ell$ in this half-plane,
$$
 D_N(w)+K_N(s,w-s)
 =\frac{1-N^{-w}}{w^2}
   +O\!\left(\frac{\ell}{|w|}+\ell^2\right). \tag{5}
$$
The constants in (5) can depend on the stated height compactum. The boundary norm estimate below treats unbounded heights separately.

**Global bound on the Beta model.** Write $s=a+it$, $z=b-iy$, $w=\sigma+i(t-y)$ with $a,b\in\{\alpha,\beta\}$ and $\sigma=a+b$. Stirling bounds both Gamma quotients uniformly for these real parts. The factors $N^{-w}\pi^w$ are bounded. On $|w|\le c/\ell$, (4) bounds the weighted kernel by
$$
 \frac{C}{(\sigma^2+(t-y)^2)\sqrt{1+t^2}\sqrt{1+y^2}} .
$$
Its row and column integrals are $O(\sigma^{-1})$. For its Hilbert–Schmidt norm square integrate in $t-y$ using $\int [(1+t^2)(1+(t-v)^2)]^{-1}dt=2\pi/(4+v^2)$. The result is $O(\sigma^{-3})$.

On $|w|>c/\ell$, $|\Im w|\le1$, each zeta factor is $O(\ell)$ by its Laurent expansion and compactness; (4) gives an $O(\ell^4)$ Hilbert–Schmidt bound after boundary normalization. On $|\tau|=|\Im w|\ge1$ choose $R=2+|\tau|$. Euler summation for $\zeta(1\pm w)$ through $R$ gives
$$
 |\zeta(1+w)|\ll 1+\log R,\qquad
 |\zeta(1-w)|\ll R^\sigma(1+\log R).
$$
Indeed the second finite sum is bounded by $1+(R^\sigma-1)/\sigma\le 1+R^\sigma\log R$, the pole term has denominator $|w|\ge|\tau|$, and one Euler remainder is $O(R^\sigma)$ since $0<\sigma\le1/4$. The first estimate follows by the same summation and the harmonic sum bound. The range $1/2\le|\tau|\le1$ could equally use $|w|\ge1/2$. Equation (4) and the preceding convolution integral bound the large-height Hilbert–Schmidt norm by
$$
 C\ell^2\left(\int_1^\infty
       (2+v)^{1/2}(1+\log(2+v))^4(4+v^2)^{-1}\,dv\right)^{1/2}
 \ll\ell^2.
$$
Adding the four boundary pairs and restricting to the Hardy trace subspace gives $\|\mathbf K_N\|_{\rm op}\ll L$ and $\|\mathbf K_N\|_{\rm HS}\ll L^{3/2}$, since $\ell^4=o(L)$.

**The sign of the remaining obstruction.** Li–Liu's Lemma 6.4 gives $\operatorname{tr}\mathbf P_N\ll L^2$ under local GRH. In the physical representation, restricting **both** variables to $x,y\le N/2$ gives exactly the diagonal for $\mathbf P_N$. This controls one compression. On the whole space, $T_N=\mathbf P_N-(\mathbf D_N+\mathbf K_N)$ with $\mathbf P_N\ge0$. Hence the negative spectrum has modulus $O(L)$. Moreover, if $\|\mathbf D_N+\mathbf K_N\|\le A L$, the variational principle gives
$$
 \#\{\mu_j(T_N)>2A L\}\le
 \#\{\lambda_j(\mathbf P_N)>A L\}\le\operatorname{tr}\mathbf P_N/(A L)\ll L .
$$
Indeed any subspace on which $T_N>2AL$ in quadratic form also has $\mathbf P_N>AL$ there. Removing these $O(L)$ positive eigenvalue factors thus gives a determinant zero-free width $\gg\mathfrak S(N)L/N$; the same width holds for the negative spectrum alone. For the *entire* determinant the bound established here is $O(L^2)$ and the width is $\gg\mathfrak S(N)/(NL)$. A bound $\|\mathbf P_N\|\ll L$ would prove the requested total bound. The trace estimate and the zero low-low compression of the residual do not supply it.

## 5. Narrow weights, proper powers, and the dyadic mean square

**Centered primes, target by target.** Fix a nonzero nonnegative even smooth $w_0$ supported on $[-1,1]$, bounded by one. Write $\phi_\eta(u)=w_0((u-1/2)/\eta)$ for $0<\eta\le1/6$; $\Phi=\sqrt u\,\phi_\eta$. Then $c_{\phi_\eta}=\eta\int w_0^2$. Proposition 7.4 of Li–Liu gives
$$
 Q_N=\frac1{2\pi}\int
 \frac{(Nu)^{2\alpha}}{1+(Nu)^{-2(\beta-\alpha)}}
 |\Phi-u\Phi'|^2\,\frac{du}{u}.
$$
The prefactor is bounded above and below on $[1/3,2/3]$ uniformly for $N>e^{10}$, since $N^{2\alpha}=e^2$. Integration by parts gives
$$
 \int|\Phi-u\Phi'|^2du/u
  =\tfrac34\int\phi_\eta^2du+\int u^2|\phi_\eta'|^2du
  \asymp_{w_0}\eta^{-1}.
$$
The derivative term supplies the positive lower bound. The exact form identity holds at each $\eta$; it uses smoothness for the identity, while the displayed norm gives its uniform dependence. If $\|T_N\|\le C\delta_N$, then
$$
 G_{\phi_\eta}(N)\ge c_{w_0}\eta\mathfrak S(N)
                          - B_{w_0} C\delta_N/\eta.
$$
Choose $\eta=A\sqrt{C\delta_N/\mathfrak S(N)}$, with fixed $A$ large enough to leave at least half the main term. For each fixed $C>0$, $\eta\le1/6$ eventually. The radius in the original integer coordinates is
$$
 H=N\eta=A C^{1/2}N^{3/4}L^{3/4}\mathfrak S(N)^{-1/4}.
$$
This is an endpoint with a log factor and implies the pure-power radius $N^\theta$ for each fixed $\theta>3/4$ at the targets satisfying the norm premise.

To extract genuine primes, a proper prime power $p^j\le N$ has $2\le j\le\log_2 N$ and $p\le\sqrt N$. There are at most $(\lfloor\sqrt N\rfloor+1)(\lfloor\log_2 N\rfloor+1)$ candidate values with multiplicity. There are two choices of slot and the other integer is determined. Each ordered pair has weight at most $L^2$. Their contribution to normalized $G$ is $O(N^{-1/2}L^3)=o(\eta\mathfrak S(N))$. The remaining positive term has $p+q=N$, both prime, and $|2p-N|\le2H$. The character sum already omits all nonunits. If a genuine prime pair contains $p\mid N$, then $p\mid q$ forces $p=q$ and $N=2p$; this special representation is unnecessary to the lower bound on the coprime count. Thus the deduction has no almost-prime target. With fixed broad $\phi$, the same calculation gives the conditional error $O_\phi(C\delta_N)$.

**The fixed-vector argument.** For fixed $\phi$, $Q_N\asymp_\phi1$. The main term in the *normalized* $G$ is $c_\phi\mathfrak S(N)$, and this is constant on dyadic moduli. The direct GRH Cauchy–Schwarz upper bound is $O_\phi(L^2)$, or would be $O_\phi(L)$ even with the proposed sharpening. Neither guarantees a positive lower bound for $G$. There is no additional factor $1/N$ to insert into that error. This addresses the fixed-vector inference attributed in the question to Chun Wing Lai. It uses Li and Liu’s own functional norm and residual identity, with no assumption about the actual size of the quadratic form on individual targets. [Li and Liu, Proposition 7.4 and Theorem 7.1](https://mrc.sdu.edu.cn/english/info/1018/1514.htm)

**Dyadic second moment.** Under global Dirichlet GRH, for each fixed Li–Liu weight,
$$
 \sum_{\substack{Y<N\le2Y\\2\mid N}}
 |\langle T_N v_N,v_N\rangle|^2
 \ll_\phi Y^{1/2}\log^3(2Y).                                      \tag{6}
$$
This is a sufficient log power, with no optimality claim. Here the weight varies with the target inside the dyadic block. An exceptional-set bound for a different cutoff cannot by itself imply (6). We give the transfer argument explicitly.

Write $\lambda\in[1,2]$, $f_\lambda(t)=\phi(t/(\lambda Y))$, $S_\lambda(\theta)=\sum\Lambda(n)f_\lambda(n)e(n\theta)$ and $V_\lambda(\xi)=\int f_\lambda(t)e(t\xi)dt$, where $e(a)=\exp(2\pi ia)$. Write $L_Y=\log(2Y)$. For both $f_\lambda$ and its $\lambda$ derivative the support is contained in $[Y/3,4Y/3]$ and the $j$-th derivative is $O_j(Y^{-j})$ for the required orders. Nonnegativity is unnecessary for the $\lambda$ derivative. For coprime $a,q$, $q\le\sqrt Y$, $|\xi|\le1$, the smooth GRH explicit formula gives
$$
 S_\lambda(a/q+\xi)=\mu(q)V_\lambda(\xi)/\varphi(q)
       +O_\phi\!\left(\sqrt{qY}\sqrt{1+Y|\xi|}\,L_Y\right).       \tag{7}
$$
The bound is uniform in $\lambda$ and also applies to the derivative. For details, expand $e(an/q)$ on the unit group; the absolute character coefficient sum is at most $\sqrt{\varphi(q)}$ by finite Parseval. The principal coefficient is $\mu(q)/\varphi(q)$. Replacement by inducing characters and the nonunit sums cost $O(\sqrt q L_Y^2)$. For a primitive character use the smooth explicit formula with weight $f(t)e(\xi t)$; after the pole, the contribution is the sum of its Mellin transforms at $1/2+i\gamma$, plus $O_\phi(1)$ from trivial zeros. This follows by shifting $-(L'/L)(s,\chi)$ against the compact Mellin transform; horizontal contours away from zeros and the smooth decay justify the shift.

For the zero sum put $t=Y e^v$, extract the linear phase $2\pi\xi Y v$, and write $G(u)$ for the Fourier transform of the remaining compact amplitude $e^{v/2}f(Ye^v)e(\xi Y(e^v-1-v))$. Its support in $v$ has bounded length, its size is bounded, and its first derivative is $O(B)$ for $B=1+Y|\xi|$. Plancherel for this amplitude, its derivative and their counterparts after multiplication by $v$ gives $\int(1+u^2/B^2)(|G|^2+|G'|^2)du\ll1$. Unit-interval Sobolev controls the local supremum. The unit-interval zero count $b_j\ll\log(2q(2+|j|+2\pi Y|\xi|))$ implies $\sum_j b_j^2/(1+j^2/B^2)\ll B L_Y^2$ by dyadic summation. Cauchy–Schwarz, followed by restoring $Y^{1/2}$, proves the character bound in (7). This proof uses one height logarithm and keeps the square root of the oscillation parameter. [Explicit formula and fixed-weight arc argument in the project, §§3.2–3.3](../analytic_rh_circle/THEOREMS.md) · [Languasco–Zaccagnini, Lemma 6, the exponential-weight analogue](https://arxiv.org/pdf/1101.3489)

Take $T=\lfloor\sqrt Y\rfloor$ and disjoint core arcs $|\xi|\le1/(2qT)$ for $q\le T$. Define $B_\lambda=\mu(q)V_\lambda(\xi)/\varphi(q)$ there, zero elsewhere. Dirichlet approximation of order $T$ and (7) give $\|S_\lambda-B_\lambda\|_\infty\ll Y^{3/4}L_Y$. Off the cores the leftover main term is $O(Tq/\varphi(q))$ by integration by parts. Parseval and Chebyshev give $\|S_\lambda\|_2^2\ll YL_Y$. Plancherel on the individual cores gives $\|B_\lambda\|_2^2\ll Y\sum_{q\le T}1/\varphi(q)\ll YL_Y$. All three estimates hold for the derivative as well. Bessel applied to $(S_\lambda-B_\lambda)(S_\lambda+B_\lambda)$ therefore gives
$$
 \sum_k |\widehat{S_\lambda^2-B_\lambda^2}(k)|^2
       \ll_\phi Y^{5/2}L_Y^3.                                      \tag{8}
$$
The product rule and the same bounds prove (8) for its first $\lambda$ derivative.

For each $Y<k\le2Y$, extend the model integrals to the real line. Combining the numerators **before** taking absolute values gives the Ramanujan sum $c_q(k)$. The missing tails cost
$$
 \ll T\sum_{q\le T}\frac{q\, (q,k)}{\varphi(q)^2}
 \ll_\epsilon T^{1+\epsilon}\tau(k)Y^\epsilon
$$
using $|V_\lambda|\ll|\xi|^{-1}$, $\varphi(q)^{-1}\ll_\epsilon q^{-1+\epsilon}$ with a reduced epsilon, and $(q,k)\le\sum_{d\mid(q,k)}d$. The extended coefficient is $(f_\lambda*f_\lambda)(k)\sum_{q\le T}\mu(q)^2 c_q(k)/\varphi(q)^2$. The infinite series is $\mathfrak S(k)$ for even $k$ by its Euler product. The absolute tail is $O_\epsilon(\tau(k)T^{-1+\epsilon})$ by summing first over $d\mid k$; multiplication by the convolution costs $O(Y)$. Together these errors are $O_\epsilon(Y^{1/2+\epsilon})$ pointwise after renaming epsilon, and their squared sum is absorbed by (8). The derivative has the same tail bounds. Retaining only positive main-term comparability here would give a counting result but would lose the stated error moment.

Let $A_\lambda(k)=\widehat{S_\lambda^2}(k)-\mathfrak S(k)(f_\lambda*f_\lambda)(k)$ for the even $k$ in the block. Apply the one-dimensional inequality $\sup_{[1,2]}|A|^2\ll\int_1^2(|A|^2+|A'|^2)d\lambda$ to each $k$ and sum (8). We may now set $\lambda=k/Y$ separately for each coefficient. Symmetry gives $(f_{k/Y}*f_{k/Y})(k)=k c_\phi$. In a nonunit pair with nonzero von Mangoldt weight, both entries are powers of the same prime dividing $k$. For unequal exponents, the smaller exponent equals the $p$-adic valuation of $k$, and the other summand is then determined. Equal exponents give at most one additional pair per prime. All nonunit pairs therefore contribute $O(\omega(k)L_Y^2)$ for each $k$. This is also absorbed after squaring and summation. Thus the squared sum of $k(G(k)-c_\phi\mathfrak S(k))$ is $O_\phi(Y^{5/2}L_Y^3)$. Divide by $k^2\ge Y^2$ and apply Li–Liu's exact identity for (6). The RMS per even target is $O_\phi(Y^{-1/4}L_Y^{3/2})$. On an exception to genuine prime representation the proper-power bound makes $G=o(1)$, while $c_\phi\mathfrak S(k)\ge2c_\phi C_2>0$. Markov's inequality bounds the number of such exceptions by $O_\phi(Y^{1/2}L_Y^3)$. It does not give a zero-exception theorem from GRH.

## 6. Formal statements and reproduction

The package uses Lean 4.36.0 and `Init`/`Std`. Its scalar inequalities are polymorphic over an ordered field. Square-root existence is a displayed hypothesis wherever the argument constructs a spectral zero. The following table gives the inputs needed to apply the checked results to the analytic operator.

| Checked in Lean | Analytic or algebraic input at application |
|---|---|
| Geometric character sums over a product of cyclic groups, the odd-character projector, both residue tests, and the central weighted projection | Supply a cyclic presentation of the unit group, including its cardinality and the tests for an element or its negative to be the identity. The finite orthogonality sum itself is evaluated in the package. [Characters](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Characters.lean) · [Finite kernel](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Kernel.lean) |
| Diagonal cancellation, empty model integration intervals, open-triangle and central-square restrictions, and the exact prime boundary pair | Sections 1 and 2 supply the unitary transform, analytic continuation, model inversion and indicator tests for the infinite-dimensional operator. [Arithmetic](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Arithmetic.lean) |
| Hamilton multiplication of the quaternionic factor, real and central zeros on each slice, open half-space equivalence at equality, and rationalized width | The spectral predicate lists positive squared normalized eigenvalues. Compact self-adjointness supplies the attained top, and absolute product convergence identifies the determinant zero set with its factor zeros. [Spectral dictionary](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Spectral.lean) |
| At 32768, exact rational separation and two exceptional zeros from the enclosed forms. At 33646, interval propagation through both actual signed arithmetic expressions, 134 power-table rows, correctness of the prime-power filter for every natural input at this modulus, and the two-vector variational argument | At 32768 the outward computation in Section 3 supplies the five scalar enclosures in `dyadic_exceptional_zeros`. At 33646 the real meanings of the primitive log, square root and positive integral enclosures, the sign of the continuous mixed form and the variational interpretation are supplied by Section 3. The Lean kernel independently reduces the small integer tables and expression endpoints. [Certificate](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Certificate.lean) |
| Finite Schur inequality, concrete geometric Hardy bound, Euler-factor cancellations and the centered fourth-power inequality | The real-line operator estimates, PNT, Euler summation and Mellin analysis are proved in Sections 1–4. [Hardy convolution](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Hardy.lean) · [Scale algebra](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Scales.lean) |
| Weighted prime-power removal, centered genuine primes, classification of divisors of the target, dyadic normalization and the exceptional-set count | The input is a lower bound for the actual weighted correlation or a second-moment bound. Section 5 supplies the analytic estimates under their respective spectral or GRH hypotheses. The conclusion uses the ordinary divisor definition of `Nat.Prime` and the integer absolute value of $2p-N$. [Weights and extraction](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1/Bounds.lean) |

The real Hilbert space, the Dirichlet GRH theorem and the analytic compact-operator spectral theorem are outside this dependency-free formalization. The distinction matters particularly at 32768. The rational Lean inequalities alone do not identify the input scalars with the Li–Liu operator. The proof of that identification uses the physical representation and the independently reproducible interval calculation. [Axiom audit](../../lean/LiLiuHardyOperator1Plus1/VerifyAxioms.lean) · [Empty dependency manifest](../../lean/LiLiuHardyOperator1Plus1/lake-manifest.json)

From the project root, with the specified toolchain, Python 3 and NumPy installed, run the following commands. The lab recomputes the directed endpoints, tests the signs of the boundary and open-rectangle samples, and compares both Galerkin and boundary-grid diagnostics with the saved data.

```sh
guarded() {
  systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" \
    LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
(
  cd lean/LiLiuHardyOperator1Plus1 || exit 1
  guarded lake build &&
    guarded lake env lean VerifyAxioms.lean &&
    guarded lake env leanchecker --fresh LiLiuHardyOperator1Plus1
)
guarded python3 -B tracks/wave16_1plus1_liliu_hardy_operator/liliu_operator_lab.py --verify
```

