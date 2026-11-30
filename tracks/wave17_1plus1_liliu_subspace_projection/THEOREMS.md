# The physical-window Goldbach operator

Let $N>e^{10}$ be even, $L=\log N,\ \alpha=1/L,\ \beta=1/8$. Write
$$
 W(x)=x^{-2\alpha}+x^{-2\beta},\quad d\mu=W(x)\,dx/x,\quad
 J_N=[N/3,2N/3],\qquad J=[1/3,2/3].
$$
Use ordered pairs, von Mangoldt weights $\Lambda(p^j)=\log p\ (j\ge1)$, and the unit restriction $(nm,N)=1$. Our normalizations are
$$
 S=\mathfrak S(N)=2\prod_{p>2}(1-(p-1)^{-2})
               \prod_{p\mid N,\ p>2}(p-1)/(p-2),\qquad
 \delta_N^2=SL^3/N .
$$
For the operator defined below the following hold.

* For every even $N>e^{10}$, unconditionally, $\|T_N^{\rm win}\|_{\rm op}\le\|T_N^{\rm win}\|_{\rm HS}\le 761 S$. Compression preserves the Goldbach test form exactly.
* At $32768$ and $33646$, respectively, the normalized HS norms lie in $[0.106365635,0.106376156]$ and $[0.044216585,0.044223155]$. Every zero of each compressed determinant has real part $1/2$ and nonzero imaginary part.
* Over the even $Y<N\le2Y$, the sum of the squared HS norms is $O_A(Y(\log Y)^{-A})$ for every $A>0$ unconditionally, and $O(Y^{1/2}\log^3(2Y))$ under global Dirichlet GRH. The GRH assertion concerns the entire operator and includes sharp cutoffs in both kernel coordinates. Optimality of the logarithm exponent is open here.

## 1. Exact form and variational constant

Define
$$
 A_N(x,y)=\sum_{\substack{1\le n\le x,\ 1\le N-n\le y\$n,N)=1}}
      \Lambda(n)\Lambda(N-n)\sqrt{n(N-n)},\qquad
 I_N(x,y)=\int_{[0,x]\cap[N-y,N]}\sqrt{a(N-a)}\,da .
$$
Set $\Delta=A_N-SI_N$, with zero integral on an empty interval or singleton. Define the window operator **directly**, on $L^2(J_N,d\mu)$, by the kernel
$$
 K_N(x,y)=-\frac{2\pi}{xy}\Delta(x,y)\mathbf1_{x+y\ge N}.                 \tag{1}
$$
The arithmetic sum is finite. The kernel is bounded, symmetric and measurable on this finite-measure square. It defines a compact self-adjoint Hilbert–Schmidt operator without any hypothesis on zeros of $L$-functions. Boundary atoms at $x+y=N$ are allowed in (1). This line has product measure zero.

In the cumulative kernel of the full operator, each shift of length $kN$ requires $b=a+kN$ or $a=b+kN$ with $0\le a\le x,\ 0\le b\le y$. Both are impossible for $x,y<N,\ k\ge1$. A sum of period $k\ge2$ requires $a+b=kN$, whereas $x+y<2N$. This eliminates both the arithmetic and the continuous terms, including any endpoint contacts with these excluded lines. The equal-index term cancels the full diagonal. When the full Hardy operator exists under ${\rm GRH}(N)$, the unitary cumulative-kernel identity therefore identifies (1) with $P_{\rm win}U_H^{-1}T_NU_HP_{\rm win}$, restricted to the range of the projection. The uncompressed middle expression below has this same existence condition. [Physical kernel, §§1–2](../wave16_1plus1_liliu_hardy_operator/THEOREMS.md) · [Meng, Theorem 1.4](https://hexagonmath.org/pdf/2611.00966v1)

For a real symmetric $\phi\in C_c^\infty(\mathbb R)$ supported on $J$, let
$$
 F(a)=(2\pi N)^{-1/2}\phi(a/N),\quad f(x)=-x^2(F(x)/\sqrt x)'/W(x),\quad
 c_\phi=\int_J\phi^2 .
$$
Both $F$ and its derivative vanish off $J_N$. Thus ${\rm supp}(f)\subset J_N$ and $P_{\rm win}f=f$. For every $a>0$,
$$
 \sqrt a\int_a^\infty f(x)W(x)\,dx/x^2=F(a).
$$
Insert this identity twice into (1). Finite summation and ordinary Fubini give
$$
 \langle T_N^{\rm win}f,f\rangle
 =2\pi S\!\int_0^N F(a)F(N-a)\,da
   -2\pi\!\!\sum_{\substack{n+m=N\$nm,N)=1}}\Lambda(n)\Lambda(m)F(n)F(m)
 =c_\phi S-G_\phi(N).                                                     \tag{2}
$$
Here $G_\phi=N^{-1}\sum^*\Lambda(n)\Lambda(m)\phi(n/N)\phi(m/N)$. Under local GRH, $v_N=U_H f$ is the Li–Liu Riesz vector and (2) also equals $\langle T_N v_N,v_N\rangle$. Both the first and last expressions of (2) are unconditional. For complex-valued symmetric tests, conjugate the second slot and use $c_\phi=\int|\phi|^2$. [Li–Liu, Theorem 7.1 and Proposition 7.4](https://mrc.sdu.edu.cn/english/info/1018/1514.htm)

**Optimal constant.** Put $h_N(u)=1/W(Nu)$. Substitution of $f$ gives exactly
$$
 Q_N(\phi)=\|f\|^2=\frac1{2\pi}\int_J h_N(u)|u\phi'(u)-\phi(u)/2|^2\,du. \tag{3}
$$
Here $h_N=e^2(1+O(1/L+N^{-1/4}))$ uniformly on $J$ as $N\to\infty$. It is bounded above and below by positive absolute constants for $L>10$. For every fixed nonzero test, $Q_N\asymp_\phi1$. Let $\bar b(u)=(b(u)+b(1-u))/2$. Integration by parts on the symmetric class gives the coefficients
$$
 p_N=\overline{u^2h_N},\qquad v_N^{\rm pot}=\overline{h_N/4+(uh_N)'/2}.
$$
At finite $N$ the exact supremum of $c_\phi/Q_N(\phi)$ on this class is $2\pi/\kappa_N$, where $\kappa_N$ is the least eigenvalue of $-(p_N y')'+v_N^{\rm pot}y$ on $[1/2,2/3]$ with $y'(1/2)=0,\ y(2/3)=0$. Equivalently, shoot with $y(1/2)=1,\ y'(1/2)=0$ and take the first eigenvalue for which $y(2/3)=0$. Indeed the Dirichlet energy is coercive on $H^1_0(J)$ by (3) and the unweighted integration by parts below. The regular Sturm–Liouville variational principle and even reflection give the assertion. Symmetric smooth tests supported in the interior are dense in the symmetric Dirichlet form domain. The ground state is positive in the interior, and can be approximated by nonnegative symmetric smooth tests by cutting off near the endpoints and mollifying. Scaling to $0\le\phi\le1$ preserves the quotient.

The uniform relative approximation of (3) works for **every** test, so it commutes with taking the supremum. At the limit, after removing $e^2/(2\pi)$, the energy is
$$
 \int_J (u^2|\phi'|^2+3|\phi|^2/4)\,du .
$$
On symmetric tests replace $u^2$ by $(u-1/2)^2+1/4$. With $z=2u-1$, let $\lambda_1$ be the first Neumann–Dirichlet eigenvalue of $-((1+z^2)y')'$ on $[0,1/3]$. The limiting optimal ratio is exactly
$$
 \boxed{\frac{2\pi e^{-2}}{3/4+\lambda_1}}\ \in[0.035053419,0.035053420]. \tag{4}
$$
An explicit scalar equation for $\lambda_1$ is ${}_2F_1(a,b;1/2;-1/9)=0$, with $a+b=1/2,\ ab=\lambda/4$, taking the smallest positive root. The even normalized solution has Taylor-term ratio at $1/3$ equal to $-[j(j+1)+\lambda]/[9(j+1)(j+2)]$ for $j=0,2,\ldots$. At $\lambda=23,25$ the endpoint signs are respectively positive and negative. The second Neumann–Dirichlet eigenvalue is at least $(9\pi/2)^2$ by min–max and $1+z^2\ge1$. Thus the isolated root is the first. The lab brackets it by rational bisection, bounds the series tail after 40 steps by one seventh of the last term, and obtains $[23.508308449,23.508308450]$.

If the supremum in the question is taken over **all** tests on $J$, drop reflection in the finite-$N$ coefficients and use Dirichlet endpoints at $1/3,2/3$. At the limit $s=\log u,\ \phi=u^{-1/2}g(s)$ transforms the energy quotient to $\int(|g'|^2+|g|^2)/\int |g|^2$ on an interval of length $\log 2$. The unrestricted ratio tends to $2\pi e^{-2}/(1+\pi^2/\log^2 2)\in[0.039472903,0.039472904]$. Equation (2) with $c_\phi=\int|\phi|^2$ uses the symmetric class.

**Pointwise hypotheses and primes.** Write $S^{\rm win}$ for $\|T_N^{\rm win}\|_{\rm op}/S\to0$ on the stated sequence of even targets. A weaker sufficient condition for each fixed nonzero symmetric $0\le\phi\le1$ is
$$
 \lambda_{\max}^+(T_N^{\rm win})\le(c_\phi/Q_N(\phi)-\eta)S,\qquad \eta>0 .
$$
Here $\lambda_{\max}^+=\max(0,\sup\sigma)$. By (2), $G_\phi\ge\eta Q_NS$. For any finite $N$, it suffices that
$$
 c_\phi S-\lambda_{\max}^+ Q_N >
 B_N=2(\lfloor\sqrt N\rfloor+1)(\lfloor\log_2 N\rfloor+1)L^2/N.          \tag{5}
$$
Indeed, for a proper power $p^j\le N,\ j\ge2$, there are at most $(\lfloor\sqrt N\rfloor+1)(\lfloor\log_2 N\rfloor+1)$ choices of base and exponent. Either slot can be the power, its partner is determined and each ordered weight is at most $L^2/N$. A positive remaining contribution is an actual pair of coprime-to-$N$ primes in $J_N$. A bare strict inequality with no margin gives a positive von Mangoldt correlation, which by itself leaves the proper-power contribution in place. The fixed $\eta$ suffices for large $N$, since $S\ge1$ and $B_N=o(1)$. Any fixed contraction constant strictly below (4) works with one fixed sufficiently good smooth symmetric test, for all sufficiently large $N$.

## 2. An effective unconditional bound for all targets

Let $H_N=\sum_{0<n<N}^{*}\Lambda(n)\Lambda(N-n)$. Then
$$
 H_N\le215\,SN,\qquad \|T_N^{\rm win}\|_{\rm HS}\le 761\,S
 \qquad(N>e^{10},\ 2\mid N).                                                \tag{6}
$$
The notation $H_N$ in this section denotes the weighted arithmetic sum.

**Sieve proof with constants.** Take $D=\lfloor N^{1/5}\rfloor,\ R=\lfloor N^{1/10}\rfloor,\ z=D$, and $P=\prod_{p\le z}p$, allowing $P=1$. The polynomial $n(N-n)$ has $\nu(p)=1$ forbidden residue for $p\mid N$ and two for $p\nmid N$. For squarefree $d\mid P$ let $g(d)=\prod_{p\mid d}\nu(p)/p,\ h(d)=\prod_{p\mid d}\nu(p)/(p-\nu(p))$, with empty products one. Write $G=\sum_{d\mid P,\ d\le D}h(d)$. The number of survivors among $1,\ldots,N$ is at most $N/G+D^4$.

For details, set
$$
 \lambda_d=\frac{\mu(d)}{G}\prod_{p\mid d}(1-g(p))^{-1}
       \sum_{\substack{k\mid P,\ k\le D/d\$k,d)=1}}h(k)
 \quad(d\mid P,\ d\le D),
$$
zero otherwise. Then $\lambda_1=1$ and $|\lambda_d|\le1$, since the product in front of the sum equals $\sum_{j\mid d}h(j)$ and all $jk$ so produced are distinct and at most $D$. For $r\mid P,\ r\le D$, Möbius inversion gives
$\sum_{r\mid d}\lambda_d g(d)=\mu(r)h(r)/G$. Indeed invert the latter system using $\lambda_d g(d)=\sum_{d\mid r}\mu(r/d)\mu(r)h(r)/G$. Also $1/g((d,e))=\sum_{r\mid(d,e)}1/h(r)$. Consequently $\sum_{d,e}\lambda_d\lambda_e g([d,e])=1/G$. Sum $(\sum_{d\mid n(N-n)}\lambda_d)^2$ over $n\le N$. By the Chinese remainder theorem the count for each least common multiple $d'$ differs from $Ng(d')$ by at most $\nu(d')=\prod_{p\mid d'}\nu(p)\le d'$. The accumulated absolute error is at most $\sum_{d,e\le D}de\le D^4$. Each survivor contributes one.

Let $H_R^{(1)}=\sum_{a\le R}1/a$. Group the terms of $(H_R^{(1)})^2$ by $d=\operatorname{rad}(ab)\le R^2\le D$. For a prescribed support $d$, enlarge the exponents at its primes to all nonnegative pairs other than $(0,0)$. The local sum of reciprocals is $e(p)=(1-1/p)^{-2}-1$. At $p\nmid N$, $e(p)=(2p-1)/(p-1)^2\le2/(p-2)=h(p)$. At $p\mid N$, put $u=1/(p-1)=h(p)$; then $e(p)=2u+u^2$. For the truncated support sum on the other primes, write $A$ for the level-$D$ sum with local factors $h$ and $B$ for the level-$\lfloor D/p\rfloor$ sum. Since $B\le A$,
$$
 A+(2u+u^2)B\le (1+u)(A+uB).
$$
Induction over the list of primes proves
$$
 (H_R^{(1)})^2\le G\prod_{p\mid N,\ p\le D}(1-1/p)^{-1}
 \le G\,N/\varphi(N).
$$
Equivalently one can first impose $(a,N)=1$ on the harmonic square and then restore the $N$-smooth part by an Euler product. Comparing normalized local factors gives $S/(N/\varphi(N))=\prod_{p\nmid N}(1-1/(p-1)^2)\ge\prod_{j\ge2}(1-1/j^2)=1/2$; also $S\ge1$. Since $H_R^{(1)}\ge\log(R+1)> L/10$, it follows that $1/G\le200S/L^2$.

Every nonzero pair weight outside the sifted set has at least one base $p\le D$. Each such base has at most $\lfloor L/\log2\rfloor$ positive exponents and there are two ordered slots. Each pair weight is at most $L^2$. After division by $N$ the resulting bound is $200S+L^2e^{-L/5}+(2/\log2)L^3e^{-4L/5}$. For $L\ge10$ both error terms decrease and at 10 are respectively less than 14 and 1. For rational checks on the endpoint, $\sum_{j=0}^5 2^j/j!>100/14$, $\sum_{j=0}^{15}8^j/j!>2900$, and $2(1/3+1/81+1/1215)>20/29$ bounds $\log2$ from below. This proves the first part of (6).

The familiar asymptotic estimate $H_N\le(4+o(1))SN$ uses a stronger sieve input than the elementary dimension-two calculation above. In the ordered-pair convention the classical Bombieri–Davenport upper bound for prime pairs is $(4+o(1))SN/L^2$; Wu's Theorem 1 gives $3.91045\,SN/L^2$ for sufficiently large $N$. Multiplication by $L^2$ bounds the prime weights, and the proper powers cost at most $NB_N=o(N)$. This proves the requested asymptotic independently of the threshold in (6). [Wu, introduction and Theorem 1](https://arxiv.org/pdf/0705.1652)

**Passage to the operator.** On the window, $0\le A_N/N^2\le H_N/(2N)$ and $0\le SI_N/N^2\le S/6$. The second estimate uses a segment of length at most $N/3$. Thus $|\Delta|/N^2\le215S/2$. Write $w(t)=W(Nt)t^{-3}$. For $x\ge N/3$, $x>N^{5/6}$ and $x>9^4$, so $W(x)<e^{-5/3}+1/9<1/3$. Hence $\int_J w\le(1/3)(27/8)=9/8$. Exactly
$$
 \|T_N^{\rm win}\|_{\rm HS}^2
 =4\pi^2\int_{J^2}|\Delta(Nu,Nv)/N^2|^2 w(u)w(v)\,du\,dv.                \tag{7}
$$
Use the two preceding bounds and $\pi<22/7$ in (7). Cauchy–Schwarz gives $\|T_N^{\rm win}\|_{\rm op}\le\|T_N^{\rm win}\|_{\rm HS}$. This proves (6). Also $S\ll N/\varphi(N)\ll\log\log N$ by the Euler product and Mertens' bound (split prime divisors at $L$). The constant in (6) proves boundedness at the natural scale, whereas (5) requires a sufficiently small constant or a vanishing ratio. Meng's Theorem 1.4(c) treats an $XY$-product window and the operator norm in a full-space reduction. Equation (7) treats the Hilbert–Schmidt norm of a square-window operator defined locally. [Meng, Theorem 1.4(c) and §5](https://hexagonmath.org/pdf/2611.00966v1)

## 3. Finite critical-line certificates and the high-mode test

Write $R^{\rm win}(N)$ for $\|T_N^{\rm win}\|\le\delta_N$, and $R_C^{\rm win}(N)$ for the version with $C\delta_N,\ C>0$. The determinant is the complex Fredholm determinant of $1-4q(1-q)(T_N^{\rm win})^2/\delta_N^2$, extended to quaternions by the same real-coefficient product on each complex slice. For real eigenvalues $\mu_j$, put $m_j=\mu_j^2/\delta_N^2$. The trace-class identity gives $\sum_j m_j=\|T_N^{\rm win}\|_{\rm HS}^2/\delta_N^2$. The product converges locally uniformly. If no factor vanishes, discard finitely many factors until $4|q(1-q)|\sum_{\rm tail}m_j<1/2$; the absolute value of every remaining finite tail product is at least $1-4|q(1-q)|\sum_{\rm tail}m_j>1/2$. Thus its zeros are precisely the factor zeros. On any slice put $q=(1+u+Iv)/2$. A nonzero eigenvalue contributes a zero precisely when
$$
 m_j(1-u^2+v^2)=1,\qquad uv=0.
$$
For $0<m_j<1$ this gives $u=0,\ v^2=1/m_j-1>0$. For $m_j=1$ the zero is $q=1/2$. For $m_j>1$ it gives two off-line real zeros. Compact self-adjointness attains the largest absolute eigenvalue unless the operator is zero; the zero operator has determinant one. This proves the equivalence with $R^{\rm win}(N)$, including equality at the threshold.

**Interval method.** Both $A_N$ and $I_N$ increase in each coordinate, even across the triangle boundary. For a box with opposite corners $l,r$, their difference belongs to
$$
 [\,A_N(l)-S I_N(r),\ A_N(r)-S I_N(l)\,].                               \tag{8}
$$
Separate monotonicity of $\Delta$ itself is unnecessary. The independent Lean computation uses (8); the fine lab also splits every atom and integrates an affine model on each resulting subrectangle.

In (7) set $a=1-v,\ b=u$. On $a<b$, $\Delta/N^2=D(b)-D(a)$ almost everywhere, where
$$
 D(t)=\frac1N\sum_{\substack{n/N\in[1/3,t]\$n,N)=1}}
  \Lambda(n)\Lambda(N-n)\sqrt{(n/N)(1-n/N)}
    -S\int_{1/3}^{t}\sqrt{r(1-r)}\,dr .
$$
The exact endpoint convention is $D(b)-D(a-)$, taking the cumulative measure from the left of $J$. Atom endpoints do not affect (7). Start from $K$ equal subintervals of $J$ and insert all nonzero atom coordinates. Reflection $t\mapsto1-t$ preserves the mesh. On each open cell use its constant arithmetic prefix at both ends. Interpolate the smooth part of $D$ linearly, giving endpoint values $d_0,d_1$, mean $m=(d_0+d_1)/2$ and mean square $s=m^2+(d_1-d_0)^2/12$. The second derivative of the primitive of $\sqrt{r(1-r)}$ has absolute value less than one on $J$, hence the interpolation error in a difference of two prefixes is at most $S(3K)^{-2}/4$.

For disjoint ordered cells $i<j$ of lengths $h_i,h_j$, the integral of the squared affine difference is exactly $h_i h_j(s_i+s_j-2m_i m_j)$. On one diagonal half-cell it is $h_i^2(d_1-d_0)^2/12$. Multiply the nonnegative integral on each region by the lower or upper endpoint bounds for $w(1-a)w(b)$. Monotonicity of $w$ gives these bounds. Three prefix sums evaluate all off-diagonal contributions in $O(M)$ storage and $O(M\log M)$ operations for $M$ cells. The error in the weighted $L^2$ norm of the increment is at most $S(3K)^{-2}\max_J w/12$, by the triangle inequality and the area bound $1/9$. Multiply by $2\pi$ for the HS norm.

All arithmetic endpoints are dyadic enclosures, with outward rounding after each binary operation. The prime-power enumeration and mesh ticks are integers. Square-root bounds are checked by squaring. The log and exponential use range reduction and rational Taylor tails, and $\pi$ uses Machin's formula. For the primitive at $t$, integrate the first 14 terms of $\sqrt{1-z^2}$, with $z=2t-1$. In the bracket after extracting $z/4$ the tail is at most $9^{-14}/(1-1/9)$. The singular series uses prime factors through one million and the lower tail factor $1-1/999999$. The displayed decimal bounds round the final dyadics outwards. No eigenvalue cutoff or estimate of a quadrature convergence rate enters these enclosures.

| $N$ | Cells before splitting | HS norm divided by $\delta_N$ | Exact coarse upper bound for the **squared** ratio |
|---:|---:|---:|---:|
| 32768 | 32768 | [0.106365635, 0.106376156] | $2425023/40960000<1/16$ |
| 33646 | 32768 | [0.044216585, 0.044223155] | $954297/40960000<1/40$ |

Thus both $R^{\rm win}(N)$ hold strictly and unconditionally. Every zero has real part $1/2$ and nonzero imaginary part. The directed scan certifies all 17 tested targets, ranging from $22028$ through $1999966$. It includes every $2^k,\ 15\le k\le20$, the primorials $30030,510510$, and $1021020=2\cdot510510$. [Exact bounds for every target](results.json) · [Reproducible interval lab](window_operator_lab.py)

**Meaning of the Lean upper cut.** Here are the rational upper sums used by the second implementation. For $k$ equal bins $J_i=[(k+i)/(3k),(k+i+1)/(3k))$, and independent precision $m$, put $s=1000(m+1)^2$. Bin atom masses and continuous masses are enclosed in integer units $1/(Ns)$. Enumerate exactly the integers in each bin with two ceilings. An atom is included precisely when its two coprime prime-power bases are nonzero. Both logarithms are enclosed by binary range reduction followed by $m+4$ terms of the positive atanh series. For $r\le1/3$, the discarded part of $2\operatorname{atanh}(r)$ is at most $3/3^{2(m+4)+1}$. Integer divisions round down for lower bounds and up for upper bounds. Each truncated lower log sum is enlarged by one tick per rounded term and the series tail. Integer square roots enclose $\sqrt{n(d-n)}/d$. For the continuous mass on a bin, use the endpoint minimum and the endpoint maximum, or $1/2$ for the maximum if the bin contains $1/2$. The series for $S$ uses the actual primes through $100+m$, the same integer tail argument as above, and the odd divisor $16823$ only for the second modulus.

On the ordered cell $i\le j$, the bin interval from $i+1$ to $j-1$ is contained in $[a,b]$; the interval from $i$ to $j$ contains it. Empty inner intervals give zero. The largest of the two outward signed differences in (8), with zero as a lower bound for the absolute value, gives an integer $d_{ij}$ in units $1/(Ns)$. When subtracting two prefixes of **lower** bin bounds the common prefix cancels exactly, and likewise for **upper** bounds. This encloses a signed difference regardless of its sign. Full cell area on diagonal cells is also an upper bound. Let $w_i^+$ be an integer upper bound for $sW(N(k+i)/(3k))$, computed with the reciprocal of the positive exponential Taylor sum through degree $m+8$ evaluated at lower exponent bounds. Use the upper Leibniz partial sum $p$ for $\pi$ ending at index $2m$, and lower ticks $d,l$ for $S,\log N$. The rational contribution from each cell to the squared **normalized** HS norm is at most
$$
 \frac{4p^2(3k)^4\, w_{k-1-i}^+ w_j^+ d_{ij}^2}
 {N d l^3 ((2k-i-1)(k+j))^3}.
$$
Round each upwards in units $1/[10000 k^2(m+1)]$ and sum. This is the function called *upper* in the Lean package. No table of prime pairs, per-cell upper bounds or HS estimates is imported. The Lean kernel computes the two displayed fractions with $k=64,\ m=0$.

For precision tending to infinity at each fixed mesh, all primitive enclosures tend to the specified values: the accumulated log-rounding width is $O((m+4)/s)$ for fixed arguments, both tails for the prime product tend to one, and the elementary series converge. The normalized total ceiling error is at most $1/[10000(m+1)]$. As $k\to\infty$, the continuous mass Riemann sums converge uniformly on all subintervals. Away from the finitely many vertical or horizontal atom lines and the diagonal, the inner/outer bin discrepancy converges pointwise to the actual discrepancy. These step majorants are uniformly bounded after taking the precision limit, because the total atom and continuous masses are finite and $J$ stays away from zero. Dominated convergence proves that the infimum of these rational upper sums is *exactly* (7) divided by $\delta_N^2$. Thus the strict upper cut used in the package is a representation of that number; its certificate needs only one mesh. The proof of analytic identification is given here. [Rational quadrature](../../lean/LiLiuSubspaceProjection1Plus1/LiLiuSubspaceProjection1Plus1/Quadrature.lean) · [Kernel computations](../../lean/LiLiuSubspaceProjection1Plus1/LiLiuSubspaceProjection1Plus1/Certificates.lean)

**Identification of the spectrum in the rational representation.** The Lean determinant predicate also fixes every even trace, so it specifies the spectrum of this particular arithmetic operator. For mesh size $k$ let $m=k^2,\ s=1000(m+1)^2$. On each physical square use the signed difference of the inner bin sums, take the symmetric part, and use one endpoint weight per integration variable. Denote the symmetric signed differences in integer-tick units by $b_{ij}$, so the numerical discrepancy is $b_{ij}/(Ns)$. Multiplication of $f(Nu)$ by $u$ gives a unitary map to $L^2(J,w(u)\,du)$, in which the kernel is $-2\pi\Delta(Nu,Nv)/N^2$. The matrix
$$
 Z_{ij}=\frac{b_{ij}}{Ns}\,(w_j^+/s)\,(3k)^2/(k+j)^3
$$
includes the bin length and $u_j^{-3}$. The rational approximation to $\operatorname{Tr}((T^{\rm win}/\delta_N)^{2r})$ is
$\big(4 p^2 N s^4/(d\,l^3)\big)^r\operatorname{tr}(Z^{2r})$. For fixed $N$, total bin rounding costs $O_N(k/s)$; the prime, log and exponential enclosures converge with the prescribed diagonal choice of precision. The kernels converge almost everywhere and are uniformly bounded on a compact square. Expanding each trace into its cyclic integral gives convergence by dominated convergence for every fixed $r\ge1$. The cyclic integral formula follows first for finite-rank step kernels and then by Hilbert–Schmidt approximation (products of two Hilbert–Schmidt operators are trace-class). The sign of the compressed kernel disappears in each even trace.

The spectral theorem supplies a sequence of squared normalized eigenvalues $m_j\ge0$ with these power sums and the upper cut described above. Conversely these data determine all its positive entries with multiplicity. The finite measure $\sum_j m_j\,\delta_{m_j}$ lives on a compact interval since its total mass is finite. Its moments of order $r-1$ are the prescribed even traces. Polynomial approximation and uniqueness of finite measures determine it; its mass at $t>0$ divided by $t$ gives the multiplicity. Zero entries do not affect the Fredholm product. This identifies the package's quaternion zero predicate with the zero set of the analytic determinant.

**Scope of the high-mode obstruction.** Under Dirichlet GRH, Yilin Liu's Theorem 1.1 produces at least $X\exp(-(\log X)^\varepsilon)$ even $N\in[X,2X]$ with $\sqrt N\,\|T_N\|>(\log N)^D$, for fixed $D>0$, $0<\varepsilon<1$ and sufficiently large $X$. The arithmetic construction is unconditional and its Hardy norm conclusion uses GRH at the target. Meng's Theorem 1.1 also gives full-space failures at $2^{15},2^{16},2^{17},2^{18}$ under the corresponding local GRH. Yilin Liu's Lemma 2.1 takes $f(u)=b(Nu)$ with $b$ supported in $[M,2M]$, $M<N/20$, and $g$ supported in $(4/5,6/5)$ after scaling by $N$. Formula (3) of that lemma involves $N-m$ and $N+m$, with $m<N/10$. Applying the derivative formula for the two Riesz preimages gives physical supports contained in $[M,2M]$ and $(4N/5,6N/5)$, respectively. Each has zero projection. The continuous cancellation in that entry pairs the equal values $g(1-m/N)=g(1+m/N)=1$. The arithmetic terms then sample different rough-number densities. After compression the entry is zero, and the $N+m$ summand family is absent even for arbitrary supported tests. The witness already uses **only period one**; its failure to transfer does not rely on removing $k\ge2$. Meng's shifted prime-pair test of Theorem 1.2 also uses disjoint off-window supports. Full-space lower bounds give no lower bounds for this compression. For example, (2) forces $|G_\phi-c_\phi S|\le C\delta_N Q_N(\phi)$ under $R_C^{\rm win}(N)$. A sequence of central tests violating this inequality would give an actual lower-bound witness. More generally every matrix entry of the compressed operator involves only central sums. These arguments neither produce nor exclude such a construction. The eventual all-even statements $R^{\rm win}$, $R_C^{\rm win}$ for a fixed $C>0$, and even $S^{\rm win}$ for every large even target remain unresolved here. [Y. Liu, Lemma 2.1 and Theorem 1.1](https://hexagonmath.org/pdf/2611.00788v1) · [Meng, Theorems 1.1–1.2](https://hexagonmath.org/pdf/2611.00966v1)

## 4. An almost-all theorem for the entire operator

Let $Y\ge e^{10}$. In this section $\sum_N^*$ denotes a sum over even targets in the indicated interval, and $L_Y=\log(2Y)$. Then
$$
 \sum_{Y<N\le2Y}^{*}\|T_N^{\rm win}\|_{\rm HS}^2
 \ll_A Y L_Y^{-A}\quad(A>0),\qquad
 \sum_{Y<N\le2Y}^{*}\|T_N^{\rm win}\|_{\rm HS}^2
 \ll Y^{1/2}L_Y^3\quad\text{under global Dirichlet GRH}.                    \tag{9}
$$
Both estimates therefore hold with the squared operator norm in place of the squared HS norm. The second assumes the zero-location statement for every primitive Dirichlet $L$-function, including $\zeta$. It can use that conclusion from Alpöge's announcement as an external input. [Alpöge, original statement](https://alpo.ge/remark.pdf)

### 4.1 A common integration box

Put $r=7/6$. Four intervals of ratio $r$ cannot cover a dyadic block: $r^4=2401/1296<2$. Use **five** adjacent blocks starting at $r^jY,\ 0\le j\le4$, clipping the last at $2Y$, since $r^5>2$. Fix one left endpoint $X$. If $X<N\le rX$, then $J_N^2\subset B=[X/3,7X/9]^2$. Throughout $B$, both coordinates are less than $N$, and $x+y\le14X/9<2N$. The same family exclusion as in §1 applies. By nonnegativity, enlarging the integration square and majorizing the positive density in (7) gives
$$
 \sum_{X<N\le rX}^{*}\|T_N^{\rm win}\|_{\rm HS}^2
 \ll X^{-6}\iint_B\sum_{X<N\le rX}^{*}|\Delta_N(x,y)|^2\,dx\,dy.          \tag{10}
$$
The finite sum interchanges with the integral. All implicit constants in the rest of this section are uniform on these boxes.

Choose a fixed $C_c^\infty((1/9,1))$ function equal to one on $[2/9,7/9]$, multiply it by $\sqrt u$, and call the resulting function $w_0(u)$. Let
$$
 f_x(t)=w_0(t/X)\mathbf1_{t\le x},\quad
 U_x(\theta)=\sum_n\Lambda(n)f_x(n)e(n\theta),\qquad
 V_x(\xi)=\int f_x(t)e(t\xi)\,dt,\qquad e(t)=e^{2\pi it}.
$$
For $n+m=N,\ n\le x,\ m\le y$, each variable is at least $N-7X/9>2X/9$. Thus the Fourier coefficient $\widehat{U_xU_y}(N)$ is the unrestricted arithmetic sum divided by $X$, and $(f_x*f_y)(N)=I_N(x,y)/X$. We use $\widehat F(k)=\int_0^1 F(\theta)e(-k\theta)d\theta$ for periodic functions. Removing nonunits costs $O(\omega(N)L_Y^2)$ for these *divided* coefficients. Indeed if a prime dividing $N$ divides one summand, both nonzero summands must be powers of that same prime. For unequal exponents the smaller is exactly its valuation in $N$, and the partner is determined. Equal exponents give at most one further pair per prime. This error can be squared and summed for a cost $O(XL_Y^6)$.

### 4.2 Circle estimates and the model coefficient

In this subsection $x,y\in[X/3,7X/9]$. Uniformly, $|V_x(\xi)|\ll\min(X,1/|\xi|)$ by bounded variation. For the unconditional estimate take $P=\lfloor L_Y^B\rfloor$ with $B$ chosen sufficiently large depending on the requested log saving. It suffices to treat $X$ sufficiently large in terms of $B$, since bounded blocks are covered by (6). Use disjoint cores $\theta=a/q+\xi\bmod 1,\ q\le P,\ (a,q)=1,\ |\xi|\le 2P/(qX)$. For the GRH estimate use $P=\lfloor\sqrt X\rfloor$ and core radii $1/(2qP)$. Overlap at endpoints can be ignored. In either case define $M_x(\theta)=\mu(q)V_x(\xi)/\varphi(q)$ on the cores and zero elsewhere. Parseval, the Chebyshev bound and real-line Plancherel imply
$$
 \int_0^1 |U_x|^2\ll XL_Y,\qquad
 \int_0^1 |M_x|^2\ll X\sum_{q\le P}1/\varphi(q)\ll XL_Y.                 \tag{11}
$$
For the last sum, expand $q/\varphi(q)=\sum_{d\mid q}\mu^2(d)/\varphi(d)$ and use $\sum_d\mu^2(d)/(d\varphi(d))<\infty$.

For completeness the model can be replaced by the full singular series **in mean square**, including when $P$ is only polylogarithmic. Sum the numerators of a fixed denominator before bounding any missing integral. This gives the Ramanujan sum $c_q(k)$ with $|c_q(k)|\le(q,k)$ for squarefree $q$. Extending one core integral of $V_xV_y$ costs $O(qX/P)$. The full real-line integral is the convolution by Fourier inversion, and has magnitude $O(X)$. The infinite arithmetic sum $\sum_q\mu(q)^2c_q(k)/\varphi(q)^2=\mathfrak S(k)$ for positive even $k$ by the absolutely convergent Euler product. Both errors together are bounded by
$$
 \frac{CX}{\sqrt P}\sum_{q\ge1}\frac{\mu(q)^2 q^{1/2}(q,k)}{\varphi(q)^2}
 \ll \frac X{\sqrt P}\sum_{d\mid k}d^{-1/4}.                              \tag{12}
$$
Indeed for $q\le P$, $q/P\le(q/P)^{1/2}$, and for $q>P$ the same square root exceeds one. Use $\varphi(q)^{-2}\ll q^{-2+1/4}$, expand $(q,k)\le\sum_{d\mid(q,k)}d$, then sum the convergent multiples of $d$. The divisor sum on the right has bounded mean square: its squared sum over $k\le 2X$ is at most $2X\sum_{d,e}d^{-1/4}e^{-1/4}/[d,e]\ll X$, by writing $d=gu,e=gv,(u,v)=1$. Hence the model-replacement cost in squared sum is $O(X^3/P)$, uniformly for $x,y$. This step avoids a pointwise divisor bound that would destroy the polylogarithmic saving.

**Unconditional arcs.** On the small-denominator cores expand the additive character in residue classes and use partial summation. The supremum of $|U_x-M_x|$ there is $O_C(XL_Y^{-C})$ for every fixed $B,C$. Indeed Bombieri–Vinogradov with its maximal endpoint version bounds each residue-class remainder for $q\le P$ by $O_D(XL_Y^{-D})$, for each fixed $D$, and the total partial-summation multiplier is $O(q(1+X|\xi|))=O(P)$. Nonunit prime powers for $q$ cost $O(L_Y^2)$. For the complement use Dirichlet approximation of order $\lfloor X/P\rfloor$. Outside the cores its denominator satisfies $P<q\le X/P$ and $|\theta-a/q|\le q^{-2}$. Vaughan's prime exponential-sum estimate and bounded variation give
$$
 |U_x(\theta)|\ll(XP^{-1/2}+X^{4/5})L_Y^4 .
$$
Partial summation needs only endpoints $t\asymp X$ because $w_0$ vanishes at the lower cutoff. This minor-arc input is additional to Bombieri–Vinogradov. Taking $B$ sufficiently large gives any fixed log saving. By Bessel applied to $(U_x-M_x)U_y+M_x(U_y-M_y)$ and (11), the squared coefficient error is $O_A(X^3L_Y^{-A})$. Combine (12), the nonunit estimate and (10), remembering $\Delta_N=X$ times the divided error. Integration over $B$ costs $O(X^2)$, so the contribution to (10) is $O_A(XL_Y^{-A})$. [Montgomery–Vaughan, prime exponential-sum estimate, §17.2](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf) · [Vaughan, binary exceptional-set circle method](https://personal.science.psu.edu/rcv4/personal/Publications/StLouis72.pdf)

### 4.3 Global GRH with a sharp moving endpoint

The extra argument for a sharp cutoff is needed here. A fixed smooth-weight estimate does not give a pointwise bound of the same strength at a jump. For a function of the endpoint define $\|H\|_x^2=X^{-1}\int_{X/3}^{7X/9}|H(x)|^2dx$. Under GRH for all primitive Dirichlet functions, including zeta, we claim for $q\le\sqrt X,\ |\xi|\le1/(q\lfloor\sqrt X\rfloor)$ that
$$
 \left\|U_x(a/q+\xi)-\frac{\mu(q)}{\varphi(q)}V_x(\xi)\right\|_x
 \ll (qX)^{1/2}(1+X|\xi|)^{1/2}L_Y .                                      \tag{13}
$$
Here and below the norm integrates both real and imaginary parts via squared absolute value.

**Proof.** First consider a primitive character of conductor $d\le q$ and subtract its pole term if principal. Put $z=\log(x/X)$, in a fixed compact interval, $v=\log(t/X)$, $A(v)=e^{v/2}w_0(e^v)$, $\psi(v)=2\pi\xi X e^v$, $B_0=1+X|\xi|$. The $x$-norm is equivalent to $L^2(dz)$ on this interval. The distributional explicit formula for the weighted sum has nontrivial-zero contributions, up to a common sign,
$$
 X^{1/2+i\gamma} I_\gamma(z),\qquad
 I_\gamma(z)=\int_{-\infty}^z A(v)e^{i\psi(v)+i\gamma v}\,dv .
$$
To justify the formula with this endpoint, test first against a smooth compactly supported function $h(z)$. The inserted factor $\int_v^\infty h(z)dz$ gives a smooth compact Mellin test after multiplication by $w_0(e^v)$, so the ordinary explicit formula applies. The trivial zeros contribute $O(1)$ uniformly, by summing $\int_{X/9}^X t^{-1-j}dt,\ j\ge0$, for large $X$. The standard formula for smooth tests follows by moving the contour of $-L'/L$ in Mellin inversion. For the nontrivial zeros counted with multiplicity, there are $O(\log(2d(2+|j|)))$ in every unit height interval $[j,j+1]$. This follows, for instance, by taking the real part of the logarithmic derivative of the completed function at $2+ij$, using Stirling and the convergent Dirichlet series there. The following bounds establish convergence in $L^2(dz)$, identifying the tested expression with the original sharp sum almost everywhere. [Helfgott, explicit formula for twisted prime sums](https://webusers.imj-prg.fr/~harald.helfgott/anglais/PartIV.pdf)

For $|\gamma|\le C_1 B_0$, choose $C_1$ a fixed large constant. For each $z$, $I_t(z)$ is the Fourier transform in $v$ of a bounded, compactly supported truncated amplitude. Therefore $\int_{\mathbb R}(|I_t(z)|^2+|\partial_t I_t(z)|^2)dt\ll1$, uniformly in $z,\xi$, by Plancherel, including after multiplication by $v$. On each unit interval in $t$, the squared supremum is bounded by a constant times this local Sobolev integral. Cauchy–Schwarz over the intervals, with the squared local zero counts as weights, gives $\sum_{|\gamma|\le C_1B_0}|I_\gamma(z)|\ll\sqrt{B_0}L_Y$.

For $|\gamma|>C_1 B_0$ one has $|\gamma+\psi'|\ge|\gamma|/2$ on the support. Integrating twice by parts with the full phase yields
$$
 I_\gamma(z)=\frac{A(z)e^{i\psi(z)+i\gamma z}}{i\gamma}
                +O\!\left(\frac{B_0}{|\gamma|^2}\right).
$$
After the first integration the boundary denominator is $i(\gamma+\psi'(z))$. Replacing it by $i\gamma$ costs $O(B_0/|\gamma|^2)$. In the second integration the differentiated amplitudes are bounded using $\|\psi^{(j)}\|_\infty\ll_j B_0$ for $1\le j\le3$ and two bounded derivatives of $A$; the remaining boundary and integral are $O(|\gamma|^{-2})$. The displayed remainders sum absolutely to $O(L_Y)$ by the unit zero count.

For $H<|\gamma|\le2H,\ H\ge C_1B_0$, the squared local $L^2_z$ norm of $\sum X^{i\gamma}e^{i\gamma z}/\gamma$ is $O(H^{-1}\log^2(2d(2+H)))$. To see this, majorize the $z$-interval indicator by a fixed nonnegative smooth bump. Its Fourier transform is $O((1+|\gamma-\gamma'|)^{-2})$. Grouping both height variables into unit bins and using the summability of $(1+|j-j'|)^{-2}$ bounds the resulting quadratic form by the sum of squares of the absolute coefficient masses in the bins. Each mass is $O(\log(2d(2+H))/H)$ and there are $O(H)$ bins. The dyadic **norms** are summable, with total $O(L_Y/\sqrt{B_0})$. This proves the primitive-character estimate $O(\sqrt X\sqrt{B_0} L_Y)$ in endpoint mean square. In particular the high-zero boundary series has not been estimated by its divergent absolute sum.

On the units modulo $q$, the absolute sum of the character coefficients of $e(an/q)$ is at most $\sqrt{\varphi(q)}$ by finite Parseval. The principal coefficient is $\mu(q)/\varphi(q)$. Replacing imprimitive characters by their inducing characters or counting omitted nonunits costs $O(L_Y^2)$ per character before these coefficients are summed. Minkowski's inequality now proves (13).

On the GRH cores, (13) gives $\|U_x-M_x\|_x\ll X^{3/4}L_Y$. Off the cores, Dirichlet approximation of order $P$ gives the same estimate for the residual from its own main term. The additional main term there is $O(Pq/\varphi(q))$ because $|\xi|>1/(2qP)$ and $|V_x(\xi)|\ll1/|\xi|$. It is absorbed uniformly, for instance by $q/\varphi(q)\ll\log(2q)$. Consequently
$$
 \sup_{\theta}\|U_x(\theta)-M_x(\theta)\|_x^2\ll X^{3/2}L_Y^2 .
$$
At fixed $\theta$ the two endpoint integrals in $x$ and $y$ are independent. Integrate Bessel's inequality on their product, use the last supremum on each error factor, and (11) on the remaining factor. This gives
$$
 X^{-2}\iint_B\sum_k
    |\widehat{U_xU_y-M_xM_y}(k)|^2\,dx\,dy
 \ll X^{5/2}L_Y^3 .
$$
The model tail in (12) costs $O(X^{5/2})$; the unit correction is smaller. Multiplication by $X^2$ restores the squared $\sqrt{n(N-n)}$ scale. Equation (10) therefore gives $O(X^{1/2}L_Y^3)$, and the five-block cover proves (9). The GRH input concerns all relevant characters, not just conductors dividing one target. No proof of GRH is embedded in the Lean package.

**What the first-moment papers imply.** Languasco–Zaccagnini, Theorem 1, bound the error in the *sum* of the full Goldbach representation function after subtracting the main term and explicit zeta-zero terms under ordinary RH. Bhowmik–Schlage-Puchta also study that first moment. Opposite signed coefficient errors can cancel in such a sum. Neither theorem supplies an upper bound for a sum of **squared** subinterval discrepancies at independent endpoints. Neither partial summation nor Bessel turns their first-moment saving into the desired endpoint second moment. The exponent proved for (9) here is 3. We give neither a log-squared or log-free estimate nor a lower bound proving the exponent 3 optimal. [Languasco–Zaccagnini, Theorem 1](https://arxiv.org/pdf/1011.3198) · [Bhowmik–Schlage-Puchta](https://arxiv.org/abs/0806.3295)

### 4.4 Exceptional sets

For $h\ge1$, each target with $\|T_N^{\rm win}\|_{\rm op}>S/h$ costs at least $h^{-2}$ in (9), since $S\ge1$. Unconditionally take $h=\log(2Y)$ and use (9) with exponent $A+2$. Off $O_A(YL_Y^{-A})$ even targets, the norm ratio is at most $1/\log(2Y)$. Dyadic summation gives $O_A(X(\log(2X))^{-A})$ exceptions up to $X$, using the trivial bound for the initial segment $N\le\sqrt X$. This defines one density-one set on which $S^{\rm win}$ holds, with all fixed log savings in its complement.

Under global GRH, a fixed positive threshold for $\|T_N^{\rm win}\|/S$ has $O(\sqrt X\log^3(2X))$ exceptions up to $X$. For a nondecreasing $h(X)\to\infty$, a vanishing threshold $1/h(N)$ gives $O(h(X)^2\sqrt X\log^3(2X))$ exceptions by dyadic summation; for example take $h(X)=\log\log(10X)$. For centered genuine-prime existence it suffices to take a **fixed** threshold strictly below (4) and use (5). Hence the GRH exceptional count for genuine $p+q=N$ with $p,q\in J_N$ is $O(\sqrt X\log^3(2X))$, without the growing $h(X)^2$. This last count follows from the operator estimate. For comparison, the recent additive-energy theorem for unrestricted missing sums gives a smaller counting bound under GRH. Its stated localized condition puts one prime in $[X/10,X/6]$; it supplies no bound on (10). [Additive energy and the exceptional set, Theorem 1 and Proposition 3](https://hexagonmath.org/pdf/2611.01316v1)

## 5. Formal statements and reproducibility

The standalone Lean 4.36.0 package has an empty package dependency list. It uses finite arithmetic and rational cuts, together with ordered-field statements where the scalar field is arbitrary.

| Kernel-checked result | Interpretation in the continuum |
|---|---|
| The support mask fixes any preimage whose two differential terms vanish off the window. Compression by a self-adjoint projection preserves its quadratic form on every fixed vector. Both shift families and all higher sum periods are excluded in the physical and common integration boxes. The signed finite-atom quadratic form reduces to the product of the two tails in `cumulative_bilinear`. | Differentiation of the smooth preimage, Fubini and the Hardy-unitary identification give (1)–(3). The package also checks the two endpoint signs for the rational shooting bracket and its tail ratio. Section 1 identifies the Sturm–Liouville eigenvalue. The interval lab converts it to the limiting quotient. |
| The actual residue sets of $n(N-n)$ have the specified period counts. Optimal finite Selberg weights, the harmonic denominator, all eligible unit prime powers, and the two small-base slots give `scalar_sieve`. `all_even_natural` bounds the computable rational majorant by 761. `natural_step_operator` proves the corresponding weighted-matrix and HS inequalities for arbitrary cell measures. | Formula (7), the elementary logarithm and Euler-product estimates of §2, and convergence of step kernels identify the majorant with an upper bound for the integral operator. The asymptotic sieve constant 4 uses the cited analytic sieve theorem. |
| `hs_32768` and `hs_33646` evaluate the rational upper cut. The trial test recognizes exactly the ordinary primes. `signed_cell_square` handles saturated integer subtractions. The Fredholm product can vanish only at a factor zero. Both concrete quaternion critical-line theorems use the modulus-specific arithmetic cuts for all even trace powers. | The real enclosures of elementary functions, cofinality of the upper sums, the spectral theorem, and uniqueness of the moment measure are established or invoked in §3. They identify these predicates with the Lebesgue integral and the Fredholm determinant. The package does not construct a real Hilbert space or prove the spectral theorem. |
| `dyadic_cover`, `common_box_moment`, `shrinking_threshold_count` and `centered_exception_count` prove the five-block geometry, finite-target Fubini interchange and exceptional counts from the corresponding moment bounds. `centered_exception_count` pays explicitly for proper powers and concludes ordinary primality in both physical windows. | The real-line integrals, Bombieri–Vinogradov, Vaughan's minor-arc bound, the explicit formula and the analytic second-moment estimates are proved or cited in §4. The package does not formalize these analytic inputs. |

For the natural-scale majorant take $R=\lfloor N^{1/10}\rfloor$ and $D=R^2$. The sieve proof in §2 applies at these levels since $D\le N^{1/5}$. Let $C_N$ count all nonzero eligible ordered pair weights, $c=\prod_{p\mid N,\ p\le D}(1-1/p)^{-1}$, and $\sigma=\max(1,c/2)\le S$. Define
$$
 V=\min\left(100(H_R^{(1)})^2,\ \frac{14N}{D^4},\
                   \frac{N}{2D\lfloor\log_2N\rfloor}\right).
$$
The three scalar estimates of §2 give $L^2\le V$. The finite sieve with the exact count of the small-base slots proves $C_NV\le215 N\sigma$ by applying one of the three bounds for $V$ to each term. Hence
$$
 \frac{\|T_N^{\rm win}\|_{\rm op}}{S}
 \le\frac{\|T_N^{\rm win}\|_{\rm HS}}{S}
 \le\frac{99}{14}\max\left(\frac{C_NV}{2N\sigma},\frac16\right)\le761.
$$
For the step-operator assertion use the positive measure $w(u)\,du/(9/8)$, of mass at most one. The corresponding kernel contains the factor $2\pi(9/8)\le99/14$. [Effective sieve and rational majorant](../../lean/LiLiuSubspaceProjection1Plus1/LiLiuSubspaceProjection1Plus1/Natural.lean) · [Finite operator bounds](../../lean/LiLiuSubspaceProjection1Plus1/LiLiuSubspaceProjection1Plus1/Enclosures.lean)

The finite Selberg diagonalization adapts the project's `UnitBoundedRigidity` proof. The prime extraction and Hamilton product calculations adapt the preceding `LiLiuHardyOperator1Plus1` package. Their definitions and proofs are included locally. The Python lab uses NumPy and imports directed elementary primitives and the integer prime sieve from the adjacent Wave 16 lab. [Selberg diagonalization](../../lean/UnitBoundedRigidity/UnitBoundedRigidity/SelbergLambda2.lean) · [Previous Hardy-operator package](../../lean/LiLiuHardyOperator1Plus1/LiLiuHardyOperator1Plus1.lean)

Run the following from the workspace root. Each verification process has a 12 GiB memory cap and a single Lean thread.

```sh
guard() {
  systemd-run --user --scope -p MemoryMax=12G \
    env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
(
  cd lean/LiLiuSubspaceProjection1Plus1 || exit 1
  guard lake build &&
  guard lake env lean VerifyAxioms.lean &&
  guard lake env leanchecker --fresh LiLiuSubspaceProjection1Plus1
) &&
(
  cd tracks/wave17_1plus1_liliu_subspace_projection || exit 1
  guard python3 window_operator_lab.py --verify
)
```

The declaration audit checked 1,234 declarations, including 626 public and 223 private theorem declarations (compiler-generated theorems included). The only axioms in their transitive closures were `propext`, `Classical.choice` and `Quot.sound`. The source contains 211 explicitly written theorem declarations. The package build, axiom audit, fresh replay of the imported environment and Python recomputation of all 17 enclosures and both limiting variational constants completed successfully. [Axiom audit](../../lean/LiLiuSubspaceProjection1Plus1/VerifyAxioms.lean) · [Saved numerical enclosures](results.json)
