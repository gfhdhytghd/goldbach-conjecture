# Track Z1 · The truncated divisor sum and binary Goldbach

For every even \(N\), the exact threshold for **two primes** is the proper-prime-power contribution minus the computed truncated main term. A fixed positive fraction of the Hardy–Littlewood main term gives a stronger, sufficient certificate. Its converse would require a quantitative lower bound on the number of representations. The coefficient for an interior upper majorant with the two specified correlation asymptotics is exactly \(\kappa(2-\kappa)\).

## 1. Ordered convolution and the exact threshold

Use natural logarithms. Write \(\theta(n)=1_{\mathbb P}(n)\log n\), \(\Lambda(p^k)=\log p\) for primes \(p\) and \(k\ge1\), and zero elsewhere. For a real \(R>0\), let \(b_d=\mu(d)\log(R/d)1_{d\le R}\) and \(g(n)=\Lambda_R(n)=\sum_{d\mid n}b_d\). The additive convolution is over \(1\le n<N\). Write
\[
 M=(\Lambda*g)(N),\quad Q=(g*g)(N),\quad A_R=2M-Q,\quad
 E_R=((\Lambda-g)*(\Lambda-g))(N).
\]
The change of variable \(n\mapsto N-n\) interchanges the mixed factors. Expansion gives \(R_\Lambda=A_R+E_R\), exactly, including the diagonal \(n=N/2\). The identity holds for every integer \(N\ge1\) over every commutative ring.

Let \(P_N\) be the sum of \(\Lambda(n)\Lambda(N-n)\) over pairs with at least one proper prime power \(p^k,\ k\ge2\), counting a pair with two such entries once. Thus
\[
 R_\theta=A_R+E_R-P_N,\qquad
 0\le P_N\le 2\sqrt N\,(\log N)^2.
\]
Indeed, each base \(p\le\sqrt N\) contributes at most \(\log N\) to the sum of \(\log p\) over its proper powers below \(N\). There are at most \(\sqrt N\) bases, the opposite weight is at most \(\log N\), and either endpoint can be a proper power. Since each true-prime pair has positive weight, the exact pointwise equivalence is
\[
 \boxed{\quad \exists p,q\in\mathbb P,\ p+q=N\quad\Longleftrightarrow\quad
 E_R(N)>P_N-A_R(N).\quad}                                      \tag{1}
\]
This holds even when the residual or the main term is negative.

For even \(N\) put
\[
 S_N=\mathfrak S(N)=2C_2\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2},
 \qquad C_2=\prod_{p>2}(1-(p-1)^{-2}),\qquad H_N=S_N N .
\]
In particular \(S_N\ge2C_2>0\). At any cutoff for which \(A_R/H_N\to1\) pointwise along all even \(N\), the identity gives
\[
 R_\theta/H_N=1+E_R/H_N+o(1).
\]
Consequently \(\liminf R_\theta/H_N>0\) is equivalent to the existence of a **fixed** \(\eta>0\) with \(E_R\ge-(1-\eta)H_N\) eventually. One can decrease \(\eta\) to absorb the errors in either direction. This implies strong binary Goldbach for all sufficiently large even integers. Bare existence of a pair supplies only a positive weight, with a single unordered pair contributing at most \(2\log^2N=o(H_N)\). No reverse implication from bare existence to a positive proportion is established. The equality in (1) identifies precisely where a proof of that stronger assertion would have to enter.

## 2. Unconditional pointwise estimates

The CRT count for \(d\mid n,\ e\mid N-n\) vanishes unless \((d,e)\mid N\). In the compatible case there is exactly one class modulo \([d,e]\), containing \(N/[d,e]+O(1)\) admissible integers. Since \(\sum |b_d|\le\int_1^R\lfloor t\rfloor\,dt/t\le R\) for \(R\ge1\),
\[
 Q=NK_R+O(R^2),\qquad K_R=\sum_{\substack{d,e\le R\\(d,e)\mid N}}\frac{b_db_e}{[d,e]} . \tag{2}
\]
Both additive reflection and translation by \(N\) give the same kernel. This permits use of the *divisor sum* evaluated in the nonzero-shift case of Goldston–Yıldırım, including when the shift equals the size of the interval. Their condition here is \(\log(2N)\ll\log R\). Equations (2.32)–(2.35) and the subsequent contour estimate give \(K_R=S_N+O(\exp(-c\sqrt{\log R}))\) in this range. The Euler factors and residue that fix the constant are computed below. The analytic evaluation uses cancellation in the Möbius function beyond the elementary CRT count. [Goldston–Yıldırım III, §2, Theorem 2.1 and its proof](https://arxiv.org/pdf/math/0209102)

The local factors of the pre-truncation Dirichlet series for \(K_R\), **before** the two logarithmic weights are applied, are
\[
 F_p(s,t)=1-\frac{x+y}{p}+1_{p\mid N}\frac{xy}{p},\qquad x=p^{-s},\ y=p^{-t}.
\]
Divide by \((1-x/p)(1-y/p)\) and call the resulting Euler product \(J_N(s,t)\). Thus \(F=J_N/(\zeta(1+s)\zeta(1+t))\). Logarithmic Perron kernels \(R^s/s^2,R^t/t^2\) encounter a simple zero of each zeta reciprocal at zero with derivative \(1\). The double residue is \(J_N(0,0)\). Each prime dividing \(N\) contributes \(p/(p-1)\); each other prime contributes \(p(p-2)/(p-1)^2\). Their product is \(S_N\), including the factor 2. For each fixed \(B>0\), \(R=\sqrt N/(\log N)^B\) therefore gives
\[
                         Q=H_N+O_B(N/(\log N)^{2B}).             \tag{3}
\]
There is no log loss in the rounding estimate.

The endpoint in the mixed term is \(N-1\). In the usual inclusive notation for \(\psi\),
\[
 M=\sum_{d\le R} b_d\,\psi(N-1;d,N\bmod d)
   =N T_R+\mathcal E,\qquad
 T_R=\sum_{\substack{d\le R\\(d,N)=1}}\frac{b_d}{\varphi(d)}.    \tag{4}
\]
Using \(\psi(N;d,N\bmod d)\) in the exact sum would add \(\Lambda(N)\sum b_d\). If \(g_0=(d,N)>1\), every term counted is a multiple of \(g_0\). A nonzero Mangoldt term then requires \(g_0\) to be a power of a single prime \(p\), and the entire progression contributes at most \(\lfloor\log N/\log p\rfloor\log p\le\log N\). This bounds all nonreduced classes by \(O(R\log N)\). Replacing \(N-1\) by \(N\) in the reduced main term costs at most \(R\). With \(D(x,d)=\max_{(a,d)=1}|\psi(x;d,a)-x/\varphi(d)|\),
\[
 |\mathcal E|\ll R\log N+(\log R)\sum_{d\le R}D(N-1,d).
\]

The Euler product for the one-variable sum is
\[
 \prod_{p\nmid N}\left(1-\frac{p^{-s}}{p-1}\right)
                 =J_N(s,0)/\zeta(1+s).
\]
Goldston–Yıldırım I, Lemma 2.1 with \(j=1,k=N\), evaluates \(T_R=S_N+O(e^{-c\sqrt{\log R}})\) uniformly when \(\log(2N)\ll\log R\). Apply Bombieri–Vinogradov with exponent \(A+2\) to absorb the weight and the endpoint. For each \(A>0\), choose \(B\ge B(A)\) sufficiently large. Then, for every sufficiently large even \(N\),
\[
             M=H_N+O_A(N/(\log N)^A).                            \tag{5}
\]
The maximum over reduced residues allows the residue \(N\bmod d\) to vary with \(d,N\). This is a pointwise statement in \(N\). Standard BV supplies \(B\) **after** \(A\). It supplies no arbitrary-\(A\) assertion at one preassigned \(B\) by this argument. At \(R=N^{0.45}\), (5) holds unconditionally for **every** fixed \(A\), since this cutoff eventually lies below every required logarithmic level. [Goldston–Yıldırım I, Lemma 2.1 and (5.7)](https://math.colgate.edu/~integers/d5/d5.pdf) · [Bombieri, On the large sieve](https://doi.org/10.1112/S0025579300005313)

For the one-point mean, direct counting yields \(\sum_{n\le x}\Lambda_R(n)=xU(R)+O(R)\), where \(U(y)=\sum_{m\le y}\mu(m)\log(y/m)/m\). Here \(U(R)=1+O(e^{-c\sqrt{\log R}})\). For example \(U(2)=\log 2\); the displayed \(O(R)\) accounts only for rounding. Dividing each weight by \(\log R\) divides the shifted two-weight main term by \((\log R)^2\), and the mixed main term by \(\log R\). A repeated shift has a different diagonal: its unnormalized second moment has leading term \(x\log R\), so its normalized second moment has leading term \(x/\log R\) in a range with negligible remainder. [Goldston–Yıldırım I, Lemma 2.1](https://math.colgate.edu/~integers/d5/d5.pdf) · [Goldston–Yıldırım III, Theorem 2.1](https://arxiv.org/pdf/math/0209102)

## 3. The GRH pointwise power saving and the cancellation of both edge terms

Here \(2\le R\le\sqrt N\). Write \(J_N(s,t)=\sum h_N(a,b)a^{-s}b^{-t}\). For any fixed \(0<\sigma<1/2\) and any \(\epsilon>0\),
\[
                 \sum_{a,b}|h_N(a,b)|(ab)^\sigma\ll_{\sigma,\epsilon}N^\epsilon. \tag{6}
\]
Indeed the local factor is \(1+(1_{p\mid N}/p-1/p^2)xy/((1-x/p)(1-y/p))\). Expand both geometric denominators absolutely at \(|x|=|y|=p^\sigma\). The good primes contribute a convergent product \(1+O(p^{-2+2\sigma})\). The exceptional primes contribute \(1+O(p^{-1+2\sigma})\) per prime; for large \(p\) this is at most \(p^\epsilon\). The finitely many smaller primes cost a constant independent of \(N\).

Under RH, \(V(y)=\sum_{m\le y}\mu(m)/m\ll_\sigma y^{-\sigma}\). This follows by partial summation from the RH Mertens bound and \(\sum\mu(m)/m=0\). Put \(U=V=0\) for \(0<y<1\). For \(y\ge1\), \(U(y)=\int_1^y V(t)\,dt/t\). The integral to infinity is \(1\), since its Abel limit is \(\lim_{s\downarrow0}1/(s\zeta(1+s))=1\). Hence \(|U(y)-1|\ll_\sigma y^{-\sigma}\) for **all** \(y>0\). Only ordinary RH is used for this input. [Maier–Montgomery, The sum of the Möbius function, §1](https://doi.org/10.1112/blms/bdn119)

Multiplying absolutely convergent Dirichlet series first on the positive half-planes and inserting the two logarithmic cutoffs gives exact identities
\[
 K_R=\sum h_N(a,b)U(R/a)U(R/b),\qquad
 T_R=\sum h_N(a,b)U(R/a),\qquad S_N=\sum h_N(a,b).
\]
The second formula follows from the one-variable Euler product in §2. Symmetry supplies the same formula with \(b\). In particular
\[
 2T_R-K_R=S_N-\sum_{a,b}h_N(a,b)(U(R/a)-1)(U(R/b)-1)
          =S_N+O_{\epsilon}(N^\epsilon R^{-1+\epsilon}).         \tag{7}
\]
Here and below shrink the auxiliary epsilon exponents before combining them. Each edge error alone has only the bound \(O_\epsilon(N^\epsilon R^{-1/2+\epsilon})\). Equation (7) cancels **both**.

The sharp logarithmic tail in the question also follows. The partial sums \(\sum_{d\le y,(d,N)=1}\mu(d)/\varphi(d)\) equal \(\sum h_N(a,b)V(y/a)\), which is \(O_{\sigma,\epsilon}(N^\epsilon y^{-\sigma})\). Partial summation bounds the tail weighted by \(\log d\) by \(O_{\sigma,\epsilon}(N^\epsilon R^{-\sigma}\log(2R))\). Its full sum with weight \(-\log d\) is \(S_N\), by differentiating the one-variable series at zero or by integrating those partial sums. The Euler factors \(p-1\) are essential. Multiplying the single-edge estimate by \(N\) costs \(N^{3/4+\delta/2+\epsilon}\) at the proposed radius, which exceeds the requested exponent for \(\delta>1/6\).

Dirichlet GRH gives \(D(x,d)\ll\sqrt x\log^2(2xd)\), uniformly for \(d\le\sqrt N\), by the character explicit formula. In (4) use \(\sum |b_d|\le R\). Combining (2), (4) and (7) gives
\[
 A_R=H_N+O_\epsilon\!\left(R\sqrt N\log^2(2N)+R^2+
                         N^{1+\epsilon}R^{-1+\epsilon}\right).
\]
For \(R=N^{1/2-\delta}\), the three exponents, apart from epsilon, are \(1-\delta,\ 1-2\delta,\ 1/2+\delta\). Therefore for \(0<\delta<1/4\) (also at equality)
\[
                         A_R=H_N+O_\epsilon(N^{1-\delta+\epsilon}). \tag{8}
\]
This estimates the two computed correlations. The individual \(E_R(N)\) in (1) remains. A stronger dyadic **average** bound for \(E_R\), valid for both moving cutoffs, is proved in [the RMS derivation](RMS.md).

## 4. The upper-majorant coefficient and the endpoint loss

Let \(w\ge\theta\) on \(I=[R_0,N-R_0]\cap[1,N-1]\). Write \(D=w-\theta\) and \(u_-=\max(0,-u)\). Reflection preserves \(I\). The exact decomposition and nonnegativity on \(I\) imply
\[
 R_\theta\ \ge\ 2(\theta*w)(N)-(w*w)(N)-E_{\rm end},\qquad
 E_{\rm end}=\sum_{n\notin I,\ 1\le n<N}\big(D(n)D(N-n)\big)_-.         \tag{9}
\]
An interior inequality alone leaves the endpoint products unrestricted. For example, take \(N=10,\ R_0=4\), set \(w(3)=0,\ w(7)=2\log7\) and \(w=\theta\) elsewhere. Then \((D*D)(10)=-2\log3\log7\). A global majorant has \(E_{\rm end}=0\).

Suppose the mixed and square correlations are respectively \((\kappa+o(1))H_N\) and \((\kappa^2+o(1))H_N\), and \(E_{\rm end}=o(H_N)\), for all sufficiently large even targets. Dividing (9) by \(H_N\) gives
\[
                      R_\theta/H_N\ge\kappa(2-\kappa)+o(1).              \tag{10}
\]
The coefficient is positive exactly for \(0<\kappa<2\), vanishes at \(0,2\), and is negative for \(\kappa>2\). At \(4\) it is \(-8\). At \(2-\eta\) it is \(\eta(2-\eta)\), strictly positive for fixed \(0<\eta<2\). This proves the true-prime conclusion under the stated correlations and endpoint control. Only a lower estimate for the mixed correlation and an upper estimate for the square are needed. If the gap to two shrinks, the errors must be smaller than the surplus. No distribution theorem for an unspecified hybrid majorant follows from (9).

## 5. Selberg normalizations and what the constants 4 and 2 measure

Write \(z\) for the **divisor** cutoff in one Selberg square, and \(D\) for the level of distribution available to evaluate its expansion. The expansion can involve moduli up to \(z^2\). At density \(1/p\), the optimal Selberg quadratic form with \(\lambda_1=1\) has minimum \(1/G(z)\), where \(G(z)=\sum_{d\le z}\mu^2(d)/\varphi(d)=\log z+O(1)\). For this asymptotic factor its Dirichlet series as \(\zeta(1+s)K(s)\). Each \(K_p=(1+p^{-s}/(p-1))(1-p^{-1-s})\) has value 1 at zero, and the coefficient absolute norms at \(-\sigma\) have convergent product for any \(0<\sigma<1/2\). Convolving with the harmonic sum gives the claimed \(O(1)\). The usual normalization for the log-weighted primes multiplies by \(L=\log N\), giving the marginal factor \(L/\log z\). Track O proves the finite quadratic minimum. Its correlated two-sieve theorem is an upper bound. Neither finite statement alone specifies both correlation asymptotics in (10). [Track O, Selberg minimum](../../lean/UnitBoundedRigidity/UnitBoundedRigidity/SelbergLambda2.lean) · [Track O, correlated sieve bound](../../lean/UnitBoundedRigidity/UnitBoundedRigidity/CorrelatedTwoSieve.lean)

For an **explicit** Selberg-form majorant the correlations can in fact be checked. Take
\[
        W_z(n)=L\,\Lambda_z(n)^2/(\log z)^2,\qquad
        z=N^\alpha,\quad 0<\alpha<1/4,\quad R_0=\lfloor z\rfloor+1 .
\]
A prime \(p>z\) has \(\Lambda_z(p)=\log z\), so \(W_z(p)=L\ge\log p\); composites have \(\theta=0\). The endpoints cost \(O_\epsilon(zN^\epsilon)\), since \(|\Lambda_z(n)|\le\tau(n)\log z\) for \(1\le n<N\). The next calculation proves, uniformly as even \(N\) grows,
\[
 \frac{(\theta*W_z)(N)}{H_N}=\alpha^{-1}+o(1),\qquad
 \frac{(W_z*W_z)(N)}{H_N}=\alpha^{-2}+o(1).                            \tag{11}
\]
The coefficients of this square are the logarithmic Möbius weights. Equation (11) concerns this specified weight. The following proof evaluates its growing shift directly.

**Arithmetic reduction.** Before the normalizing factors, the square-square case is a four-divisor expansion. Each compatible tuple determines one residue class modulo the least common multiple of all four divisors. Thus the CRT error is \(O(z^4)=o(N)\), by the same absolute logarithmic-weight bound as in (2). In the mixed case replace \(\theta\) by \(\Lambda\) with error \(O_\epsilon(N^{1/2+\epsilon})\) by the proper-power bound and the divisor bound. The two divisors on the square side yield a modulus \(h=[d,e]\le z^2\). The nonreduced progressions cost \(O(z^2 L)\) by §2. For reduced progressions the absolute coefficient at squarefree \(h\) is at most \(L^2\tau(h)^2\). BV applies with arbitrary log saving because \(z^2=N^{2\alpha}\) and \(2\alpha<1/2\). For details, Cauchy–Schwarz bounds \(\sum \mu^2(h)\tau(h)^2 D(N-1,h)\) by the geometric mean of \(\sum D(N-1,h)\) and \(\sum\mu^2(h)\tau(h)^4D(N-1,h)\). Simple progression counting gives \(D(N-1,h)\ll NL/h\) here. The second sum is \(O(NL^{17})\) by \(\prod_{p\le z^2}(1+16/p)\ll L^{16}\). Thus the reduced error after weighting is \(O_A(N/L^A)\). Replacement of \(N-1\) by \(N\) in the main term costs \(O(z^2)\).

**Evaluation of the two kernels.** Use a block of two variables \(x=p^{-s},y=p^{-t}\) for each squared endpoint. Write \(B(x,y)=-x-y+xy\). In the one-block mixed kernel the local density series is \(1+B_1/(p-1)\) when \(p\nmid N\), and \(1\) otherwise. This uses the uniform model on reduced residue classes for the prime endpoint. In the two-block CRT kernel it is
\[
          1+(B_1+B_2+1_{p\mid N}B_1B_2)/p.
\]
At \(p\nmid N\) the two divisibility flags cannot both occur; at \(p\mid N\) their events coincide. These formulas retain that dependence.

Extract for every block the factor \(Z(s,t)=\zeta(1+s+t)/(\zeta(1+s)\zeta(1+t))\). Let \(J\) be the residual product, with \(h=1\) or \(2\) blocks, and \(j(\mathbf a)\) its Dirichlet coefficients. In both cases \(J(\mathbf 0)=S_N\): the single-block local \(Z_p(\mathbf 0)=1-1/p\); dividing the stated local densities by \((1-1/p)^h\) gives precisely the factors in §2. For some absolute \(C\),
\[
 \sum_{\mathbf a}|j(\mathbf a)|\big(1+\log\prod_i a_i\big)
                              \ll (1+\log\log(3N))^C .                    \tag{12}
\]
Indeed \(Z_p=(1-x/p)(1-y/p)/(1-xy/p)=1+B(x,y)/p+O_{\ell^1}(p^{-2})\), with the error in the sum of absolute power-series coefficients at unit radii. Geometric series give the same second-order bound after inversion and cancellation of the linear-in-\(1/p\) term. At \(p\nmid N\) the local quotient differs from 1 by \(O_{\ell^1}(p^{-2})\); at \(p\mid N\) the bound is \(O_{\ell^1}(p^{-1})\). Weighting by total monomial degree times \(\log p\) inserts at most a constant times \(\log p\) in these bounds, by differentiating the absolutely convergent geometric majorants. The norm product is bounded by \(\exp(O(1+\sum_{p\mid N}1/p))\); its first log moment gains at most \(O(1+\sum_{p\mid N}\log p/p)\). Splitting at \(p=\log N\) and using Mertens' estimates below the split bounds the product by a power of \(1+\log\log(3N)\) and the moment factor by \(O(1+\log\log(3N))\). This proves (12).

The logarithmically truncated \(Z\)-block at radii \(A,B\ge1\) equals
\[
   Z[A,B]=\sum_{v\le\min(A,B)}\frac{U(A/v)U(B/v)}v=\log\min(A,B)+O(1).
\]
The error is uniform: \(U(y)=1+O((1+\log y)^{-2})\) for \(y\ge1\), and the sum of this error with weight \(1/v\) is bounded uniformly, for instance by grouping \(v\) in dyadic intervals below \(\min(A,B)\). Set the block to zero when \(\min(A,B)<1\). At \(A=z/a_i,B=z/a_j\) it is \(O(1+\log z)\) and differs from \(\log z\) by \(O(1+\log(a_i a_j))\), including when a radius is below 1. Multiply the \(h\) blocks, telescope, and sum against \(j(\mathbf a)\). By (12) the result is
\[
       S_N(\log z)^h+
       O\!\left((1+\log z)^{h-1}(1+\log\log(3N))^C\right).
\]
The factorization follows by coefficient multiplication on positive half-planes; all residual coefficient sums used here converge absolutely by (12). This evaluates both arithmetic main terms. Multiplication by \(N\) and the factors \(L/(\log z)^2\) for each square proves (11).

**Fixed deficits and limits.** At \(z=N^{1/4-\delta}\) with a fixed \(0<\delta<1/4\), (11) gives \(\kappa=4/(1-4\delta)>4\). Its coefficient is below \(-8\); as \(\delta\downarrow0\) the coefficient tends to \(-8\). For an ideal distribution level \(D=N^{1-\delta}\) the nominal largest square cutoff is \(\sqrt D\), giving marginal factor \(2/(1-\delta)>2\). The upper linear sieve gives the same constant at the prime threshold \(y=\sqrt N\): with \(s=\log D/\log y=2(1-\delta)\) in \([1,2]\), \(F(s)=2e^\gamma/s\) and the Mertens density is asymptotic to \(e^{-\gamma}/\log y\). Multiplication by \(L\) yields \(2L/\log D\). In the full-level limit the factor tends to \(2\) and (10) gives zero. The marginal calculation at the idealized level does not establish the square-square asymptotic there; for \(z\) near \(\sqrt N\), the elementary four-divisor rounding bound \(O(z^4)\) exceeds \(N\). [Matomäki–Zuniga Alterman, linear sieve functions, equation (2.4)](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/weighted-sieves-with-switching/986429394BA969687D48224E177E2F1C)

## 6. Numerical coverage and reproduction

Run in this directory with Python 3 and NumPy:
~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B goldston_majorant_lab.py
~~~
The default run writes [the summary](results.json). To save all coefficients as well, append the option shown below. The generated per-target CSV is excluded from version control.
~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B goldston_majorant_lab.py --csv residuals.csv
~~~

The script evaluates all 15,000 even \(N=2,4,\ldots,30000\), including the empty true-prime case \(N=2\). Each \(N\) uses its own floating-point \(\log R\), retaining the non-integer part of the cutoff in the logarithmic weights. The chosen logarithmic example is \(B=1\) so that it is nondegenerate on these small targets. The theoretical quantifier \(B\ge B(A)\) in (5) still applies. Both numerical experiments use ordinary prime and divisor arithmetic. They use no hypothesis on zeros.

| Domain | Cutoff | Minimum (target) | Maximum (target) | Mean | RMS |
|---|---|---:|---:|---:|---:|
| All even \(N\le30000\) | \(\sqrt N/\log N\) | −0.370028 (2804) | 0.571876 (210) | −0.004902 | 0.140682 |
| All even \(N\le30000\) | \(N^{0.45}\) | −0.258058 (284) | 0.235766 (210) | −0.004357 | 0.038736 |
| \(15000<N\le30000\) | \(\sqrt N/\log N\) | −0.233008 (16222) | 0.366553 (16170) | −0.017786 | 0.104456 |
| \(15000<N\le30000\) | \(N^{0.45}\) | −0.099584 (18314) | 0.112606 (16170) | −0.002585 | 0.027441 |

All four statistics concern \(E_R/H_N\). The JSON gives every nonempty dyadic window obtained by halving 30000, with counts and the targets attaining both extrema. The largest absolute decomposition discrepancy was \(5.83\cdot10^{-11}\) or less across both radii. The independent proper-power calculation differed from \(R_\Lambda-R_\theta\) by at most \(3.28\cdot10^{-11}\). Trial-division weights at every even \(N\le128\) and at \(15000,30000\) agreed to \(3.56\cdot10^{-15}\). Exact integer CRT class counts and independent progression sums were also compared against the floating-point convolutions for every even \(N\le128\).

For the singular-series normalization, the script extracts \((1-p^{-2})(1-p^{-3})^2(1-p^{-4})^3\) from each twin-prime Euler factor. It evaluates the extracted product by \(\zeta(2),\zeta(3),\zeta(4)\), omitting \(p=2\), and sums logarithms of the corrections through \(10^5\). The logarithmic residual starts at degree five in \(1/p\). Beyond \(P=10^5\) its absolute tail is at most \(128\sum_{n>P}n^{-5}\le32/P^4\), before floating-point rounding. This follows by expanding \(\log(1-2x)-2\log(1-x)\) and the three extracted logarithms at \(x=0\). The resulting \(C_2\) is \(0.66016181584687\) at the recorded precision. Finite experiments test the computations; the all-target conditions in (1), (5), (8) and (10) have the meanings proved above.
