# AL1. Trace class and the ground-state criterion for the centered Goldbach operator

Let \(N>e^{10}\) be even. Write \(L=\log N\), \(J=[1/3,2/3]\), \(b=2/3\), \(m=1/2\), \(J_N=NJ\), \(\Gamma=\{2/L,1/4\}\) (two summands), \(W(x)=\sum_{\gamma\in\Gamma}x^{-\gamma}\), and \(d\mu=W(x)\,dx/x\). We use ordered pairs, \(w_n=\mathbf1_{(n(N-n),N)=1}\Lambda(n)\Lambda(N-n)\), and the AK1 normalization
\[
 S=\mathfrak S(N)=2\prod_{p>2}(1-(p-1)^{-2})
                 \prod_{2<p\mid N}(p-1)/(p-2),\qquad \delta_N^2=S L^3/N .
\]
In particular \(S\ge1\), by comparison with the telescoping product over all integers \(j\ge2\) of \(1-j^{-2}\). All operator statements about the local window are unconditional. [AK1, definitions and effective sieve](../wave17_1plus1_liliu_subspace_projection/THEOREMS.md)

**Results.** The window has nuclear norm \(<163.74S\). Both signs of its trace occur among the two designated targets. Its even compression is the difference of positive trace-class operators, with exact model threshold \(a=\Lambda_N^*S\). The largest positive eigenvalue equals \(a\) exactly when the open window has no coprime prime-power pair. A fixed fractional drop below \(a\) forces genuine centered primes eventually. Its size is quantitatively equivalent to the ground-state arithmetic mass, with the sharp abstract lower bound in §3.

**Correction of the proposed constants.** The optimum uniform continuum threshold is attained at \(N=22028\), the first eligible even integer. It is about \(0.0641S\). At \(32768\), the first continuum eigenvalue exceeds \(0.049S\) and the second exceeds \(0.0055S\) even by elementary trial-space comparisons. Thus the proposed finite-\(N\) inequalities for the continuum spectrum and the claimed \(21600\)-fold deduction from positivity fail. The signed arithmetic top at this same target is less than \(0.001S\). The analytic counterexample concerns the continuum comparison. The value \(0.035053419\ldots\) is its limiting first eigenvalue in units of \(S\). [AK1, equation (4)](../wave17_1plus1_liliu_subspace_projection/THEOREMS.md) · [Directed enclosures](results.json)

## 1. The nuclear decomposition, signed trace and ordinary determinant

Put \(H=L^2(J_N,d\mu)\), \(k_a(x)=\sqrt a\,\mathbf1_{x\ge a}/x\) and \(F_f(a)=\langle f,k_a\rangle\), with the inner product linear in the first argument. For \(a\in J_N\) set
\[
 R_a=\tfrac12(k_a\otimes k_{N-a}+k_{N-a}\otimes k_a),\qquad
 (u\otimes v)f=\langle f,v\rangle u.
\]
Inserting these vectors into the cumulative kernel of AK1 gives
\[
 T^{\rm win}=2\pi\left[S\int_{J_N}R_a\,da-\sum_{n\in J_N\cap\mathbb Z}w_n R_n\right]. \tag{1}
\]
For \(x,y\in J_N\) the allowed continuous range is \([N-y,x]\) when \(x+y\ge N\); the arithmetic term uses its integer points. This gives AK1's kernel, including the sign. Reflection preserves both measures in (1), so it gives the same operator if the first oriented tensor is used throughout. Complex forms use conjugation.

The map \(a\mapsto k_a\) is norm continuous by dominated convergence on the finite interval. The possible jump occurs at a single \(x\), and the denominator stays away from zero. Thus \(a\mapsto R_a\) is continuous in nuclear norm, by \(\|u\otimes v\|_1=\|u\|\|v\|\). The integral in (1) exists in trace norm. More explicitly, for nonzero vectors \(k_a=rU,\ k_{N-a}=sV\) of unit directions,
\[
 R_a=\frac{rs}{4}\big[(U+V)\otimes(U+V)-(U-V)\otimes(U-V)\big].
\]
The directions in the two tensors are orthogonal because \(\langle U,V\rangle\) is real. Their two costs sum to \(rs\). This also handles collinearity, and a zero vector gives \(R_a=0\).

### Effective bound and sharp paired geometry

For \(u\in J\), \(\|k_{Nu}\|^2=(u/N)\int_u^b W(Nx)x^{-3}dx\). The largest admissible weight is bounded by
\[
 W(Nu)\le w_*:=3^{1/5}e^{-2}+3^{1/4}e^{-5/2}
 \in[0.276621283,0.276621284].
\]
Indeed \(W(Nu)=e^{-2}u^{-2/L}+e^{-L/4}u^{-1/4}\) decreases in \(u\) and in \(L\). Therefore
\(\|k_{Nu}\|^2\le (w_*/2N)(1/u-9u/4)\). For \(v=1-u\),
\[
 49uv-4(4-9u^2)(4-9v^2)=(u-v)^2(80+81uv)\ge0.
\]
Consequently \(\|k_{Nu}\|\|k_{Nv}\|\le 7w_*/(16N)\). The factor \(7/16\) is attained at the midpoint in the constant-weight comparison. Using separate maxima for the two vectors loses that gain. AK1 proves \(\sum_{0<n<N}w_n\le 215SN\). Since \(|J_N|=N/3\),
\[
 \sum_j|\mu_j(T^{\rm win})|=\|T^{\rm win}\|_1
 \le C_1S,\qquad C_1=\tfrac{7\pi}{8}\,w_*(215+1/3)
 \in[163.739997880,163.739997881].                                      \tag{2}
\]
This explicit majorant uses the full-interval sieve for the arithmetic mass. Optimality of \(C_1\) for the arithmetic operator is not asserted. In the same bound replace \(w_*\) by \(e^{-2}+o(1)\) and 215 by \(3.91045+o(1)\) as \(N\to\infty\). Wu counts ordered genuine prime pairs with upper constant \(7.8209\) in the normalization \(S/2\). Multiplication by \(L^2\) bounds their von Mangoldt mass. Proper powers contribute \(O(\sqrt N L^3)=o(N)\). Thus the asymptotic coefficient is at most \((7\pi/8)e^{-2}(3.91045+1/3)<1.579\). [Wu, Theorem 1](https://arxiv.org/pdf/0705.1652) · [AK1, §2](../wave17_1plus1_liliu_subspace_projection/THEOREMS.md)

### Exact trace

For \(t\in[m,b]\) define
\[
 H_N(t)=\sum_{\gamma\in\Gamma}\frac{N^{-\gamma}}{2+\gamma}
               (t^{-2-\gamma}-b^{-2-\gamma}),\qquad
 V_N(t)=\sqrt{t(1-t)}\,H_N(t).
\]
Then \(\operatorname{tr}R_{Nu}=V_N(\max(u,1-u))/N\). Linearity and continuity of the trace in (1) give
\[
 \boxed{\operatorname{tr}T^{\rm win}
 =4\pi S\int_m^b V_N(t)\,dt-\frac{4\pi}{N}
       \sum_{N/2<n<2N/3} w_n V_N(n/N).}                                  \tag{3}
\]
The midpoint is a nonunit since \(\gcd(N/2,N)=N/2>1\). All off-midpoint pairs have overlapping kernel vectors on an interval of positive measure when both coordinates are interior. The continuous trace is strictly positive. Its diagonal kernel for \(x>N/2\) is \(2\pi S x^{-2}\int_{N-x}^x\sqrt{a(N-a)}\,da\). The rank-one calculation proves the trace identity directly and also applies to the atomic sum.

For a closed expression write \(B_{m,b}(s,t)=\int_m^b x^{s-1}(1-x)^{t-1}dx\), a difference of incomplete beta values. The endpoints are positive, so negative \(s\) requires no regularization here. The first integral in (3) equals
\[
 \sum_{\gamma\in\Gamma}\frac{N^{-\gamma}}{2+\gamma}
 \left[B_{m,b}(-\tfrac12-\gamma,\tfrac32)
       -b^{-2-\gamma}B_{m,b}(\tfrac32,\tfrac32)\right].
\]

The ordinary Fredholm determinant \(D_N^{\rm win}(z)=\prod_j(1-z\mu_j)\) is an entire genus-zero product with \(D(0)=1,\ D'(0)=-\operatorname{tr}T^{\rm win}\) and \(|D(z)|\le e^{|z|C_1 S}\). The zeros are the real reciprocals of the nonzero eigenvalues, with multiplicities. Absolute summability gives locally uniform convergence and excludes extra product zeros. In fact the exponential type is zero for fixed \(N\), by taking an arbitrarily small \(\ell^1\) tail after a finite polynomial. These assertions apply to the even compression as well. For source accuracy, Li and Liu establish the Hilbert–Schmidt property of the full \(T_N\) under local GRH and use the **ordinary** determinant of a scalar multiple of \(T_N^2\) in Proposition 6.1. This does not establish \(T_N\notin\mathcal S_1\). The ordinary determinant here acts directly on the signed, unsquared window operator. [Li–Liu, Proposition 6.1](https://mrc.sdu.edu.cn/__local/6/14/8E/28753731EE31D7635BAF60732C2_0C644604_2CE958.pdf)

## 2. The exact even projection and the finite continuum spectrum

Let \(\mathcal U f(u)=\sqrt{2\pi N}\,F_f(Nu)\), \(h(u)=W(Nu)^{-1}\) and \(D\psi=u\psi'-\psi/2\). This is an isometry onto \(\{\psi\in H^1(J):\psi(b)=0\}\) with norm
\[
 Q(\psi)=\frac1{2\pi}\int_J h|D\psi|^2.
\]
Indeed \(F=\psi(\cdot/N)/\sqrt{2\pi N}\) has preimage \(f(x)=-x^2(F(x)/\sqrt x)'/W(x)\); integration gives the right inverse for every such Sobolev profile. These formulas on the bounded interval also give equivalence with the \(H^1\) norm (use the right-trace condition and the primitive of \((F/\sqrt x)'\)). All evaluations have continuous representatives. The even subspace is the intersection of the closed kernels of the functionals \(k_a-k_{N-a}\). Symmetry forces the additional left boundary value zero. The image is exactly \(H^1_0(J)^{\rm even}\); requiring the left endpoint alone would not impose symmetry. Every symmetric smooth interior test has its prescribed preimage there.

Write \(\bar g(u)=(g(u)+g(1-u))/2\), and set
\[
 p=\overline{u^2h},\qquad V=\overline{3h/4+uh'/2}.
\]
On the right half the even norm is \(Q(y)=\pi^{-1}E(y)\), \(E(y)=\int_m^b(p|y'|^2+V|y|^2)\). This follows by integration by parts on the entire interval and reflection. Both coefficients are smooth and positive.

**Projection formula.** Given an arbitrary \(\psi=\mathcal U f\), on \(m\le u\le b\) put \(v=1-u\),
\[
 B(u)=\tfrac12[u h(u)D\psi(u)-v h(v)D\psi(v)],\qquad
 C(u)=-\tfrac14[h(u)D\psi(u)+h(v)D\psi(v)] .
\]
Solve uniquely for \(y(b)=0\) with
\[
 \int_m^b (p y'\overline{\eta'}+V y\bar\eta)
   =\int_m^b (B\overline{\eta'}+C\bar\eta)
 \quad(\eta\in H^1,\ \eta(b)=0).
\]
The positive coercive left form gives existence and uniqueness. Reflect \(y\) evenly and apply \(\mathcal U^{-1}\). This is \(P_{\rm even} f\) because the displayed equation is exactly energy orthogonality to every even test. For smooth data the equation is \(-(py')'+Vy=-B'+C\), with \(py'(m)=B(m)\). Equivalently, if \(K(u,z)\) is the mixed Green kernel for this form, \(y(u)=\int_m^b [B(z)\partial_z K(u,z)+C(z)K(u,z)]dz\). Its explicit two-solution factorization is given in §4. These formulas account for the nonsymmetric energy on the original profile space.

For \(T^{\rm even}=P_{\rm even}T^{\rm win}P_{\rm even}\) on its range, put \(g_a=P_{\rm even}k_a\). The two reflected evaluation vectors coincide. Equation (1) becomes
\[
 T^{\rm even}=A-B_d,\quad A=2\pi S\int_{J_N}g_a\otimes g_a\,da,\qquad
 B_d=2\pi\sum_n w_n\,g_n\otimes g_n.                                      \tag{4}
\]
Both operators are positive and trace class, and \(B_d\) has finite rank. Their forms are \(2\pi S\int |F|^2\) and \(2\pi\sum w_n|F(n)|^2\). In particular for **every** symmetric profile in \(H_0^1(J)\), including all the prescribed smooth tests and the ground state,
\[
 \langle T^{\rm even} f_\phi,f_\phi\rangle=c_\phi S-G_\phi(N),\qquad
 c_\phi=\int_J|\phi|^2,\qquad G_\phi(N)=N^{-1}\sum_n w_n|\phi(n/N)|^2 . \tag{5}
\]
Endpoint values are zero. Since \(\|g_a\|^2\le\|k_a\|\|k_{N-a}\|\), (2) separately gives \(\|B_d\|\le(7\pi/8)215w_*S<163.49S\).

### Sharp threshold, simplicity and a uniform gap

Let \(0<\kappa_1<\kappa_2<\cdots\) be the eigenvalues of \(-(p y')'+Vy=\kappa y\), \(y'(m)=0,\ y(b)=0\). The compact embedding of the form domain in \(L^2\) and the variational principle give \(\lambda_j(A)/S=2\pi/\kappa_j\). A minimizer can be chosen nonnegative by taking its absolute value. At an interior zero its derivative vanishes, which would make the solution identically zero by ODE uniqueness. The same uniqueness and the single Neumann endpoint condition give simplicity. Write \(\Lambda_N^*=2\pi/\kappa_1\), and extend the positive ground profile evenly.

Without any arithmetic estimate, \(0\le\lambda_{\max}^+(T^{\rm even})\le\lambda_1(A)=\Lambda_N^*S\). Here \(\lambda_{\max}^+=\max(0,\sup\sigma)\). For each fixed \(u\in J\), \(W(Nu)\) strictly decreases with \(N\). Thus the **unsymmetrized square** in \(Q\) increases on every nonzero profile. Min–max shows that both continuum ratios are nonincreasing with \(N\) (strict for the top by testing the optimizer at the larger \(N\)). The sharp uniform model constants are consequently the respective values at \(22028\). Section 4 computes them on a purely uniform grid with no arithmetic input.

For independent analytic bounds introduce
\[
 E_0(\phi)=\int_J [((u-1/2)^2+1/4)|\phi'|^2+3|\phi|^2/4].
\]
On even Dirichlet profiles this is exactly \(\int_J|D\phi|^2\). Hence
\(E_0/(2\pi w_*)\le Q\le e^2 E_0/(2\pi)\). The first eigenvalue of \(E_0\) is \(3/4+\nu_1\), where AK1 brackets \(\nu_1\) in \([23.508308449,23.508308450]\). For the second eigenvalue use \(p_0\ge1/4\) and the second Neumann–Dirichlet frequency \(9\pi\). It follows that
\[
 0.035<\Lambda_N^*<0.0717,\qquad
 \lambda_2(A)/S\le\frac{2\pi w_*}{(9\pi)^2/4+3/4}<0.0087,\qquad
 g:=\lambda_1(A)-\lambda_2(A)>0.0263S.                                  \tag{6}
\]
Uniform convergence \(W(Nu)\to e^{-2}\) gives \(\Lambda_\infty=\lim_{N\to\infty}\Lambda_N^*=2\pi e^{-2}/(3/4+\nu_1)\in[0.035053419,0.035053420]\). The proposed zero-sieve \(0.0351\) constant does hold on the explicit tail \(L\ge1700\). Indeed
\[
 \Lambda_N^*/\Lambda_\infty\le 3^{2/L}+e^2 3^{1/4}e^{-L/4}
 \le 8500/8489+10^{-10}.
\]
Here \(\log3<1.1\), \(e^x\le1/(1-x)\) for \(0\le x<1\), \(e^2 3^{1/4}<10\) and \(10\cdot2^{-425}<10^{-10}\). The right side times \(0.035053420\) is less than \(0.0351\). The proposed second-mode cutoff \(0.005S\) holds already for \(L\ge30\): replace \(w_*\) in (6) by \(W(N/3)<(17/125)(150/139)+(4/3)/1000\), using \(e^{-2}<17/125\) and \(e^{7.5}>1000\).

**Elementary finite counterexample.** For \(N=32768\) or \(33646\), \(2N/3<13^4\) and \(W(Nu)>e^{-2}+1/13>1/5\). Then \(Q\le5E_0/(2\pi)\), and \(p_0\le5/18\). On the spans of the first one and first two unweighted half-window cosine modes, the largest derivative quotients are \((3\pi)^2\) and \((9\pi)^2\). A second application of min–max gives
\[
 \frac{\lambda_j(A)}S\ge
 \frac{2\pi}{5[(5/18)((2j-1)3\pi)^2+3/4]}
 >\begin{cases}0.049& j=1,\\0.0055&j=2.\end{cases}                    \tag{7}
\]
No floating eigensolver enters this counterexample. [Lean rational comparisons](../../lean/LiLiuEvenTraceClass1Plus1/LiLiuEvenTraceClass1Plus1/Nuclear.lean)

## 3. Equality, sharp reverse perturbation and extraction of two primes

Normalize the positive ground profile to \(\|\phi_*\|_\infty=1\) and write \(e=f_{\phi_*}/\sqrt{Q(\phi_*)}\). Put \(a=\lambda_1(A)\), \(g=a-\lambda_2(A)\), \(d=\|B_d\|\), \(M=\langle B_de,e\rangle\), \(t_+=\lambda_{\max}^+(A-B_d)\), and \(\Delta=a-t_+\). Then
\[
  0\le M\le d,\qquad \frac M a=\frac{G_{\phi_*}(N)}{c_{\phi_*}S},\qquad
  \boxed{\frac{g+d-\sqrt{(g+d)^2-4gM}}2\ \le\ \Delta\ \le\ \min(a,M).}    \tag{8}
\]
In particular \(\Delta\ge gM/(g+d)\). The upper inequality follows by testing \(e\). The discriminant is nonnegative since \(M\le d\).

**Proof of the lower inequality.** For each unit trial vector use its plane with \(e\), absorbing phases so its coordinates \(x,y\) are real with \(x^2+y^2=1\). An arbitrary perpendicular unit vector suffices for a trial parallel to \(e\). The loss from \(A\) alone is at least \(g y^2\). In this plane write the real quadratic form of \(B_d\) as \(M x^2+2zxy+h y^2\). The two operator inequalities \(0\le B_d\le dI\) imply
\[
 0\le h\le d,\qquad z^2\le Mh,\qquad z^2\le(d-M)(d-h).
\]
Take \(s\) to be the smaller root of \(s^2-(g+d)s+gM=0\). It belongs to \([0,\min(M,g,d)]\), by evaluating the polynomial at \(0,M,g,d\). For \(h\le d-M\),
\[
 (M-s)(g+h-s)-z^2\ge (M-s)(g-s)-s(d-M)=0.
\]
For \(h\ge d-M\) use the other bound on \(z^2\); the resulting affine lower bound has slope \(d-s\ge0\) and equals zero at \(h=d-M\). The two diagonal entries \(M-s\) and \(g+h-s\) are nonnegative. This proves the required positive-semidefinite inequality on every plane, including a zero diagonal. Taking suprema is legitimate since \(s\le a\). For sharpness let \(A=\operatorname{diag}(a,a-g)\) and \(B_d\) have diagonal \((M,d-M)\) and off-diagonal \(\sqrt{M(d-M)}\). Its eigenvalues are \(0,d\); the smaller loss eigenvalue is exactly \(s\). This proves optimality from \(g,d,M\) alone.

**Exact dichotomy.** By (8), \(\Delta=0\) if and only if \(M=0\). The ground profile is strictly positive throughout the open window. Every active summand of \(G_{\phi_*}\) there is positive. Thus \(t_+=a\) if and only if there are no coprime prime-power pairs in the open window. This excludes endpoint atoms even before the coprimality observation because the profile vanishes there. In fact \(t_+>0\) for every \(N\): there is a nonzero even bump supported in two reflected open intervals avoiding the finitely many arithmetic atoms. In this observation finiteness is enough; the number of atoms is immaterial.

**Conversion of margins.** If \(G_{\phi_*}\ge\kappa c_{\phi_*}S\), then \(\Delta/a\ge\kappa g/(g+d)>\kappa/6300\) by (4) and (6); the left side of (8) gives the sharp nonlinear improvement. If \(\Delta/a\ge\varepsilon\), then \(G_{\phi_*}\ge\varepsilon c_{\phi_*}S\). To control the normalization uniformly, at any maximum point integrate the derivative back to each Dirichlet endpoint and apply Cauchy–Schwarz separately. This gives \(\int_J|\phi_*'|^2\ge12\). Consequently
\[
 \frac13\ge c_{\phi_*}\ge \frac{12\Lambda_N^*}{8\pi w_*}>\frac1{20}.
\]
Together with (6) these inequalities prove, on any sequence of eligible targets,
\[
 G_{\phi_*}(N)\gg S \quad\Longleftrightarrow\quad
 \Lambda_N^*S-\lambda_{\max}^+(T^{\rm even})\gg S.                        \tag{9}
\]
The constants in the two directions are specified above. There is no universal literal biconditional for prescribed threshold pairs deducible from the abstract data. For example, take \(A=\operatorname{diag}(1,1/2)\). With \(B_d=\operatorname{diag}(1/4,1)\), the mass is \(1/4\) and the loss is \(1/4\). With \(B_d=\tfrac12\left(\begin{smallmatrix}1&1\\1&1\end{smallmatrix}\right)\), the mass is \(1/2\); the vector \((2,-1)\) gives Rayleigh quotient \(4/5\), so the loss is at most \(1/5\). Both perturbations have norm one and the same underlying gap. These two examples rule out any single threshold for the loss characterizing \(M\ge1/2\).

**Finite genuine-prime criterion.** Put
\[
 B_N=\frac{2(\lfloor\sqrt N\rfloor+1)(\lfloor\log_2 N\rfloor+1)L^2}{N}.
\]
There are at most \((\lfloor\sqrt N\rfloor+1)(\lfloor\log_2 N\rfloor+1)\) choices for the base and exponent of a proper prime power. Its slot and the total determine the partner. Each normalized weight costs at most \(L^2/N\). Therefore a contraction \(t_+\le(1-\varepsilon)a\) with \(\varepsilon c_{\phi_*}S>B_N\) forces two ordinary primes \(p+q=N\) with \(N/3<p,q<2N/3\), both coprime to \(N\). The test only counts the open window. A fixed \(0<\varepsilon<1\), even \(10^{-100}\), suffices eventually: \(B_N<12L^3/\sqrt N\), and \(L^3\le e^{L/4}\) for \(L\ge48\). For instance
\[
                  N>\max(e^{48},(240/\varepsilon)^4)
\]
is a sufficient explicit size for this implication. The finite budget using the actual \(c_{\phi_*}S\) is stronger. Single-pair existence supplies no fixed mass fraction. A representation \(p+p=N\) is nonunit for these targets. Equations (8)–(9) do not prove contraction for every large even target.

## 4. Reproducible finite enclosures and the exceptional-set paper

The computations use outward-rounded dyadics for elementary operations and decimal endpoints. The integer prime-power sieve stores the base and enforces coprimality. Each squared logarithmic weight uses the two correct bases, including for proper powers. The elementary log/exp/pi routines and the singular-series Euler-product tail through one million are shared with AK1. Local writes are confined to this track. The full list of 17 moduli is the AK1 list with the two designated targets counted once. [Interval laboratory](even_trace_operator_lab.py) · [All results](results.json)

### Signed diagonal and ordinary window determinant

On the upper half \(V_N(t)\) in (3) is decreasing. The laboratory checks the trapezoidal enclosure against independent monotone lower and upper sums. For its error, write \(V_N=sH_N\), \(s=\sqrt{t(1-t)}\); \(s''=-1/(4s^3)\). On \([1/2,2/3]\), \(4/9<s\le1/2\), \(|s'|\le3/8\), \(H_N\le7/24,\ |H_N'|\le8/3,\ 0\le H_N''\le52/3\), using \(W<1/3\) and the two positive powers. These bounds imply \(|V_N''|<16\). For \(K=32768\) bins the integrated error is at most \(16/(12\cdot6^3 K^2)\). The finite sum uses each atom directly.

At \(z=1\) the laboratory recomputes an independent AK1 window HS upper bound \(H<1\), so all real factors \(1-\mu_j\) are positive. For \(|v|\le H\),
\[
 -v-\frac{v^2}{2(1-H)}\le\log(1-v)\le-v.
\]
Summation and exponentiation bound \(D_N^{\rm win}(1)\) using the two signed trace endpoints and \(H^2\). This computes a value of the ordinary determinant itself.

### Even Hilbert–Schmidt norm without spectral truncation

Orient the half interval by \(t=b-u\in[0,\ell]\), \(\ell=1/6\), so the Dirichlet end is first. In the following formulas \(p,V\) denote the reflected coefficients in this coordinate. The signed measure and energy are
\[
 d\nu=S\,dt-\sum_{N/2<n<2N/3}(w_n/N)\,\delta_{b-n/N},\qquad
 E(y)=\int_0^\ell(p|y'|^2+V|y|^2),\quad y(0)=0.
\]
The even Rayleigh quotient is \(2\pi\int|y|^2d\nu/E(y)\). All jumps are inserted in a 2048-cell uniform mesh as exact integer ticks. For a cell, enclose \(p,V\) by interval evaluation on both reflected coordinates. In particular \(x h'(x)/h(x)=(\sum\gamma(Nx)^{-\gamma})/W(Nx)\).

Let \(r(\ell)=1,\ r'(\ell)=0,\ -(p r')'+Vr=0\). Moving outwards from the midpoint, \(r\ge1\) and the outward flux is nonnegative. Substitution \(y=rz\) and one integration by parts give the exact energy \(\int p r^2|z'|^2\). The boundary term vanishes at both ends. Thus the original evaluation kernel is
\[
 K(t,u)=r(t)r(u)R(\min(t,u)),\qquad R(t)=\int_0^t\frac{ds}{p(s)r(s)^2}.
\]
Expanding the square trace of the signed operator as a double integral of \(K^2\), then using \(R(\min(t,u))^2=\int_0^{\min(t,u)}2RR'\), yields the nonnegative integrand
\[
 \frac{\|T^{\rm even}\|_{\rm HS}^2}{4\pi^2}
 =\int_0^\ell 2R(t)R'(t)\,
       \left(\int_{[t,\ell]}r(u)^2d\nu(u)\right)^2dt.                      \tag{10}
\]
The measures have finite total variation and the kernels are bounded, so all interchanges apply also to atoms. Single side conventions at mesh points do not change the outer integral.

For reproducibility, a cell of length \(h_i\) transports the outward Cauchy data \((r,s)\), \(s=-pr'\). In the outward coordinate \(r'=s/p,\ s'=Vr\). The nonnegative ordered-integral series is entrywise monotone in \(1/p,V\). Bound it between the two constant-coefficient transfers formed with the lower and upper cell endpoints for both coefficients. Put \(z=h_i^2 V/p\); the matrix entries are \(\cosh\sqrt z\) on both diagonals and \(h_i(1/p)\operatorname{sinhc}\sqrt z,\ h_iV\operatorname{sinhc}\sqrt z\) off diagonal, where \(\operatorname{sinhc} x=\sinh(x)/x\). The lab checks \(0\le z<1\). The remainders beyond \(1+z/2\) and \(1+z/6\) are each in \([0,z^2]\) by their positive factorial series. Directed matrix prefix products give validated nodal \(r,s\).

Within each cell the nodal flux bounds divided by the cell \(p\) bound the outward slope. If \(r_R\) is the right nodal value in the \(t\)-coordinate and \(d\) this interval of slopes, the continuous cell integral of \(r^2\) belongs to \(h_i[r_R^2+r_R h_i d+(h_i d)^2/3]\), by bounding \(r\) between two affine functions. Sum these positive intervals from the midpoint, then subtract the atomic suffix including the right endpoint atom. This gives the two one-sided endpoint values of the smooth signed tail on each open cell. Replacing that tail by its chord costs at most \(S h_i^2\max(r|r'|)/4\) pointwise. In the weighted \(L^2\) norm of (10) the cost is at most the largest pointwise error times \(R(\ell)\). Interval integration of \(1/(pr^2)\) supplies two affine bounds for \(R\) on each cell. For the chord of the tail, the bound for \(R\) times the chord squared is cubic. Simpson's identity integrates each cubic exactly; the elementary interval factors also enclose \(R'\). These steps directly certify the infinite-dimensional HS norm, including all unresolved modes.

### Positive top and the first two continuum modes

For the signed positive top the lab uses the actual energy with a two-sided stiffness enclosure. Let \(p_i^-,V_i^-\) denote cellwise lower bounds. Search for a positive \(x\) such that on piecewise affine functions \(I y\),
\[
 \int (S-xV_i^-)|I y|^2-\sum (w_n/N)|I y(t_n)|^2
 \ \le\ x\int p_i^-|(I y)'|^2 .                                           \tag{11}
\]
The cell stiffness is \(p_i^-/h_i\); the consistent mass matrix is \(h_i\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)/6\). Remove the fixed node(s), and place atomic penalties on the diagonal. A floating tridiagonal factorization proposes \(x\) and a strictly positive vector \(z\) on the free nodes. The lab verifies \(M(x)z>0\) component by component using intervals, with \(M\) the right side of (11) minus its left side as a matrix. All off-diagonals are negative, since the test checks \(S-xV_i^->0\) on every cell. Thus \(\operatorname{diag}(z)M\operatorname{diag}(z)\) is strictly diagonally dominant with positive diagonal and is positive definite. The same vector, with exact dyadic ordinates and fixed values zero, gives a certified lower quotient by using upper energy bounds. Every certificate would remain valid if the candidate solver were replaced by a guess.

For the full-space upper bound, \(v=y-Iy\) vanishes at every node and atom and is derivative-energy orthogonal to \(Iy\) for \(E_-(f)=\int p_i^-|f'|^2\). Write \(h=\max h_i,\ p_0=\min p_i^-\). Poincaré on the half interval and on each Dirichlet cell gives \(\|Iy\|_2\le E_-(Iy)^{1/2}/(3\pi\sqrt{p_0})\), \(\|v\|_2\le h E_-(v)^{1/2}/(\pi\sqrt{p_0})\). These bounds also apply on shorter subintervals with a left Dirichlet endpoint. For the numerator with density \(S-xV_i^-\), the two-by-two upper matrix relative to \(E_-\) has diagonal \(x,d_0\) and off-diagonal \(c_0\), where
\[
 d_0=Sh^2/(\pi^2 p_0),\qquad c_0=Sh/(3\pi^2 p_0).
\]
The lab verifies \(x>d_0\). The largest eigenvalue of this matrix is at most \(U=x+c_0^2/(x-d_0)\). Add \(x\int V_i^-|y|^2\) back and use \(x\le U\): the original numerator is \(\le U E(y)\). Multiply by \(2\pi\). Thus the enclosure is for the true top even in the presence of high-frequency test functions.

For the continuum comparison take \(S=1\), zero atomic penalties, and a uniform mesh constructed **without computing prime powers or adding arithmetic nodes**. To bound the second eigenvalue, cut the half interval once at an interior mesh node. On the left impose Dirichlet conditions at both ends. On the right use Dirichlet–Neumann conditions. The two disjoint ground states give a two-dimensional test space, and the space vanishing at the cut has codimension one. Min–max bounds the second eigenvalue between the smaller and larger of these two subinterval tops. The lab chooses a cut where the two trial tops nearly agree and certifies both by (11). Choosing the exact nodal zero of the second eigenfunction is unnecessary.

### Certified constants and benchmark values

Taking \(N=22028\) in the **arithmetic-free continuum computation**, and using monotonicity from §2, gives
\[
 \sup_N\Lambda_N^*\in[0.064068117,0.064095684],\qquad
 \sup_N\lambda_2(A)/S\in[0.007521296,0.007539492].
\]
Thus every eligible \(N\) satisfies \(\lambda_{\max}^+(T^{\rm even})<0.064096S\), improving the AK1 constant 761 for this one-sided question by a factor greater than 11870. The first interval also gives a lower bound on the best possible **continuum comparison**. These sharp uniform continuum constants include all even \(N>e^{10}\), not only the benchmark list.

| \(N\) | \(\operatorname{tr}T^{\rm win}\) | \(\|T^{\rm even}\|_{\rm HS}/\delta_N\) | \(\lambda_{\max}^+(T^{\rm even})/(\Lambda_N^* S)\) | \(D_N^{\rm win}(1)\) |
|---:|---:|---:|---:|---:|
| 32768 | [−0.016391736, −0.016391615] | [0.067945551, 0.067976696] | [0.015911646, 0.015930449] | [1.016260227, 1.016526818] |
| 33646 | [0.005657267, 0.005657388] | [0.028586586, 0.028600998] | [0.071603118, 0.071666221] | [0.994314959, 0.994358709] |

The continuum second-eigenvalue intervals at these two targets are respectively \([0.007223270,0.007243997]S\) and \([0.007204444,0.007225332]S\). The JSON gives the raw model and arithmetic bounds separately. All 17 upper endpoints for the signed top divided by its own ground threshold are below 0.088. In every row the contraction lower bound \(S(1-t_+/a)/20\) exceeds the separately enumerated total normalized proper-power mass. This verifies the genuine-prime implication at each of these finite targets.

At 32768 there are 156 ordered genuine pairs and 10 ordered pairs with a proper power in the coprime open window. At 33646 the counts are 154 and 2. Even the coarse kernel bounds \(t_+/a<1/3,1/7\) pay these exact support sizes at cost \(11^2/N\) per term, since \(L<11\) and \(c_{\phi_*}S>(1/20)(13/10)\). Direct witnesses are \(16249+16519=32768\) and \(16763+16883=33646\). Lean checks primality, both open-window inequalities and coprimality. [Finite prime budgets and witnesses](../../lean/LiLiuEvenTraceClass1Plus1/LiLiuEvenTraceClass1Plus1/FinitePrimes.lean)

### The stated GRH exceptional set

The PDF served at the requested v1 URL is Wren Aquila's *Additive energy and the exceptional set in Goldbach's problem*, dated 29 November 2026. It includes a “Changes in version 2” paragraph. Its displayed Theorem 1, under GRH for all Dirichlet \(L\)-functions, bounds the number of **unrestricted missing two-prime totals** up to \(X\) by \(O_\beta(\sqrt X\exp(-(\log X)^\beta))\) for fixed \(\beta<1/4\). Proposition 3 tests absence with one prime in \([X/10,X/6]\) for targets in \([X/2,X]\); this prime is at or below the left endpoint of our central open window. Corollary 2 varies a prime-square shift. [Aquila, Theorem 1, Proposition 3 and Corollary 2](https://hexagonmath.org/pdf/2611.01316v1)

Beyond the finite budget threshold, an unrestricted missing total must fail a fixed fractional contraction. An upper count for that subset gives no upper count for the larger set of contraction failures. Even a centered unit prime pair gives only a strict drop, with its size depending on the weighted mass. No contraction density or exceptional exponent for (9) follows from the stated additive-energy bound alone. An independent result does apply: AK1's dyadic HS second moment and \(\Lambda_N^*>0.035\) imply that the fraction satisfying any fixed \(0<\varepsilon<1\) contraction tends to one. The exceptional count to \(X\) is \(O_{A,\varepsilon}(X(\log(2X))^{-A})\) for all fixed \(A>0\), and \(O_\varepsilon(\sqrt X\log^3(2X))\) under global Dirichlet GRH. Indeed a failure costs at least \((0.035(1-\varepsilon))^2\) in the unnormalized window squared HS moment, since \(S\ge1\). [AK1, §4 and §4.4](../wave17_1plus1_liliu_subspace_projection/THEOREMS.md)

## 5. Lean statements, independent arithmetic cuts and verification

The package uses Lean 4.36.0 with Init/Std and an empty package dependency list. The finite Selberg combinatorics, ordinary divisor definition of primality, prime-power budget, and the AK1 window HS grid are adapted locally from AK1. The new half-window grid computes both forms of atomic mass from the integer modulus. It imports no Python results. [Lean entry point](../../lean/LiLiuEvenTraceClass1Plus1/LiLiuEvenTraceClass1Plus1.lean) · [Manifest](../../lean/LiLiuEvenTraceClass1Plus1/lake-manifest.json)

| Kernel-checked statement | Analytic identification used here |
|---|---|
| Rank-two polarization and its two costs, the overlap trace, a Bessel bound on arbitrary finite subsums of the absolute eigenvalues, the reflection geometry, midpoint nonunit, and the arithmetic nuclear majorant \(<16374/100<761\). Rational root, exponential and Machin bounds check its elementary constants. | Equation (1), trace-norm integration, the spectral theorem, the real logarithm estimates connecting the finite Selberg envelope to \(\sum w_n\), and (2). |
| A recursive rational energy projection eliminates each evaluation-difference row, including repeated and null rows, without an inverse assumption. Its range and orthogonality are proved. The abstract weak normal equation yields uniqueness, idempotence, self-adjointness and form preservation. Finite positive Gram sums and variational suprema give the zero-sieve inequality. | The Sobolev inverse, coercive mixed boundary problem, Riesz representation and compact Sturm–Liouville spectrum in §2. |
| Both PSD inequalities for a two-dimensional block imply the sharp polynomial lower test, the two-sided mass bound and the equivalence of *existence* of uniform margins. Strict positivity gives the exact empty-support iff for the actual coprime prime-power predicate. The proper-power counting theorem and the spectral budget yield two ordinary primes, with strict open-window inequalities. Rational trials disprove the two proposed model cutoffs. | The min–max principle, the positive simple ground state, and the identification of the block hypotheses with compressions of \(0\le B_d\le dI\) in §3. |
| The modulus-specific 192-cell signed trace and even HS cuts, independent 12-segment positive Ritz witnesses, ordinary product zero/reciprocal equivalence under absolute summability, the ordinary first coefficient, zero-free discs and rational bounds for \(D(1)\). | The elementary enclosures, Lebesgue integrals, compact spectral representation and logarithm inequality in §§1 and 4. The fresh checker replays the Lean declarations. Python separately proves its finer intervals by the stated directed algorithms. |

In the half-grid, enumerate the right half outward from the midpoint with \(k=192\), \(m_0=2\), scale \(s=1000(m_0+1)^2\). The exact first and exclusive-stop integers are ceilings. Trial division and pure-power tests supply the two bases. The AK1 rational logarithm bounds use binary range reduction and the positive odd atanh series. The finite prime product and its tail bound the density; for 33646 include the odd prime divisor 16823. In each bin accumulate plain masses and masses multiplied by \(\sqrt{u(1-u)}\), rounding each product outwards; the scaled atomic ticks have unit \(1/(Ns)\). Bound any signed partial prefix on that cell by continuous mass through the left endpoint minus atomic mass through the right, and vice versa. The continuous shape decreases from the midpoint. For the trace, integrate the shaped prefix with multiplier \(4\pi W(Nu)/u^3\). The local positive multiplier bounds use \(1/5<W(Nu)<277/1000\) at both designated moduli. Select the correct multiplier for each sign; round each resulting cell contribution outwards to a billionth.

For the independent even HS cut, \(E\ge E_c=(4w_*)^{-1}\int|y'|^2\). The actual signed operator is \(J^*T_cJ\) under the contractive identity from the physical energy space into the reference space. Hence its HS norm is at most that of \(T_c\), including for signed measures. Formula (10) with \(r=1,\ R(t)=4w_*t\) bounds the square by integrating \(2t\) times the squared plain prefix with multiplier \((2\pi\,4w_*)^2\). The Lean upper sum uses each cell's largest \(t\) and the largest absolute endpoint of its prefix enclosure. This yields raw HS upper bounds 0.021 and 0.009.

The lower eigenvalue witnesses use twelve equal half-window segments. The ordinate lists are part of the formal certificate; they may be chosen arbitrarily. For consecutive ordinates \(a_i,b_i\) the mass integral is \(\sum(a_i^2+a_i b_i+b_i^2)/(18k)\), and the derivative integral is \(6k\sum(a_i-b_i)^2\). The test value at an atom is interpolated with integer denominator \(N\). The numerator uses the lower density, upper logarithmic penalties and \(2\pi>6\) after checking positivity. The denominator uses \(Q\)'s constant-weight upper comparison from (7). The certified raw positive tops exceed \(S/2000\) and \(S/400\), respectively. With (6)–(7), \(S>1.3\), and the even HS bounds, the kernel checks ground-normalized cuts \((1/150,1/3)\) and \((1/30,1/7)\). [Signed grid](../../lean/LiLiuEvenTraceClass1Plus1/LiLiuEvenTraceClass1Plus1/HalfCuts.lean) · [Ritz witnesses](../../lean/LiLiuEvenTraceClass1Plus1/LiLiuEvenTraceClass1Plus1/Trials.lean)

The rational trace intervals are \((-0.024,-0.011)\) and \((0.0019,0.009)\). The two AK1 full-window HS cuts in squared \(\delta_N\) units are \(2425023/40960000<1/16\) and \(954297/40960000<1/40\). A separate actual log/density evaluation gives \(\delta_N^2<1/16\) in both cases. It follows that the ordinary \(D_N^{\rm win}(z)\) and \(D_N^{\rm even}(z)\) have no zeros on the closed discs \(|z|\le16\) and \(|z|\le25\) at the respective moduli. The Lean product theorem uses the squared modulus of **the linear factor** \(1-z\mu_j\); the summable majorant is \(|\mu_j|\). A short tail bounds its product away from zero. The formal spectral-cut interface states precisely how the signed eigenvalues are dominated by the computed window cuts. The sign of the first coefficient comes from (3).

For \(D^{\rm win}(1)\), apply the logarithm bound above with \(H<1/16\) and the computed full-window square cut. For log interval \([l,u]\), \(u<1\), use \(1+l\le D(1)\le1/(1-u)\). Lean evaluates these rational majorants from the actual signed grid and certifies \((1.009,1.025)\) at 32768 and \((0.990,0.999)\) at 33646. The complex Hilbert space, Bochner integral, ODE solution and analytic identification of the rational cuts are established in the manuscript. The package does not present them as kernel constructions of real analysis. [Ordinary factor theorem](../../lean/LiLiuEvenTraceClass1Plus1/LiLiuEvenTraceClass1Plus1/Fredholm.lean) · [Determinant values](../../lean/LiLiuEvenTraceClass1Plus1/LiLiuEvenTraceClass1Plus1/DeterminantCuts.lean)

Run the following from the workspace root, with the per-command limits shown.

```sh
guard() {
  systemd-run --user --scope -p MemoryMax=12G \
    env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
(
  cd lean/LiLiuEvenTraceClass1Plus1 || exit 1
  guard lake build &&
  guard lake env lean VerifyAxioms.lean &&
  guard lake env leanchecker --fresh LiLiuEvenTraceClass1Plus1
) && (
  cd tracks/wave18_1plus1_liliu_even_trace_class || exit 1
  guard python3 even_trace_operator_lab.py --verify
)
```

The package build, the axiom audit and fresh kernel replay succeeded. The audit covered 1445 declarations, including 741 public and 229 private theorem declarations with generated theorems included. Its transitive axiom set is exactly `propext`, `Quot.sound` and `Classical.choice`. The source scan found no proof placeholders, custom axioms or native decision shortcuts. The Python verification reconstructs all 17 rows from their moduli. [Audit implementation](../../lean/LiLiuEvenTraceClass1Plus1/VerifyAxioms.lean)
