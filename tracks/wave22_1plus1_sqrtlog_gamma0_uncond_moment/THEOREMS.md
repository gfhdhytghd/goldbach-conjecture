# AP5. A square-root-logarithmic true-level cutoff and an unconditional displaced boundary moment

Write \(X=\log N,\ S_b(X)=\sqrt X(\log X)^b\). Two statements use different hypotheses.

1. Under Dirichlet GRH, for the matched AH4/AI2 physical kernels, one may take \(b=14\), with fixed \(C,A>0\) such that the high replacement above \(L=\exp(A S_b(X))\) costs \(O(N\exp(-C S_b(X)))\). A one-sided margin on the centered true levels below this cutoff implies two genuine primes at each sufficiently large even target. The argument uses a **weighted average** of twisted Möbius polynomials. It does not require a Soundararajan bound uniform in every character and every prescribed twist.
2. For the actual double principal arithmetic projection at \((v,\beta,\rho)=(15/64,3/8,1/256)\) there exist \(c,C>0\) and arbitrarily large \(Y\) such that
\[
 \sup_{|u|,|t|\le C\sqrt{\log Y}}
   \sum_{Y\le N\le 2Y,\;2\mid N}|D_{u,t}(N)|^2\ \ge cY^{217/64}.       \tag{1}
\]
This statement is unconditional. The shifts multiply the lower bounds for the Möbius multiplier and the true level by \(e^u,e^t\), respectively. The lower bound on the multiplier **prime** stays at its original value. The proof treats ordinary RH, \(1/2<\Theta\le13/16\), and \(\Theta>13/16\) separately, where \(\Theta=\sup_{\zeta(\rho')=0,\ 0<\Re\rho'<1}\Re\rho'\). In particular it includes \(\Theta=1\). The second statement concerns a signed arithmetic projection. It supplies no pointwise low-level margin.

## 1. The critical kernel and its prime factor

Here are the input normalizations. Fix smooth nonnegative \(w\) supported in \((3/8,5/8)\) with \(w(1/2)>0\). Write \(Q=\sqrt N\). The physical count is \(R_\Lambda=\sum_{j+n=N}\Lambda(j)\Lambda(n)w(j/N)w(n/N)\), its main term \(M=\mathfrak S(N)N\int w(y)w(1-y)dy\gg_w N\) on even targets. The signed ledger gives \(R_\Lambda=M+R_1^{\rm outer}+o(M)\) under the matching and Dirichlet-GRH prices. Use \((v,\rho,\sigma,p,\mu_0)=(3/16,1/16,1/128,5/64,5/16)\) **for the cutoff only**. The other ledger rows and the outer target energy are those of [AO5, Theorems 1, 3–4](../wave21_1plus1_subpoly_gamma0_purerh/THEOREMS.md), [AI2, §5](../wave15_1plus1_double_principal_cancellation/THEOREMS.md) and [AH4, §§2–5](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md).

The sole vanishing power gap is the mean-zero left vector paired with the full right polynomial. On a dyad put \(g\le N^\rho,\ e\mid d\mid g,\ t_0=g/d,\ r=lm,\ l\asymp T,\ m\asymp M_0,\ \ell=ef\asymp H,\ F=H/e\). Write \(l=fn_0,\ j=j_fj_n,\ j_n\mid n_0,\ i=f/j_f,\ j_f\asymp J_f,\ j_*=j/(j,d)\); \(j_f\mid j_*\). The Möbius signs on the free variables are those on \(i\) and the free part of \(a\). The multiplier is \(ap_0\asymp X_1\asymp AB\), \(a\asymp A,\ p_0\asymp B\) prime. Put \(J=M_0X_1/N\), so \(J\ll M_0\), \(TM_0\ll Q/g\). The nonconstant character coefficient at a single divisor tuple is the product, divided by \(X_1\), of:
* a twisted Möbius polynomial on the free interval of scale \(A/c\), with \(c=(a,gj_*)\);
* a twisted log-prime polynomial on scale \(B\) if \(c=gj_*\), or the weight of the **fixed** prime \(p_0=gj_*/c\), in which case \(Bc/(gj_*)\asymp1\);
* the mode sum \(H_\chi=\sum_{h\ne0}\chi(h)W(h/J)\), up to conjugations and unit phases.

All character averages below use \(1/\phi(m)\). The arithmetic mask on \(i\) is \((i,dj_fj_n)=1\). The masks on the Möbius sums delete primes of polynomial-size integers. These facts follow by expanding the unit congruence \(a_1db'=h_1\pmod m\) and sorting \(gj_*\mid ap_0\) by \(c\). The flat subtraction is constant on units. The derivative bounds on the common left test, including its derivatives in \(h/J\), follow by differentiating the physical Fourier integral in AH4 (1) and integrating by parts in its compact variable. They cost fixed powers of \(1+X\) at each fixed order. Compact separation in logarithms gives summable Schwartz seminorm bounds for \(W\) on both half-lines, with arbitrary fixed decay order in the separation frequencies. The only sharp tests involving both free multiplier factors bound the **product** \(ap_0\), including its short lower cutoff at fixed \(g,N\). The level interval, the \(l\) dyad and any endpoint in \(gr\) restrict \(i\) directly at fixed \(m,n_0,j_f\); none involves \(ap_0\). Thus a high Perron twist from the product cutoff need never be imposed on the independent \(i\)-sum. [AH4 (9)–(13)](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md) · [AF2, physical cuts](../wave12_1plus1_grand_kuznetsov_reduction/THEOREMS.md)

**Prime lemma.** On Dirichlet GRH a nonprincipal log-prime sum, twisted by \(n^{it}\), on any subinterval of \([B,2B]\) is \(O(\sqrt B(1+X)^2)\), uniformly for polynomial moduli, lengths and heights. For primitive characters use Perron at half integers with an outer height a sufficiently large power of \(N\). Shift the logarithmic derivative to real part \(1/4\). The horizontal ends can be taken at distance \(\gg1/\log N\) from all translated zeros in the neighboring unit intervals; the local logarithmic derivative formula costs \(O(\log^2 N)\) there and \(O(\log N)\) on the left line. The zeros contribute in absolute value at most \(\sqrt{2B}\sum_{|\gamma-t|\ll N^{O(1)}}(1+|\gamma-t|)^{-1}\ll\sqrt B(1+X)^2\), by the local zero count. The shifted pole of a principal function, if included, gives the corresponding continuous integral. Proper powers cost \(O(\sqrt B\log^2(2B))\), and the sum of log weights at distinct deleted primes is \(O(1+X)\). Signs of the translation depend only on the twist convention. The Perron truncation error is negligible by the half-integer gap. This argument uses the logarithmic derivative, with no reciprocal bound near its poles. [Ernvall-Hytönen–Palojärvi, explicit-formula framework](https://arxiv.org/pdf/2003.01925)

## 2. A hybrid estimate with the Perron weight

We give details of the average used here. They matter for both the conductor aspect and the heights of hard cutoffs. In this section implicit constants may depend on fixed polynomial ranges. Increase \(X\) by a fixed constant factor when bounding logarithms of lengths and heights. Write \(d\nu(t)=\mathbf1_{|t|\le N^D}dt/(1+|t|)\), for fixed \(D\); the atom at zero is also allowed. Let
\[
 A_\chi(t)=\sum_{n\in I}\mu(n)\chi(n)\mathbf1_{(n,k)=1}n^{it},
 \qquad I\subset[D_1,2D_1].
\]
There is a fixed \(b\) such that
\[
 \int \mathbb E_{\chi\ne\chi_0}|A_\chi(t)/\sqrt{D_1}|^p\,d\nu(t)
                  \ll \exp(C S_b(X)) .                              \tag{2}
\]
Here the expectation always divides by the full group size. For \(m\ge N^\kappa\) and fixed \(\kappa>0\), take \(p=4\); for arbitrary \(m\), take \(p=1+1/k_1\), \(k_1=\max(2,\lfloor c\log X\rfloor)\), with any sufficiently small fixed \(c>0\). A translation of \(\nu\) or its atom by \(t_1\) costs \(O((1+|t_1|)^{O(1)})\), on the polynomial ranges. Formula (2) does **not** assert a supremum at polynomially large \(t_1\). It suffices to prove this for each interval endpoint up to \(2D_1\).

Here is a proof using typical ordinates. We include the cell weights and moment orders to distinguish this use from the untwisted bound for a single progression. The Beurling–Selberg majorant and the typical-ordinate method are given in [Soundararajan, §§2–4](https://arxiv.org/pdf/0705.0723) and [Ye, §§2–5](https://arxiv.org/pdf/1406.7326). In particular no estimate for an individual twisted character is inferred by Fourier inversion of Ye's progression theorem.

Consider unit cells at absolute height \(T\le |t|+O(1)\le 2T+O(1)\), including one bounded-height block, and put \(d_0=\log(m(3+T))\). In the proof let \(X'\asymp X\) exceed all the \(d_0\)'s and all log lengths by a fixed factor. If \(d_0\ll\sqrt X(\log X)^2\), use the line \(1/2+1/X'\); the local zero count and integration of the local logarithmic derivative from 2 give
\[
 \log^+|1/L(\sigma+it,\chi^*)|\ll d_0\log(2X')
     \quad(1/2+1/X'\le\sigma\le2).
\]
Here \(\chi^*\) is the primitive inducing character. Only nonprincipal characters occur. The cost of changing or deleting Euler factors anywhere on these lines is \(O(\sqrt X)\) in the logarithm, by \(\sum_{j\le O(X)}(j+1)^{-1/2}\ll\sqrt X\).

For larger \(d_0\) take \(V_{\min}=\lceil\sqrt X(\log X)^2\rceil\). Use the preceding small-height bound as long as \(d_0\le 200 V_{\min}\). For each integer \(V_{\min}\le V\le\lceil d_0/100\rceil\), put \(a=V/d_0\). Call a cell good at \(V\) if the following tests hold on it, enlarging its endpoints by 3 for the zero counts.
* Every interval centered there of radius \(a/\log V\) contains at most \(V\) primitive zeros, with multiplicity. Every interval of radius \(a\) contains at most \(10V\).
* The prime polynomial in the horizontally integrated Selberg formula with endpoints \(Z=e^{d_0/(2V)},Z^2\) has absolute value at most \(V\) for \(1/2\le\sigma\le2\) on the cell. Its prime coefficients before \(p^{-\sigma-it}\) have modulus at most one: the smoothing is one through \(Z\) and then linear in \(\log p\) through \(Z^2\).

The proportion of bad \((\chi,\text{cell})\), relative to \(\phi(m)(T+1)\), is at most
\[
  X^{O(1)}\exp\{-V\log V+O(V\log\log X)\}.                       \tag{3}
\]
Here and below constants in the \(O\)'s are fixed. For the zero counts use the nonnegative majorant of an interval of half-length \(h\) with Fourier support \([-\Delta,\Delta]\), \(2\pi\Delta=d_0/[(1-10/\log V)V]\). Its mass is at most \(2h+1/\Delta\). The explicit formula for the *entire completed primitive nonprincipal* function then gives, above the oscillatory prime polynomial, an upper term
\[
 hd_0/\pi+(1-10/\log V)V+O(1+\log X).
\]
Indeed the conductor multiplies the mass by \(\log q^*/(2\pi)\); the gamma term is bounded using \(\Re\Gamma'/\Gamma((1/2+\kappa+iy)/2)\le \log(3+|y|)+O(1)\). Subtract \(\log(3+T)\) in its integral and use the majorant's real-axis tail \(O((\Delta |y-t|)^{-2})\) beyond distance 2. This also works at bounded or negative height, with all signed ordinates counted. There is no principal pole term. The prime coefficients before \(p^{-1/2-it}\) are bounded absolutely, since \(\widehat F(\xi)=\sin(2\pi h\xi)/(\pi\xi)+O(1/\Delta)\) on its support. Prime powers cost \(O(1+\log X)\). Replacing the primitive prime coefficients by the induced ones costs \(O(\sqrt X)\), less than \(V/\log V\) eventually. Either failed zero count therefore produces a prime polynomial of length \(e^{2\pi\Delta}\) exceeding a constant times \(V/\log V\). The polynomial test has no longer length and the same implication.

For clarity, at \(j=\lfloor(1-10/\log V)V\rfloor\) the \(j\)-th power of each polynomial has length \(K\le m(3+T)\) and squared coefficient norm at most \(j!(C\log X)^j\), by matching prime multisets. The hybrid mean-value bound here costs \(O(\phi(m)(1+T)\log(2K))\) times this norm. Indeed character orthogonality groups terms by residue modulo \(m\). For comparable integers \(n,n'\le K\) in a common class, the off-diagonal integral costs at most \(2K/|n-n'|\); summing the harmonic progression and using \(2|uv|\le |u|^2+|v|^2\) proves the bound also for noncomparable integers. Taking a supremum on a unit cell costs a polynomial in \(1+X\) by one-dimensional Sobolev on an enlarged cell applied to the powered polynomial, whose derivative costs \(\log K\) in coefficient norm. For the extra supremum in \(\sigma\), apply the same inequality on a bounded real interval, using also the mixed derivative (cost at most \(\log^2 K\)); the coefficient majorant is at \(1/2\). The enlarged cells have bounded overlap. Markov's inequality at \((cV/\log V)^{2j}\) gives (3), with the leading coefficient **one** in \(-V\log V\). At \(V=\lceil d_0/100\rceil\) all three tests hold eventually: the majorant prime polynomials then have bounded length, and their bounded values are smaller than \(V/\log V\). This also proves existence of a good integer in every cell. No monotonicity in \(V\) is needed.

On a good cell use the line \(1/2+V/X'\). For \(b'\ge 8a\) up to 1 the positive zero kernel \(\sum_\gamma b'/((b')^2+(t-\gamma)^2)\ll d_0\): use the wide count to distance 1 and the ordinary unit-interval count farther away. The smoothed logarithmic derivative formula with \(Z,Z^2\) has absolute zero remainder at most \((Z^{-b'}+Z^{-2b'})F/(b'\log Z)\), where \(F\) denotes this positive kernel. Its horizontal integral from \(8a\) costs \(O(d_0/\log Z)=O(V)\). The gamma/trivial-zero terms are bounded on the strip, and the prime-power contribution after integration is \(O(1+\log X)\). This proves \(-\log |L|\ll V\) between \(1/2+8a\) and 2, by the polynomial test. One can obtain this formula by integrating \(-L'/L(s+w)(Z^{2w}-Z^w)/(w^2\log Z)\) on a right line and shifting past its poles.

From \(8a\) down to \(\delta\ge V/X'\), the near zeros within \(a/\log V\) cost at most \(V\log^+(8a/\delta)\), by integrating the logarithmic derivative. The next \(O(V)\) zeros out to distance \(2a\) cost \(O(V\log\log V)\). Subsequent intervals of width \(a\) out to distance 1 cost \(O(V\sum_{j\ge1}j^{-2})\). Beyond 1 the cost is \(O(d_0a^2)\); the gamma term costs \(O(d_0a)\). Thus the bound for the integrand divided by the square root of the endpoint is
\[
 \exp\{V\log(X'/d_0)+O(V\log\log X+\sqrt X)\}.                    \tag{4}
\]
Use the smallest good \(V\) per cell. If this exceeds \(V_{\min}\), the cell failed at \(V-1\). Use vertical segments on these lines and join them horizontally. At a join the smaller displacement bounds the reciprocal up to the larger displacement, and the larger contributes at most \(e^{O(V_{\rm larger})}\) from the endpoint power. Equivalently charge the sum of the two adjoining prices, enlarging the absolute constant in (4); adjacent dyadic height scales have comparable \(d_0\) differing by \(O(1)\). At a join with a small-height cell use its uniform reciprocal bound and the larger endpoint power.

Here are details of the integrals. For a half-integer endpoint \(x\) smooth its Perron test inside the integer gap by a mass-one smooth bump in log radius \(N^{-D_2}\); take \(D_2\) larger than the length exponents. For twist \(t\) shift the variable so that the \(L\)-function has **absolute** height \(n+O(1)\). The Perron denominator on a cell now costs \(O((1+|n-t|)^{-1})\); the translated smooth transform is bounded there. Truncate at fixed polynomial height much larger than both \(N^{D_2}\) and the given twists. Horizontal ends are negligible by any sufficiently high fixed derivative of the bump: on polynomial heights and \(\Re s\ge1/2+1/X'\) the reciprocal is polynomially bounded under GRH. For the latter fact start at distance \(d=4/\log X\) as in AO5 Lemma 2, where \(F\ll X\); integrating nearer gives an extra logarithm at most \(dF\log(dX')=O(X)\) by the positive zero kernel. This justifies closing the finite rectangles without bounding reciprocal residues. All constants can be fixed after selecting the polynomial height. Endpoint ranges below one are empty or bounded.

Apply weighted Jensen to the positive sum of the cell majorants and then integrate in \(t\). The cell weights have total \(O(1+X)\), and convolution of two truncated weights \((1+|t|)^{-1}\) is \(\ll (1+X)/(1+|n|)\) by splitting at \(|n|/2\). This reduces the integral to polylogarithmic factors times an average per height block of the \(p\)-th powers of (4). The same argument includes the atom. On \(m\ge N^\kappa\), \(\log(X'/d_0)=O_\kappa(1)\). For arbitrary \(m\) on the nontrivial blocks, \(p\log(X'/d_0)\le\frac12\log X+O_c(1)\) at the specified near-one moment order. In both cases the negative term of (3) dominates as soon as \(V\ge\sqrt X(\log X)^{C_1}\), with a fixed sufficiently large \(C_1\). The smaller \(V\)'s cost at most \(\exp(O(\sqrt X(\log X)^{C_1+1}))\) even without (3). There are \(O(X)\) possible integers \(V\) and height blocks individually. Translation of a weight follows from \(1+|n|\le(1+|t_1|)(1+|n-t_1|)\); boundedly many Perron convolutions only add powers of \(1+X\). This proves (2).

One explicit common exponent in (2) is **14**. In (3) Stirling's upper bound gives
\(-V\log V+3V\log\log X+O(V+\log X)\): one logarithm comes from the prime harmonic sum, and two from the threshold \(V/\log V\). In (4) only zeros between radii \(a/\log V\) and \(a\) need the \(\log\log V\) allowance. There are at most \(10V\) of these, each costing at most \(\log\log V+O(1)\); those at distances between \(a\) and \(2a\) cost \(O(V)\) in total. Thus its coefficient is at most 10, apart from an \(O(V+\sqrt X)\) remainder. At fourth moment on large moduli, \(\log V\ge\tfrac12\log X\) beats all these iterated logarithms. In the near-one case \(10p\le11\) eventually and \(d_0>200V_{\min}\) gives
\(p\log(X'/d_0)\le\tfrac12\log X-2\log\log X+O_c(1)\).
Consequently \(V\ge\sqrt X(\log X)^{13}\) makes the combined exponent negative eventually (the remaining coefficient is at most \(3+11-2=12\)). Below it the raw price is \(\exp(O(S_{14}(X)))\). This choice also covers the independent classical untwisted Möbius bound used below.

**The smooth mode in high moments.** For each nonprincipal character the Mellin transform on the two half-lines gives \(H_\chi\) on \(\Re s=1/2\) with \(J^s L(s,\chi)\), a possible parity sign, and a rapidly decreasing Mellin transform (also for tests nonzero at the origin). For \(2\le r\le c_2\log X\),
\[
     (\mathbb E_{\chi\ne\chi_0}|H_\chi|^r)^{1/r}
         \ll_W \sqrt J\,e^{C\sqrt X}.                              \tag{5}
\]
To see this, on \(|t|\le(2m)^2\) use the GRH upper bound for \(\log|L(1/2+it,\chi^*)|\) by the real part of the smoothed prime sum of length \(Z\), coefficients \(\ll p^{-1/2}\), plus \(C\log(2m)/\log Z+O(1+\log X)\). This is the explicit-formula upper bound with shift \(1/\log Z\); discard its nonpositive zero term. The conductor and Euler-factor replacements cost \(O(\sqrt X)\) uniformly. [Chandee, Theorem 2.1 and its proof](https://arxiv.org/pdf/0906.4177) At a threshold \(U_1>C_0\sqrt X\), choose \(\log Z=C_3\log(2m)/U_1\) so the conductor term is less than \(U_1/4\). One may first restrict to \(U_1\ll\log(2m)\) by the trivial polynomial bound and take \(C_3\) sufficiently large. Orthogonality applied to the \(j\)-th power with \(j=\lfloor\log m/\log Z\rfloor\asymp U_1/C_3\) gives an exceptional proportion \(\ll\exp[-c_3U_1\log(U_1/\log X)]\). Its integral against \(r e^{rU_1}\) above \(C_0\sqrt X\) is bounded if \(c_2\) is sufficiently small. This gives an \(L^r\) norm \(\ll e^{C\sqrt X}\). For \(|t|>(2m)^2\) polynomial pointwise growth in \(2+|t|\) suffices in the Mellin integral. Minkowski now gives (5) with fixed-order test seminorms, independent of \(r\). Choose \(c\) in (2) small enough for \(r=k_1+1\). Formula (5) has no cutoff at \(h\asymp J\).

## 3. Assembly, divisor moments and the separate modular-group term

For \(i\asymp F/J_f\), ordinary RH and Soundararajan's untwisted theorem give \(O(\sqrt{F/J_f}\exp(C S_{14}(X)))\), including the coprimality mask. Indeed convolve \(\mu\) with the indicator of integers supported on the deleted primes and sum \(d^{-1/2}\) over those integers; the product costs \(e^{O(\sqrt X)}\). A compact Fourier twist \(i^{it_1}\) costs at most \(O(1+|t_1|)\) by partial summation on the dyad. We use \(b=14\) throughout the assembly. The sharp product cutoff in the multiplier is separated by half-integer Perron at polynomial height, with measure bounded by a fixed power of \(1+X\) times \(d\nu\); the other compact Fourier frequencies contribute only polynomial translations of the bounds in §2 against rapidly decreasing coefficients. The fixed prime in a forced sector contributes at most \(O(1+X)\). The following two estimates retain the factor \(\sqrt{J}\) rather than a length enlargement.

* For \(m\ge N^{1/16}\), apply (2) at fourth moment and (5) at fourth moment, with the prime lemma in supremum. Cauchy in the character average bounds the **second moment of the product**. Jensen or Minkowski for the Perron measure costs a power of \(1+X\). For a single divisor tuple the resulting Euclidean norm on unit outputs at fixed \(m\), integrated over the separation, is bounded by
\[
  E\,\tau(gj_*)\sqrt{J/(gj_* X_1)},\qquad E=\exp(C S_b(X)).
\]
For simultaneous summation over \(m\) before the right large sieve, apply Cauchy to the Perron measure *outside* that Euclidean norm, then use (2) for each \(m\). The positive fourth-moment majorant holds with the same endpoint bound in every such interval. The factor \(1/\phi(m)\) in Parseval is essential.
* For \(m<N^{1/16}\) split the lifted right endpoint into continuous principal term and remainder. The latter costs \(O_\epsilon(N^{1/2+\epsilon}(t_0 M_0)^{3/2})\) times the original AI2 norm \(N^\epsilon/(g^{3/2}\sqrt F)\); since \(t_0\le N^{1/16}\), it has a fixed power surplus even after summation. In the principal term \(m\) must be squarefree and coprime to \(t_0\). Sorting lifts by CRT gives, per input character and apart from the right integral, the factor
\[
   T_{t_0}(N)\,\frac{\mu(m)}{\phi(m)}
   \sum_{a_1\bmod m}^{*}\chi(a_1)e_m(\overline{t_0}Na_1),
 \qquad T_t(N)=\mathbf1_{(t,N)=1}t/\phi(t).
\]
Here \(t_0\) is squarefree on Möbius support. The \(t_0\) coordinate sums to \(T_{t_0}\) by the prime-by-prime lift identity. For conductor \(q_0\mid m\) the Gauss sum has magnitude at most \(\sqrt{q_0}|c_{m/q_0}(N)|\le\sqrt{m(m,N)}\), by CRT and the primitive Gauss identity. Consequently the right endpoint needs the **first absolute character moment** of the left product, times \(O(N(1+X)^2\sqrt{(m,N)/m})\). Apply Hölder with conjugate orders \(1+1/k_1,k_1+1\) to (2), (5). The same tuple bound as above follows, in normalized first moment. The extra gcd costs at most \(e^{O(\sqrt X)}\) on the modulus dyad, since
\[
 M_0^{-1}\sum_{m\asymp M_0}\sqrt{(m,N)}
     \ll \sum_{d\mid N}d^{-1/2}\le\prod_{p\mid N}(1-p^{-1/2})^{-1}.
\]
The inequalities \(t/\phi(t),m/\phi(m)\ll1+X\) follow by ordering the distinct prime divisors. Thus the small-modulus principal sum costs the same total \(O(N E)\) times the dyadic left scale as the large-sieve pairing. At \(m=1\) the nonconstant vector is zero.

Here is the divisor accounting in both cases. For integer \(k\ge1\), \(\tau(n)^k\le d_{2^k}(n)\), with \(d_r=1^{*r}\). At a prime power use induction, splitting the \(2r\)-fold convolution into halves: \((j+1)(a-j+1)\ge a+1\) for every \(0\le j\le a\). Hence
\[
 \sum_{n\le Z}\tau(n)^k\le Z(1+\log Z)^{2^k-1},\qquad
 \sum_{n\le Z}\tau(n)^k/n\le(1+\log Z)^{2^k}.
\]
These constants are one for prefix sums, by counting tuples and bounding harmonic sums. Use \(\tau(gj_*)\le\tau(g)\tau(j_f)\tau(j_n)\), \(\sum_{j_n\mid n_0}\tau(j_n)\le\tau(n_0)^2\). The \(n_0\ll T/F\) count costs \(O((T/F)(1+X)^3)\), the \(j_f\ll J_f\) count \(O(J_f(1+X))\). Actual subsets can be enlarged after the signed \(i\)-sum; there is no short-interval divisor asymptotic. Since \(j_f\mid j_*\), the remaining scale after the two counts, the \(i\)-saving and the mode factor is
\[
 T\sqrt J\sqrt{M_0/(gX_1 F)}\ \ll\ 1/(g^{3/2}\sqrt F).
\]
For small moduli the same \(\sqrt{M_0}\) here is \(M_0/\sqrt{M_0}\) from the Gauss estimate. For large moduli the right progression large sieve before lifting costs \(O(N(1+X))\), including the exterior \(t_0\); the length is \(O(N/t_0)\), as is the squared modulus spacing parameter, and the squared prime-weight sum is \(O((N/t_0)(1+X)^2)\). Finally
\[
 \sum_{g\le G}\frac{\tau(g)}{g^{3/2}}\sum_{e\mid d\mid g}\sqrt e
       \le \sum_{g\le G}\tau(g)^3/g\le(1+X)^8 .
\]
This removes all four maximal-divisor prices. Prefix moment powers in this count add to \(3+1+8=12\), before the fixed test and dyad powers.

**High replacement.** Each critical dyad has price \(N\exp(C_*S_b(X))/\sqrt H\), after increasing \(C_*\). Take \(A>2C_*\), \(L_{**}=\exp(A S_b(X))\). Geometric summation, and the fixed power gaps of AO5 Theorem 1 on the other *replacement* rows, give
\[
 |R_{\ge L_{**}}-D^{\rm tr}_{\ge L_{**}}|
       \ll N e^{-cS_b(X)}\ll_K N/(\log N)^K,\qquad c>0.            \tag{6}
\]
Here the retained moduli satisfy \(m^{16}\le N^5\). Since \(S_b(X)/(X/\log X)=(\log X)^{b+1}/\sqrt X\to0\), this is exponentially below the AO5 level. The width still exceeds every fixed multiple of \(\log X\). Orthogonality alone for a length \(D_1\) polynomial gives an off-diagonal occupancy factor \(1+D_1/m\); e.g. on the allowed \(m=3,\ ap_0\asymp N\) boxes, \(a\) can have polynomial length. Nor does a separate second moment for each of two polynomials bound the second moment of their product by the product of the second moments. The independent \(i\)-sum has no character average. This calculation establishes no cutoff \((\log N)^B\). An estimate for an untwisted Mertens function does not imply the suggested pointwise hybrid bound by changing a truncation length.

There is also a fixed-target gcd cost in the small-modulus first-moment route. The absolute majorant \(\sum_{d\mid N}d^{-1/2}\) need not be polylogarithmic: for the product of primes through \(z\), its logarithm is \(\gg\sqrt z/\log z\), while \(\log N\asymp z\). One sufficient *additional* input for a polylogarithmic cutoff would be a polylogarithmic normalized second moment for the joint Möbius/mode product on **all** moduli with the actual deleted primes and Perron measure, and a polylogarithmic normalized bound for the independent level sum or its weighted divisor average. Then the unlifted large sieve on every modulus gives \(N(1+X)^D/\sqrt H\); \(L=X^{2D+2K+2}\) pays a prescribed \(N/X^K\) price. Neither of these additional estimates is assumed in (6).

**Spectral statement.** A matched real-weight-zero trace at level one has one cusp. In the standard orthonormal spectral measure its stationary contribution is a sum over the weight-zero Maass cusp basis for \(SL_2(\mathbb Z)\), plus \((4\pi)^{-1}\int_{\mathbb R}\) of the stationary Eisenstein coefficients at the cusp infinity with \(E(z,1/2+ir)\). Both signs, exterior weights, Bessel tests and the matched speed subtraction are those of the same input. Equivalently, on each nonzero Fourier-index pair the two spectral weights are the products of the relevant Fourier coefficients of the basis element and its conjugate against the prescribed transform; the constant eigenfunction has zero nonzero-index coefficient. Changing Fourier normalization transfers the Plancherel factors into the test. Higher trace levels include their oldforms. Let \(R_\ell\) denote this matched inner trace and \(D^{\rm tr}_\ell\) its singleton **arithmetic** subtraction. Its selector is \(\mu(\ell)\mathbf1_{\ell\mid l(d,m)}\). On retained terms \(l=r/m>1\) eventually, since \(r\gg Q/(g\log^4 N)\). Thus \(\sum_{\ell\mid l(d,m)}\mu(\ell)=0\). With \(B=\lceil L_{**}\rceil\) this gives the exact centered partition
\[
 (R_{SL_2(\mathbb Z)}-D^{\rm tr}_1)+
     \sum_{2\le\ell<B}(R_{\Gamma_0(\ell)}-D^{\rm tr}_\ell)
   = R_1^{\rm outer}-(R_{\ge L_{**}}-D^{\rm tr}_{\ge L_{**}}).        \tag{7}
\]
Here \(\Gamma_0(\ell)=\{\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in SL_2(\mathbb Z):\ell\mid c\}\). Ordinary arithmetic centering is performed at *every* level, including one. Under the same inputs (6) and the outer energy bound give \(O_\epsilon(Y^{5/2+\epsilon}+Y^3 e^{-c'S_b(\log Y)})\) for the energy of (7).

More explicitly, let \(i,j>0\) be the absolute Fourier indices of a single packet, and write \(z^{[+]}=\bar z,\ z^{[-]}=z\). In the Deshouillers–Iwaniec Fourier normalization its two level-one stationary terms are
\[
 \sum_{f\text{ on }SL_2(\mathbb Z)}\!
   \frac{\mathcal B_\pm(t_f)}{\cosh(\pi t_f)}
      \rho_f(i)^{[\pm]}\rho_f(j)
 \quad+\quad \frac1\pi\int_{\mathbb R}\mathcal B_\pm(r)
             b_i(r)^{[\pm]} b_j(r)\,dr ,
 \qquad b_j(r)=j^{ir}\frac{\sigma_{-2ir}(j)}{\zeta(1+2ir)} .
\]
Here the sum is over the real cuspidal parameters in the given basis, \(\sigma_z(j)=\sum_{d\mid j}d^z\), and \(\mathcal B_+,\mathcal B_-\) are the packet's stationary \(J\)- and \(K\)-transforms, respectively, including its real spectral window. In this normalization the Eisenstein coefficient at infinity is obtained from \(\sum_{c\ge1}c_c(j)c^{-2s}=\sigma_{1-2s}(j)/\zeta(2s)\) and meromorphic continuation. The physical exterior sum of these expressions is the first spectral term of (7), with the same matching convention as for higher levels. [Pascadi, (3.16), (3.18), (3.26)–(3.27)](https://arxiv.org/html/2404.04239v3#S3)

If the left member of (7) is \(\ge-(1-\xi)M\) for all sufficiently large even targets, for fixed \(0<\xi<1\), then \(R_\Lambda\ge(\xi-o(1))M\). The total weight with a proper power at either endpoint is at most \(2\|w\|_\infty^2\sqrt N\log^2 N\): for a fixed prime base the sum of its log weights over exponents is at most \(\log N\), and the partner is unique. Strict excess proves \(\exists p_1,p_2\in\mathbb N\) with both prime and \(p_1+p_2=N\).

## 4. The physical arithmetic array, signed tests and zeros

The remainder of the paper fixes the moment parameters in statement 2. To specify \(D\), set \(B_r=\phi(r)/r,\ c_m(n)=\sum_{j\mid(m,n)}j\mu(m/j)\). Let \(x=gr/Q\), \(W_N(x)=1-\eta(x\log^4(2N))\) be the critical collar, where \(\eta\) is the fixed smooth cutoff equal to one near zero and vanishing beyond a fixed positive argument. Write
\[
 H(x,s)=\sum_{j\ge1}\frac{\omega(xj)-\omega(|s|/(xj))}{xj},
 \quad f_x(y)=w(y)\int w(1+s-y)H(x,s)ds ,
 \quad C_m(x;y)=y\sum_{k\ge1} f_x(yk)c_m(k)-\mathbf1_{m=1}\int f_x .
\]
Here \(\omega\) is the fixed smooth mass-one bump in \([1/2,1]\), \(c_*=Q/\sum_j\omega(j/Q)=1+O_J(Q^{-J})\). The support in \(x\) stops at 1, \(\int_{|s|\le1/4}|H(x,s)|ds\ll1\), and critical scaled derivative norms cost powers of \(\log N\). In the following sum set \(z_0=ap_0, b'=z_0/g,\ I=\mathbf1_{(db',r)=1}\). Fix the short-product exponent \(\xi_0>0\) from the physical kernel. Include the physical cuts \(g\mid z_0, g\le G=N^\rho,d\mid g, b'>2QN^{-\xi_0},z_0\le\lfloor3N/4\rfloor,\ p_0>\lfloor N^v\rfloor\) prime. Take \(m\mid r, (m,t_0)=1,\ l=r/m\); only squarefree \(m\) contribute. Then the summand of \(D_{u,t}\), summed over these indices and \(\ell\mid l(d,m)\), is
\[
 c_* N W_N(x)\,\frac{\mu(d)\mu(a)\log p_0}{a p_0}\mu(\ell)
 (I-B_r)T_{t_0}(N)\frac{\mu(m)c_m(N)}{\phi(m)^2}\, C_m(x;z_0/N)
 \mathbf1_{a>N^v e^u}\mathbf1_{\ell\ge N^\beta e^t}.                \tag{8}
\]
This is the full double mean, without a reduced-modulus truncation. It follows by summing the unit lifts of the geometric selector, taking their mean and the continuous Dirichlet principal projection on the right; ordinary Poisson summation gives \(C_m\). No zero hypothesis enters (8). [AM5 (3)–(4), (8)–(13)](../wave19_1plus1_lowlevel_gamma0_push/THEOREMS.md)

Write \(\mathcal E_Y(F)=\sum_{N\in[Y,2Y]\cap2\mathbb Z}|F(N)|^2\). We may test with signed or complex displacement densities. If \(|k_N(u,t)|\le K_Y(u,t)\) and \(\int K_Y\le B_0\), then Cauchy and Fubini give
\[
 \mathcal E_Y\left(\iint k_N H_{u,t}\right)
  \le B_0\iint K_Y\mathcal E_Y(H_{u,t})
  \le B_0^2\sup\mathcal E_Y(H_{u,t}).                               \tag{9}
\]
In each use below the envelope is bounded in mass independently of \(Y\). Truncating Gaussian tails at \(C\sqrt{\log Y}\) costs \(O(Y^{-J})\) for any prescribed \(J\) by choosing \(C\); the raw finite sums (8) are bounded by a fixed polynomial uniformly in both lower cuts. The resulting supremum uses **one common pair** per block even when the testing density depends on \(N\).

For a fixed nontrivial zero \(b\), define a complex log-band test \(B_b\) by its bilateral transform
\[
 K_b(z)=e^{z^2}\xi(1+z)/(1+z-b),\qquad
 \xi(w)=\tfrac12 w(w-1)\pi^{-w/2}\Gamma(w/2)\zeta(w).
\]
Both \(B_b\) and \(B'_b\) have Gaussian tails. In detail, write \(\xi(1+z)=\int h(t)e^{zt}dt\) with the doubly exponentially decreasing, tilted theta kernel of AO5 Lemma 6. With \(d=b-1\), the inverse transform of the quotient is \(e^{-dt}\int_t^\infty e^{dv}h(v)dv\), by integration by parts; \(\xi(b)=0\) gives the same decay at the negative end. Convolve with the Gaussian of transform \(e^{z^2}\), differentiating on the Gaussian for the derivative bound. Thus \(B_b(\log(n/L))\) is the integral of hard lower selectors against \(B'_b(t)dt\). At the desired cofactor residue the **exact** ratio \(K_b(w-1)/\zeta(w)\) has a single simple pole at \(b\), with nonzero residue, regardless of the multiplicity of \(b\). Complex weights avoid collisions with conjugate frequencies. For these band tests both high and low log tails of the *selected integers* decay as well. We can restrict integer dyads to log-distance \(O(\sqrt{\log Y})\), using the polynomial raw count; harmonic sums far out in an extended multiplier have only logarithmic growth. Sharp endpoint conventions on null displacement sets do not matter.

If ordinary RH holds, AO5 Theorem 7 and its §7 Jensen transfer give (1) directly with a nonnegative fixed-width test. If RH fails, reflection across the critical line gives a zero to its right. We now prove both alternatives. The proposed semi-filter in the *level* alone cancels \(1/\zeta(w')\) only at \(z=1\), because its actual argument is \(w'-z\). Moreover replacing the multiplier prime in (8) by its integral at the RH price would use RH. Our proof uses distinct estimates for these two operations.

## 5. Zeros right of the line, with \(1/2<\Theta\le13/16\)

Choose a zero \(a\) with \(\theta=\Re a>1/2\) arbitrarily close to \(\Theta\) from below (or at the supremum), and let \(b=\bar a\). Use \(B_a(\log(a_{\rm int}/N^v))\) and \(B_b(\log(\ell/N^\beta))\); \(a_{\rm int}\) denotes the integer multiplier in this paragraph. Set \(\lambda_\theta=3/2-(v+\beta)(1-\theta)\), \(\lambda=\lambda_{1/2}=153/128\). We prove a signal of order \(Y^{1+\lambda_\theta}\). Three independent steps are required.

**Discrete prime and physical endpoints.** On \(\Re s\ge\Theta+\delta\), Perron gives \(O_{\delta,\epsilon}(D^{\Theta+\delta}N^\epsilon)\) for a polynomial-height twisted ordinary Möbius interval and for the twisted log-prime interval minus its integral, on scale \(D\). For the reciprocal bound, take a zero-free disk centered at \(2+it\) reaching \(\Theta+\delta/4\) at large height. Borel–Carathéodory and the polynomial bound for \(\zeta\) bound \(\log\zeta\) by \(O_\delta(\log(3+|t|))\) on a slightly smaller disk. Interpolate by three circles from an interior disk in \(\Re s>1\) to get \(O_\delta((\log(3+|t|))^{1-c_\delta})\) at \(\Theta+\delta\). A Cauchy derivative bound suffices for the logarithmic derivative. Include its translated main pole and the ordinary proper-power error. Deleted Euler factors cost \(N^\epsilon\); the compact low heights present no reciprocal singularity in this half-plane. Fixed interior epsilons below may be chosen arbitrarily small.

For precision the resulting replacement of the remaining prime by \(dp_0\) in (8) on a localized dyad costs
\[
  \ll N^{3/2+\epsilon} (X_1 H)^{-(1-\Theta-\delta)}/M_0^2.            \tag{10}
\]
Here is the comparison with AM5 (8), AI2 (12b). Before the right scalar the mean-row bound there is \(N^\epsilon T/(M_0\sqrt{gX_1 F})\) for this error. Its three interval gains come from the free part \(a_{\rm int}/c\), the free prime error (a fixed prime costs only a logarithm), and \(i\). Replacing their square-root bounds by the preceding bounds increases the price by at most \((A B H)^{\Theta+\delta-1/2}\), because \(c,J_f,e\ge1\). For the flat term \(j^{-1}\) pays the same divisor count. The right divisor sum at fixed \(t_0\) costs \(N^{1+\epsilon}\) against the coefficient supremum, by \(\sum_{m\asymp M_0}(m,N)/m\ll \tau(N)\); inserting \(T\ll Q/(gM_0)\) and summing \(\sqrt e/g^{3/2}\) over \(e\mid d\mid g\) gives (10). The integration in the free-prime sector keeps the original \(1/a_{\rm int}\), product endpoints and unit tests on \(da_{\rm int}/g\). This argument prices the prime **inside the multiplier**.

The band restrictions give \(A=N^{v+o(1)}, H=N^{\beta+o(1)}, B\gg N^v\). Therefore (10) saves a fixed power relative to \(N^{\lambda_\theta}\) if
\[
       (v+\beta)(\Theta-\theta) < v(1-\Theta)
\]
with room for \(\delta,\epsilon\). On these same bands \(m\le QN^{-\beta+o(1)}\) and the missing lower integral up to \(\max(a_{\rm int} V_c,O(GQ))\) is rapid. Indeed the two upper bounds for its argument \(m z_0/N\) have exponents \(2v-1/2-\beta\) and \(\rho-\beta\), both negative; integrate the Fourier series for the punctured comb by parts. Also \(a_{\rm int}V_c<C=3N/4\) throughout. Thus no extension over large multiplier dyads or moving upper multiplier boundary has to be paid here. Changing the half-integer upper product endpoint to \(3N/4\) costs at most \(N^{1/2+\epsilon}\) after the boundary integral, by absolute counting as in AM5; alternatively on \(z_0/N>5/8\) only the \(m=1\) constant puncture remains. These arguments apply to the band tests by dyadic partial summation; their total variations are bounded.

The complete integral of \(C_m(x;y)dy/y\) to \(3/4\) is \(\int f_x(h)[\gamma_E+\log(4h/3)]dh\) for \(m=1\), and \(-\Lambda(m)\int f_x\) for \(m>1\). To verify this, integrate each sample over a finite interval first and expand \(c_m(k)\) by divisors. The lower primitive is \(\sum_{j\mid m}\mu(m/j)H_{\lfloor h/(jy)\rfloor}\). At zero its common logarithm is canceled by the puncture, leaving \(-\sum_{j\mid m}\mu(m/j)\log j=-\Lambda(m)\) when \(m>1\). Squarefree composites now vanish. With \(r=\ell k,\ e=(\ell,d)\), the forced column prime divides \(ek\) and does not divide \(t_0\).

**Probes and the cofactor.** Use the constant probe or \(c_P(N)\) for one fixed odd prime \(P\). On even targets, odd \(t_0\) have mean-one \(T_{t_0}\); even ones vanish. Against \(c_P\) the unit mean is \(-1\) precisely for \(P\mid t_0\), and a forced \(P\)-column has mean factor \(P-1\) for \(P\nmid t_0\). An unforced odd prime distinct from \(P\) has a fresh zero-mean factor when it occurs in the volume. Thus the constant scalar row keeps the unit and forced-2 columns. The \(P\)-scalar keeps the unrestricted-at-2 forced-\(P\) column times \(\log P/(P-1)\), and **subtracts** the two constant rows restricted to \(P\mid t_0\). Interval discrepancies cost \(O_{P,\epsilon}(Y^{3/2+\epsilon})\) in a smooth block mean. Indeed expand the coprimality mask of \(t_0\) and \(c_p(N)\) on the even mesh; each floor costs less than one, at most \(O_P(p\tau(t_0)/B_{t_0})\) per moving column prime. Its squared totient denominator absorbs this. The remaining coefficient has supremum plus variation \(O(Y^{1+\epsilon})\) apart from the arithmetic weights; there are \(O(\sqrt Y/g)\) moduli and harmonic multiplier mass \(O(\log Y/g)\). This proof also allows bounded smooth demodulation in \(N/Y\). It compares continuous scalar block integrals and discrete even sums with mesh factor \(1/2\). [AN5 (4), (7)–(12)](../wave20_1plus1_loglevel_gamma0_moment/THEOREMS.md)

For reproducibility, at a local prime write \(x=p^{-s},y=p^{-w'},Z=p^{-z},u=1/p\). The cofactor Mellin transform in \(x_{\rm phys}=g\ell k/Q\) produces \(\widetilde F_{j,N}(z)Q^z\). Write the multiplier as \(g b'\) after prime integration. For fixed \(g,d\), sum the exponent \(B'=0,1\) in \(b'\), \(E'=0,1\) in \(\ell\), and \(j'\ge0\) in \(k\), with weights \((-x)^{B'}(-y)^{E'}Z^{j'}\); require \(B'=0\) on \(p\mid g\). The indicator part \(I\) requires \((\mathbf1_{p\mid d}+B')(E'+j')=0\); the flat part \(F\) has weight \(1-u\) if \(E'+j'>0\), else one. A forced prime requires \(j'>0\) or \(p\mid d, E'=1\). Include the exterior \(\mu(g)\mu(d)g^{-s-z}\). The local Dirichlet series then gives the scalar integral for each of the indicated columns,
\[
 c_*N\iiint \widetilde F_{j,N}(z)Q^z U^{s-1} L^{w'-z}
 K_a(s-1) K_b(w'-z)
 \frac{\zeta(z)\mathcal H_{j,G}(s,w',z)}{\zeta(s)\zeta(w')} .       \tag{11}
\]
Here \(U=N^v,L=N^\beta\); each measure is \(ds/(2\pi i)\) in its own variable. Band inversion has **no** \(1/(z-w')\) or upper multiplier endpoint. \(F_{j,N}\) includes \(W_N\), with kernel \(\int f_x(h)[\gamma_E+\log(4h/3)]dh\) or \(\int f_x\), times the specified real prime multiplier. Initially take \((\Re s,\Re w',\Re z)=(5/4,5/4,2)\). At ordinary primes the numerators after removing the cofactor series are \(1-x-y+xZ\) and \((1-x)[1-uZ-(1-u)y]\). Divide both by \((1-x)(1-y)\); in the first product one can further extract \(1/\zeta(s+w')\). The remaining local errors have absolutely summable majorants from \(xZ,x^2y,xy^2,x^2y^2\) or \(u(y-Z)\). Exceptional prime factors at \(2gP\) cost \(O_{P,\epsilon}(g^\epsilon)\). These bounds are uniform on the contours below. In particular \(1/\zeta(s+w')\) is holomorphic and nonzero whenever \(\Re(s+w')>1\), by absolute convergence of \(\sum_{p,k}p^{-k(s+w')}/k\); on \(\Re(s+w')\ge1+h\) its modulus lies between \(1/\zeta(1+h)\) and \(\zeta(1+h)\). This says nothing by itself about a **difference** of products.

Move \(s,w'\) to \(\Theta+\delta<1\), then \(z\) to \(3/4\). Only the simple cofactor pole at 1 is crossed, including when \(\Theta+\delta\ge3/4\). The remaining line costs, relative to \(N^{\lambda_\theta}\),
\[
 N^{-(1/2-\beta)/4+(v+\beta)(\Theta+\delta-\theta)+\epsilon}.
\]
Choose \(\theta\) sufficiently near \(\Theta\) also for this strict saving. The translated Gaussian in \(w'-z\) and the rapid physical transform in \(z\) justify absolute integration; the latter has only fixed polylogarithmic seminorms. At \(z=1\), shift both other lines to \(\theta-\eta>1/2\). The exact filtered ratios leave only \(s=a,w'=b\). The sum of the two real parts stays strictly larger than one throughout. On the new lines each remaining integration saves \(U^{-\eta}\) or \(L^{-\eta}\) after fully shifting the other variable. At the double pole the cost of extending the \(g,d\) sum is \(O_\epsilon(G^{-\theta+\epsilon})\) relative, by absolute convergence. The resulting scalar equals
\[
  N^{\lambda_\theta+i(v-\beta)\Im a}\,d_a d_b
       \sum_j \widetilde F_{j,N}(1)\mathcal H_j(a,b,1)
       +O(N^{\lambda_\theta-\eta'}),\qquad d_a d_b\ne0.             \tag{12}
\]
The two limits of the physical integrals are denoted \(\mathcal K_0,\mathcal K_H\), with \(\mathcal K_2=(\log2)\mathcal K_H\). The collar omission is \(O((\log N)^{-4})\) **in these coefficients**, after (12). In particular \(\mathcal K_H>0\): Mellin transformation of \(H\) at \(z=1\) gives the density \(\int(\omega(t)/t)\log(t^2/|s|)dt>0\) for \(0<|s|<1/4\), integrated against the two nonnegative overlapping bumps. This follows by substituting \(t=xj\) and \(t=|s|/(xj)\) on \(\Re z>1\) before taking the limit. The logarithmic singularity is integrable.

**Nonvanishing in the physical array.** The following local check avoids an assumption about the off-line zero. At \(z=1,\ s=a,\ w'=\bar a\), let \(u=1/p,\ x=p^{-a},y=\bar x\). Denominators are \(d_p=(1-x)(1-y)\). At an ordinary odd prime, summing over \(p\nmid g, p\mid g/d,p\mid d\) yields numerators
\[
 I_p=1-x-y+xu(1+y-u),\quad F_p=(1-x)C_p,\quad C_p=(1-u)(1+u-y).
\]
For a forced odd prime with \(p\nmid t_0\), the two are \(I_f=u(1-y),\ F_f=u(1-u)[1-(1-u)x-y]\). On \(p\mid t_0\) the two **negative** restricted-row numerators are \(xu(1-y),xu C_p\), including the probe's minus sign. These follow by summing the three valuation choices in (11). At 2 require \(t_0\) odd. In particular the unforced flat numerator there is \((1-x/2)(3/4-y/2)\ne0\).

Write \(A-B\) for the limiting constant-probe coefficient, with \(A\) the indicator and \(B\) the flat product including their respective combined 2-factors. Write \(A_0,B_0\) for the same two products with only the **unforced** factor at 2 and multiplier \(\mathcal K_H\). All ordinary factors include \(d_p^{-1}\). We have \(B_0\ne0\): its individual factors are nonzero and the odd product is absolutely convergent. No division by a possibly zero small indicator factor is needed. For every sufficiently large odd prime \(P\), both \(I_P,F_P\ne0\). At this prime the other probe's coefficient is exactly
\[
 xu\{A(1-y)/I_P-B C_P/F_P\}
   +\frac{\log P}{P-1}\{A_0 I_f/I_P-B_0 F_f/F_P\}.                \tag{13}
\]
If \(A\ne B\) the constant probe works. Otherwise the difference of ratios in the first brace, before the common coefficient, is \(x(1-u)(y-u)/(I_P(1-x))\). Its entire term is \(O(u|x|^3)\). If \(A_0\ne B_0\), the second brace is \(u(A_0-B_0+o(1))\), yielding a dominant term of order \(u^2\log P\). If \(A_0=B_0\ne0\), expand the two displayed rational functions at \((u,x,y)=(0,0,0)\):
\[
 I_f/I_P-F_f/F_P=u\,[x+O(u+|x|^2)].
\]
The errors are uniform since \(|y|=|x|\) and the denominators tend to one. As \(\theta<1\), \(u=o(|x|)\). The new term has order \(u^2|x|\log P\), which still dominates \(u|x|^3\) since \(|x|^2/u=P^{1-2\theta}\to0\). This proves nonvanishing for at least one fixed physical probe. It need not be the unit scalar alone.

Choose that probe and multiply a nonnegative nonzero smooth block test in \((1,2)\) by the conjugate log phase in (12) and a fixed unit phase. Equations (10)–(13) and the residue-class discrepancy give signed block mass \(\gg Y^{1+\lambda_\theta}\) in absolute value. The test has squared norm \(O_P(Y)\). Cauchy and (9) imply (1), with a power surplus in this branch. The proof extracts a single pole in each variable only after estimating the full cofactor contour.

## 6. The branch \(\Theta>13/16\), including \(\Theta=1\)

Choose any zero \(b\) with \(\theta=\Re b>13/16\). We spend the **full cost of one multiplier integer** and compensate with this level zero. This avoids a power-saving prime number theorem. Put \(U_0=\lceil Y^v\rceil\), \(h=\log(1+1/(10U_0))\asymp Y^{-v}\). For each even \(N\) and each prime \(a\in[U_0,2U_0]\), integrate the difference \(D_{u,t}-D_{u+h,t}\) for
\[
        \log(a/N^v)-h\ \le u<\log(a/N^v).
\]
The two lower cuts enclose exactly \(a\) up to null endpoints, by the integer spacing. These intervals are disjoint, lie in a fixed bounded box, and their indicators sum to at most one. In the level coordinate integrate against \(B_b'(t)\). This produces \(h\sum_{a\ {\rm prime}} D^{(a)}_{B_b}(N)\) with **no displacement-norm loss** in (9): translate the two bounded-box indicators separately. Each \(D^{(a)}\) includes the coefficient \(\mu(a)=-1\) and its original \(1/a\). The set of prime multipliers is used only as a test of the family of hard arrays. The physical array in (1) still has its original Möbius multiplier sum.

Now \(g\mid ap_0,\ g\le G<\min(a,p_0)\) forces \(g=d=t_0=1\). For each \(\ell\) we have \(r=m\ell k\). Use the probe \(c_P(N)\) for a fixed odd prime \(P\), to be chosen below. In the signed mean, even-mesh averaging replaces \(c_P(N)c_m(N)\) by zero except at \(m=P,2P\), where its mean is \(P-1\). This follows by the divisor expansion or the complete-period orthogonality of Ramanujan sums at odd squarefree moduli. The floor error is \(O_P(m\tau(m))\) per interval. For fixed integers and \(z_0=ap_0\), the normalized size and scaled first target derivative of \(C_m(x;z_0/N)W_N(x)\) are \(O_\epsilon(Y^\epsilon)\): expand divisors in \(|c_m(k)|\le(k,m)\) and use \(\sum_{k\le K}(k,m)\le K\tau(m)\) and the compact support of all differentiated sample tests. The same bound applies to a bounded smooth block test and its demodulation. Moving product and prime thresholds give intervals, and the smooth level band has bounded variation. After \(1/\phi(m)^2\), the discrepancy factor is \(O_{P,\epsilon}(Y^\epsilon)\). Counting \(r\ll\sqrt Y\), its divisor choices, \(\sum_{p_0}\log p_0/p_0\ll\log Y\), and \(h\sum_a1/a\ll Y^{-v}\), the total signed-mean discrepancy is \(O_{P,\epsilon}(Y^{3/2-v+\epsilon})\). This includes the mesh error against half the continuous integral. No square was averaged by its signed mean.

With \(m=P,2P\) fixed, \(C_m(x;y)\ll_{m,j} y^j\) as \(y\downarrow0\) for every fixed \(j\), by Poisson on its nonzero modes. The derivatives of \(f_x\) in the sample variable are uniformly bounded by the physical \(L^1\) kernel bound. Terms with \(y=ap_0/N<N^{-\eta}\) are therefore negligible for small fixed \(\eta>0\), even after absolute summation. Else \(p_0\gg Y^{1-v-\eta}>r\), the lower prime and short cutoffs are inactive, and the indicator in (8) is one except when \(a\mid r\). Removing that exception costs \(O(Y^{3/2-2v+\epsilon})\) **pointwise in the scalar expression**: count multiples of the fixed prime \(a\) up to \(O(\sqrt Y)\) before summing its harmonic weight. This price is below \(Y^\lambda\).

At fixed \(a,p_0,m,\ell\) sum the cofactor \(k\) **before** replacing any primes by an integral. With \(y=ap_0/N\) and \(G_{m,N}(y)=\int_0^1 W_N(x) C_m(x;y)dx\) the resulting sum of \((1-B_{m\ell k})W_N C_m\) is
\[
 \frac Q{m\ell}G_{m,N}(y)
  \left[1-\zeta(2)^{-1}\prod_{p\mid m\ell}(1+1/p)^{-1}\right]
   + O_{P,\epsilon}(Y^\epsilon).                                    \tag{14}
\]
Indeed expand \(B_{Dk}=B_D\sum_{j\mid k,(j,D)=1}\mu(j)/j\). Rectangle summation at mesh \(jm\ell/Q\) costs the variation of the test, which is polylogarithmic by the critical derivative estimates. Sum the harmonic discrepancy through \(Q/(m\ell)\) and the integral tail beyond that point. For a mesh larger than the support the same bound holds directly. Only \(O(Y^{\beta+o(1)})\) level integers survive the Gaussian band up to a negligible tail. The total pointwise price of (14) in the tested array is \(O(Y^{1+\beta-v+\epsilon})\), again below \(Y^\lambda\).

In the main term the prime sum is now **independent of the level sum**. To see the resulting nonvanishing explicitly, define, for \(\Re w>0\),
\[
 F(w)=\prod_p\frac{(1-u)(1+u-p^{-w})}{1-p^{-w}},\qquad
 K_m(w)=\frac1m\left[1-F(w)\prod_{p\mid m}
                      \frac{1-p^{-w}}{1+u-p^{-w}}\right],\quad u=1/p.
\]
The normalized local factors differ from 1 by \(O_\sigma(p^{-1-\sigma}+p^{-2})\), and none vanishes. Multiplication by \(1/\zeta(w)\) restores precisely the Dirichlet series in \(\mu(\ell)\) of the bracket in (14) divided by \(m\). Mellin inversion of the log band in \(\mu(\ell)/\ell\) thus gives
\[
 L^{b-1} d_b K_m(b)+O_P(L^{s_0-1}),\qquad 0<s_0<\theta,\quad L=N^\beta .
\]
Shift the explicitly canceled ratio \(K_b(w-1)/\zeta(w)\); the regular products have uniform absolute bounds. Here the subscript on \(K_m\) is an integer identifying the local product, whereas \(K_b\) denotes the band transform of §4. Choose \(s_0=1/2\). If \(F(b)\ne1\), then \(P K_P(b)\to 1-F(b)\) over large primes. If \(F(b)=1\), then \(P K_P(b)=u/(1+u-P^{-b})\ne0\). Fix an odd \(P\) giving a nonzero coefficient.

For both surviving moduli we have, uniformly in \(a\in[U_0,2U_0], N\in[Y,2Y]\),
\[
 \sum_{p_0\le 3N/(4a)}\frac{\log p_0}{p_0}G_{m,N}(ap_0/N)
   =\int_0^{3/4}G_{m,N}(y)\frac{dy}{y}+o(1)
   =-\Lambda(m)\,(\mathcal K_H+o(1))+o(1).                         \tag{15}
\]
For the first equality first restrict to \(y\ge\delta>0\). The normalized tests and their first \(y\)-derivatives are uniformly bounded there, so ordinary PNT and partial summation apply at scale \(N/a\to\infty\). On smaller dyads Chebyshev and the uniform \(O_{m,j}(y^j)\) bound make both tails \(O_m(\delta)\). The half-integer physical upper endpoint has the same discrete selection or an \(O((\log Y)Y^{v-1})\) endpoint error. The second equality is the integrated comb of §5; \(\Lambda(2P)=0\), \(\Lambda(P)=\log P\). In particular an \(o(1)\) prime error suffices because it multiplies the **already filtered level factor**, even in the composite column. This ordering is essential when \(\Theta=1\).

The surviving coefficient contains \((P-1)\mu(P)d_bK_P(b)(-\log P)\mathcal K_H/\phi(P)^2\ne0\). All selected multipliers have the same sign. The prime number theorem gives \(h\sum_{U_0\le a\le2U_0,\ a\ {\rm prime}}1/a\asymp Y^{-v}/\log Y\). After demodulation by \(N^{-i\beta\Im b}\), the main signed block mass therefore has order
\[
       Y^{1+\lambda_J}/\log Y,\qquad
       \lambda_J=3/2-v-\beta(1-\theta).
\]
The line at \(s_0=1/2\) has a fixed power saving relative to that main term. The two absolute scalar errors have exponents \(3/2-2v=33/32\) and \(1+\beta-v=73/64\). Both are strictly below \(153/128\). Finally \(\lambda_J-\lambda=\beta(\theta-13/16)>0\). The strict power pays for the logarithm. Apply Cauchy on the even block and then (9) to prove (1). No zero attaining the supremum, zero spacings, nonzero reciprocal derivatives, or assertion about the *nominal* hard cut is required.

For every fixed \(1/2<\Theta<1\), the proof of §5 also works without its convenient upper split at \(13/16\): choose \(\delta<1-\Theta\) and the zero sufficiently close to \(\Theta\) for both displayed savings there. It yields the hard energy exponent \(4-2(v+\beta)(1-\Theta)-\epsilon\) on all sufficiently large blocks, for each fixed \(\epsilon>0\) (with constants allowed to depend on it). At \(\Theta=1\), §6 gives every exponent strictly below \(4-2v=113/32\). For the common exponent in (1) only an unbounded sequence is asserted because that is what the RH branch supplies.

The uses of primes in (8), (15), and the jump test concern arithmetic weights. The sole Goldbach implication is the conditional conclusion of §3 for two prime endpoints.

## 7. Exact certificates and scope of the Lean proof

The rational certificate records the exponent prices at all eight vertices of the box
\(1/2\le\Theta\le13/16,\ 0\le\Theta-\theta,\delta\le1/256\).
The minimum savings in (10) and on the cofactor contour are \(627/16384\) and \(217/8192\), respectively. The tested box includes endpoints outside the zero hypotheses to make the affine bounds uniform. The verifier also computes the near-one moment allowance \(3+10(11/10)-2=12<13\), the raw log power 14, ordered-factorization prefix and harmonic bounds, the local numerator identities of (13), and the even-mesh arithmetic and common-shift bounds. For the coupled denominator, every \(\sigma\ge1+1/k,\ k\ge1\), gives
\[
  (1+k)^{-1}\le |1/\zeta(\sigma+it)|\le 1+k,\qquad
  \sum_{p>2^{kj}}\sum_{n\ge1}\frac{p^{-n\sigma}}n\le 2k\,2^{-j}.
\]
The first inequality follows by applying the absolutely convergent Euler product and its reciprocal and bounding \(\zeta(1+1/k)\) by \(1+\int_1^\infty x^{-1-1/k}\,dx\). For the second, bound each inner sum by \(2p^{-1-1/k}\) and integrate the decreasing majorant over the integer tail. These estimates cover the entire open half-plane by varying \(k\). The replay checks outward-rounded rational disks at five margins. Equations (13) and (15) prove nonvanishing of the *combined* physical probe in the respective branches. The resulting constant can depend on the zero selected there. [Exact verifier](sqrtlog_gamma0_lab.py) · [Recorded certificates](results.json)

The standalone Lean package uses the dyadic width \(2^{\lfloor k/2\rfloor}(k+1)^b\), \(k=\lfloor\log_2\lfloor\log_2N\rfloor\rfloor\). This width and \(S_b(\log N)\) differ by bounded positive factors for fixed \(b\). An increase in the fixed cutoff constant absorbs the rounding. The package proves eventual domination in both scale comparisons, the logarithmic reserve, the ordered-tuple estimates with coefficient one, the divisor accounting and the centered level-one split. Its genuine-prime theorem uses the physical count, the matched packets, the high error price and the one-sided low-level margin of §3. [Scale comparison](../../lean/SqrtLogGamma0UncondMoment1Plus1/SqrtLogGamma0UncondMoment1Plus1/Scales.lean) · [Finite arithmetic](../../lean/SqrtLogGamma0UncondMoment1Plus1/SqrtLogGamma0UncondMoment1Plus1/Accounting.lean) · [Prime-pair theorem](../../lean/SqrtLogGamma0UncondMoment1Plus1/SqrtLogGamma0UncondMoment1Plus1/PrimePairs.lean)

For the moment, the finite proof works on the actual even mesh. All hard arrays on a fixed block and displacement box are constant on finitely many joint cells, apart from boundaries of measure zero. Choose one shift in each cell. Normalize the envelope in (9) to mass at most one, integrate its target-dependent signed weights cell by cell, and use the square root of each cell mass as the corresponding Lean weight. A common rotation and the real part of the tested expression supply real weights of modulus at most one, since (8) is real. The three analytic branches give a tested mass of order \(Y^{281/128}\) against a probe of squared norm \(O(Y)\). On the RH branch the same certificate follows directly from the displaced energy lower bound by taking the single detected hard array and a normalized multiple of it as the probe. Lean proves that at least one common pair has energy of order \(Y^{434/128}=Y^{217/64}\), allowing different constants and sequences in the three branches. The construction of the analytic probes, the \(L\)-function bounds, contour shifts, and spectral matching are the manuscript inputs to these finite theorems. [Energy transfer](../../lean/SqrtLogGamma0UncondMoment1Plus1/SqrtLogGamma0UncondMoment1Plus1/Energy.lean) · [Package-wide axiom audit](../../lean/SqrtLogGamma0UncondMoment1Plus1/VerifyAxioms.lean)

From the workspace containing `tracks` and `lean`, the four acceptance commands are reproduced by the following shell block. The manifest contains no external packages. The toolchain is Lean 4.36.0.

```bash
scope=(systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
cd tracks/wave22_1plus1_sqrtlog_gamma0_uncond_moment
"${scope[@]}" python3 sqrtlog_gamma0_lab.py --verify
cd ../../lean/SqrtLogGamma0UncondMoment1Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh SqrtLogGamma0UncondMoment1Plus1
```
