# AD1 · Expanding Siegel windows and opposite character signs in binary Goldbach

Let \(D\ne1\) be a fundamental discriminant, \(r=|D|\ge2\), and \(\chi=(D/\cdot)\). Assume a real zero \(L(\beta,\chi)=0\), with \(H=((1-\beta)\log r)^{-1}\ge10\). All claims involving large \(H\) concern this same character throughout its window. For an even \(N\ge4\) put \(V=\log N/\log r\), \(t=V/H\), and \(M_N=N\mathfrak S(N)\). Count **ordered** pairs of genuine primes, including a diagonal pair once:
\[
R_{1,1}(N)=\#\{(p,q):p,q\text{ prime},\ p+q=N\},\qquad
\Theta_2(N)=\sum_{p+q=N}\log p\log q.
\]

* Outside the cancellation class (1), the exceptional-zero hypothesis gives \(R_{1,1}(N)\ge M_N/(3\log^2 N)\) for **every** even \(r^{20}\le N\le r^{\varepsilon_0 H/\log^6 H}\). An even character with \((r,6)=1\) covers every even integer there.
* On (1), after removing squares and terms of zero weight, the number of split prime factors is **one plus the number of composite endpoints**. Factors are counted with multiplicity across the two endpoints.
* A linear lower bound on the full rough correlation and a quadratic upper bound on three explicit composite sums suffice to obtain genuine prime pairs on (1). These two estimates are additional hypotheses. Section 5 gives the exact strict inequality for extraction, the shared-prime correction, and the distribution range missing from a proposed proof.

## 1. The expanding window

Write \(r=r_2 s\), \(r_2\in\{1,4,8\}\), \(s\) odd squarefree, \(u_2=\varphi(r_2)\), \(r^*=\prod_{p\mid r,\,p\ge5}p\), \(\delta=\mathbf1_{\chi(-1)=-1}\) and \(e_3=\mathbf1_{3\mid r,\,3\nmid N}\). The cancellation class is
\[
 r^*\mid N,\qquad u_2\mid N,\qquad (\delta+e_3+N/u_2)\bmod 2=1. \tag{1}
\]
The quotient is used only when the divisibility condition holds. With \(K=S_{11}/\mathfrak S(N)\), the explicit signed factor is zero if \(u_2\nmid N\). Otherwise it is
\[
 K=\chi(-1)(-1)^{N/u_2}\prod_{p\mid s,\,p\nmid N}\frac{-1}{p-2}.
\]
If a prime \(p\ge5\) is missing from \(N\), then \(|K|\le1/3\). If all are present and \(u_2\mid N\), only the signs in (1) remain. Thus \(K=-1\) exactly on (1), and \(1+K\ge2/3\) elsewhere. If \(\delta=0\) and \((r,6)=1\), then \(u_2=1\), \(e_3=0\), and \(N/u_2\) is even. [AC2 finite calculation](../wave9_1plus1_siegel_zero_goldbach/THEOREMS.md) · [Matomäki–Merikoski (MM), Theorem 1.4 and Lemma 2.5 in arXiv v2](https://arxiv.org/pdf/2112.11412v2)

**Theorem AD1.1.** Fix \(C\ge1\), \(0<\xi<3/5\). There are \(\varepsilon_0>0\) and \(H_0\) depending only on these choices such that the first claim above holds when \(H\ge H_0\).

**Proof.** Write \(G(N)=\sum_{a+b=N}\Lambda(a)\Lambda(b)\) over positive integers and \(d=3/5-\xi>0\). By MM Theorem 1.4, there is one constant \(A=A(C,\xi)\ge1\), independent of \(r,H,N\), such that for \(V\ge10\)
\[
 |G(N)-M_N(1+K)|\le A N\frac{N}{\varphi(N)}E,\qquad
 E=e^{-C\sqrt{V\log H}}+e^{-C(\log N)^d}+\frac{V\log^6 H}{H}. \tag{2}
\]
Use \(C_2=\prod_{p>2}(1-(p-1)^{-2})\) and \(\mathfrak S(N)=2C_2\prod_{p\mid N,p>2}(p-1)/(p-2)\). We have \(C_2\ge\prod_{j\ge2}(1-j^{-2})=1/2\), hence \(\mathfrak S(N)\ge1\). Comparing \(p/(p-1)\le(p-1)/(p-2)\) gives \(N/\varphi(N)\le\mathfrak S(N)/C_2\). [MM, Theorem 1.4 and equation (6), journal text](https://www.utupub.fi/server/api/core/bitstreams/8f46b427-a8ed-4ffd-af2e-0534078bc62c/content)

Take
\[
 A_0=20,\qquad \varepsilon_0=C_2/(18A).
\]
The third summand in (2) is at most \(\varepsilon_0\) throughout the closed window. The first is at most \(e^{-C\sqrt{20\log H}}\). MM (6), for example with exponent 1, gives \(H\le B r\) with a fixed \(B\). Thus the second summand tends uniformly to zero since \(N\ge r^{20}\ge(H/B)^{20}\). Increase \(H_0\) until each exponential is at most \(\varepsilon_0\), and until all targets satisfy the power-stripping budget below. This gives \(AE\le C_2/6\), including the implicit constant in (2). The upper exponent tends to infinity because \(\log^6 H=o(H)\). No numerical value for the ineffective \(H_0\) is asserted. The same estimates allow any fixed lower exponent at least 10.

For an elementary stripping bound there are at most \(\sqrt N\lfloor\log_2 N\rfloor\) proper prime powers up to \(N\), after overcounting their bases. Each endpoint contributes at most one orientation per such power and each weight is at most \(\log^2 N\). Hence \(0\le G-\Theta_2\le2\sqrt N\lfloor\log_2 N\rfloor\log^2 N=o(N)\) uniformly as the smallest \(N\) tends to infinity. The Lean proof gives \(G-\Theta_2\le4\sqrt N\log^2 N\) by bounding each orientation by \(\log N(\psi(N)-\vartheta(N))\). In particular \(G-\Theta_2\le N/6\) eventually. Off (1) we obtain
\[
  \Theta_2(N)\ge(2/3-1/6-1/6)M_N=M_N/3,\qquad
  R_{1,1}(N)\ge M_N/(3\log^2 N)>0.
\]
Every witness has two prime endpoints. [Formal count and window](../../lean/UniversalSiegelWindow1Plus1/UniversalSiegelWindow1Plus1/Window.lean)

## 2. What happens near the transition

**Precision of the stated theorem.** Theorem 1.4 applies even at \(V\asymp H\). Its *stated majorant* tends to zero only if \(t\log^6 H=o(1)\), and a small fixed margin is guaranteed by \(t\log^6 H\le\varepsilon_0\) as above. At \(t\in[c,C']\subset(0,\infty)\) that majorant diverges. For \(H\to\infty\), the candidate zero-square factor from the unsmoothed beta integral is
\[
 I_\beta=N^{2(\beta-1)}B(\beta,\beta)
         =e^{-2t}\bigl(1+O(1-\beta)\bigr).
\]
Indeed the beta integral and its derivative are bounded near \((1,1)\), and \(B(1,1)=1\). On (1) the candidate difference is \(1-e^{-2t}+o(1)\), uniformly on compact \(t\)-intervals. At \(t=o(1)\) it is \(2t+O(t^2+t/\log N)\). Inserting this factor into (2) within its error cannot establish the sign of the residual. Already the last summand of \(E\), divided by \(t\), equals \(\log^6 H\). The estimate is compatible with \(G(N)=0\) on this class.

MM Corollary 1.1 treats fixed differences, Corollary 1.2 uses a two-sided Goldbach estimate as a premise, Theorem 1.3 treats translations, and Corollary 1.5 gives a mean square over intervals. None supplies a positive secondary term at an individual reflected target in (1). In the proof of Theorem 1.4 the nonnegative replacement error in (13) is estimated in absolute value. The two exceptional factors do not create a second saving in that estimate. [MM, §§1–2 and 7](https://arxiv.org/pdf/2112.11412v2)

Two related results clarify this distinction. For a primitive real character and \(x>r^{3500}\), Friedlander–Iwaniec Theorem 1 gives an error \(O_h(L(1,\chi)x\log x+x/\log x)\) for \(\sum_{n\le x}\Lambda(n)\Lambda(n+h)\), with a constant depending on the positive even shift. Pintz's Theorem B addresses sums of two primes directly. For fixed small \(\kappa>0\), sufficiently large \(X\), conductor \(r\le X^{4/9-\kappa}\), and \((1-\beta)\log X<h(\kappa)\) for its sufficiently small positive constant, it bounds the number of Goldbach exceptions up to \(X\) by \(X^{3/5+\kappa}\). That bound permits exceptions at individual targets in (1). In Pintz's equations (2.4)–(2.6), a pointwise major-arc formula still leaves a minor-arc integral. [Friedlander–Iwaniec, Theorem 1](https://arxiv.org/pdf/1607.03261#page=2) · [Pintz, Theorem B and §2](https://arxiv.org/pdf/1804.09084v2#page=5)

Pintz's Theorem A identifies where the beta factor does occur. Take its small constants \(0<e<e_0\), \(e<\vartheta<4/9-e\), large \(X\), and an even \(m\in[X/2,X]\). It supplies a major-arc cutoff \(P\in(X^{\vartheta-e},X^\vartheta)\). When \(r\le P\) and \((1-\beta)\log X\) is within the zero cutoff in his (2.7), the \((\beta,\beta)\) summand of (2.10) is \(S(\chi,\chi,m)B(\beta,\beta)m^{2\beta-1}\). Equation (2.10) also contains the other qualifying singularities and estimates only the major-arc contribution \(R_1(m)\). [Pintz, Theorem A, (2.4), (2.7) and (2.10)](https://arxiv.org/pdf/1804.09084v2#page=4)

**Fixed accuracy outside (1).** There is a distinction between the optimized bound (2) and what the intermediate estimates imply at a fixed accuracy. For each fixed \(C_1>0\), there is a sufficiently small constant \(\varepsilon_*>0\) such that throughout
\[
                 C_1\log H\le V\le\varepsilon_* H,                 \tag{3}
\]
the exterior class satisfies \(G(N)\ge M_N/5\) for all sufficiently large \(H\). Here is a derivation from the intermediate estimates, with the order of choice of constants. This use of a fixed sieve parameter is an inference from the proof.

Take \(X=N/4\) and one fixed smooth \(0\le g\le1\), supported in \((1,2)\), with \(\int g\ge3/4\). The reflected second argument lies in \((2X,3X)\), so the two orientations have disjoint supports. In §7 fix an integer \(A_s\ge2\), \(C_s\ge2\), and \(0<\xi<3/5\). Choose the auxiliary sieve parameter \(U\ge1000\beta_s(A_s)\), with \(z_s=X^{1/U}\), where \(\beta_s\) is the beta-sieve parameter. Write \(V'=\log X/\log r=V+O(1/\log r)\). The following estimates precede insertion of (41).

| Step in arXiv v2 | Contributions in units of \(X N/\varphi(N)\) |
|---|---|
| (13), Lemmas 2.1–2.2, display immediately before (41) | \(\ll U^8/(V^2 H^{V/(3U)})+U^6t+U^{10}/r^{V/(2U)}\), plus \(O((z_s+\omega(r))\log^2 X/X)\) |
| (42), Proposition 2.3, (15), the four short/long blocks | Sieve tails \(O_{A_s}((1+U)e^{-A_sU/3000}+U^6/z_s)\), and the power remainder \(O_{A_s}(X^{-2/9+3/1000}r^2)\) |
| §6 and §7, evaluation of the two unmixed blocks | \(O_{A_s,C_s,\xi}(U^6/(V^2 H^{V/(3U)})+U^4t+U^4/r^{V/(2U)}+(1+U)e^{-A_sU/3000}+e^{-C_s(\log X)^d})\) |
| Last mixed-block estimate in §7 | The extra main terms cost \(O_{\xi}(U^4/r^{1-\xi})\); the errors have the preceding bounds. |

The block estimates here are the **summed** estimates in §7, including the smooth partition and the Kloosterman remainder. The one-variable relative estimates occur multiplied in the main term. When their errors are small, expanding the product costs only a fixed multiple of their sum. The derivative bounds hold for fixed \(g\), the two product lengths are comparable to \(X\), and \(X^{1/10}\ll X^{1/2}\ll X^2\) for the cutoffs in the partial summations. A bounded change of cutoff at the edges is covered by the same estimates. The absolute constants involved in the exponential sieve tails are independent of \(U\) after \(A_s,C_s,\xi,g\) are fixed. In the journal version the sieve tail (15) is Lemma 2.4, the one-variable estimate is Lemma 2.5, and the finite character sums are Lemma 2.6. [MM, arXiv v2, pp. 27–30](https://arxiv.org/pdf/2112.11412v2#page=27) · [MM, journal §§2 and 7](https://www.utupub.fi/server/api/core/bitstreams/8f46b427-a8ed-4ffd-af2e-0534078bc62c/content)

Choose \(U\) large enough that the exponential tails, including constants and conversion to singular-series units, use less than \(1/60\) of \(X\mathfrak S(N)\). With this \(U\) fixed, choose \(\varepsilon_*\) small enough that the \(U^6t\) and \(U^4t\) terms together use less than another \(1/60\). All remaining terms tend uniformly to zero: \(V'\to\infty\), \(r=X^{1/V'}\), and \(z_s=X^{1/U}\). In particular \(X^{-2/9+3/1000}r^2=o(1)\). Enlarge \(H_0\) to put the total error below \(X\mathfrak S(N)/12\). The two unmixed terms have coefficient \(1+K\) by the complete residue sums. Off (1), either orientation therefore supplies at least \(X\mathfrak S(N)((3/4)(2/3)-1/12)=5X\mathfrak S(N)/12\). Adding the two gives \(G(N)\ge5M_N/24>M_N/5\). After power stripping this suffices for a genuine prime pair. On (1) the summed main coefficient of these two terms is zero. The estimate does not recover a positive secondary term at any fixed positive fraction of \(H\) there.

The ranges of §§1 and 2 overlap eventually, since \(C_1\log H=o(H/\log^6 H)\). Together they give exterior pointwise positivity from \(V=20\) to \(V=\varepsilon_*H\). The explicit count \(M_N/(3\log^2N)\) above applies throughout the window of §1.

**Actual loss of depletion.** MM Lemma 4.1, with its fixed parameter \(1/2\), gives
\[
 \sum_{r<p\le Y}\frac{1+\chi(p)}p\ll\frac{\log Y}{H\log r}\qquad(Y>r).
\]
At \(t\asymp1\) even the underlying split-prime proportion at macroscopic powers has a positive limit along convergent \(t\). To see this, take fixed \(0<\alpha\le1\), \(x=N^\alpha\), \(h=x/2\). With \(t\in[c,C']\), uniformly on the interval \(x/2\le y\le x\) one has \(y^{\beta-1}=e^{-\alpha t}(1+o(1))\). For sufficiently large \(H\) this zero is the exceptional zero in Thorner–Zaman's strip at modulus \(r\). The mean \(\lambda=h^{-1}\int_{x-h}^x(1-\chi(a)y^{\beta-1})\,dy\) is bounded below on every unit class. Their exceptional-case exponent is \(32/37\). Since \(r=x^{1/(\alpha V)}=x^{o(1)}\), \(\lambda h/\varphi(r)\ge x^{32/37+\kappa}\) eventually for any fixed \(0<\kappa<5/37\). The relative error tends to zero, since the denominator in its exponential is \(o(\log x)\) for \(h=x/2\). Summing over the \(\varphi(r)/2\) split classes gives split prime log-mass
\[
   (h/2)(1-e^{-\alpha t}+o(1)).
\]
The total prime log-mass is \(h(1+o(1))\) by summing all classes. This is a marginal prime distribution result. It imposes no additive correlation between the two endpoints. [Thorner–Zaman, Theorem 1.1 and the exceptional strip just before it](https://arxiv.org/pdf/2108.10878v2#page=1)

There is also a sharp transition for the reciprocal sum actually entering the sieve. Fix \(0<\alpha<\gamma\le1\) and \(C_1,C'>0\). Uniformly for \(C_1\log H\le V\le C'H\),
\[
 \sum_{N^\alpha<p\le N^\gamma}\frac{\lambda(p)}p
   =\int_\alpha^\gamma\frac{1-e^{-v t}}{v}\,dv+o(t).
\]
Indeed \(y=N^v\ge r^{12}\) eventually throughout this interval. Thorner–Zaman Corollary 1.4 and Remark 1.5, summed over split residue classes, give
\[
  2\sum_{p\le y,\ \chi(p)=1}\log p
     =y-\frac{y^\beta}{\beta}+o(ty).
\]
Their relative error tends uniformly to zero because \(\log y/\log r\ge\alpha C_1\log H\). Their mean for a split class is \(1-e^{-vt}/\beta=O(t)\), using \(1-\beta=t/\log N\). All primes of the interval exceed \(r\). Partial summation with \(1/(y\log y)\) against the last display gives the integral above: differentiation of \(y-y^\beta/\beta\) gives \(1-y^{\beta-1}\), and \(\int_{N^\alpha}^{N^\gamma}dy/(y\log y)=\log(\gamma/\alpha)\) bounds the integrated relative error. Thus the reciprocal sum is \((\gamma-\alpha)t+o(t)\) when \(t\to0\), and is bounded below by a positive constant when \(c\le t\le C'\) for fixed \(c>0\). The single-factor saving is genuinely linear in the depleted range. [Thorner–Zaman, Corollary 1.4 and Remark 1.5](https://arxiv.org/pdf/2108.10878v2#page=3)

## 3. Exact arithmetic of the cube-root rough substitute

For positive \(n\), use Dirichlet convolution for \(\lambda=1*\chi\) and \(w=\chi*\log\). Set \(w_z(n)=\mathbf1_{P^-(n)\ge z}w(n)\), with \(w(1)=0\). The convolution in \(T_z(N)=\sum_{a+b=N}w_z(a)w_z(b)\) is **additive**. Assume \(z>\max(r,N^{1/3})\). In the analytic reductions take \(z=\lceil N^{3/8}\rceil\). For every prime \(p\), the inequalities \(p\ge N^{3/8}\) and \(p\ge z\) are equivalent. The windows have \(N^{3/8}>r\).

Since both Dirichlet factors for \(\lambda\) are multiplicative on coprime inputs, so is \(\lambda\). At a prime power its value is \(\sum_{j=0}^k\chi(p)^j\), nonnegative for all three character values. The divisor identity \(1*\Lambda=\log\) and associativity give
\[
 w(n)=\Lambda(n)+\sum_{mk=n,\ m>1}\lambda(m)\Lambda(k)\ge\Lambda(n)\ge0.    \tag{4}
\]
For \(z\le n\le N-z\), a rough integer has at most two prime factors counted with multiplicity, since three would give \(n\ge z^3>N\). Each prime factor is a unit at \(r\). At a prime \(w(p)=\log p\); at a square \(w(p^2)=(2+\chi(p))\log p\). For distinct primes \(p,q\), the four divisors yield
\[
 w(pq)=(1+\chi(q))\log p+(1+\chi(p))\log q.                 \tag{5}
\]
Two inert factors give zero, one split and one inert factor give twice the log of the **inert** prime, and two split factors give \(2\log(pq)\). Every nonzero rough endpoint thus has \(w_z(n)\le2\log n\). [MM, (9)–(11) for the starting identity](https://arxiv.org/pdf/2112.11412v2#page=7) · [Formal divisor convolution](../../lean/UniversalSiegelWindow1Plus1/UniversalSiegelWindow1Plus1/Weights.lean)

**Theorem AD1.2.** On (1), orient a rough pair so its positive-character endpoint comes first. Every admissible residue-pair product is \(+1\) or \(-1\); their mean \(K=-1\) forces every product to be \(-1\). The mean follows by dividing the complete sums in MM (18) and (16). Rough endpoints are units because \(z>r\). With \(S\) denoting a split prime and \(I\) an inert prime, the following list is exhaustive after removing prime squares and zero weights.

| Positive endpoint | Negative endpoint | Split occurrences | Product weight |
|---|---|---:|---|
| \(s\) of type \(S\) | \(i\) of type \(I\) | 1 | \(\log s\log i\) |
| \(s\) of type \(S\) | \(q i\) of type \(SI\) | 2 | \(2\log s\log i\) |
| \(p q\) of type \(SS\), \(p<q\) | \(i\) of type \(I\) | 2 | \(2\log(pq)\log i\) |
| \(p q\) of type \(SS\), \(p<q\) | \(s i\) of type \(SI\) | 3 | \(4\log(pq)\log i\) |

This gives the stronger exact identity \(\Omega_+(a)+\Omega_+(b)=1+\mathbf1_{a\text{ composite}}+\mathbf1_{b\text{ composite}}\). Its first row consists exclusively of two true primes. Inert squares have positive weight and cannot be discarded as zero. Any square lies on the positive-character side and has the square weight from (4)–(5). With \(Q_z\) the total square-pair mass, there are at most \(\lfloor\sqrt N\rfloor\) square endpoints and two orientations. Thus
\[
                 0\le Q_z(N)\le8\lfloor\sqrt N\rfloor\log^2 N.            \tag{6}
\]
[Residue lock](../../lean/UniversalSiegelWindow1Plus1/UniversalSiegelWindow1Plus1/Residues.lean) · [Formal multiplicity theorem](../../lean/UniversalSiegelWindow1Plus1/UniversalSiegelWindow1Plus1/Rough.lean)

## 4. Where the quadratic inference stops

The equality \(\lambda(p)=2\) at a split prime yields only one reciprocal-sum bound per **free** variable. In the second table row, fixing \(q\) forces \(s=N-qi\); summing \(1/q\) does not establish split-prime density in the reflected progression. Even in a finite thinning model two marks can designate the *same* prime. For instance \(D=-31, N=2542, z=32, (a,b)=(41,41\cdot61)\) is a surviving pair. The prime 41 splits and 61 is inert. Independent retention of each distinct split prime with probability \(s_0\) retains that composite pair with probability \(s_0\).

The shared-prime contribution is small in the analytic range. Any shared prime \(p\ge z\) divides \(N\), and there are at most \(\log N/\log z\) such primes. For each, at most \(N/p\) first endpoints are multiples of \(p\). The combined mass is at most \(4N\log^2 N(\log N/\log z)/z\), including all orientations. For \(z\ge N^{3/8}\), \(V\ge20\), and \(H\le B r\le B N^{1/20}\), this is \(o(t^2 M_N)\). Distinct marked primes in the remaining pairs still satisfy the same additive equation.

There are two explicit failures of the proposed black-box estimates.

1. In MM (13) and Lemma 2.1 the substitution cost is bounded by a sum with one \(\lambda(m)\) and a divisor majorant on the opposite side. Lemma 2.2 and the display preceding (41) then cost \(O(U^6t)\). Even if \(V\ge C_1\log H\) makes the first exponential in (2) tiny, this term alone does not give \(o(t)\). Moreover \(K=-1\) and \(G=0\) meet the inequality (2) at a single target; its numerical content cannot imply a positive \(G\) there.
2. MM Proposition 2.3 sifts to \(X^{1/U}\) with \(U\ge1000\beta_s\) for sufficiently large \(\beta_s\). In the central range \(X\asymp N\), the cutoff \(N^{3/8}\) gives \(U=8/3+o(1)\). Their level \(X^{1/1000}\) and the hyperbola split at \(M_j\asymp\sqrt X\) enter the incomplete Kloosterman estimate in §5.2. The proposition sums divisor variables with smooth and character weights. Neither its sifting hypotheses nor its coefficient hypotheses cover two marked large prime variables at the proposed cutoff. Retaining \(s\equiv N\pmod q\) in the second row also exceeds the direct range of Thorner–Zaman Theorem 1.1: combining a split residue modulo \(r\) with \(q\ge N^{3/8}\) gives a modulus \(rq\) with \(\varphi(rq)\ge q-1\). Even taking \(h\asymp N\) gives at most \(O(N^{5/8})\) for \(\lambda h/\varphi(rq)\). Their exceptional-case condition requires at least \(N^{32/37+\kappa}\), with \(32/37>5/8\). Indeed the character induced to \(rq\) retains the zero, and for sufficiently small \(t\) it lies in their exceptional strip there since \((1-\beta)\log(rq)\ll 1/H+t\). If the progression is a nonunit, one instead checks the shared-prime case directly. [MM, Proposition 2.3, (13)–(15), §§4–7](https://arxiv.org/pdf/2112.11412v2) · [Thorner–Zaman, Theorem 1.1](https://arxiv.org/pdf/2108.10878v2)

These are limitations of specific inequalities. An impossibility theorem for every dispersion or bilinear sieve would require a separate argument. The estimates audited here supply neither the needed upper bound for the distinct marked factors nor the full rough-correlation lower bound on (1).

## 5. Sharp reduction and the congruence-free conditional theorem

Let \(B_z(N)\) be the sum of the **last three rows** of the table, counting both orientations. Equivalently, with all primes at least \(z\), letters \(p,q,s\) split, \(i\) inert, and each displayed equation imposed inside its sum, its three explicit bilinear sums are
\[
\begin{aligned}
 B_z(N)={}&4\sum_{s+qi=N}\log s\log i
           +4\sum_{pq+i=N,\ p<q}\log(pq)\log i\\
          &+8\sum_{pq+si=N,\ p<q}\log(pq)\log i .
\end{aligned}                                                        \tag{7}
\]
No disjointness between the factors of opposite endpoints is imposed. On (1), the exact additive partition is
\[
              \Theta_{2,z}(N)=T_z(N)-B_z(N)-Q_z(N),                     \tag{8}
\]
where \(\Theta_{2,z}\) counts true-prime pairs with both primes at least \(z\) and the usual log weights. In particular \(T_z>B_z+Q_z\) is **necessary and sufficient** for a genuine pair with this cutoff. A smaller prime in a different representation can of course contribute to the unrestricted \(R_{1,1}\). [Kernel-checked partition and strict criterion](../../lean/UniversalSiegelWindow1Plus1/UniversalSiegelWindow1Plus1/Extraction.lean)

**Theorem AD1.3 (conditional).** On (1), suppose there exist fixed constants \(c>0, L\ge0\) with the following uniform bounds at each even target in the proposed range:
\[
                T_z(N)\ge c\,t M_N,\qquad B_z(N)\le L\,t^2 M_N.           \tag{9}
\]
The second inequality can equivalently be sought for the three nonnegative, explicitly weighted sums (7), with a constant for their total. A bound on their distinct-mark part suffices after increasing \(L\) by a fixed amount, by §4. The first inequality concerns the entire rough divisor convolution \(w_z*w_z\) defined in §3. Neither premise counts only two true primes.

For the range (3), choose \(0<\varepsilon\le\varepsilon_*\) such that \(L\varepsilon\le c/4\). Then every even integer
\[
                       r^{C_1\log H}\le N\le r^{\varepsilon H}
\]
is a sum of two primes for all sufficiently large \(H\), assuming (9) only at the canceled targets. The exterior estimate in §2 gives \(G\ge M_N/5\), and prime powers cost at most \(N/6\). In the interior \(V\ge20\) eventually, so \(t\ge 20/(B N^{1/20})\); (6) costs at most \(ct M_N/4\) uniformly. The quadratic term costs at most another \(ct M_N/4\). Equation (8) gives
\[
       \Theta_{2,z}\ge(c/2)tM_N,\qquad R_{1,1}(N)\ge(c/2)tM_N/\log^2N>0.
\]
Likewise, if (9) holds on (1) in the *entire* AD1.1 window, then its congruence exclusion disappears there: \(t\le\varepsilon_0/\log^6 H\) is eventually small enough and §1 covers its complement. Hypotheses imposed only for \(V\ge C_1\log H\) give no interior result at \(V=20\). More generally (8) permits any upper bound strictly below the available lower bound after adding the square cost. [Formal universal theorems and automatic square budgets](../../lean/UniversalSiegelWindow1Plus1/UniversalSiegelWindow1Plus1/Universal.lean)

## 6. Finite certificates

The lab uses all 20 nontrivial fundamental discriminants with \(|D|\le32\), and every even \(4\le N\le4096\). Its cutoff is \(\max(r+1,\lceil N^{3/8}\rceil)\). It computes each \(w(n)\) two ways, as integer coefficients of the independent prime logarithms. Unique factorization makes the zero test exact. The direct residue-pair test agrees with (1) at every target. Each admissible rough pair is enumerated up to reflection and counted with both orientations.

| Exact category on (1) | Ordered pairs |
|---|---:|
| Zero product weight | 69,578 |
| Positive product, one square endpoint | 28,736 |
| One split occurrence, two true primes | 576,734 |
| Two split occurrences, one composite | 158,216 |
| Three split occurrences, two composites | 5,698 |
| **Total over 6,199 targets** | **838,962** |

Across discriminants, 5,207 distinct inert-by-inert semiprime inputs \((D,n)\) gave zero. The certificate includes the individual discriminants, in particular \(D=-7,21,28\).

On \(2048\le N\le4096\), 16 discriminants have cancellation targets. Using the original characters, count each prime \(z\le p\le N-z\) once per target. The observed split fraction ranges from \(19457/39847=0.48829272\) at \(D=-11\) to \(15423/30987=0.49772485\) at \(D=28\), to eight decimal places. The mean ordered weights per target for true pairs and nonsquare composite pairs are \((6403.42,3600.52)\) and \((6767.95,2685.24)\), respectively. The certificate records all 16 rows. These characters sample only a narrow range of split densities.

For \(D=-7, 2048\le N\le4096\), the lab retains each **distinct** split prime independently with probability \(s_0\), sharing its mark across all its occurrences. Inert primes are retained. The baseline split fraction among eligible prime exposures is 0.49632347, hence expected density relative to the original prime pool is \(0.49632347s_0\). The finite expected true-prime weight is \(989200.43s_0\). The expected composite weight is \(817.09s_0+510294.48s_0^2+30585.16s_0^3\). These coefficients are sums of the original enumerated log weights, rounded here; the linear composite coefficient comes entirely from coincident split primes. The lab also measures seven retention levels over 192 seeded trials. At \(s_0=1/4\) the observed true-prime and composite weights per trial are \(247454.79\) and \(35359.66\). This experiment changes retention in a finite prime set. It neither samples exceptional zeros nor establishes a density law at fixed arithmetic targets. [Python lab](universal_siegel_lab.py) · [Recomputable certificate](results.json) · [Standalone Lean package](../../lean/UniversalSiegelWindow1Plus1/README.md)
