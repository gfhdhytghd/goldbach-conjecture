# AC2. Pointwise binary Goldbach in the presence of an exceptional real zero

Let \(D\ne1\) be a fundamental discriminant, \(r=|D|\), and \(\chi=(D/\cdot)\). Suppose \(L(\beta,\chi)=0\), where
\[
 \eta_1=(1-\beta)\log r,\qquad H=1/\eta_1 .
\]
The zero hypothesis in this note concerns one character. No averaging over targets or conductors occurs in the representation theorem. For even \(N\ge4\) define the ordered true-prime count and its logarithmic weight by
\[
 R_{1,1}(N)=\sum_{p+p'=N}1,\qquad
 \Theta_2(N)=\sum_{p+p'=N}\log p\log p'.
\]
Both letters in these sums denote primes. A diagonal pair occurs once.

**AC2.1 (pointwise theorem).** There exists \(H_0\) such that, if \(H\ge H_0\), every even \(N\in[r^{200},r^{300}]\) outside the congruences (1) satisfies
\[
 \Theta_2(N)\ \ge\ \tfrac13 N\mathfrak S(N),\qquad
 R_{1,1}(N)\ \ge\ \frac{N\mathfrak S(N)}{3\log^2 N}>0.
\]
For even \(\chi\) with \((r,6)=1\), this covers **every even target in the window**. An even character ramified at 2 or 3 can have a vanishing leading term. For example \(D=28,\ N\equiv14\bmod28\) has this property. The formula determines the leading term on such targets. Existence of a prime pair there requires information below its error bound.

## 1. The exact cancellation congruences

Write \(r=t s\), with \(t\in\{1,4,8\}\) and \(s\) odd and squarefree. Set \(u=\varphi(t)\in\{1,2,4\}\), \(r^*=\prod_{p\mid r,\ p\ge5}p\),
\(\delta=\mathbf1_{\chi(-1)=-1}\), and \(e_3=\mathbf1_{3\mid r,\ 3\nmid N}\). The complete cancellation condition is
\[
 \boxed{\quad r^*\mid N,\qquad u\mid N,\qquad
      \delta+e_3+N/u\equiv1\pmod2.\quad} \tag{1}
\]
The quotient in the last test is evaluated after the divisibility test. For \(r\mid N\) and even \(N\), the last parity equals \(\delta\).

Use \(C_2=\prod_{p>2}(1-1/(p-1)^2)\) and the usual binary singular series
\[
 \mathfrak S(N)=2 C_2 \prod_{p\mid N,\ p>2}\frac{p-1}{p-2}.
\]
Let \(K(N;\chi)=S_{11}/\mathfrak S(N)\) denote the **signed** exceptional-square ratio. Put \(b_2=0\) when \(u\nmid N\), otherwise \(b_2=(-1)^{N/u}\). Then
\[
 K(N;\chi)=\chi(-1)b_2
   \prod_{\substack{p\mid s\\p\nmid N}}\frac{-1}{p-2}. \tag{2}
\]
Write \(\sigma=\chi(-1)b_2(-1)^{e_3}\). These four rows partition all even targets.

| Condition | \(K\) | \(1+K\) |
|---|---:|---:|
| \(u\nmid N\), equivalently \(t=8,\ N\equiv2\bmod4\) | \(0\) | \(1\) |
| \(u\mid N,\ r^*\nmid N\) | \(0<\lvert K\rvert\le1/3\), with sign from (2) | \([2/3,4/3]\) |
| \(u\mid N,\ r^*\mid N,\ \sigma=+1\) | \(+1\) | \(2\) |
| \(u\mid N,\ r^*\mid N,\ \sigma=-1\) | \(-1\) | \(0\) |

Every omitted prime \(p\ge5\) gives attenuation by \(1/(p-2)\). An omitted 3 reverses the sign with unit magnitude. A conductor-4 factor reverses the sign at \(N\equiv2\bmod4\). A conductor-8 factor reverses it at \(N\equiv4\bmod8\). These facts prove the table from (2), including the equivalence between failure of (1) and \(1+K\ge2/3\). The algebraic constant is sharp, for example \(D=5,\ N=4\).

| \(D\) | \(N\) | \(\chi(-1)\) | \(b_2\) | \((-1)^{e_3}\) | \(1+K\) |
|---:|---:|---:|---:|---:|---:|
| \(28\) | 14 | \(+1\) | \(-1\) | \(+1\) | 0 |
| \(-20\) | 10 | \(-1\) | \(-1\) | \(+1\) | 2 |
| \(21\) | 14 | \(+1\) | \(+1\) | \(-1\) | 0 |
| \(-15\) | 10 | \(-1\) | \(+1\) | \(-1\) | 2 |

AA2 excludes every nontrivial conductor dividing 24 from the real-zero interval \([1/2,1]\). All four conductors satisfy \(r\nmid24\). The entries test an exact arithmetic assertion and require no exceptional zero at a small conductor. For an in-window example, \(28^{200}+14\) has the same residue as 14. Even \(14=3+11\) illustrates the distinction between disappearance of the main term and absence of prime representations.

More generally an even character has a positive leading coefficient at **all** even targets exactly when \((r,6)=1\). Indeed, if \(4\mid r\), the even class \(N\equiv r/2\bmod r\) has every odd conductor prime dividing \(N\) and has \(b_2=-1\). If \(r\) is odd with \(3\mid r\), take \(N\equiv 2r/3\bmod 2r\). Here \(e_3=1\) and \(b_2=1\). Both classes recur in the stated power window, whose length exceeds \(2r\). For any odd character the even multiples of \(r\) cancel. Both parities can also have doubling at a proper multiple of \(r^*\).

### Gauss sign and finite proof of (2)

Let \(e_r(a)=e^{2\pi i a/r}\), \(\tau=\sum_a\chi(a)e_r(a)\), and \(c_r(n)=\sum_a^* e_r(an)\). All these finite sums run modulo \(r\). Negation \(a\mapsto-a\) gives \(c_r(-N)=c_r(N)\). Primitivity gives \(\sum_a\chi(a)e_r(ha)=\chi(h)\tau\), including zero at nonunits. Parseval gives \(|\tau|^2=r\), and conjugation gives \(\bar\tau=\chi(-1)\tau\). Hence \(\tau^2=\chi(-1)r\). The two minus signs from exceptional-zero residues multiply to \(+1\).

Let \(M=\#\{a\bmod r:(a(N-a),r)=1\}\) and \(T=\sum_a\chi(a)\chi(N-a)\). Finite Fourier inversion yields
\[
 rT=\tau^2c_r(-N)=\chi(-1)r c_r(N). \tag{3}
\]
At the single modulus \(r\), the exceptional-square coefficient is \(\chi(-1)r c_r(N)/\varphi(r)^2\). For \(r\mid N\) this equals \(\chi(-1)r/\varphi(r)\). To normalize the **full** series, at \(q=rk\) the induced Gauss sum is \(\mu(k)\chi(k)\tau\). Möbius inversion of the extra unit restrictions gives this identity, since summing the lifts of a primitive additive phase kills every divisor except \(k\). Thus the remaining squarefree \(k\) coprime to \(r\) supply the same Euler factors as in the principal series. At each prime of the conductor the principal Euler factor is \(B_p=1+c_p(N)/(p-1)^2\). The count of admissible residues gives \(\prod_{p\mid r}B_p=rM/\varphi(r)^2\), so the full ratio is exactly \(T/M\). [AA2, §AA2.1](../wave7_1plus1_montgomery_vaughan/THEOREMS.md)

For odd \(p\mid r\) the two local counts \((c_p(N),M_p)\) are \((p-1,p-1)\) when \(p\mid N\), and \((-1,p-2)\) otherwise. For \(t=4,8\) the corresponding ratio is
\[
 \frac{t\mathbf1_{t\mid N}-(t/2)\mathbf1_{t/2\mid N}}{\varphi(t)}.
\]
Every odd residue is admissible at these powers of two. CRT now gives (2). Since \(M>0\) and every unit-pair product is \(+1\) or \(-1\), \(K=-1\) is equivalent to **opposite signs at every admissible pair**. AA3 gives the special reflection \(\chi(N-a)=-\chi(a)\) when \(\chi\) is odd and \(r\mid N\). In its odd squarefree family one can equivalently write \(r\mid N/2\). Formula (1) detects all the further cases, including those where reflection exchanges the signs only on admissible pairs. [AA3, §§1–2](../wave7_1plus1_kronecker_antipodal/THEOREMS.md)

## 2. The published analytic input and proof of AC2.1

Let \(G(N)=\sum_{a+b=N}\Lambda(a)\Lambda(b)\), \(V=\log N/\log r\), and fix \(C\ge1,\ 0<\epsilon<3/5\). For \(H\ge10,\ N\ge r^{10}\), Matomäki–Merikoski's Theorem 1.4 gives, at each even \(N\),
\[
 G(N)=N\mathfrak S(N)(1+K)
       + O_{C,\epsilon}\!\left(N\,\frac{N}{\varphi(N)}\,E\right),\qquad
 E=e^{-C\sqrt{V\log H}}+e^{-C(\log N)^{3/5-\epsilon}}
                         +\frac{V\log^6 H}{H}. \tag{4}
\]
This is the reflected, growing-target theorem. It covers the entire specified power window with one character. [Matomäki–Merikoski, Theorem 1.4, journal version](https://academic.oup.com/imrn/article/2023/23/20337/7111993) · [Authors' preprint, Theorem 1.4](https://arxiv.org/pdf/2112.11412)

For every even \(N\), \(N/\varphi(N)\le \mathfrak S(N)/C_2\). Also \(\mathfrak S(N)\ge1\), since \(\prod_{j\ge2}(1-j^{-2})=1/2\). In \(200\le V\le300\), \(E=o(1)\) uniformly as \(H\to\infty\). Indeed \(H\to\infty\) forces \(r\to\infty\), for example by (6) in the same paper. Thus for sufficiently large \(H\) the absolute error in (4) is at most \(N\mathfrak S(N)/6\). No numerical \(H_0\) is assigned. At fixed \(V\), the first term in \(E\) decays more slowly than \(H^{-c}\) for every fixed \(c>0\), even if \(C\) is a large fixed constant. A relative \(O(\eta_1^c)\) bound is a stronger analytic hypothesis.

At most \(\sqrt N\lfloor\log_2N\rfloor\) integers up to \(N\) are proper prime powers. Each endpoint can contribute one, and its pair weight is at most \(\log^2 N\). This gives at each target
\[
 0\le G(N)-\Theta_2(N)\le2\sqrt N\lfloor\log_2N\rfloor\log^2N.
\]
Consequently \(\Theta_2(N)/(N\mathfrak S(N))=1+K+O_{C,\epsilon}(E)+O(N^{-1/2}\log^3N)\). The Lean package proves the explicit stripping budget \(N/6\) already for \(N\ge2^{128}\). Since \(r\ge2\), that cutoff holds in the whole window. Outside (1), subtracting the two budgets from \(2N\mathfrak S(N)/3\) proves AC2.1. On (1), (4) gives an upper bound \(G(N)\ll E N\mathfrak S(N)\) and supplies no positive lower bound. For any other fixed \(20\le A_1<A_2\), the same argument works with \(H_0(A_1,A_2)\). Sufficiently large \(H\) forces \(r^{A_1}\ge2^{128}\).

**Relation to a pole/zero expansion.** For the unsmoothed integral the zero-square factor relative to \(N\) is
\[
 I_\beta(N)=N^{2(\beta-1)}B(\beta,\beta)=1+O(V/H).
\]
This follows from \(|1-e^{-x}|\le x\) for \(x\ge0\) and differentiability of \(B(s,s)\) near 1. Thus replacing \(K\) by \(K I_\beta(N)\) in (4) preserves its stated error. An explicit circle expansion also has two mixed pole/zero terms with negative signs. AA2 obtains \(S_{01}/\mathfrak S(N)=\mu(r)\chi(N)/\prod_{p\mid r}(p-2)\) for odd \(r\) coprime to \(N\), and zero otherwise. In the nonzero case its magnitude is at most \(\sqrt{3/r}\). This is absorbed at the precision of (4) in the fixed power window. In particular the replacement of the archimedean factor cannot resolve an \(O(V/H)\) residual on (1). [AA2, equations (1), (3), (7)](../wave7_1plus1_montgomery_vaughan/THEOREMS.md)

AB4 used multiples of \(2r\) to test an uncorrected asymptotic for two rough-number correlations. Equation (4) explains that test. The normalized prime mass approaches \(2\) or \(0\) according to \(\chi(-1)\) on those multiples. Equation (1) identifies the classes where the argument for a positive main term works at each individual target. [AB4, paragraph beginning “Why a power saving”](../wave8_1plus1_rough_chowla_duality/THEOREMS.md)

## 3. Depletion, the cube-root cutoff and parity breaking

For \(z=N^{3/8}\), let a rough endpoint \(m\) lie in \([z,N-z]\) with no prime divisor below \(z\). Since \(z^3>N\), a composite rough endpoint must be a product \(p\ell\) of two primes \(\ge z\), including possible repetition. If \(\chi(m)=-1\), one factor has value \(+1\), the other \(-1\). In particular a square cannot occur in this signed subset.

**Size of the depleted set.** Let \(\lambda_\chi=1*\chi\) for Dirichlet convolution. For \(Y>r^{1/2+d}\), fixed \(d>0\), Matomäki–Merikoski's Lemma 4.1 bounds \(\sum_{r^{1/2+d}<p\le Y}\lambda_\chi(p)/p\) by \(O_d(\log Y/(H\log r))\). At a split prime \(\lambda_\chi(p)=2\). Taking \(d=1/2\), all possible factors with \(\chi(p)=1\) lie in \([z,N/z]\) for the composite under consideration. Thus
\[
 \sum_{\substack{z\le p\le N/z\\\chi(p)=1}}\frac1p\ll \frac{V}{H},\qquad
 \sum_{\substack{z\le p\le N/z\\\chi(p)=1}}\frac1{p\log(N/p)}
       \ll \frac{V}{H\log N}. \tag{5}
\]
Only the first bound is needed below. [Matomäki–Merikoski, Lemma 4.1](https://arxiv.org/pdf/2112.11412) · [Tao–Teräväinen, Proposition 3.5](https://arxiv.org/pdf/2109.06291)

There is also a direct estimate on a dyadic interval at the large powers relevant here. At \(X\ge r^{12}\), Thorner–Zaman's Corollary 1.4 and Remark 1.5 bound the prime \(\log p\) mass up to \(X\) in a split residue class by \(O(X[1-X^{\beta-1}/\beta]/\varphi(r))\), for a zero in their exceptional strip and \(X\) sufficiently large. Small enough \(\eta_1\) puts the hypothesized zero in that strip. Uniformly, the bracket is at most \((1-\beta)\log X\). Sum over the \(\varphi(r)/2\) split classes. Writing \(V_X=\log X/\log r\), this gives
\[
 \sum_{\substack{X/2<p\le X\\ \chi(p)=1}}\frac{\log p}{p}\ll V_X/H,\qquad
 \sum_{X/2<m\le X}\Lambda(m)(1+\chi(m))
       \ll (V_X/H)X + \sqrt X\log^2 X .
\]
The ramified primes lie below \(X/2\). The last term is absorbed for \(X\ge r^{12}\) and large \(r\) by their bound \(1-\beta\gg r^{-1/2}\). The upper bound uses the relative prime number theorem, which controls the other zeros. For two-sided comparability, apply their Theorem 1.1 with interval length \(X/2\). Its main average of \(1-t^{\beta-1}\) on that interval is comparable to \(V_X/H\) if \(V_X/H\le1\). For \(V_X\) sufficiently large in terms of the theorem's absolute constants and \(X\) sufficiently large, its relative error is below \(1/2\). We use only the upper bound at the prescribed exponents. Independently, \(L(1,\chi)\ll(1-\beta)\log^2 r=\eta_1\log r\) follows by bounding \(L'(\sigma,\chi)\) between \(\beta\) and 1. Sum absolutely through \(r\), then use partial summation with character partial sums bounded by \(r\). The factors \(r^{1-\sigma}\) stay bounded. [Thorner–Zaman, (1.2), Corollary 1.4 and Remark 1.5](https://arxiv.org/pdf/2108.10878)

**Contamination at one target.** Fix the split factor \(p\) and write \(X=N/p\). To count prime \(\ell\ge z\) with \(N-p\ell\) rough, apply an upper-bound sieve to the integers \(k\le X\), sifting both \(k\) and \(N-pk\) up to \(w=X^{1/20}<z\). For any prime \(v<w<p\), the forbidden classes are \(0,Np^{-1}\bmod v\). Their number \(\nu(v)\) is 1 if \(v\mid N\), otherwise 2. This includes \(v=2\) and also works when \(p\mid N\). By CRT the remainder at squarefree \(d\) is \(O(\prod_{v\mid d}\nu(v))\). The dimension-two upper sieve with level \(X^{1/2}\) and fixed sifting ratio 10 bounds the count by
\[
 \ll X\prod_{v<w}(1-\nu(v)/v)+O(X^{1/2}\log X)
 \ll \mathfrak S(N)\,X/\log^2 X .
\]
Here the product bound follows by Mertens' theorem after dividing by \(\prod(1-1/v)^2\). The tail of the convergent twin-prime product costs an absolute constant. The total remainder uses \(\sum_{d\le D}2^{\omega(d)}\le\sum_{d\le D}\tau(d)\ll D\log(2D)\). The sieve has uniformly bounded dimension because \(\nu(v)\le2\) and \(\nu(2)=1\). [Friedlander–Iwaniec, *Opera de Cribro*, upper-bound sieve](https://doi.org/10.1090/coll/057)

Since \(\log X\ge(3/8)\log N\), summing this bound over (5) and allowing either endpoint to be composite costs
\[
 O\!\left(\frac VH\,\mathfrak S(N)\frac{N}{\log^2 N}\right).
\]
This upper bound would allow extraction from a sufficiently large count of negatively selected rough pairs. A uniform lower bound for that count across all even \(N\) is arithmetically impossible. On (1), every admissible pair has opposite signs by (3). Both rough endpoints are units since \(z>r\).

**Which sieve supplies the lower bound?** At distribution exponent \(1/2\), sifting to \(N^{3/8}\) gives \(s_{\rm sieve}=4/3\), below the dimension-two DHR lower sifting limit \(4.2664\ldots\). Sifting to \(N^{1/10}\) raises that parameter but admits triple products of inert primes with character value \(-1\). The sign of a composite alone cannot eliminate them. The proof of AC2.1 uses the actual prime correlation (4). [Diamond–Halberstam, sieve parameters](https://www.cambridge.org/core/books/abs/higherdimensional-sieve-method/parameters-of-and/6A8B340BB4C663DF58BA5B08FAF9F420)

Heath-Brown's 1983 result for fixed forms uses the exceptional character to replace Möbius coefficients on rough arguments and reduces the main term to divisor sums. Bounds for Kloosterman sums handle the intermediate divisor ranges. Its fixed-shift error does not allow substituting a moving target \(h=N\). Tao gives a variant using \(\mu*(\log)^2\) at \(n(n+2)\) and an unsquared sieve weight. Friedlander and Iwaniec give a separate proof for twin primes. Chapter 24 of their textbook concerns the least prime in an arithmetic progression. [Heath-Brown, *Prime Twins and Siegel Zeros*, 1983](https://doi.org/10.1112/plms/s3-47.2.193) · [Tao's derivation, §§2–4](https://terrytao.wordpress.com/2015/08/26/heath-browns-theorem-on-prime-twins-and-siegel-zeroes/) · [Friedlander–Iwaniec, *Twin primes via exceptional characters*](https://www.impan.pl/shop/publication/transaction/download/product/113099) · [Book contents](https://doi.org/10.1090/coll/057)

For the reflected problem the exact substitute is \(\lambda'_\chi=\chi*\log\). It satisfies
\[
 \lambda'_\chi(n)-\Lambda(n)=\sum_{\substack{mk=n\\m>1}}\lambda_\chi(m)\Lambda(k)\ \ge0.
\]
At a squarefree product of inert primes, \(\chi(d)=\mu(d)\) for every divisor. Thus the substitute is **exact even on a product of three distinct inert primes**, where both sides give zero for the Mangoldt weight. On rough integers the remaining discrepancy involves a large divisor with nonzero \(\lambda_\chi\), including possible squares. Matomäki–Merikoski control its **correlated** contribution in (13) and Lemmas 2.1–2.2. Their Proposition 2.3 evaluates the rough divisor correlation with \(m_1k_1+m_2k_2=N\). The proof uses a beta sieve and Kloosterman bounds. The complete residue sum retains (3), which gives the sign dependence in (4). This handles the growing determinant and the contaminating composites in the same pointwise theorem. [Matomäki–Merikoski, §§2–7](https://arxiv.org/pdf/2112.11412)

## 4. Exact certificates

The lab covers 123 signed fundamental discriminants with \(|D|\le200\), including the trivial \(D=1\) only in the finite arithmetic. Each has 999 even targets from 4 through 2000. For each conductor, the program constructs the Kronecker character twice, by quadratic reciprocity and by its prime-discriminant factors. It squares the Gauss polynomial over the integers and reduces it modulo the cyclotomic polynomial. It independently reduces both Ramanujan root sums and checks the Möbius divisor formula, all admissible residue pairs, (3), and the four rows of the table.

| Exact result | Number of \((D,N)\) |
|---|---:|
| Attenuated nonzero correction | 101,355 |
| Zero correction | 10,978 |
| Cancellation of the main term | 4,623 |
| Doubling of the main term | 5,921 |

Restricting to \(r\nmid24\), the proposed odd-only condition misses 923 cancellations and predicts 895 cancellations where the main term doubles. These counts concern finite character arithmetic. The calculation makes no assumption about zeros of small-conductor \(L\)-functions.

At \(r\mid N\) the lab also enumerates ordered **true-prime** pairs with the literal weight \((1-\chi(p))(1-\chi(p'))\). Over the full unit residue system its mean is exactly \(1+\chi(-1)\) by orthogonality. Over actual unit prime pairs its empirical mean through \(N=2000\) is \(7012/3279\) for \(D=5\) and 0 for \(D=-7\). In the latter sample the raw unprojected weight totals 1, contributed by \(7+7=14\). On the odd-character unit pairs the weight vanishes term by term. On an even-character unit pair it can equal either 0 or 4. The value 2 describes the complete residue mean and the limiting normalized main term at a hypothetical high-quality zero. [Certificate](results.json) · [Python lab](siegel_goldbach_lab.py)

The Lean package proves the congruence classification of the local Ramanujan product, the cube-root signed-composite lemma, the counterexamples, and the extraction from an explicit pointwise correlation estimate. The analytic hypothesis has the actual additive von Mangoldt convolution as its left side. The zero-to-estimate step uses (4) in the manuscript. The formal bridge also accepts a stronger power-size error whenever its normalized size fits the same budget. [Lean package and reproduction commands](../../lean/SiegelZeroGoldbach1Plus1/README.md)
