# AB3. Short intervals for sums of two primes

## Results

Let \(L=\log X\), \(H=\lfloor X^\theta\rfloor\), and \(N\) range over even integers \(X<N\le X+H\). All counts of representations below use **two primes**. Weighted counts use ordered pairs and the weight \(\log p_1\log p_2\). The finite census counts unordered pairs. The analytic deductions are unconditional unless a row explicitly specifies an additional estimate.

| Quantity | Exponent for the length of the output interval | What gives the result |
|---|---:|---|
| Centered representations with \(\lvert p_i-N/2\rvert\le H\), almost all \(N\) in every window | \(\theta>3/5\) | Genuine-prime asymptotic for a fixed common summand interval in §3, using an unconditional 2026 preprint on linear phases. The published \(5/8\) input also works. |
| Requested centered result AB3.1 | \(\theta>17/30\) | The major arcs reach this range. The needed small fourth moment on the complementary arcs has not been established here. |
| Perelli–Pintz restricted asymptotic, one summand between \(Y\) and \(2Y\) | \(\theta>17/90\) | Updated major-arc scale \(Y=X^y,\ y>17/30\), and the classical local minor-arc range \(H>Y^{1/3+\delta}\), §4. |
| Same restricted asymptotic with the Matomäki–Radziwiłł–Tao local estimate | \(\theta>68/495\) | The local minor-arc exponent is \(8/33\) at scale \(Y\), §4. This is a deduction combining the stated sources. |
| Full unrestricted asymptotic for two primes | \(\theta>8/33\) | Matomäki–Radziwiłł–Tao, Theorem 1.3(iv), with proper powers stripped. |
| Requested unrestricted asymptotic AB3.2 | \(\theta>17/90\), or better | No such full-count exponent follows from the proposed substitution. A separate local minor-arc estimate at scale \(X\) would suffice, §4. |

Every almost-all result in the table has \(O_{A,\theta}(HL^{-A})\) exceptions for any fixed \(A>0\) and sufficiently large \(X\). Constants can also depend on fixed internal scale margins. Integer starts suffice. For a real start \(X\) and fixed \(0<\theta<1\), rounding it down changes the block by at most two endpoints, and its required radius is at least the radius at the rounded start. Unrestricted **existence** in every such window is already known in the much shorter range \(H>X^{7/120+\varepsilon}\) by Grimmelt's Theorem 1.1. The restricted deductions above concern an asymptotic for a specified subsum. [Grimmelt](https://arxiv.org/pdf/1910.05187) · [Matomäki–Radziwiłł–Tao, Theorem 1.3](https://arxiv.org/pdf/1707.01315)

## 1. Zero detection for a fixed character

Write \(U=q(T+3)\), \(T\ge2\). Count the nontrivial zeros of \(L(s,\chi)\) with \(\Re s\ge\sigma,\ |\Im s|\le T\), with multiplicity. The explicit envelope used here is
\[
 A(\sigma)=
 \begin{cases}
  3/(2-\sigma),&1/2\le\sigma\le7/10,\\
  15/(3+5\sigma),&7/10<\sigma\le4/5,\\
  3/(3\sigma-1),&4/5<\sigma\le5/6,\\
  2,&5/6<\sigma\le1.
 \end{cases}                                                     \tag{1}
\]
Guth–Maynard Theorem 1.2 states the middle formula as an upper bound for zeta zeros. Their proof uses Ingham below \(7/10\) and Huxley above \(4/5\). Theorem 1.1 bounds the **cardinality of a level set**. For 1-spaced ordinates in an interval of length \(T\), 1-bounded coefficients, length \(M\), and level \(V\), the bound is
\[
 T^{o(1)}\big(M^2V^{-2}+M^{18/5}V^{-4}+T M^{12/5}V^{-4}\big).
\]
Changing signs or translating the ordinates preserves this result by conjugation or coefficient rotation. The paper was posted in 2024 and published in 2026. [Guth–Maynard, Theorems 1.1, 1.2 and §13](https://arxiv.org/pdf/2405.20552) · [Annals publication](https://annals.math.princeton.edu/2026/203-2/p06)

**Fixed-character estimate.** Uniformly for primitive \(\chi\bmod q\),
\[
 N(\sigma,T,\chi)\ll_\varepsilon U^{A(\sigma)(1-\sigma)+\varepsilon}.
                                                               \tag{2}
\]
For an induced character the missing finite Euler factors have their zeros on \(\Re s=0\). The same bound with the inducing conductor, hence also with \(q\), holds in (2).

Here are the conductor and height details. The first branch follows from the classical Ingham–Montgomery character-family bound by retaining one nonnegative summand. For the right side, use Huxley's family estimate (2.23) with \(Q=q_0=q\), so its parameter \(D=Q^2T/q_0\) equals \(qT\). Its two terms give the coefficient \(\max(3/(3\sigma-1),2)\). The constant branch in (1) retains the second term for \(\sigma>5/6\). This also avoids any extrapolation of the sharper zeta-only curve to arbitrary conductors in that range. At \(\sigma=1/2\) the zero count is \(O((T+1)\log U)\). We give the transfer in the new range \(7/10\le\sigma\le4/5\). This argument uses the classical fourth moment for characters and the ordinary Guth–Maynard large-value theorem. A hybrid large-value theorem uniform in a varying character on the same set of ordinates is unnecessary. [Chen–Gupta–Li, (1.4) and §§12.1–12.3](https://arxiv.org/pdf/2507.08296) · [Huxley, (2.2), (2.23)](https://doi.org/10.4064/aa-26-4-435-444)

1. Choose a small fixed \(\delta>0\), \(Z=U^\delta,\ Y=U^{1/2}\), and \(M_Z(s,\chi)=\sum_{d\le Z}\mu(d)\chi(d)d^{-s}\). The coefficients of \(L(s,\chi)M_Z(s,\chi)\) are \(c_n\chi(n)\), where \(c_n=\sum_{d\mid n,\,d\le Z}\mu(d)\). This follows from complete multiplicativity, including the zero values on nonunits. Here \(c_1=1,\ c_n=0\) for \(1<n\le Z\), and \(|c_n|\le\tau(n)\).
2. Apply Mellin inversion with weight \(e^{-n/Y}\) at a zero \(\rho=\beta+i\gamma\). Shift the integration line for \(w\) from 2 to \(1/2-\beta\). At \(w=0\) the residue \(L(\rho,\chi)M_Z(\rho,\chi)\) vanishes. The principal pole gives a term proportional to \(M_Z(1,\chi)Y^{1-\rho}\Gamma(1-\rho)\). Ordinates \(|\gamma|\ll\log U\) cost \(O(\log^2 U)\) per character and can be discarded. Off this range the pole term is negligible. The tails \(n>Y\log^2 U\) and \(|\Im w|>\log^2 U\) are negligible by exponential decay. Polynomial conductor growth on the shifted contour is harmless in this truncation. All remaining zeros give either a large dyadic polynomial on \(Z\ll M\ll Y\log^2 U\), or a shifted-line integral of size \(\gg1\). The shift may use a fixed smooth dyadic partition. The local bound \(O(\log U)\) zeros, counted with multiplicity, per unit of height allows a subset separated by \(4\log^2 U\) at a polylogarithmic cost. These are precisely the two alternatives in Chen–Gupta–Li (12.2) and (12.3).
3. **Shifted-line integral (class II).** On \(\Re s=1/2\), \(|M_Z|\le2\sqrt Z\). For \(7/10\le\beta<1\), the integral of \(|\Gamma(1/2-\beta+iu)|\) is uniformly bounded. For each retained class-II zero choose \(t_r\) within \(\log^2 U\) of its ordinate maximizing the modulus of \(L(1/2+it,\chi)\). Then
   \[
     1\ll Z^{1/2}Y^{1/2-\sigma}|L(1/2+it_r,\chi)|.
   \]
   The \(t_r\) remain 1-spaced. Montgomery's discrete fourth moment (Theorem 10.3 in *Topics in Multiplicative Number Theory*, in the precise application of Chen–Gupta–Li §12.2) bounds the sum of these fourth powers by \(O_\kappa(U^{1+\kappa})\), even when summed in its admissible character family. For fixed \(\chi\) take its subfamily. Replacing \(T\) by \(T+\log^2 U\) costs at most powers of \(\log U\). Including the spacing loss by increasing \(\kappa\), the number is
   \[
      \ll_{\delta,\kappa} Z^2 U^{1+\kappa}Y^{2-4\sigma}
       =U^{2(1-\sigma)+2\delta+\kappa}.
   \]
   Thus the main conductor contribution after optimization is \(q^{2(1-\sigma)}\); the controllable losses are included in \(U^{2\delta+\kappa}\). There is no use of a fourth moment on a short segment far up the critical line. The full-height moment suffices.
4. **Detector polynomial (class I).** At least one common dyadic piece has modulus \(\gg1/\log U\) for a logarithmic fraction of the zeros. Remove \(\beta-\sigma\) by smooth Fourier completion on the dyadic interval as in Guth–Maynard §13.1 (equivalently use partial summation and completion of partial dyadic sums). For any fixed \(\kappa>0\), the completing Fourier integral can be truncated at \(|u|\le U^\kappa\). In the variable \(\log(n/M)\), a smooth cutoff times \((n/M)^{\sigma-\beta}\) has uniformly bounded derivatives of each fixed order. Choose enough derivatives to dominate the trivial polynomial bound on the discarded tail. Its Fourier transform has bounded \(L^1\) norm. The factor \(M^{\sigma-\beta}\le1\) can only strengthen the required large value. Retain spacing after these shifts at a cost \(O(U^\kappa\log U)\) in the zero count. The resulting level is \(M^{\sigma-o(1)}\) after multiplying by \(M^\sigma\). Its coefficients before normalization have the fixed factors \(c_n e^{-n/Y}(M/n)^\sigma\chi(n)\). Their moduli are \(\ll_\kappa M^\kappa\) for every \(\kappa>0\). In particular \(|b_n\chi(n)|\le|b_n|\). All applications of the large-value bound may use the larger time parameter \(O(U)\).

   For clarity, the length calculation is as follows. Put \(e=15(1-\sigma)/(3+5\sigma)\), \(v=5/(3+5\sigma)\), and \(b=e/(18/5-4\sigma)\). A power \(k=O_\delta(1)\) gives length \(D=M^k\) with \(U^v\le D\le U^{3v/2+o(1)}\). If \(M\le U^{v/2}\), take the first power above \(U^v\). Otherwise square, using \(M\le U^{1/2+o(1)}\) and \(3v/2>1\) throughout this range. Dyadically split the bounded number of length factors in the power. Its coefficients have divisor bounds \(D^{o_\delta(1)}\) and level \(D^{\sigma-o_\delta(1)}\). Below \(D=U^b\) the three terms in Theorem 1.1 are \(D^{2(1-\sigma)},D^{18/5-4\sigma},UD^{12/5-4\sigma}\); each is at most \(U^{e+o_\delta(1)}\). Above this dividing point the classical discrete mean value theorem gives \(D^{2(1-\sigma)}+UD^{1-2\sigma}\), up to \(U^{o_\delta(1)}\). The lower endpoint satisfies \(1+(12/5-4\sigma)v=e\) and the upper endpoint satisfies \(2(1-\sigma)\cdot3v/2=e\). At the changeover, \(1+(1-2\sigma)b\le e\) follows after multiplication by the positive denominators from
   \[
      15(1-\sigma)(13-10\sigma)-(18-20\sigma)(3+5\sigma)
          =250(\sigma-3/4)^2+3/8>0 .
   \] Also \(2(1-\sigma)\le e\) on this range. First choose \(\delta\) small in terms of the desired loss, then absorb the remaining divisor, dyadic and completion losses. This proves (2). [Guth–Maynard, §13.1](https://arxiv.org/pdf/2405.20552) · [character detector and fourth moment](https://arxiv.org/pdf/2507.08296)

Let \(P=L^B\). The number of characters is at most \(\sum_{q\le P}\varphi(q)\le P(P+1)/2\). Since \(e(\sigma)=A(\sigma)(1-\sigma)\le1\), summing (2) gives
\[
  \sum_{q\le P}\sum_{\chi\bmod q}^{*}N(\sigma,T,\chi)
  \ll_\kappa (1+P)^{3+\kappa}(T+3)^{e(\sigma)+\kappa}.              \tag{3}
\]
The character count alone costs \(O(P^2)\); (3) includes the conductor of the individual moments as well. At \(T=X^\eta\), \(\eta>0\) fixed, each fixed power of \(P\) is \(o(T^\varepsilon)\). Thus for each \(\varepsilon>0\), first applying (2) with a smaller loss gives \(N(\sigma,T,\chi)\ll_{B,\eta,\varepsilon}(qT)^\varepsilon T^{A(\sigma)(1-\sigma)}\) in this regime. There is no such absorption uniformly down to \(T=2\) with \(X\) unbounded. Keeping \(U\) in the detector avoids this issue.

In (1) the first branch increases strictly. The next two branches decrease strictly. The last branch is constant at \(2\). They join at \(7/10,4/5,5/6\). The unique maximum of **this upper-envelope function** is \(30/13\) at \(7/10\). The old envelope joins at \(3/4\) with maximum \(12/5\). An upper-envelope maximum gives no matching lower bound for an actual zero count.

## 2. From density to the major arcs

Fix \(y>17/30\) with \(y<1\), \(Y\asymp X^y\), and \(q\le L^B\). Uniformly for all prefixes \(J\) of a fixed interval of length \(O(Y)\) at height \(\asymp X\), and for every fixed \(D>0\),
\[
  \sum_{m\in J}\Lambda(m)\chi(m)
       ={\bf1}_{\chi\ {\rm principal}}\#(J\cap\mathbb Z)+O_{B,D,y}(YL^{-D}).       \tag{4}
\]
The error is absolute at scale \(Y\), including for very short prefixes. A direct difference of two ordinary long-interval Siegel–Walfisz error terms would be too large.

Choose \(T=X^\eta\) with \(1-y<\eta<13/30\). These two strict inequalities are feasible exactly when \(y>1-1/(30/13)=17/30\). The truncated explicit formula at half-integer endpoints has remainder \(O(XL^{O(1)}/T)\) after differencing. One may choose the truncation height in \([T,T+1]\) separately for each primitive character. Moving an endpoint by \(O(1)\) costs \(O(L)\). The zero term for \(\rho\) is bounded by \(O(YX^{\beta-1})\) by integrating \(u^{\rho-1}\). This difference also removes constant terms at zero. For \(\beta<1/2\) the total cost is \(O(YX^{-1/2}T L^{O_B(1)})\). Above \(1/2\), subdivide the real parts in bins of width \(1/L\). For \(1/2\le\sigma\le9/10\), the inequality \(\eta(30/13)<1\) gives a fixed power saving after taking \(\kappa\) small in (3).

**At the line \(\sigma=1\), an additive \(T^\kappa\) is too large.** For \(9/10\le\sigma<1\), use Montgomery's bound \(U^{(2/\sigma)(1-\sigma)}(\log U)^{14}\), with \(2/\sigma\le20/9<30/13\). The Vinogradov–Korobov region gives \(1-\beta\gg1/(\log(2q)+(\log(3+T))^{2/3}(\log\log(4+T))^{1/3})\) away from the possible exceptional real zero. For the latter, Siegel's theorem gives \(1-\beta\gg_\nu q^{-\nu}\); take \(\nu=1/(4(B+1))\). In both cases \(X^{-c(1-\beta)}\) beats every power of \(L^{-1}\) for fixed \(c>0\). Constants may be ineffective. Imprimitive Euler factors remove only prime powers dividing the modulus, of total von Mangoldt weight \(O(\omega(q)\log X)\). This proves (4), also when summed over the small moduli with any prescribed logarithmic saving. [Jutila, (1.1) with Montgomery's logarithmic factor](https://www.acadsci.fi/mathematica/1972/no520pp01-13.pdf) · [character zero-free region and exceptional zero](https://arxiv.org/pdf/2507.08296) · [unshifted explicit-formula calculation, Guth–Maynard §13.2](https://arxiv.org/pdf/2405.20552)

Use the arcs \(q\le P=L^B,\ |\alpha-a/q|\le \Delta=L^{B'}/Y\) with \((a,q)=1\), disjoint for large \(X\). On the centered problem one may take \(B'=B\). On a full dyadic interval at height \(Y\), ordinary Siegel–Walfisz gives the analogue of (4) at scale \(Y\). For either interval \(I\), partial summation of the character estimates and orthogonality on units give
\[
 S_I(a/q+\beta)=\frac{\mu(q)}{\varphi(q)}V_I(\beta)+O(YL^{-D}),
 \quad V_I(\beta)=\sum_{m\in I\cap\mathbb Z}e(\beta m),             \tag{5}
\]
where \(e(t)=\exp(2\pi it)\). The bounded number of logs in the character expansion, prime factors of \(q\), and \(1+Y|\beta|\) are paid by increasing the accuracy in (4). The two intervals of length \(O(Y)\) may be different. Inserting (5) into their product costs \(O(YL^{-D})\) per coefficient after summing over \(O(P^2)\) arcs of length \(2\Delta\), again increasing the input accuracy.

The binary singular series for even \(n\) is
\[
 \mathfrak S(n)=2\prod_{p>2}(1-(p-1)^{-2})
       \prod_{p\mid n,\ p>2}\frac{p-1}{p-2}\ \ge 1.
\]
The floor follows by comparison with \(\prod_{j\ge2}(1-j^{-2})=1/2\). Summing the model over numerators gives the partial series \(\sum_{q\le P}\mu(q)^2 c_q(-n)/\varphi(q)^2\). Extending both model factors to the whole unit circle gives the exact lattice count \(K(n)=\#\{(i,j)\in I\times J:i+j=n\}\). Indeed \(|V_I V_J|\ll\min(Y,\|\beta\|^{-1})^2\); the extension costs \(O(YL^{-B'}\sum_{q\le P}1/\varphi(q))=O(YL^{-B'}\log^2(2P))\).

For use with every polynomial output length \(H\), the singular-series tail has mean square \(O_D(HL^{-D})\) if \(B\) is sufficiently large. Here is an elementary verification. For any fixed \(0<\delta<1/2\), \(|c_q(n)|\le(q,n)\) and \(\varphi(q)^{-2}\ll_\delta q^{-2+\delta}\). Expanding a divisor bound for \((q,n)\), the tail in absolute value is
\[
 \ll_\delta\sum_{d\mid n} d^{-1+\delta}
             \min(1,(P/d)^{-1+\delta}).
\]
Divisors above \(H^{1/4}\) cost \(O(H^{-(1-\delta)/4}X^{o(1)})\) per \(n\asymp X\). Each of the other terms is \(O(P^{-1+\delta})\). The sum over \(n\) of the square of the number of these small divisors is
\[
 \ll H\sum_{d,e\le H^{1/4}}1/[d,e]\ll H(1+\log H)^3.
\]
The first inequality uses \([d,e]\le H^{1/2}\); the second groups by the gcd. Thus the major-arc mean-square error relative to \(K(n)\mathfrak S(n)\) is \(O_D(HY^2L^{-D})\). This derivation also works for the full interval of length \(\asymp X\), replacing \(Y\) by \(X\) and using long-interval Siegel–Walfisz for the prime sum.

## 3. Centered summands and the minor arcs

Let \(I=[X/2-H,X/2+H]\), \(S_I(\alpha)=\sum_{m\in I}\Lambda(m)e(m\alpha)\). For \(N\in(X,X+H]\), pairs in \(I^2\) with sum \(N\) obey both midpoint constraints: each summand is at most \(X/2+H\le N/2+H\), and reflection gives the lower bound. The lattice count \(K_I(N)\ge H\) for \(2H\le X\): each integer \(i\in(\lfloor X/2\rfloor,\lfloor X/2\rfloor+H]\) and its reflection qualify. A single common \(I\) works for the entire output window. Summing over primes in this interval gives a subcount of the centered representations specified in AB3.1.

Let \(\mathfrak m\) be the complement of the arcs in §2 with \(Y=H,\ B'=B\). The precise missing estimate at the target exponent is, for every \(D\), some \(B=B(D,\theta)\) with
\[
       \int_{\mathfrak m}|S_I(\alpha)|^4\,d\alpha
                   \ll_{D,\theta} H^3 L^{-D}.                              \tag{6}
\]
A sufficient pointwise hypothesis is \(\sup_{\mathfrak m}|S_I|\ll H L^{-J}\) with arbitrarily large \(J\). Indeed Parseval gives \(\int |S_I|^2=\sum_{m\in I}\Lambda(m)^2\ll HL^2\); their product bounds (6) by \(O(H^3L^{2-2J})\). Parseval alone loses the required logarithms. Bessel for the distinct integer frequencies gives
\[
 \sum_{X<N\le X+H}\left|\int_{\mathfrak m}S_I(\alpha)^2e(-N\alpha)d\alpha\right|^2
 \le \int_{\mathfrak m}|S_I|^4 .
\]
The relationship with the pointwise problem also goes in the other direction after slightly enlarging the major arcs. Modulate \(S_I\) by \(e(-\lfloor X/2\rfloor\alpha)\). The resulting polynomial has derivative \(O(H^2L)\). A value of modulus at least \(HL^{-J}\) therefore persists with at least half that modulus over a radius \(c/(HL^{J+1})\). If the point lies outside the arcs with twice the original width, that entire interval lies in \(\mathfrak m\). Its fourth-moment contribution is \(\gg H^3L^{-5J-1}\), contradicting (6) with \(D>5J+1\) for large \(X\). This explains the strength of the proposed fourth-moment input. The binary representation conclusion itself could in principle follow from a weaker estimate on its coefficients.

By §2 the squared major error summed on the same block is \(O_D(H^3L^{-D})\). The inequality \(|a+b|^2\le2(|a|^2+|b|^2)\) combines the estimates. At a tolerance \(HL^{-A}\), Chebyshev's inequality with \(D\ge3A+2\) leaves \(O_A(HL^{-A})\) exceptions.

**Proper powers.** For either summand, the number of \(p^k\le N,\ k\ge2\), is at most \((\lfloor\sqrt N\rfloor+1)(\lfloor\log_2 N\rfloor+1)\): enumerate bases and exponents; duplicates are harmless. The reflection \(N-i\) doubles the bound. Each ordered pair has weight at most \((\log N)^2\). Removing all such pairs costs \(O(\sqrt X L^3)\) per coefficient, which is \(o(HL^{-A})\) for \(\theta>1/2\). The prime-only count therefore differs from \(K_I(N)\mathfrak S(N)\) by \(O(HL^{-A})\) outside the same order of exceptional set. Since \(K_I(N)\mathfrak S(N)\ge H\), this gives two genuine primes. This proves the asserted implication from (6) at every \(\theta>17/30\) in the short-interval regime.

### What the available exponential-sum estimates control

An elementary Vaughan calculation illustrates both the length and the width restrictions. Put \(x\asymp X,\ L=\log X,\ |\alpha-a/q|\le q^{-2}\). In the usual identity with parameters \(U,V\), the Type I divisor ranges extend to \(UV\). A dyadic block \(d\asymp D\) of Type I has an inner geometric sum of size \(\ll\min(H/D+1,\|d\alpha\|^{-1})\), with one additional logarithm for a log weight. For \(D\le H\), the sum of the unweighted minima is \(\ll(H/q+D+q)L\): split into blocks of length \(\le q/2\) with \(1/(2q)\) separation; for \(2D<q/2\), include zero in the separation argument. Cauchy with \(\sum_{d\asymp D}\tau(d)^2\ll DL^3\) bounds the divisor-weighted block by \(L^{O(1)}[H(H/q+D+q)]^{1/2}\).

In a Type II block of side lengths \(M,K\), \(MK\asymp X\). Apply Cauchy in the \(M\)-variable and expand the square. Only shifts \(|r|\ll H/M\) occur in the \(K\)-variable. For each shifted pair the remaining \(M\)-sum is over an interval of length \(O(1+H/K)\) and has phase \(r\alpha\). Cauchy bounds each shifted coefficient product sum by \(KL^{O(1)}\); the outer coefficient second moment is \(ML^{O(1)}\). The diagonal and the rational-spacing bound for the nonzero shifts consequently give, for \(M,K\le H\),
\[
 \frac{|S_{II}|^2}{H^2}\ll L^{O(1)}
   \left(q^{-1}+\frac{M+K}{H}+\frac{Xq}{H^2}\right).                   \tag{7}
\]
For instance \(U=V\asymp X^{1/3}\) works in these estimates for \(H\ge X^{2/3+\varepsilon}\) and \(L^C\le q\le H^2/(XL^C)\), by choosing \(C\) large. More generally this argument asks that \(UV\ll H L^{-C}\) and both \(X/U,X/V\ll H L^{-C}\). These requirements need \(H^3\gg X^2 L^{3C}\). This is a sufficient range and a limitation of this particular estimate. The rational approximation with that upper bound on \(q\) leaves small-denominator arcs of width of order \(XL^C/(qH^2)\), wider than \(L^B/H\). It supplies no elementary \(17/30\) bound on the required complement.

- Zhan's Theorem 2 has a \(3/5\) length threshold for highly irrational frequencies, with a wider exceptional region. The narrow minor arcs for the raw \(\Lambda\)-sum have a published unconditional bound at \(H\ge X^{5/8+\varepsilon}\) in Matomäki–Shao–Tao–Teräväinen, Corollary 1.3. [Zhan](https://doi.org/10.1007/BF02583003) · [published Corollary 1.3](https://www.cambridge.org/core/journals/forum-of-mathematics-pi/article/higher-uniformity-of-arithmetic-functions-in-short-intervals-i-all-intervals/6DF08E2A3EFABB2DD0DA6CDA38649B18)
- Matomäki–Maynard–Shao Theorem 1.1 is a ternary existence theorem. Proposition 5.1 estimates the exponential sums of the smooth **sieve majorant** \(\rho^+\). Theorem 2.1 uses a lower density for the primes on progressions and the inequality \(\alpha^+<3\alpha^-\). The Fourier phases prevent coefficient-wise domination of the transform after replacing \(\rho^+\) by the prime indicator. The authors explicitly describe this distinction after Theorem 2.1. Thus \(11/20<17/30\) is a valid numerical comparison with no corresponding raw minor-arc implication. [MMS, §§2, 5](https://ora.ox.ac.uk/objects/uuid%3Af436b764-d990-4f7d-9155-f79fae7bee5e/files/m51a5579f44756671c452a33f9ede4d82)
- In the binary problem itself, Coppola–Laporta Theorem 1 gives a centered mean square for a **dyadic output block** with radius at least \(X^{5/8+\varepsilon}\). Their Theorem 2 gives existence with radius \(X^{7/12+\varepsilon}\), also on a dyadic block. Their equation (1.2) records Jia's lower bound in an individual short output window with \(O(H/\log^2 X)\) exceptions at the latter radius. The dyadic count and the fixed logarithmic power leave different gaps to the proposed assertion for every short output window and every \(A\). [Coppola–Laporta, pp. 246–247](https://www.giovannicoppola.name/files/articoli/8_giovanni_coppola_number_theory_seminar_politecnico_torino_245.pdf)
- The October 2026 preprint of Matomäki–Pandey–Pliego–Teräväinen–Wang, Corollary 1.3 with degree one, gives \(HL^{-J}\) except when \(\|q\alpha\|\ll L^{O_J(1)}/H\) for some \(q\ll L^{O_J(1)}\), for \(H\ge X^{3/5+\varepsilon}\) and \(H\le X^{1-\varepsilon}\). Increase \(B\) to cover those exceptions. Hence (6), and the centered almost-all theorem above, hold unconditionally for fixed \(3/5<\theta<1\). Pliego–Wang Theorem 1.2 gets down to \(29/50+\varepsilon\) with the wider allowance \(XL^{O_J(1)}/H^2\) for \(\|q\alpha\|\). Their narrow-width Theorem 1.3 assumes an extra short fourth moment. Both the range and the width matter. [M–P–P–T–W, Corollary 1.3](https://arxiv.org/pdf/2610.09567) · [Pliego–Wang, Theorems 1.2–1.3](https://arxiv.org/pdf/2610.11487)

At \(17/30<\theta\le3/5\) this proof still requires (6) or an independent sufficient coefficient bound. It does not show that (6) is false. For \(\theta\ge1\), \(N/2\le H\) throughout the window and the centered existence assertion follows from the classical dyadic almost-all Goldbach theorem by summing blocks. The substantive issue is the lower end of the short-interval range.

## 4. What the Perelli–Pintz calculation improves

**Historical statement.** The full count has main term \(N\mathfrak S(N)\) and the classical every-window mean-square range \(H\ge X^{1/3+\varepsilon}\). At \(7/36\) the Perelli–Pintz localization restricts one prime to a range of size \(Y\) and the reflected prime to a range near \(X\). For example take \(Y<p_1\le2Y\). The main factor is then \(Y\). Baker–Harman–Pintz spell out the two scales at the start of their paper. Halupczok gives both the original full mean square and the localized formulation, including the condition on the reflected interval, just before and in Theorem 2.3. Perelli's own later Corollary 1 and the remark following it distinguish the full formula from the localization giving existence. The 1993 publisher record provides the bibliographic identification; the reconstruction below uses the publicly accessible formulas and proves the needed estimate directly. [Perelli–Pintz, JLMS 47 (1993), 41–49](https://doi.org/10.1112/jlms/s2-47.1.41) · [Baker–Harman–Pintz, pp. 1–3](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf) · [Halupczok, §2](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.839/) · [Perelli, pp. 478–479](https://content.ems.press/assets/public/full-texts/serials/rmi/12/2/5197/online/10.4171-rmi-205.pdf)

**Localized mean-square principle.** For trigonometric sums \(F,G\) of finite sequences and a measurable minor set \(m\), set \(r(n)=\int_m FG\,e(-n\alpha)d\alpha\). Then
\[
 \sum_{X<n\le X+H}|r(n)|^2
 \ll H \int_m |F(\alpha)G(\alpha)|
       \int_{m\cap[\alpha-1/(2H),\,\alpha+1/(2H)]}
                     |F(\beta)G(\beta)|\,d\beta\,d\alpha.                 \tag{8}
\]
To prove this, majorize the window indicator by \(\Phi((n-X)/H)\), where \(\Phi\ge0\) is Schwartz, at least one on \([-1,1]\), with bounded Fourier transform supported on \([-1/2,1/2]\). One can square the inverse transform of a narrow even bump and scale it to construct \(\Phi\). Expand the square and apply Poisson to the sum over \(n\). The periodized transform vanishes for \(\|\alpha-\beta\|>1/(2H)\) and has size \(O(H)\); the phase from \(X\) has modulus one. This proves (8), including for complex \(F,G\). For arbitrary dual coefficients \(c_n\), a bound by \(\min(H,\|\alpha\|^{-1})\) fails: choose \(c_n=e(n\alpha_0)\). At \(\alpha=\alpha_0=1/2\) the sum has size \(H\). The smoothing in (8) is on the output interval after expanding the square. [Matomäki–Radziwiłł–Tao (MRT), Proposition 3.1](https://arxiv.org/pdf/1707.01315)

Write \(J_F=\sup_{\alpha\in m}\int_{m\cap[\alpha-1/(2H),\alpha+1/(2H)]}|F(\beta)|^2d\beta\) and \(B_F=\int_{\mathbb T}|F|^2\), with \(B_G\) defined likewise. Two applications of Cauchy in (8) give
\[
        \sum |r(n)|^2 \ll H(B_F B_G)^{1/2}(J_F B_G)^{1/2}.             \tag{9}
\]
For \(F=G\), (8) gives the stronger direct bound \(H B_F J_F\). Plain global Bessel on a full sum of length \(X\) loses the localization factor when \(H\ll X\).

**Restricted two-prime theorem.** Fix \(17/30<y<1\), set \(Y=\lfloor X^y\rfloor\), and take \(Y^{\nu+\delta}\le H\le Y\) for fixed \(\delta>0\). Define
\[
 R^*_{\mathbb P}(N;Y)=
 \sum_{\substack{Y<p\le2Y\\p,\ N-p\ {\rm prime}}}\log p\log(N-p).
\]
For \(\nu=1/3\), and also for \(\nu=8/33\) using the stronger local minor-arc input, one has
\[
 \sum_{\substack{X<N\le X+H\\2\mid N}}
          |R^*_{\mathbb P}(N;Y)-Y\mathfrak S(N)|^2
             \ll_{D,y,\delta} HY^2L^{-D}\qquad(D>0).                    \tag{10}
\]
Here is the scale check for each term.

1. Use \(f=\Lambda\,1_{(Y,2Y]}\), \(g=\Lambda\,1_{[X-2Y,\,X+H-Y]}\), \(F=\widehat f,G=\widehat g\) with positive-exponential convention. The second interval contains every reflection for the target window. Its length is \(Y+H+O(1)\); \(K(N)=Y\) exactly. Parseval bounds both global masses by \(O(YL^2)\).
2. Take the arcs of §2 with \(Q=(\log Y)^B\), \(\Delta=(\log Y)^{B'}/Y\), with \(B'\) sufficiently large in terms of \(B,D\). Logs of \(X,Y\) are comparable. Siegel–Walfisz applies to \(f\) at its native scale; (4) applies to \(g\) near \(X\). Thus §2 gives \(O(HY^2L^{-D})\) for the squared major error.
3. At the native scale \(Y\), MRT Proposition 3.4(i),(ii) gives \(J_F\ll_{J,\delta}Y L^{-J}\) for any \(J\), \(H\ge Y^{8/33+\delta}\). Specifically, approximate \(\alpha\in m\) by \(a/q+\lambda\) with \(q\le Q,\ |\lambda|\le1/(qQ)\). If \(|\lambda|\ll Y^{-1/6-\varepsilon}\), intersecting with \(m\) excludes the central \(\Delta\)-arc and (i) bounds the mass. Otherwise (ii) bounds the whole interval about \(\lambda\). Choose \(\varepsilon>0\) smaller than the available power margin so that \(1/H\) fits both widths. The authors also identify the \(1/3\) range of (ii) with the classical treatment; using that weaker range gives the Perelli–Pintz balance. This input concerns the whole dyadic interval \((Y,2Y]\). Only this factor needs a local minor estimate. Equation (9) now gives \(O(HY^2L^{3-J/2})\); choose \(J\ge2D+8\). [MRT, Proposition 3.4, (62)–(63), and discussion following (63)](https://arxiv.org/pdf/1707.01315)
4. The pointwise proper-power cost from §3 is \(O(\sqrt X L^3)\), which is \(o(YL^{-A})\) for every \(A\), since \(y>1/2\). Squaring and summing preserves (10). Chebyshev now gives the restricted prime-only asymptotic with error \(O(YL^{-A})\) outside \(O(HL^{-A})\) exceptions.

**Strict thresholds.** For \(H=X^\theta\) with \(0<\theta<1\), one can choose \(\max(\theta,17/30)<y<\min(1,\theta/\nu)\) precisely when \(\theta>(17/30)\nu\). Small fixed margins accommodate the floors and \(\delta\). The old two inequalities were \(y>7/12\) and \(\theta>y/3\). Thus their infimum is \(7/36\), and the exact infimum after changing **only the large-prime zero-density input** is \(17/90\). Replacing the local minor-arc estimate as well gives \(68/495\). These are strict thresholds of sufficient parameter systems. No assertion at equality follows. Each restricted prime pair is an unrestricted representation, so (10) also proves existence without a summand restriction outside the same exceptional set.

**Full asymptotic.** When both unrestricted summands range up to \(N\), the lattice count is \(N+O(1)\) and the local minor-arc problem has native scale \(X\). In (8) with the full sum \(F=G\), the sufficient estimate is
\[
   \sup_{\alpha\in m}\int_{m\cap[\alpha-1/(2H),\,\alpha+1/(2H)]}
          \left|\sum_{j\le X+H}\Lambda(j)e(j\beta)\right|^2\,d\beta
                 \ll_D X L^{-D}.                                       \tag{11}
\]
Long-interval Siegel–Walfisz handles the full major arcs already. MRT Theorem 1.3(iv) gives the full per-target asymptotic for \(H\ge X^{8/33+\varepsilon}\), \(H\le X^{1-\varepsilon}\), with every power of log in the error and exceptional count. Dropping powers there costs \(O(\sqrt X L^3)\). The \(O(1)\) difference in lattice count costs \(O(\mathfrak S(N))\), negligible at this accuracy. Formula (10) controls mass of order \(Y\); the remaining summands supply a main term of order \(X\). A bound for (11), or an equivalent estimate, down to \(H=X^{17/90+\varepsilon}\) is missing. The full-count value of \(\theta_*\) from the proposed substitution is **undetermined**. For lengths \(H\ge X\), the conventional error \(O_A(N(\log N)^{-A})\) outside \(O_A(H(\log X)^{-A})\) exceptions follows from the global dyadic almost-all theorem. Only the range \(0<\theta<1\) requires a short-window input. [MRT, Theorem 1.3(iv) and §§3–8](https://arxiv.org/pdf/1707.01315)

## 5. Reproducible checks

The [Python lab](guth_maynard_short_lab.py) checks the branch inequalities by exact affine endpoint comparisons after multiplying by positive denominators. It checks the junctions, uniqueness, and products using rational arithmetic. Its census uses every integer start \(4\le X\le200{,}000\) at seven rational output exponents. The census window is closed at both ends as requested. An integer power comparison computes each floor. A carry-free packed integer square counts unrestricted ordered pairs; symmetry and the diagonal give unordered counts. The centered enumeration visits \(p\le q\) with \(q-p\le2\lfloor (p+q)^{17/30}\rfloor\). An independent reflected-summand count checks selected targets and every centered exception. [Exact results](results.json)

There are 99,999 distinct even targets from 4 through 200,000. Every one has an unrestricted prime pair. There are 86 centered exceptions at the exact radius \(N^{17/30}\); the first is 44 and the largest is 80,144. At 44 the radius has integer part 8, while \(13+31\) has distance 9 from the midpoint. The last grid window ends at 201,236. None of these finite observations proves or refutes a logarithmic exceptional-set asymptotic.

The [standalone Lean package](../../lean/GuthMaynardShort1Plus1/README.md) checks both density maxima on rational arguments, strict scale feasibility, Bessel for a finite orthonormal family, localized mass comparison, true-prime stripping, and both conditional exceptional-set deductions. Its density certificate retains the fixed-modulus family term of Huxley's estimate above \(5/6\). Its public conclusions quantify over fixed short-interval exponents and all positive integral log powers. Taking ceilings covers real log powers in the usual interpretation. Its explicit analytic inputs identify the additional estimates needed at the requested exponents. No RH/GRH input occurs.
