# AC1 · The post-saddle twists and target mean square for binary Goldbach

Write \(v=1/4-\delta_0/2\) and \(U=V=\lfloor N^v\rfloor\). On the regular high ridge the spectral estimates below save a power up to any fixed exponent **strictly below** \(v/3\) on ordinary RH, and \(v/2\) on ordinary RH plus cuspidal \(GL(2)\)-GRH. There is also a geometric proof of the latter window on **ordinary RH alone**. For \(\delta_0=1/32\) these frontiers are \(5/64\) and \(15/128\). The first two numbers are frontiers of specified upper bounds. No lower bound for a signed Goldbach error is implicit.

On a target interval of length comparable to \(Y\), both the full centered critical top block and the isolated high-speed ridge have RMS \(O_\epsilon(Y^{3/4+\epsilon})\) under **Dirichlet GRH** (and the centered top block also has RMS \(O_\epsilon(Y^{3/4+\epsilon})\) without full GRH conditional on a minor-arc fourth-moment / uniform \(\Theta<11/12\) zero-free half-plane hypothesis; unconditionally, the primal large sieve gives \(O_\epsilon(Y^{4/5+\epsilon})\) by Vaughan's classical minor-arc estimate, or \(O_\epsilon(Y^{19/24+\epsilon})\) via Maynard–Pandey–Radziwiłł). At the unit edge \(u\asymp\sqrt Y,\ g=d=t=|h|=1\), its RMS is \(O_\epsilon(Y^{1/2+\epsilon})\) unconditionally. An exceptional-count estimate leaves a pointwise hypothesis in the all-even, two-prime criterion in §7.

## 1. The physical variables

Use (1), (3)–(5), (7), (13), (15a), (15b), (18) of [AB1](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md). The actual multiplier is \(\alpha_u=\sum_{av'=u,\ a>U,v'>V}\mu(a)\Lambda(v')\); \(|\alpha_u|\le\log u\). The other endpoint is \(\Lambda(n)w(n/N)\), with \(w\) smooth, nonnegative, compactly supported inside \((3/8,5/8)\) and positive at \(1/2\). Take \(Q=\sqrt N\), \(q=gr\asymp D\), \(u=gb\asymp X\), \(d\mid g\), \(t=g/d\), \(L=N-n=tn'\), \(T=hn'\). The regular signed trace comes from
\[
 {1\over r}S(s,hn';r)\,e_r(-sdb)\,\xi(s/r),\qquad
 e_r(x)=e^{2\pi i x/r}.
\]
Include the exterior factor \(c_*\mu(d)t\alpha_u/u\) and the original test (M6). In the expanded sum \(k\mid r,\ k\mid |h|db\) with weight \(\mu(k)\). Thus only squarefree levels occur. Restoring all levels imposes \((hdb,r)=1\). For fixed \(k,g,d,h\), the exact multiplier restriction is \(m\mid u\), where \(m=gk/(k,|h|d)\). This corrects the proposed \(\sqrt{kU}\) denominator outside the unit packet. [Track M, (M5), (M6), (M18)–(M20)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

Put \(|s|\asymp S, |h|\asymp H, B=X/g\). Throughout, \(P\) in a bound denotes the dyadic size of the actual dimensionless speed. With \(y=D/(gr)\),
\[
 P(u,s)=|s|d u/D,\qquad \beta=2\pi P(u,s),\qquad
 Z=4\pi g\sqrt{|sT|}/D,\qquad Z^2/P(u,s)=16\pi^2 |h|L/(Db).       \tag{1}
\]
In particular the dyadic speed is \(dSX/D\) when \(X\) measures **u**. Keep \(g\le G=N^\rho\) with \(\rho\) small. Keep \(|s|db/Q>N^{\sigma_0}\), \(\sigma_0=1/256\) for the concrete example. For every auxiliary \(0<\xi_0\ll\sigma_0\), (M6) permits \(|h|\ll (b/Q)N^{\xi_0}\), with arbitrarily rapid error. This auxiliary exponent can be chosen *after* the desired outer epsilon, independently of the fixed exponent in \(G\). Thus, on \(Q/\log^4(2N)\ll D\ll Q\),
\[
 Z^2/P\ll N^{\xi_0} Q/D,\quad SH\ll P N^{\xi_0}/(gd),\quad
 P\gg N^{\sigma_0},\quad S\ll P N^{\xi_0}.                           \tag{2}
\]
Signs and dyadic partitions cost at most logarithms. In particular, \(S\asymp P\) holds on the unit edge, whereas \(P\) can exceed \(Q\) elsewhere. Sharp product cuts can be kept as intervals in the scalar when the other indices are fixed. Where independent coefficients in several sums are needed, use truncated Perron on the integer product with the endpoint moved to a half-integer. At polynomial height \(N^C\) this costs \(O(\log N)\) in total variation and gives separated unit-modulus twists of polynomial height. The error per integer is \(O(N^{-A})\) on the polynomially bounded ranges by choosing \(C\) after \(A\). A common sharp cut has not been assigned bounded smooth seminorms.

## 2. AC1.1 · Simultaneous post-saddle separation

Set \(w_0=(Z/\beta)^2\) and \(e=-1\) for the same-sign \(J\) kernel, \(e=+1\) for the opposite-sign \(K\) kernel. Write \(\tau=|\tau_f|\), \(\epsilon_s=\operatorname{sgn}s\). The actual saddle is \(A=\beta\sqrt{1+e w_0}\), \(y_*=2\tau/A\), with inverse coordinate
\[
 v(z)=\log(2\beta/Z)+\log(1+z/\beta)
     +F_e\big(w_0/(1+z/\beta)^2\big),\qquad
 F_e(x)=\log((1+\sqrt{1+e x})/2).                                    \tag{3}
\]
Here \(z=Z\cosh v-\beta\) or \(Z\sinh v-\beta\). On the common shell \(\tau\asymp P\), the large exponential is **exactly**
\[
 (d/g)^{-2i\epsilon_s\tau}u^{-2i\epsilon_s\tau}
 |s|^{-i\epsilon_s\tau} (|h|L/t)^{i\epsilon_s\tau}
 \exp(-2i\epsilon_s\tau F_e(w_0)).                                   \tag{4}
\]
Indeed \(2\beta/Z=(d/g)u\sqrt{|s|}/\sqrt{|h|L/t}\). The sign change conjugates the exponentials, including for a complex amplitude. The \(L\)-factor is \(N^{i\epsilon_s\tau}(1-n/N)^{i\epsilon_s\tau}\). At fixed height this is one multiplicative twist. As the spectrum ranges across the common shell its log-coordinate frequencies span order \(P\).

For any prescribed \(A_0\), the actual transform is a finite sum of separated saddle terms plus \(O_{A_0}(N^{-A_0})\) on the high slice. Each term after extracting the explicit powers in (4) has size \(O(P^{-1}\log^{O(1)}N)\) and has a compact log-Mellin representation in \(u/X,|s|/S,L/N\), and, when needed, \(|h|/H\). Its bandwidth in each variable is \(N^{O(\xi_0)}\) with rapidly negligible tails, for \(D\asymp Q\); logarithmic factors at the other smooth critical blocks are allowed. These claims concern the smooth transform. Divisor conditions retain their arithmetic meaning.

To prove the derivative assertion, (2) gives \(w_0\ll N^{-\sigma_0+\xi_0}Q/D\). Every positive-order mixed log derivative of \(w_0\) is a constant multiple of \(w_0\), since it is a monomial in the four positive variables. Analyticity and \(F_e(0)=0\) therefore give \(|\partial^I(2\tau F_e)|\ll_I \tau w_0\ll N^{\xi_0}Q/D\), including order zero. Differentiating the *exponential* costs at most \((1+N^{\xi_0}Q/D)^{|I|}\). The argument \(y_*\) and its fixed log derivatives are bounded on the common shell. The cutoff \(a(y_*)\) thus has polylogarithmic mixed seminorms. This includes the \(\widehat w(Nh/(ur))\) factor: all fixed scaled derivatives of a Schwartz function are bounded. On lower critical blocks the compact Fourier integral defining (M6) has the same polylogarithmic bounds by integration by parts, as proved in [AB1, §3](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md).

For higher terms use the Taylor argument of AB1 §4 in the inverse coordinate (3). At zero \(v^{(j)}(0)=\beta^{-j}f_{e,j}(w_0)\) for \(j\ge1\), with \(f_{e,j}\) analytic on a fixed neighborhood of the active range. Integrate the expansion of \(v'(z)\exp[-2i\epsilon_s\tau(v(z)-v(0)-z/A)]\) against the Schwartz transform of \(a\). The moments evaluate derivatives of \(a\) at \(2\tau/A\); terms at the negative argument vanish. On \(|z|\le\beta^{1/4}\) each higher phase monomial has size \(O(\beta^{1-j}|z|^j)\) for \(j\ge2\), and the complement has arbitrary power decay. An error \(O_M(P^{-M})\) requires a Taylor order depending on \(M\); choose \(M\) after \(A_0,\sigma_0\) and the polynomial number/mass of the remaining terms. One fixed order does not give all inverse powers. Every retained coefficient obeys the same derivative accounting as the leading \(-\pi a(y_*)/A\) or \(2a(y_*)/A\).

Extend the normalized dyadic weights compactly in the log variables. Repeated integration by parts gives a common, spectrum-uniform majorant \(\ll_j P^{-1}\log^{O_j(1)}N\prod_i(1+|\nu_i|/C)^{-j}\), \(C=1+N^{\xi_0}Q/D\) (equivalently absorb the fixed log powers into an auxiliary buffer). Its integral costs \(P^{-1}N^{O(\xi_0)+o(1)}\). Taking a slightly larger power cutoff gives any desired tail. The compact normalized \(L\)-twist in (4) can be handled in a second-index large sieve at a **square-root cost** \(P^{1/2}N^\epsilon\): its Fourier kernel is a translate of a fixed Schwartz function by \(\epsilon_s\tau\). Cauchy in the transform variable with its bounded \(L^2\) norm, followed by the common-coefficient sieve at each frequency on an interval of length \(O(P N^\epsilon)\), gives this factor. The sieve acts on the entire padded shell. The sharp, index-dependent ridge window can then be restored by AB1's rapid off-window estimate.

## 3. AC1.2 · Spectral estimates, including bad primes and the continuous spectrum

Use Fourier coefficients at infinity in the Deshouillers–Iwaniec convention, absorbing the spectral measure in the norms. For an index polynomial supported at values \(m\asymp M\), the squared large sieve is \((P^2+M N^\epsilon/k)\|c\|_2^2\). The continuous coefficients here include their built-in \(m^{i\tau_f}\). The estimate holds for an orthonormal basis and does not require oldforms to diagonalize a bad Hecke operator. [Pascadi, Proposition E, (3.26) and Lemma H](https://arxiv.org/html/2404.04239v3#S3)

**(i) Ordinary RH.** On any block with \(P\le N^{v/3}\), the sum over every \(k\) and all active physical indices at this speed is
\[
                  \ll_\epsilon N^{1+\epsilon}P^{3/2}/\sqrt U.          \tag{5}
\]
At fixed \(s\) organize \(h\asymp H\) **before** the long-index sieve. Put \(l=(k,|h|d),\ l_1=l/(l,d)\). The \(u\)-scalar from AB1 (5) is at most \(N^\epsilon\sqrt{l/(gkU)}\) on RH, with the single extracted \(u\)-twist and the extra Mellin powers; it is independent of the free quotient of \(h\). An \(h\)-dyad may be extended to the rectangular active range in (2) at rapid cost. The remaining second-index coefficient at \(|T|=|h|n'\) is a divisor convolution supported at size \(HN/t\). Its squared norm is \(\ll N^\epsilon (H/l_1)(N/t)\) by divisor Cauchy, as \(l_1\mid h\), with an empty sum if \(l_1>2H\). The extracted twist in \(h,n'\) is one power of \(|T|\).

The first-index singleton norm is \(\ll P N^\epsilon\) by (2), and \(P^2\ll HN/(tk)\), since \(k\le Q/g\). Multiply the long-index norm by \(P^{1/2}\) for its twist, by \(P^{-1}\) for the transform, by the scalar and by the lift \(t\). This gives, per \(s,k,l\),
\[
 \ll_\epsilon {N^{1+\epsilon}\sqrt P\,H\sqrt{(l,d)}\over k\sqrt{gU}}.
\]
Sum over \(l\mid k\), over \(s\) by its length, and use (2). The remaining weights are bounded by \(k^{-1}g^{-3/2}d^{-1/2}\) times \(N^\epsilon\); their sum costs \(N^\epsilon\). This proves (5) for both families and the continuous spectrum. It also explains why summing the individual \(h\)-sieves by absolute values would give an inferior frontier on long multiplier blocks.

**(ii) Cuspidal GRH and the short sum.** For a primitive cuspidal Maaß newform \(f\) of level \(M\mid k\), Mellin inversion of a smooth dyadic cutoff gives
\[
 \sum_{m}\lambda_f(m)m^{i\omega}\psi(m/S)
       \ll_\epsilon S^{1/2}N^\epsilon                                   \tag{6}
\]
uniformly for polynomial level, height and twist. Shift to \(\Re z=1/2+\epsilon'\). The standard newform \(L\)-function is entire. On GRH, \(|L(z,f)|\ll_\epsilon C(z,f)^\epsilon\) there, for the analytic conductor \(C\). One proof chooses a zero-free logarithm centered at \(2+i\Im z\): on an inner disc of fixed small radius the Euler product bounds the logarithm by a constant; Borel–Carathéodory on a slightly larger zero-free disc bounds its modulus by \(O_{\epsilon'}(\log C)\) using the polynomial convexity bound. Three circles at a fixed intermediate radius give \(O_{\epsilon'}((\log C)^{1-c_{\epsilon'}})\). Choose the internal exponents after the polynomial ranges. This argument also allows further unit-modulus Perron twists. [Iwaniec–Sarnak, analytic conductor and conditional bounds](https://publications.ias.edu/sites/default/files/Perspectives%20on%20the%20Analytic%20Theory%20of%20L-functions.pdf)

Embed each level-\(M\) newform with level-\(k\) norm one. Its oldspace has an orthonormal basis of linear combinations of \(f(\ell z)\), \(\ell\mid k/M\), with coefficients \(O_\epsilon(k^\epsilon)\). Each lift has coefficient \(\sqrt\ell\,\rho_f(1)\mathbf1_{\ell\mid s}\lambda_f(s/\ell)\). Hence (6) gives \(\sqrt\ell(S/\ell)^{1/2}=\sqrt S\) on a nonempty shifted sum. This uses the full newform Euler product, including its degree-at-most-one factors at the ramified primes. [Kıral–Young, §3.5, (3.29)–(3.31)](https://ems.press/content/serial-article-files/32518)

For clarity, the following calculation handles a **long** \(h\)-dyad. On all blocks \(P\le N^{v/2}\) it gives
\[
                    \ll_\epsilon N^{1+\epsilon} P/\sqrt U              \tag{7}
\]
after the level sum. After fixing signs, use positive absolute index values throughout the Hecke identities. At the second coefficient fix a shift \(\ell\mid k/M\). Write \(a=(\ell,h), b_0=\ell/a, h=ah', n'=b_0 n_1\), with \((h',b_0)=1\). Terms with \(b_0\nmid n'\) vanish. The Hecke identity inverted on the good primes gives
\[
 \lambda_f(h'n_1)=\sum_{e\mid(h',n_1),\ (e,M)=1}
       \mu(e)\lambda_f(h'/e)\lambda_f(n_1/e).
\]
At primes dividing \(M\) the local coefficients are completely multiplicative. Set \(h=a e j\), \(n'=b_0 e m'\), \(r_0=l_1/(l_1,ae)\). The condition defining \(l\) makes \(j\) a multiple of \(r_0\); all further restrictions on \(j\) exclude primes from fixed divisors of \(k\) or give an empty block. For example \(k/l\) must be coprime to \(hd\), and \(h'\) must be coprime to \(b_0\). The twist at \(T\) factors into unit powers of \(j,m'\) and a constant. On this \(j\)-sum the bound (6) is
\[
 \ll N^\epsilon \sqrt{H/(ae r_0)}\,r_{0,\mathrm{good}}^\theta,
 \qquad r_{0,\mathrm{good}}=r_0/(r_0,M),\quad \theta=7/64.
\]
Indeed \(r_0\) is squarefree. Restriction to \(j=r_0 j'\) multiplies the \(L\)-series for \(j'\) at \(p\mid r_0\) by \(\lambda_f(p)-\mathbf1_{p\nmid M}p^{-z}\); at ramified primes use \(|\lambda_f(p)|\le p^{-1/2}\). Coprimality exclusions cost \(N^\epsilon\) by the finite Euler product since \(\theta<1/2\). [Kıral–Young, §12.1 and (3.31)](https://ems.press/content/serial-article-files/32518)

In Cauchy over newforms of level \(M\), the product of the two conversions from level-\(k\) normalization costs \(\ll N^\epsilon M/k\) by the subgroup index. The level-\(M\) singleton norm at 1 costs \(P N^\epsilon\). The long-index polynomial now has length \(L'=N/(t b_0 e)\) and squared norm \(\ll L'N^\epsilon\). We have \(P^2\ll L'/M\): indeed \(M b_0\le k\le Q/g\), \(e\ll H\ll P N^{\xi_0}\), and \(P^3 N^{\xi_0}\ll\sqrt N\) here. Apply Lemma H with the \(\sqrt P\) twist cost. Multiplying the two norms, (6), the \(j\)-bound, \(\sqrt\ell\), the scalar, \(t/P\) and the volume conversion gives
\[
 {N^{1+\epsilon}\sqrt{PSH}\over k\sqrt{gU}}\,
 \sqrt{M/k}\,
 {\sqrt l\ r_{0,\mathrm{good}}^\theta\over
              \sqrt{b_0}\, e^{3/2}\sqrt{r_0}}.                         \tag{8}
\]
The last two factors together are \(\ll \sqrt d/e\). Indeed \(l/r_0=(l,d)(l_1,ae)\), \((l_1,ae)\le (l_1,a)e\), and \((l_1,a)\) and \(r_{0,\mathrm{good}}\) are coprime divisors of \(k/M\), the latter because \(k\) is squarefree. Use \(2\theta\le1\). The \(e\)-sum is harmonic. All shifts, oldclasses, level divisors and gcd classes cost \(N^\epsilon\) at fixed \(k\). From (2), (8) summed in these indices costs \(N^{1+\epsilon}P/(kg\sqrt U)\); the \(k,g,d\)-sums are harmless. In these applications all residual cutoff coefficients have the common envelope of §2, so Cauchy and the large sieve see the same second-index polynomial at each fixed continuous separation variable.

**The continuous spectrum has a pole.** Already at level one the coefficients are proportional to \(\tau_{iT}(s)=\sum_{ab=s}(a/b)^{iT}\). After one saddle twist their Dirichlet series is \(\zeta(z)\zeta(z+2iT)\). The first pole contributes \(S\widehat\psi(1)\zeta(1+2iT)\), even on RH. For \(T\asymp S\) and a fixed cutoff of positive integral the other pole is rapidly suppressed by \(\widehat\psi(1-2iT)\); the remaining contour is \(O(S^{1/2+\epsilon})\) on RH. Thus a uniform version of (6) for Eisenstein coefficients would be false. The continuous contribution to (7) follows differently. Squarefree level and trivial nebentypus allow only the level-one primitive inducing pair, since its two conductors coincide and their product divides \(k\). Its normalized level-\(k\) shifts have coefficients \(\ll N^\epsilon k^{-1/2}\sqrt\ell\,\mathbf1_{\ell\mid s}\tau(s/\ell)\) on the shell, up to \(k^\epsilon\) change-of-basis factors. For an explicit check, Young (8.5) in the squarefree trivial case has ambient factor \(k^{-1/2}\) in modulus, an Euler quotient bounded by \(\prod_{p\mid k}(1-1/p)^{-1}\), and a double divisor sum with coefficients of modulus at most one. Each cusp has one inducing pair at its divisor. Here the level-one first coefficient costs \(O(1/|\zeta(1+2iT)|)\ll N^\epsilon\); the level norm changes by the square root of the index. Consequently the squared singleton mass over the shell is \(\ll P N^\epsilon (s,k)/k\ll P N^\epsilon\), using its Lebesgue measure and divisor counts. Use (i) with this singleton norm \(\sqrt P\) in place of \(P\). This proves (7) also for the continuous spectrum without discarding a residue. [Young, Proposition 4.1, §§8.3–8.5 and 10](https://arxiv.org/pdf/1710.03624)

## 4. The level hybrid and a second proof on ordinary RH

**Unit edge.** Take \(D\asymp X\asymp Q,\ g=d=t=|h|=1\). Let \(p=\log_N P\), \(z=\log_N k\), ignoring constant dyadic factors. Write \(a=3p/2\) for (5) and \(a=p\) for (6) with the continuous estimate above. *Before* absorbing the height floor, the per-level spectral power is
\[
 E_{\rm sp}=\tfrac12-\tfrac v2-\tfrac z2+a+
                       \tfrac12\max(2p,1-z).                           \tag{9}
\]
Here the long norm is \(\sqrt{(P^2+N/k)N}\). The first norm is \(SP\) by singleton Cauchy in (i), or \(\sqrt S P\) in (ii) by the oldform estimate and Lemma H at index 1 (the normalized newform itself is one possible vector in its oldclass). The continuous bound \(S\sqrt P\ll\sqrt S P\) suffices at this edge. Both use \(P^{-1}\sqrt P/\sqrt{kU}\). The high-level geometric bound in AB1 §5 line 200 was **per fixed** \(s,u,k\). To sum a dyad, use the following calculation instead.

For fixed \(r\asymp Q\) with \(k\mid r\), form \(A_s=\sum_{k\mid u}(\alpha_u/u)W(u,r)e_r(-su)\). Here \(|W|\ll1\); the factor \(\xi(s/r)\) stays outside. Finite Parseval in \(s\bmod r\) gives \(\sum_{s(r)}|A_s|^2\ll N^\epsilon/k\): each residue contains \(O(1)\) multipliers in the dyad, and the sum of squared weights is \(\ll N^\epsilon/(Qk)\). Parseval again shows that the squared norm of the projected coefficients seen at the units \(\bar v/r\) is \(\ll N^\epsilon/(rk)\). There are at most two representatives of a residue in the support of \(\xi\). An interval in \(s\) or a bounded dyadic weight costs a constant. A sharp cut in \(su\) costs logarithms by the separated Perron twists of §1, which leave the two Parseval bounds intact. The sum of \(1/r\) on \(k\mid r\asymp Q\) is \(\ll1/k\) on a nonempty packet. The additive large sieve on the prime endpoint now gives **\(N^{1+\epsilon}/k\) per level**, for the entire selected dyad. On \(K\le k<2K\), apply Cauchy over the divisors of the *same* \(r\) before taking the coefficient norm: their number is \(N^\epsilon\), and \(\sum_{k\asymp K}1/k^2\ll 1/K\). This gives **\(N^{1+\epsilon}/\sqrt K\) for the whole level block**. [Montgomery–Vaughan, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

The exact hybrid of this unconditional estimate and (9) is therefore
\[
 E_{\rm one}=\min(1-z,E_{\rm sp}),\qquad
 E_{\rm band}=\min(1-z/2,E_{\rm sp}+z).                               \tag{10}
\]
For \(2p\le1-z\), \(E_{\rm sp}=1-v/2-z+a\); above the crease it is \(1/2-v/2-z/2+a+p\). In the first region a fixed cuspidal-GRH level saves whenever \(p<z+v/2\). At all \(0\le p,z\le1/2\), maximizing either hybrid over \(z\) gives \(\min(1,1-v/2+a)\), attained at \(z=0\). Indeed, if \(a<v/2\) then \(2p<1/4\le1-z\); otherwise the geometric branch is at most 1 and level one attains it. In the length-dominated region the smallest splitting exponent to make the whole high-level bound as small as the low-level bound is \(\max(0,v-2a)\), by equating \(1-z/2\) and \(1-v/2+a\). Thus a large-level saving at *all* speeds on the unit edge does not increase the uniform frontier. At fixed \(\delta_0=1/32\), \(p=9/128\) in (5) gives exponent \(253/256\); \(p=7/64\) in (7) gives \(127/128\). For any fixed \(\eta>0\), \(\delta_0<4\eta\) permits \(p=1/8-\eta\) under (7). Equality at a frontier only gives exponent one. The level-one powers in (9) do not measure an intrinsic maximum for the underlying signed sum.

**Geometric recombination at general speed.** In fact, on ordinary RH a fixed level, summed over all other active variables in a speed dyad, satisfies
\[
 |R_k(P)|\ll_\epsilon {N^{1+\epsilon} P\over k\sqrt U}
                                (1+P/Q)^{1/2}.                         \tag{11}
\]
Taking the trivial scalar bound as well removes the alias loss against the RH envelope when \(P>Q\), as shown below. Consequently the fixed-level window is \(P\lesssim k N^{v/2-\eta'}\) for a saving of \(\eta'>0\), and the sum over all levels saves up to \(P\lesssim N^{v/2-\eta'}\). This includes the long \(h\)-ranges. On an arbitrary multiplier block translate speeds to lengths by \(S=PD/(dX)\) up to constants. For the literal \(1/8-\eta\) formulation take \(\eta'=\eta-\delta_0/4>0\). The following proof keeps nonunits even *within* each expanded trace level.

On the geometric side of a regular high packet we can replace its padded ridge by the entire inverse trace up to a rapid error by AB1 §§4–5, in either direction. Put the smooth \(n'\)-dependence of (M6) into common Mellin coefficients as in AB1 §3 (on the top block it is absent). At fixed \(r,s,h,k\), call the remaining signed \(u\)-sum \(A_{s,h}(r)\), including \(e_r(-sdb)\), the bounded completion weight, and the multiplier restriction (4) of AB1. In one log-\(u\) variable this linear oscillation has Mellin \(L^1\) norm \(O(\sqrt P)\) by Plancherel with weight \(1+(\nu/P)^2\); the slowly varying factors have bounded or polylogarithmic derivatives. A sharp arithmetic interval in \(u\) is allowed in AB1 (5). Ordinary RH gives
\[
 |A_{s,h}(r)|^2\ll N^\epsilon P\,(k,hd)/(gkU).                       \tag{12}
\]
The geometric completion is now a Fourier series over the residues \(v\) in \(S(s,hn';r)\). For \(l=(h,r),\ r=l r_1,\ h=l h_1\), fix \(a=h_1\bar v\pmod {r_1}\). In lifting \(v\) to modulus \(r\), impose unit conditions by inclusion-exclusion. A divisor \(j\mid l\) coprime to \(r_1\) contributes when \(m_0=l/j\mid s\); summing the \(m_0\) lifts gives \(\mu(j)m_0 e_{r_1}((s/m_0)h_1\bar a\bar j)\). The other exponential is \(e_{r_1}(an')\). This identity also holds at \(r_1=1\) with its single residue. In particular one may not invert \(h\bmod r\) at a fixed trace level.

At fixed \(l,j\) put \(s=m_0s_1\). The coefficient \(D_{r_1,a}\) of \(e_{r_1}(an')\) is a sum of the \(A_{s,h}(lr_1)\) times the phase at \(s_1h_1\bar a\bar j\), divided by \(jr_1\), up to the sign \(\mu(j)\). Enlarge the inverse-unit sum in its squared norm to all residues after the permutation. Each integer product \(s_1 h_1\) has \(N^\epsilon\) factorizations; each residue has \(O(1+SHj/(l^2r_1))\) such integer values. Finite Parseval and Cauchy yield, on summing in \(r_1\),
\[
 \|D^{l,j}\|_2^2\ll {N^\epsilon P S H\over gUk^2}
       (1+P/Q)\,{(k,l)(k,ld)\over j l^2}.                            \tag{13}
\]
Here \(\sum_{h_1\asymp H/l}(k,ldh_1)\ll N^\epsilon(k,ld)H/l\) by summing divisors on a nonempty dyad. The \(s_1\)-length is \(O(Sj/l)\). The allowed \(r_1\asymp D/(gl)\) are multiples of \(k/(k,l)\), so their reciprocal sum is \(\ll(k,l)/k\). Equation (2) bounds the product-alias factor by \((1+P/Q)N^\epsilon\), also at a polylogarithmically smaller \(D\).

The long squared norm over the reduced \(a/r_1\) is \(\ll (N/t)^2 N^\epsilon\) by the additive large sieve since \(r_1^2\ll N/t\). Restore the lift \(t\). Use \(\sqrt{(k,l)(k,ld)}\le (k,l)\sqrt d\) and \(\sum_{l\le 2H}(k,l)l^{-1}\sum_{j\mid l}j^{-1/2}\ll N^\epsilon\). Inserting \(SH\ll P N^{\xi_0}/(gd)\) leaves \(N^{1+\epsilon}P/(gk\sqrt U)\) times the alias factor in (11). The remaining \(d,g\) sum costs \(N^\epsilon\), proving (11). For a nonempty multiplier interval the trivial bound is \(N^\epsilon/m\). Its square is at most \(N^\epsilon/m\), whereas (12) is \(N^\epsilon P/(mU)\). Taking the better estimate throughout (13) gives the general per-level bound
\[
 {N^{1+\epsilon}\over k}\sqrt P\,\min(1,\sqrt{P/U})\sqrt{1+P/Q}
       \ll {N^{1+\epsilon}P\over k\sqrt U}.                           \tag{13a}
\]
For \(P>Q\), the trivial scalar yields \(P/\sqrt Q\), and \(U\le Q\); below \(Q\) use (11). The global gain follows by harmonic summation of **per-level** bounds. No Hecke hypothesis enters this proof.

At the unit edge \(l=j=1\); the level-divisor Cauchy for (10) applies to (13) as well. Adding (11) to the available bounds improves the per-level and dyadic envelopes there to \(1-z+\min(0,p-v/2)\) and \(1-z/2+\min(0,p-v/2)\) respectively. Their worst level is again one. For general \(h\) the reduced denominator \(r_1\) can repeat across different lifts; the unit-edge dyadic gain has not been used in the general-level sum. Upper bounds on a dyadic piece are uniform for a subinterval or a bounded smooth dyadic weight as specified in the proofs. All of them apply to the signed geometric/spectral matching with the true Vaughan weights.

## 5. AC1.3 · Sampling the centered top block

Write \(Y=X_0,\ Q_Y=\sqrt Y\) and let \(\mathcal I\) be the even integers in \([7Y/8,9Y/8]\); its cardinality is \(\asymp Y\). For the fixed-scale experiment freeze \(Q=Q_Y\), both endpoint weights, the normalization, and all cutoffs at \(Y\). Choose the endpoint support in \([7/16,9/16]\) for this experiment. Then \(|m+n-N|<Y/4\) on the contributing support for all these targets; (A1) is exact on \(J=[Q/2,Q]\) for the fixed-scale delta kernel. The original moving-scale top block instead uses AB1's support hypothesis at each target. The two are different sums. Uniform transfer for the estimates is justified below.

At the frozen scale the centered coefficient of \(e_q(-Na)\), \((a,q)=1\), is
\[
 c_{q,a}={c_* h_+(q/Q)\over Y}
       \left[S_{\Lambda,w}(a/q)^2-
          \left({\mu(q)Y\int w\over\varphi(q)}\right)^2\right].       \tag{14}
\]
The square is an ordinary square. The residue phase has unit modulus, but the fractions are generally **not orthogonal on the target interval**. The exact normalized second moment is the Gram form \(\sum_{x,y}c_x\bar c_y K_{\mathcal I}(y-x)\), where \(K_{\mathcal I}(h)=|\mathcal I|^{-1}\sum_{N\in\mathcal I}e(Nh)\); this includes collisions modulo \(1/2\). Enlarging to all integers in the interval before applying the dual large sieve gives
\[
 \operatorname{RMS}_{\mathcal I}^2\big(\sum_x c_x e(-Nx)\big)
        \ll (Y+Q^2)|\mathcal I|^{-1}\sum_x |c_x|^2
        \ll \sum_x |c_x|^2.                                           \tag{15}
\]
The separation of the distinct reduced fractions is \(\gg Q^{-2}\). The sampled fourth moment is the missing analytic input:
\[
 \sum_{q\in J}\sum_{a(q)}^* |S_{\Lambda,w}(a/q)|^4\ll_\epsilon
 Y^{7/2+\epsilon},\qquad \sum_{q,a}|c_{q,a}|^2\ll_\epsilon Y^{3/2+\epsilon}.
                                                                         \tag{16}
\]
The normalized pole alone has squared coefficient norm \(\ll Y^{1+\epsilon}\) because \(q\asymp Q\). All constants in these RMS bounds may depend on the fixed windows. [Montgomery–Vaughan, Theorem 1 and duality](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

Here are two independent routes to (16).

1. Under GRH for **Dirichlet** \(L\)-functions, a smoothed prime-power sum at a reduced \(a/q\) is \(\ll Y^\epsilon(Y/q+\sqrt{Yq})\). Separate prime powers sharing a prime with \(q\) at cost \(O(\log q\log Y)\). Expand the additive character on the units in multiplicative characters. The principal Gauss sum is \(\mu(q)\); the other Gauss sums have total absolute value \(\le \varphi(q)\sqrt q\) by character orthogonality and Cauchy. Each nonprincipal prime sum costs \(O_\epsilon(Y^{1/2+\epsilon})\) by the smoothed explicit formula, including imprimitive Euler-factor deletions. Thus the supremum is \(O(Y^{3/4+\epsilon})\). The primal additive large sieve gives \(\sum |S_{\Lambda,w}|^2\ll Y^{2+\epsilon}\); multiply by the squared supremum. With a general Type II polynomial at the left endpoint, its coefficient at \(m\) is \(\ll Y^\epsilon\) by divisor counting, so its sampled second moment has the same bound. [Maynard–Pandey–Radziwiłł, introduction, exact rational GRH estimate](https://arxiv.org/html/2608.14777v1#S1)
2. Conditional on a **minor-arc fourth-moment / quasi-RH hypothesis (\(\Theta<11/12\))** without full GRH: Li–Liu Theorem 1 gives \(\int_{\mathfrak m(Y^\kappa)}|S_{W,\mathrm{primes}}|^4\ll Y^{5/2}\log^{100}Y\) for their auxiliary weight \(W=1\) on \([1/8,7/8]\) and some \(4/9<\kappa<9/20\), assuming a uniform zero-free half-plane with boundary \(\Theta<11/12\) for Dirichlet \(L\)-functions. We treat \(\Theta<11/12\) (and the resulting sampled fourth moment) strictly as an explicit conditional hypothesis rather than assuming external unrefereed zero-free half-plane claims; neither analytic theorem is a dependency in the Lean package. To pass from such a minor-arc fourth moment to our weight, convolve \(S_{W,\mathrm{primes}}\) with \(K(\beta)=\sum_j w(j/Y)e(j\beta)\). Poisson gives \(|K(\beta)|\ll_B Y(1+Y\|\beta\|)^{-B}\) and \(\|K\|_1\ll1\). At a sampled fraction \(x\), Jensen/Hölder bounds the fourth power by \(O(1)\int |K(x-\alpha)|\,|S_W(\alpha)|^4d\alpha\). On the minor arcs, \(\sum_x |K(x-\alpha)|\ll Y\) by spacing. On every major arc of denominator \(b\le Y^\kappa\), the distance to every sample is at least \(1/(qb)-Y^{\kappa-1}/b\gg Y^{-1/2-\kappa}\). The rapidly decaying kernel absorbs all polynomial costs there. Finally the proper prime powers contribute \(O(Y^{1/2+\epsilon})\) pointwise, hence \(O(Y^{3+\epsilon})\) to the sampled fourth moment. This proves (16) conditionally by sampling a *minor-arc* fourth-moment theorem; integrating the unrestricted global fourth moment would include the major peaks. [Li–Liu, (1) and its weight and arc hypotheses](https://arxiv.org/html/2610.26756v1#S1)

For the full mixed coefficient asked for in the question, the left Type II polynomial at \(a/q\) in (14) equals \(S_{\Lambda,w}(a/q)+O_A(Y^{-A})\) at the top block with these cutoffs. The short Vaughan term is outside the support. For the other two pieces each multiplier is \(u\le UV\ll QY^{-\delta_0}\). A free integer sum with phase \(e_q(auz)\) has Poisson frequencies at distance at least \(1/q\) from that rational since \(q\nmid u\), and length \(\asymp Y/u\); integration by parts kills the full sum including its log weight. Summing all the multipliers is harmless. Thus (16) also gives the \(O(Y^{3/2+\epsilon})\) squared norm of \(h_+ S_{II}S_\Lambda/Y\). This argument uses **all** Type II multipliers; an arbitrarily selected completion slice has a different norm.

For the original centered block, bounded \(c_*(N)\) is harmless outside the sum. The smooth endpoint and modulus weights varying with \(N/Y\) separate by ordinary Fourier inversion with an integrable majorant for every fixed derivative in the exponent-independent variables. Concretely transform \(\chi(z) w(x/z)\) in \(\log z\), for \(z=N/Y\) in a padded compact interval. The resulting functions of \(x\) have compact support inside the plateau of \(W\) and their fixed seminorms decay arbitrarily rapidly in the transform parameter. The modulus weight on the closed top block extends smoothly by zero at its endpoints. Apply Minkowski and (15)–(16) to each common coefficient sequence. This handles the moving weights without asserting a small pointwise error on replacing \(w(m/N)\) by \(w(m/Y)\). Dyadically covering any fixed comparable target interval, including \((Y,2Y]\), gives the same exponents. For moving weights use local comparable scales; for a frozen exact top-kernel identity retain its stated support condition.

Unconditionally (without GRH or a \(\Theta<11/12\) fourth-moment hypothesis), Vaughan's classical minor-arc bound \(|S_\Lambda(a/q)|\ll Y^{4/5}\log^4 Y\) at \(q\asymp\sqrt Y\) combined with the primal sieve gives RMS exponent \(4/5\), while the unconditional pointwise prime bound of Maynard–Pandey–Radziwiłł gives exponent \(19/24\) on these samples, not \(3/4\). To apply their rational approximation statement to a partial sum of length \(x\asymp Y\) even when \(q>\sqrt x\), take a Dirichlet approximant \(b/c\) with \(c\le\sqrt x\). If the fractions differ, \(cx|a/q-b/c|\ge x/q\asymp\sqrt Y\); if they coincide, \(c\asymp\sqrt Y\). Partial summation then applies to the smooth endpoint. Neither the elementary second moment nor (16) proves exponent \(1/2\) for the full centered block, or a matching lower bound. [Maynard–Pandey–Radziwiłł, Theorem 1.1](https://arxiv.org/html/2608.14777v1#S1)

## 6. The isolated ridge needs its own coefficients

There are two useful projections. The **speed projection** keeps AB1's high slice and \(P(u,s)>N^{p_*}\). Take \(p_*=7/64\) for the finite certificate or \(p_*=1/8-\eta\) with the parameter choice in §4. The **length projection** keeps an interval of \(|s|\), for example \([Y^{p_*},Q_Y]\) at fixed scale, as well as AB1's lower cut. Each projection restores all \(k\) and includes only \(g\le G\). The speed projection equals the formal upper ridge in §7. Assume \(\rho+\sigma_0<1/4\), \(0<p_*<1/4\), and for the length projection \(\rho<1/6\). Both give
\[
         \operatorname{RMS}_{\mathcal I} R_{\rm top}
                         \ll_\epsilon Y^{3/4+\epsilon}
                         \qquad(\text{Dirichlet GRH}).                 \tag{17}
\]
For the speed projection this includes the original moving parameters. For the length projection the interval in \(s\) is fixed on the target block; all other smooth weights may move. In particular it covers the frozen experiment authorized in the question. For both projections AB1's per-tuple rapid complement lets us work in physical space; it does not identify either projection with the Fourier coefficients of the whole centered block. There is no pole subtraction in \(R_{\rm top}\).

### Speed projection

Restore all \(s\), including zero, before subtracting the excluded frequencies. Since \(g\le G\ll Q\), \(r\ge2\) and the coprime \(h\)-class excludes zero automatically. The complete Fourier inversion and (M5)–(M6) recover the original physical Type II term restricted to \((u,q)\le G\). Its left polynomial at the reduced fraction \(a/q\) is
\[
 A_q(a)=\sum_{u,z:\,(u,q)\le G}\alpha_u w(uz/Y)e_q(auz).
\]
We claim \(\sum_{q\asymp Q}\sum_a^* |A_q(a)|^2\ll Y^{2+\epsilon}\). Fix \(g=(u,q)\) and open \(((u/g),(q/g))=1\) with a Möbius divisor \(b\), giving \(u=g b v'\), \(q=g b r'\). Cauchy over the divisor pairs of each \(q\) costs \(Y^\epsilon\). For each \(g,b\), reducing \(a\) to \(r'\) has at most \(gb\) lifts. The polynomial at \(a/r'\) now has index \(v'z\ll Y/(gb)\) with coefficients \(O(Y^\epsilon)\) by the divisor bound. Its total squared norm after the primal sieve and lifts is at most
\[
  Y^\epsilon gb\left({Y\over gb}+{Q^2\over (gb)^2}\right){Y\over gb}
   \ll {Y^{2+\epsilon}\over gb}.
\]
Sum harmonically in \(g,b\). Multiplying these common coefficients by \(S_{\Lambda,w}/Y\) and using the Dirichlet-GRH supremum of §5 gives (17) for the restored component. The unconditional \(19/24\) supremum instead gives RMS \(O(Y^{19/24+\epsilon})\) for the speed projection. The sampled fourth moment of \(S_\Lambda\) does not by itself give a fourth moment for this gcd-restricted left polynomial.

For the subtractions, write \(a=h\bar v\pmod r\) after restoring the level mask, so \(a\) is a unit. Detect \(t\mid N-n\) by additive orthogonality. The lift \(t\) cancels its denominator and the target and prime phases now have frequency
\[
                  x=(a+br)/(tr),\qquad b\bmod t.                      \tag{18}
\]
For a fixed \(t\), a given reduced fraction occurs at most \(\tau(t)\) times as \(r,a,b\) vary: its original denominator is its reduced denominator times a divisor of \(t\), then the lift is determined. All reduced denominators are \(\le t r\ll Q\).

* At \(s=0\), the remaining \(h\)-sum before the unit Ramanujan sum is \(O(Y^\epsilon)\) by AB1 (16). In detail, Möbius inversion and Poisson give a sum over \(b\mid r\) of \(1/(b\lambda_0)\sum_j F(j/(b\lambda_0))\), \(\lambda_0=Y/(ur)\), with \(F\) smooth and supported in a compact subinterval of \((0,1)\). Each summand is bounded, also after any fixed number of scaled differentiations of the smooth external parameters. The resulting coefficients at (18), *before the prime endpoint*, are \(\ll Y^\epsilon/(gr)\), by summing \(|\alpha_u|/u\) at \(g\mid u\) on a dyad. Since \(gr\asymp Q\), applying the primal sieve on the endpoint and (15) gives RMS \(O(Y^{1/2+\epsilon})\) per \(g,d\). Summing costs at most \(Y^{\rho+\epsilon}\).
* For the excluded nonzero frequencies, fix \(s,h,g,d\) on a multiplier dyad. The same coefficient bound \(Y^\epsilon/(gr)\) holds by taking the \(u\)-sum absolutely. There are \(O(Y^{p_*+\epsilon}/(gd))\) choices per pair of frequency dyads for a speed cut, by (2). The AB1 lower cut gives \(O(Y^{\sigma_0+\epsilon}/d)\), before summing \(g\le G\). Take the union using inclusion-exclusion or disjoint intervals. Together the subtractions cost \(O(Y^{1/2+\max(p_*,\sigma_0+\rho)+\epsilon})\) in RMS. This is below the exponent in (17).

For the moving weights, separate the scale as in §5 *before* applying a target sieve. The sharp cuts \(a>U_N,v'>V_N\) in \(\alpha\), \(g\le G_N\), and the excluded product cuts can use the half-integer Perron formula of §1, with the rounded threshold depending on the target. Its external factor has uniformly bounded modulus on the finite contour (take real part \(1/\log(2Y)\)). The independent coefficient factors are unit twists up to bounded positive weights. They preserve the divisor bound for the restored polynomial and the absolute \(u\)-bound for the subtractions. In the latter reinsert a common rectangular restriction \(SH\) given by the *largest* threshold on the target interval before the Perron separation. Thus its cardinality estimate survives. The harmless \(h\)-truncation can use a uniform enlarged dyadic cutoff; restore its rapid complement for complete Fourier inversion. This proof also covers AB1's original ridge with only its lower speed cut. Across the other **smooth** critical blocks use the compact-coordinate separation of (M6) from AB1 §3 and the original (M0) kernel for the restored polynomial. In (M0), log derivatives of the kernel in the normalized modulus and endpoint coordinates are polylogarithmic, so Fourier expansion gives common endpoint polynomials with integrable weights. In the subtractions \(1/(gr)\ll \log^{O(1)}Y/Q\); in the restored term the GRH supremum is still \(Y^{3/4+\epsilon}\). The number of blocks is logarithmic. The speed projection on the top block, or the sum over this smooth critical partition, therefore satisfies (17).

### A selected length interval and the unit edge

Here the actual projection in the completion variable can be nontrivial even at very large \(u\). Fix a bounded interval weight on signed \(s\) (a fixed number of intervals or a dyadic cutoff of bounded variation suffice). For a representative \(-r/2<j\le r/2\) define
\[
 K_r(j)={1\over r}\sum_s \mathbf1_I(s)\xi(s/r)e_r(sj),\qquad
 |K_r(j)|\ll (1+|j|)^{-1}.
\]
This bound follows from summation by parts and the finite geometric series. In the original inverse-unit sum put \(v=db+j\). For fixed \(a\) in (18), all \(h\) in the class \(a(db+j)\bmod r\) are units when \((db+j,r)=1\). Reverse Poisson in this single complete class. With \(b=u/g\), the factor is exactly
\[
 \sum_{h\equiv a(db+j)\ (r)}\widehat w(Yh/(ur))
      ={u\over Y}\sum_z w(uz/Y)e_r(-a(db+j)z).                        \tag{19}
\]
This explains both the \(1/Y\) normalization and the shift of the *left* arithmetic polynomial. In (18) the lift variable is independent of this multiplier \(b\). The short AB1 lower-cut correction can be subtracted with the preceding small-frequency bound. For large \(Y\), multipliers \(B=X/g<QY^{-\xi_0}\) can be dropped from this selected nonzero-\(h\) calculation by (M6), uniformly to any required inverse power; constants in the dyadic cut may be enlarged.

Here are details controlling the new polynomial in (19). At fixed \(g,d,j,B\) sum \(b\asymp B,z\) with \((b,r)=(db+j,r)=1\), \((d,r)=1\); call the resulting left polynomial \(F_{r,a}\), including \(\alpha_{gb}\) and \(w(gbz/Y)\). Delete \(db+j=0\) **before** expanding coprimality, as \(r>1\). Open the two masks with divisors \(l_1,l_2\mid r\), and Cauchy over them at cost \(Y^\epsilon\). For \(l=[l_1,l_2]\), compatible conditions \(l_1\mid b, l_2\mid db+j\) select one class modulo \(l\) since \((d,l_2)=1\). There are \(\ll B/l+1\ll Y^{\xi_0}B/l\) choices, using \(l\le r\ll Q/g\). Each nonzero signed index \((db+j)z\) has \(O(Y^\epsilon)\) preimages by divisor counting; its absolute value is \(\ll Y^{1+\xi_0}/t\). Thus the squared coefficient norm is \(\ll Y^{1+\xi_0+\epsilon}/(gl)\). Apply the primal sieve to \(r\asymp Q/g\) divisible by \(l\); its length and spacing factor is \(\ll Y^{1+\xi_0}/t\), also for a signed interval. For fixed \(l\) there are \(O(Y^\epsilon)\) ordered divisor pairs with this lcm. Sum \(1/l\), and count at most \(t\) lifts in (18), obtaining
\[
 \sum_{r,a,b_{\rm lift}} |F_{r,a}|^2\ll Y^{2+2\xi_0+\epsilon}/g.
                                                                         \tag{20}
\]
The cutoff \(|j|\le r/2\), with the specified convention at equality, costs nothing in this positive norm. The same estimates apply on independent multiplier dyads, then summed logarithmically.

A fraction of reduced denominator \(f\asymp F\) now occurs across \(g,d\) as well. Its total multiplicity is \(\ll Y^\epsilon Q/F\): write \(m=(a+b_{\rm lift}r,tr)\mid t\). Then \(q=dmf\); there are \(O(Q/F)\) choices for \(dm\), divisor-many choices for \(d\), and \(t/m\mid f\) determines \(r=f/(t/m)\) once chosen. Each lift is then unique. Here \(F\gg Q/G\gg Y^{1/3}\). Under Dirichlet GRH the product of this multiplicity and the squared prime supremum is
\[
 \ll Y^\epsilon(Q/F)(Y/F+\sqrt{YF})^2\ll Y^{3/2+\epsilon}.
\]
Sum (20) over divisors \(d\mid g\) and over \(g\) harmonically, divide by \(Y^2\), and use Cauchy at equal fractions. This bounds the coefficient energy for fixed \(j\), apart from \((1+|j|)^{-2}\). In the dual sieve sum \(j\) by Minkowski at logarithmic cost. Choose the arbitrary auxiliary \(\xi_0\) sufficiently small. This proves (17) for the stated length interval. The argument accounts for imprimitive lifted target fractions rather than supposing each denominator stays equal to \(q\).

In the frozen unit packet \(g=d=t=|h|=1,\ u\asymp Q\), there is a simpler unconditional result, including a fixed high-speed or high-length cut. At each unit \(a\bmod q\), contract the \(s\)-sum first: its normalized absolute value is \(\ll(1+\mathrm{dist}(h\bar a-u,q\mathbb Z))^{-1}\), even if its interval endpoints depend on \(u\). Hence the summed left amplitude is \(O(Y^\epsilon/Q)\), using \(|\alpha_u|/u\ll\log Y/Q\) and summing the reciprocal kernel over the multiplier dyad. The coefficient energy including the prime endpoint is now \(\ll Y^{1+\epsilon}\) by the primal sieve. The dual sieve gives the claimed \(Y^{1/2+\epsilon}\) RMS. At \(X\asymp Q\), summing the rapidly decaying \(h\)-weights gives the same bound in the unit layer after restricting to \((h,q)=1\) and using the permutation for each \(h\). This improvement relies on the multiplier length. An unconditional \(Y^{3/4+\epsilon}\) bound on the entire isolated variable-length ridge does not follow from (16) or the unit calculation; for (17) on that range our proof uses Dirichlet GRH.

## 7. Exceptional targets, the all-even bridge and verification

For either quantity with RMS \(O(Y^{3/4+\epsilon})\), Chebyshev gives, for \(\lambda>0\),
\[
 \#\{N\in\mathcal I: |R(N)|\ge \lambda Y\}
        \ll_\epsilon \lambda^{-2}Y^{1/2+\epsilon}.                    \tag{21}
\]
For the frozen unit edge with the \(Y^{1/2+\epsilon}\) RMS bound the right hand side is \(O_\epsilon(\lambda^{-2}Y^\epsilon)\). These are upper bounds on counts. The exact Gram formula in §5 does not imply equality in either exponent.

For the physical bridge let \(R_{\rm near}\) be the signed portion of the AB1 regular ridge at \(P(u,s)\le N^{7/64}\) and \(R_{\rm top}\) its complement. With the concrete \(v=15/64\), (7) or (11) costs \(C(N)N^{127/128}\) on the near part, where \(C(N)\) includes the prescribed \(N^\epsilon\) and all effective constants. On the unit edge the residual window extends to \(S\asymp Q\); in the global identity retain **all** faster rows, including \(P>Q\). In the one-sided sufficient condition (19) of [AB1, §6](../wave8_1plus1_lowfreq_kuznetsov_rh/THEOREMS.md), replace its signed ridge on the left by \(R_{\rm top}\), and add \(C(N)N^{127/128}\) to the right. The other costs include the small-modulus mixed, double-zero and local terms, the critical Type I and pole terms, the AB1 low slice, the off-ridge errors, the nonunit and degenerate terms, and the truncation. For every even \(N\) above the finite check, the resulting strict surplus exceeds \(2\|w\|_\infty^2\lfloor\sqrt N\rfloor\log^2 N\). That quantity pays for a proper-power endpoint on either side. Under these **pointwise** and finite hypotheses there exist genuine primes \(p_1,p_2\) with \(p_1+p_2=N\) for every even \(N\ge4\). Neither (21) nor an ineffective asymptotic constant supplies these hypotheses.

The local Lean package checks the rational surfaces and their worst level, cyclic Parseval, finite Gram expansion and its row/column Bessel bound, the exceptional count for consecutive even targets, the exact signed split at the actual speed, and the conditional all-even implication using the inherited sampled delta identity, Vaughan identity and proper-power stripping. The trace formula, fourth moment, large-sieve constants, effective budgets and finite verification enter as external analytic results or explicit bridge hypotheses. With an effective reserve for the other terms at each target, the kernel also proves that missing genuine prime pairs are included among the exceptional targets and obey the same count. A positive upper bound on a count leaves room for individual exceptions. [Lean package and commands](../../lean/MaassRidgeExtension1Plus1/README.md)

The lab uses integer polynomial remainders modulo cyclotomic polynomials for the nonunit identity of §4, rational arithmetic for the level surfaces and Arb ball integration for the normalized kernels in (13) of AB1. At \(N=16384,\ D=Q=128,\ g=d=t=|h|=1\), use \(u\in\{160,176\}\), \(|s|\in\{40,48\}\), \(n\in\{7500,8400\}\) and a **common** \(|\tau|=175\). The saddle test is AB1's real test \(a(y)=\exp(3-3/(1-4(y-1)^2))\) on \((1/2,3/2)\) in \(dy\). Both sign families use the exact imaginary-order Bessel kernels; the negative linear phase follows by conjugation for this real test. The grid checks the split phase, the log-\(u\) derivative, and proximity of the complex leading term to the full integral. The 16 relative-error enclosures lie between 0.00780 and 0.05465. Arb omits \(|2(y-1)|>255/256\), bounding each component of the omitted integral by \(4e^{3Z/2}\max_{\rm tail}|a|\) as in AB1 §7. Records have outward endpoints in units of \(10^{-18}\); verification increases working precision from 200 to 232 bits. These are certified *numerical enclosures*, not exact symbolic Bessel values. [Johansson, rigorous Arb quadrature](https://arxiv.org/abs/1802.07942)

The RMS experiment uses \(w(x)=b(16(x-1/2)),\ \omega(x)=b((x-3/4)/(3/16))\), where \(b(y)=\exp(1-1/(1-y^2))\) on \(|y|<1\) and zero outside. It uses the complete double-ended Mangoldt polynomial, the original pole, the signed Vaughan coefficient, and (19) with the actual completion filter. At all three scales \(\lfloor Y^{1/256}\rfloor=1\), so the full small-\(g\) experiment consists of the unit layer and **all** its multipliers and Poisson classes. The geometric length projection keeps \(|s|\ge Y^{7/64}\) and AB1's old high cut. The speed projection keeps \(|s|u/Q>Y^{7/64}\). These finite projections are signed physical sums; the rapid spectral complement is an asymptotic theorem, not a numerical eigenvalue calculation.

| Frozen \(Y\) | Even targets | Centered RMS | High-length RMS | High-speed RMS | High-length RMS / \(Y\) |
|---:|---:|---:|---:|---:|---:|
| 1,024 | 129 | 22.3764 | 14.9963 | 16.7092 | 0.014645 |
| 4,096 | 513 | 51.3164 | 43.6848 | 47.1623 | 0.010665 |
| 16,384 | 2,049 | 121.0411 | 115.8000 | 116.3182 | 0.007068 |

The RMS arithmetic uses floating-point DFTs. At modulus 19, a direct signed projection and a separate evaluation of (M19) using explicit Kloosterman sums check the Fourier calculation. At scale 1,024, an integer Ramanujan-sum convolution independently checks all 129 centered values. All-frequency inversion is checked once at each scale. The falling normalized values describe these three intervals only. The theorem supplies the \(Y^{-1/4+\epsilon}\) upper envelope relative to \(Y\). Run the following inside the track directory. [Python lab](maass_ridge_lab.py) · [Exact and numerical records](results.json)

~~~sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env OPENBLAS_NUM_THREADS=1 python3 -B maass_ridge_lab.py --verify
~~~
