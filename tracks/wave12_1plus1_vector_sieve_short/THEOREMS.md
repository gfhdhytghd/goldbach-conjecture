# AF1. Two prime summands in a short interval

Write \(L=\log X\). Both summands below are primes at least two. Count an ordered pair by its distinguished small prime. For \(Y=\lfloor X^y\rfloor\), set
\[
 R_Y(n)=\sum_{\substack{Y<p\le 2Y\\p,\ n-p\ {\rm prime}}}\log p\,\log(n-p).
\]

**Localized theorem.** Fix \(13/25<y<1\), \(\sigma>1/9\), and \(A>0\). Uniformly for sufficiently large \(X\) and integers \(Y^\sigma\le H\le X\), all but \(O_{A,y,\sigma}(H L^{-A})\) even \(n\in(X,X+H]\) satisfy
\[
 R_Y(n)\gg_{y,\sigma}Y,\qquad
 \#\{Y<p\le2Y:p,\ n-p\ {\rm prime}\}\gg_{y,\sigma}Y/L^2.                 \tag{1}
\]
Consequently for each \(13/225<\theta\le1\) a single \(y\) works in every sufficiently large window of length \(\lfloor X^\theta\rfloor\). Each such \(y\) is fixed independently of the start and of the desired logarithmic saving. The statement concerns almost all even targets **in each window**, with one common dyadic interval throughout the window.

| Range and conclusion | Arithmetic input | Proof here |
|---|---|---|
| (1) for \(y>21/40\), hence \(\theta>7/120\) | Published two-minorant theorem of Grimmelt | §§2–3 localize the prime inputs, evaluate the coefficient and cover longer windows. |
| (1) for \(y>13/25\), hence \(\theta>13/225\) | Grimmelt's short minorant and Runbo Li's arXiv v8, **Theorem 3** | §4 proves a one-sided progression transfer. It avoids assuming a common character-asymptotic minorant at \(0.52\). |
| Unrestricted almost-all existence at \(13/225\) | Li v8, **Theorem 6** | This exponent is already in the literature. Its statement omits the summand support, multiplicity and explicit exceptional-set rate of (1). |
| Four-weight coefficient \(\gg Y\) outside the same exceptional set | A complete long Buchstab subtraction and a short Selberg upper sieve paired with Grimmelt's \(\nu\) | §5.1 proves local Fourier estimates for both short terms and absorbs the long prime-square contribution. Its density difference is at least \(51/2000000\). |
| Independent Buchstab density calculation | Short rough numbers and their ordered semiprime subtraction | §5.2 gives a rational integral enclosure and the margin \(29/49000\). A minor-arc estimate for this second pair of short weights remains open here. |

Grimmelt's Theorem 1.1 states unrestricted existence on \([X-H,X]\). The dyadic count in (1) follows from its proof with cutoffs. Li's Theorem 3 is a preprint input with no RH or density-hypothesis assumption. The proof below uses its stated lower bounds. The external prime-distribution theorems and Li's multi-dimensional cubature have not been independently formalized. [Grimmelt, published article](https://doi.org/10.2422/2036-2145.202002_001) · [Grimmelt, arXiv v2, Thm. 1.1 and §§2–5](https://arxiv.org/pdf/1910.05187v2) · [Li, arXiv v8, Thms. 2, 3, 6 and Appendix 2](https://arxiv.org/pdf/2308.04458v8)

## 1. Three sign calculations

Use zero extension and \((f*g)(n)=\sum_{m+p=n} f(m)g(p)\). At a fixed pair of indices abbreviate the two true weights by \(a,b\). If \(a\ge0,\ l\le a\le u,\ s,t\ge0,\ s-t\le b\), then
\[
 ab-(ls-ut)=a[b-(s-t)]+(a-l)s+(u-a)t\ge0.                              \tag{2}
\]
Thus \(a*b\ge a*(s-t)\ge l*s-u*t\) coefficient by coefficient, with the letters now denoting functions. This also holds when \(b\) is signed. When both positive majorant densities \(c_u,c_s\) are nonzero, \(c_lc_s-c_uc_t>0\) is equivalent to \(c_l/c_u+(c_s-c_t)/c_s>1\). A product of two signed minorants has no such inequality.

The proposed product \((u-a)*(b-\nu)\ge0\) has the opposite orientation. With \(\nu\le b,\ a\le u\), it gives \(a*b\le u*b-u*\nu+a*\nu\).

For a second sandwich \(v\le b\le w\) with \(b\ge0\), take \(s=w,\ t=w-v\). Equation (2) gives \(a*b\ge l*w+u*v-u*w\). This is Harman's (10.1.4), reproduced as Grimmelt's (6). The Cardiff paper uses the same sign pattern. Its bounds (1.5) are \(u_0>.99,\ u_1<1.01,\ v_0>.05,\ v_1<2.2\). Using the sandwich orders, the coefficient \(u_0v_1+u_1v_0-u_1v_1\) exceeds \(0.99(2.2)+1.01(0.05)-1.01(2.2)=13/2000\). For example first write it as \(u_1 v_0-(u_1-u_0)v_1\), lower bound \(v_0\), upper bound \(v_1\), then use the two bounds on the \(u\)'s. This calculation pertains to their summand scales. Jia's 1996 theorem uses a one-sided sieve at the \(7/108\) limiting exponent. [Baker–Harman–Pintz, Cardiff, Thm. 1 and (1.2)–(1.6)](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf) · [Jia, theorem on p. 207](https://matwbn.icm.edu.pl/ksiazki/aa/aa77/aa7731.pdf) · [Grimmelt, pp. 3–4](https://arxiv.org/pdf/1910.05187v2)

Harman's earlier limiting exponent is \((11/20)(1/9)=11/180\). Its long-side input gives both a near-full lower density and a close upper density, which suffice for the classical three-convolution expression. [Harman, *Prime-Detecting Sieves*, Ch. 10](https://doi.org/10.1515/9781400845934.201) · [Grimmelt, (6)–(7) and discussion of Harman's Thm. 10.3](https://arxiv.org/pdf/1910.05187v2)

**Grimmelt's model.** With \(\nu\le b,\ \omega\le a,\ P=T_\nu^+\ge0,\ T=T_\nu\), the exact identity at every target is
\[
 a*b-\{\omega*T+a*(\nu-P)+\omega*(P-T)\}
       =a*(b-\nu)+(a-\omega)*P\ge0.                                     \tag{3}
\]
The two inequalities in (10) and (12) are pointwise. Equations (11) and (13) are approximations with exceptional targets. In the earlier numbering, (5) is minorization, (6) the classical vector inequality, (7) the earlier long scale, (8) nonnegativity and (9) local Fourier closeness. \(P\) need not bound \(b\). Neither dropping the two errors from (3) nor multiplying the two signed minorants is justified pointwise. To recover (2), specialize \(\omega=l,\ \nu=s-t,\ P=s\). The expression in braces becomes \(l*s-a*t\), which exceeds \(l*s-u*t\) by \((u-a)*t\). This specifies both the common algebra and the different analytic requirements. [Grimmelt, (5)–(18) and Prop. 2.1](https://arxiv.org/pdf/1910.05187v2)

**Exact AC4 witness.** On \([380,388]\), let \(s=u\) indicate numbers with no prime divisor below 5. Let \(t\) count distinct divisors from \(5,7,11,13,17,19\) on those rough numbers. Set \(l=s-t\). Only 383 is prime there. At 385 one has \(s=1,\ t=3,\ l=-2\). At 770 the true and mixed coefficients are 0, the signed square is 4 and \(l*s-u*t=-2-3=-5\). All supports in this example are cut to the displayed interval. [AC4 construction](../wave9_1plus1_asymmetric_harman_short/THEOREMS.md) · [Exact AF1 results](results.json)

## 2. Short-side input and localization

Write \(e(t)=e^{2\pi it}\), \(\widehat f(\alpha)=\sum f(n)e(n\alpha)\) and \(\Lambda'(n)=\log n\) on primes, zero otherwise. For \(\epsilon>0\) small, put \(h_0=\lceil Y^{1/9+2\epsilon}\rceil\), \(I=(Y,2Y]\), \(Q=(\log Y)^B\). Grimmelt constructs \(\nu\le \Lambda'1_I\), the model \(T=c_\nu 1_I\Lambda_Q\) and \(P\ge0\) supported on \(I\), where
\[
 \Lambda_Q(k)=\sum_{q\le Q}\frac{\mu(q)}{\varphi(q)}c_q(k),\qquad
 c_q(k)=\sum_{r\bmod q}^{*}e(rk/q),\qquad c_\nu>1/20.
\]
For \(F=\nu-P,\ P-T,\) or \(\nu-T\) the supremum over **all** \(\alpha\) of the integral of \(|\widehat F|^2\) in \(\|\beta-\alpha\|\le1/h_0\) is \(\ll Y(\log Y)^{-B}\), with the precision increased as needed. Each model has global squared norm \(O(Y(\log Y)^{O(1)})\) in the application. Rounding \(h_0\) up only shrinks the arc. To obtain the short weight at a prescribed \(Y\), use the auxiliary start \(Y^{1/(21/40+\epsilon)}\) in Lemma 5.1. Its construction of \(\nu\) is at scale \(Y\), independent of the eventual Goldbach start. [Grimmelt, (20), Lemmas 3.3, 4.1, 4.2, Cor. 4.3, Lemma 5.1 and proof of Thm. 1.1](https://arxiv.org/pdf/1910.05187v2)

More precisely, (22) is a mean square over starts of character sums on intervals of length \(q\sqrt{h_0}/3\) (use the unrounded length in the input). It must hold for every \(q\le\sqrt{h_0}\), summing over characters outside a family of size \(O(\sqrt q(\log Y)^{-2B})\), with the principal main term subtracted on the support. Its right side is \(O(q^2h_0Y(\log Y)^{-B-1})\). Lemma 3.3 also requires rough support and (21), a global squared norm of at most \(Y(\log Y)^b\), \(b\le B-1\). §4 constructs \(P\) with an upper-bound sieve of level \(h_0^{1/10}\) and sifting range \(Q\). Lemma 4.2 itself allows \(Y^\delta<h_0<Y^{1-\delta}\). The value \(1/9\) enters when supplying the special \(\nu\) in Lemma 5.1 from Harman §10.6. The paper has **one** Lemma 5.1 and no Lemmas 5.2 or 5.3. [Grimmelt, pp. 8–13](https://arxiv.org/pdf/1910.05187v2)

In the proof of Lemma 5.1 Grimmelt identifies Harman's starting sieve cutoff \(z=Y^{1/9}\). With \(h=Y^{1/9+2\epsilon}\) and small \(\epsilon\), the resulting support is also \(h^{1/2}\)-rough because \(h^{1/2}=Y^{1/18+\epsilon}<z\). Shrinking \(h\) preserves that roughness. The missing input below \(1/9\) is the simultaneous character mean square on the shorter moving intervals in (22). No endpoint vanishing of the positive density follows from this argument. [Grimmelt, proof of Lemma 5.1, pp. 12–13](https://arxiv.org/pdf/1910.05187v2)

**Localized two-term energy.** For a reflected weight \(g\), a short weight \(f\), a measurable frequency set \(\mathfrak m\), and \(r_f(n)=\int_{\mathfrak m}\widehat g\,\widehat f\,e(-n\alpha)d\alpha\), put \(B_f=\sum|f|^2,\ B_g=\sum|g|^2\), and
\[
 J_f=\sup_\alpha\int_{\mathfrak m\cap\{\|\beta-\alpha\|\le1/(2h)\}}|\widehat f(\beta)|^2d\beta .
\]
On an interval \(D\) of \(h\) output integers,
\[
 \sum_{n\in D}|r_f(n)|^2\ll h\, B_g\sqrt{B_fJ_f}.                       \tag{4}
\]
Indeed majorize the output window by a translate of \(\Phi((n-n_0)/h)\), with \(\Phi\ge1\) on \([-1,1]\), nonnegative Schwartz and \(\widehat\Phi\) supported on \([-1/2,1/2]\). A scaled square of the inverse transform of a smooth, nonnegative, sufficiently narrow even bump does this. Poisson summation bounds the kernel by \(O(h)\) on \(\|\alpha-\beta\|\le1/(2h)\) and zero elsewhere. Apply Cauchy–Schwarz to the inner integral of \(|\widehat f\widehat g|\), giving \(\sqrt{J_f B_g}\), and to the outer integral, giving \(\sqrt{B_f B_g}\) by Parseval. For two pairs take twice the sum of the two right sides, using \(|z_1-z_2|^2\le2(|z_1|^2+|z_2|^2)\). This covers \((l,s),(u,t)\) on minor arcs. For (3) take the whole circle and the pairs \((a,\nu-P),(\omega,T-P)\). The long weights need only a global second moment. [Grimmelt, proof of Prop. 2.1](https://arxiv.org/pdf/1910.05187v2) · [Matomäki–Radziwiłł–Tao, Prop. 3.1 and Cor. 3.2](https://arxiv.org/pdf/1707.01315)

Choose \(1/9+2\epsilon<\min(\sigma,1/5)\). Cover \((X,X+H]\) by integer windows \((U,U+h]\) with \(h=h_0\): take consecutive full windows and, for a remainder, one final window ending at \(X+H\). For large \(X\), \(H\ge h_0\), the total of the lengths is \(\le2H\), and \(U\asymp X\). Use **the same** \(Y,I,\nu,P,T\) in all these windows. Use the common reflected core
\[
 J=(U+h-2Y,U-Y],\qquad |J|=Y-h=(1-o(1))Y.                              \tag{5}
\]
Every \(m\in J\) satisfies \(n-m\in I\) at every target in its window. Take \(a=\Lambda'1_J,\ b=\Lambda'1_I\). Then \(\|a\|_2^2\le Y\log^2(2X)\) and \(a*b(n)\le R_Y(n)\). This cutoff matters: bounding the full raw norm up to \(X\) would lose the dyadic scale. Each pair contributes at most \(\log^2(2X)\), and \(m>2Y\) eventually because \(y<1\). Distinct small primes therefore give distinct unordered representations as well. This proves the count in (1) once the weighted bound holds. Proper prime powers have weight zero from the start.

## 3. Published-input route at 7/120

Fix \(y>21/40\) and a small \(b_0\in(21/40,\min(y,0.53))\). Choose \(\ell=\lfloor X^{b_0}/4\rfloor\) and partition \(J\) into intervals \(J_j=(v_j-\ell_j,v_j]\) of lengths between \(\ell\) and \(2\ell\). For each tile use the long weight of Lemma 5.1 at the auxiliary endpoint \(Z_j=v_j+\lfloor3v_j^{b_0}/2\rfloor\). For large \(X\),
\(J_j\subset(Z_j-3Z_j^{b_0},Z_j-Z_j^{b_0}]\). Indeed \(v_j\ge X-o(X)\), \(Z_j^{b_0}=(1+o(1))v_j^{b_0}\), and \(2\ell\le(1/2+o(1))v_j^{b_0}\). Restrict each weight to its tile and take their disjoint union \(\omega\). Increase the log precision at the auxiliary scales so their roughness and character-modulus ranges cover \(Q\). Prefix subtraction in (29) gives the principal mass \(C_J=\sum_j c_{\omega,j}|J_j|>(9/100)|J|\), with arbitrary log-power error \(O(YL^{-D})\) after summing tiles. For each nonprincipal character of each modulus \(\le Q\), the corresponding sum is \(O(YL^{-D})\). The constants are uniform in the tile endpoints. The tile squared norms are \(O(X^{b_0}L^{O(1)})\) by the same second-moment estimate as in the proof of Theorem 1.1. Thus \(\|\omega\|_2^2\ll YL^{O(1)}\). Also \(C_J\ll Y\), by the \(q=1\) estimate and the elementary prime upper bound in §4. The short-side \(\epsilon\) and \(b_0-21/40\) can be chosen independently. This patching gives one \(Y\) throughout longer windows. [Grimmelt, Lemma 5.1, (29) and proof of Thm. 1.1](https://arxiv.org/pdf/1910.05187v2)

Apply (3), (4) and Chebyshev with error tolerance \(Y/L\). Outside \(O_A(hL^{-A})\) targets the prime coefficient is at least \(\omega*T(n)-O(Y/L)\). For \((r,q)=1,\ q\le Q\), expand \(e(-rm/q)\) on the reduced residue classes. Roughness permits the character expansion. The principal Gauss sum is \(\mu(q)\), and the sum of the absolute normalized Gauss coefficients is at most \(\sqrt q\). The latter bound also follows by finite Parseval and Cauchy–Schwarz. It follows from (5) that
\[
 \omega*T(n)=c_\nu C_J\, S_Q(n)+O_D(Y L^{-D}),\qquad
 S_Q(n)=\sum_{q\le Q}\frac{\mu(q)^2c_q(n)}{\varphi(q)^2}.
\]
Here the errors from the long character sums can be made smaller than any fixed power of \(Q^{-1}L^{-1}\). On the original scales Lemma 5.1 supplies \(c_\omega c_\nu>(9/100)(1/20)=9/2000\); with tiles the same bound multiplies \(|J|\). These are limits with strict scale margins. The lemma supplies no pair of majorant densities at \(y=21/40\). [Grimmelt, proof of Thm. 1.1, pp. 13–14](https://arxiv.org/pdf/1910.05187v2)

For completeness, complete \(S_Q\) in this **particular output window**. For any fixed \(0<\eta<1/4\), use \(|c_q(n)|\le(q,n)\) and \(\varphi(q)^{-2}\ll_\eta q^{-2+\eta}\). Writing \((q,n)=\sum_{d\mid(q,n)}\varphi(d)\) bounds the absolute tail by
\[
 O_\eta\!\left(\sum_{d\mid n}d^{-1+\eta}\min(1,(Q/d)^{-1+\eta})\right).
\]
Divisors \(d>h^{1/4}\) contribute \(h^{-(1-\eta)/4}X^{o(1)}\) pointwise. Smaller divisors cost at most \(Q^{-1+\eta}\) each. Their count has second moment \(O(h\log^3(2h))\): count common multiples of \(d,e\le h^{1/4}\) and sum \(2h/[d,e]\), writing \(d=gu,\ e=gv\) with \((u,v)=1\). Hence for sufficiently large \(B\) the completion costs \(o(1)\) outside \(O_A(hL^{-A})\) targets. The Euler product on even \(n\) is
\(2\prod_{p>2}(1-1/(p-1)^2)\prod_{p\mid n,p>2}(p-1)/(p-2)\ge1\).
The lower bound follows already from \(\prod_{j\ge2}(1-j^{-2})=1/2\).
The common core, the prime cutoff and the cover in §2 now prove (1) for \(y>21/40\). The original unrestricted Theorem 1.1 alone does not count these pairs.

## 4. The \(0.52\) progression input and the \(13/225\) deduction

Li v8, Theorem 3, gives, uniformly for \(q\le(\log v)^K\) and \((r,q)=1\),
\[
 \pi(v;q,r)-\pi(v-v^{13/25};q,r)\ge
       \frac{v^{13/25}}{250\,\varphi(q)\log v}
\]
at sufficiently large \(v\), for each fixed \(K\). This is stronger than an unweighted \(q=1\) count. It is a one-sided statement about primes; simply inserting it for the signed character **asymptotic** (29) would leave a gap. Li's Theorem 6 already states the unrestricted almost-all conclusion at exponent \(13/225\). We give the following alternative transfer from Theorem 3 to the localized count. [Li v8, §7, Thms. 3 and 6](https://arxiv.org/pdf/2308.04458v8)

### 4.1. Uniform upper and lower bounds on one progression

For the fixed core \(J\) of (5) write
\[
 M_d(r)=Y^{-1}\!\sum_{\substack{p\in J\\p\equiv r\pmod d}}\log p,\qquad
 \frac{\delta}{\varphi(d)}\le M_d(r)\le\frac C{\varphi(d)}
 \quad ((r,d)=1),\qquad \delta=1/1000,\ C=10.                           \tag{6}
\]
For every fixed \(E\) this holds simultaneously up to \(d\le L^E\). The constants \(\delta,C\) do not depend on \(E\); the starting point can. All the primes counted exceed every such \(d\). For the lower bound, tile from the right of \(J\) by successive intervals \((v-v^{13/25},v]\), stopping when the next full tile does not fit. The uncovered length is \(O(X^{13/25})=o(Y)\). Taking integer endpoints by flooring the next endpoint includes the same integers and changes each length by at most one. Each prime has log weight \((1+o(1))\log v\), uniformly. Apply Theorem 3 to each tile, increasing \(K\) to cover \(L^E\). Since \(|J|=(1-o(1))Y\), (6) follows.

Here is an elementary upper sieve, also used in §5. Take \(R=\lfloor X^{1/8}\rfloor\) and
\[
 G_d=\sum_{\substack{k\le R\\(k,d)=1}}\frac{\mu^2(k)}{\varphi(k)},\qquad
 y_k=\frac{\mu(k)1_{(k,d)=1,\ k\le R}}{\varphi(k)G_d},\qquad
 \lambda_j=j\sum_{j\mid k}\mu(k/j)y_k .
\]
All sums are finite. Inversion gives \(y_k=\sum_{k\mid j}\lambda_j/j\), \(\lambda_1=1\), and \(|\lambda_j|\le j/\varphi(j)\le j\) for squarefree \(j\) coprime to \(d\), with zero on other \(j\). For the bound, factor the sum over \(k=jv\) and use the subsum \(G_{dj}(R/j)\le G_d\). Expanding the square \((\sum_{j\mid m}\lambda_j)^2\) on the residue class gives the main term
\[
 \frac{|J|}{d}\sum_{i,j}\frac{\lambda_i\lambda_j}{[i,j]}
 =\frac{|J|}{d}\sum_k\varphi(k)y_k^2=\frac{|J|}{dG_d}
\]
and error \(O((\sum|\lambda_j|)^2)=O(R^4)\). The square equals 1 on primes in \(J\). Group the harmonic sum over \(n\le R,(n,d)=1\) by its squarefree radical: the unrestricted sum of \(1/n\) for radical \(k\) equals \(1/\varphi(k)\). The harmonic sum over **all** \(n\le R\) is at most \(d/\varphi(d)\) times the coprime harmonic sum, by separating prime powers at primes dividing \(d\). Thus \(G_d\ge(\varphi(d)/d)\sum_{n\le R}1/n\). Multiplying the sieve bound by \(\log(2X)/Y\) proves (6), since \(R^4 L^{E+1}=o(Y)\). In particular no uniform upper theorem about primes at exponent \(13/25\) is needed.

### 4.2. A one-sided lower bound for the truncated major coefficient

**Lemma (progression transfer).** Let a nonnegative measure of mass \(M_1(0)\) on integers satisfy (6) for its residue masses at every fixed polylogarithmic range, with support coprime to the moduli in that range. For \(Q=(\log Y)^B\), let
\[
 B_Q(n)=Y^{-1}\sum_{p\in J}\log p\,\Lambda_Q(n-p)
\]
in the prime application (in general integrate \(\Lambda_Q(n-m)\) against the measure). In any window of length \(h\gg X^\kappa\) with fixed \(\kappa>0\), \(B_Q(n)\ge\delta/4\) for all even targets except \(O_A(h L^{-A})\), for sufficiently large fixed \(B=B(A)\). The proof uses only (6), positivity, and the elementary arithmetic of residue classes. It is uniform in the measure and the window.

**Replacing the denominator cutoff.** For squarefree \(s\) put \(k_s(v)=\mu(s)c_s(v)/\varphi(s)\), extend by zero on nonsquarefree indices, and put \(k_1=1\). For a prime \(p\),
\(k_p(v)=-1\) if \(p\mid v\), and \(k_p(v)=1/(p-1)\) otherwise. These kernels multiply over coprime indices. Write \(U_s(n)=\int k_s(n-m)\,dM(m)\). Choose \(w=D_0\log\log X\), with fixed \(D_0\) to be chosen. Let \(W=\prod_{p\le w}p\), so \(W\le L^{O(D_0)}\) by the elementary primorial bound. Form \(B^*\) by summing \(U_{ds}\) over \(d\mid W,\ s\le Q,\ (s,W)=1\). Each squarefree \(q\le Q\) occurs exactly once. The extra denominators satisfy \(Q<q\le WQ\).

Over a period, \(U_q\) has only reduced frequencies of denominator \(q\). Its squared mean is at most
\[
 \varphi(q)^{-2}\sum_{a(q)^*}\left|\sum_{r(q)} M_q(r)e(ar/q)\right|^2
 \le \frac{q}{\varphi(q)^2}\sum_{r(q)}M_q(r)^2
 \le \frac{C^2q}{\varphi(q)^3}.
\]
Distinct denominators are orthogonal over their common period. Each \(|U_q|\le C\) since \(|k_q|\le1\) and the mass is \(\le C\). Replacing complete-period averages of products by averages over \(h\) consecutive targets costs \(O(C^2(WQ)^4/h)\) after summation: there are at most \((WQ)^2\) pairs, each of period at most \((WQ)^2\). Thus
\[
 h^{-1}\sum_n|B^*(n)-B_Q(n)|^2
 \ll_C Q^{-1/2}+(WQ)^4/h.                                               \tag{7}
\]
Here \(\sum_{q>Q}q/\varphi(q)^3\ll Q^{-1/2}\), for example by \(\varphi(q)\gg q^{5/6}\). The elementary bound follows from \(q/\varphi(q)\le \tau(q)\ll_\eta q^\eta\). A large fixed \(B\) makes the number of discrepancies exceeding \(\delta/4\) at most \(O_A(hL^{-A})\), for any fixed \(D_0\).

**Conditioning on the small primes.** Fix an even class \(t\bmod W\). Let
\[
 G_t=\{r\bmod W:(r,W)=(t-r,W)=1\},\qquad
 D_t=\frac{W|G_t|}{\varphi(W)^2}.
\]
The local factors of \(D_t\) are \(p/(p-1)\) for \(p\mid t\) and \(1-(p-1)^{-2}\) otherwise. In particular \(D_t\ge1\) on every even class. Since \(\sum_{d\mid W}k_d(v)=(W/\varphi(W))1_{(v,W)=1}\), for \(n\equiv t\bmod W\),
\[
 \frac{B^*(n)}{D_t}= V_1+\sum_{\substack{1<s\le Q\\(s,W)=1}} V_s(n),\quad
 V_s(n)=\sum_{u(s)^*} b_t(u;s) k_s(n-u),\quad
 b_t(u;s)=\frac{\varphi(W)}{|G_t|}\sum_{r\in G_t}M_{Ws}((r,u)).         \tag{8}
\]
The notation \((r,u)\) denotes the Chinese remainder class. We sum over squarefree \(s\). By (6), \(V_1\ge\delta\), and \(0\le b_t(u;s)\le C/\varphi(s)\), uniformly even when \(|G_t|/\varphi(W)\) is small. For each \(p\mid s\), \(V_s\) has mean zero in the \(n\bmod p\) coordinate with the other coordinates held fixed. Also
\[
 \|V_s\|_\infty\le C\prod_{p\mid s} 2/(p-1):                           \tag{9}
\]
the sum of \(|k_p(n-u)|\) over \(u\ne0\bmod p\) is at most 2. The normalization by \(D_t\) makes \(C\) independent of the small-prime product.

**High moments.** Let \(m\) be even, \(m\le\eta w\), and \(S=\sum_{s>1} V_s\) in (8). Expand the \(m\)-th power. For any ordered tuple \(s_1,\ldots,s_m\), the conditional mean over \(n\equiv t\bmod W\) differs from its full-period mean by \(O(C^m W Q^m/h)\) since \([s_1,\ldots,s_m]\le Q^m\), \(([s_1,\ldots,s_m],W)=1\), and \(\|V_s\|_\infty\le C\) for \(w\ge3\). There are at most \(Q^m\) tuples. A full-period mean vanishes if any prime occurs in exactly one \(s_i\): average first in that prime coordinate. Otherwise there are at least \(m\) incidences of primes with row indices, since each \(s_i>1\). For \(z>1\), insert \(z^{j}\) for each column of \(j\) incidences and pay \(z^{-m}\). Dropping the row size restrictions after this step increases the nonnegative envelope. Using (9) gives
\[
 {\mathbb E}_{t,h}|S|^m
 \le (C/z)^m\prod_{w<p\le Q}\left(1+
   \sum_{j=2}^{m}{m\choose j}(2z/(p-1))^j\right)
   +O(C^m WQ^{2m}/h).                                                   \tag{10}
\]
The product is just the sum over independent choices of a subset of the \(m\) rows at each prime. No independence assumption on the coefficients \(b_t\) or on the primes in \(J\) enters.

Take \(z=2^{18}\), \(\eta=(1000 z^2)^{-1}\) for the constants in (6). For general fixed \(C,\delta\) first increase \(z\) so \(2eC/(z\delta)<1/4\). For \(v=2z/(p-1)\), \(mv\le1\) and \(\sum_{j\ge2}\binom mjv^j\le (mv)^2e^{mv}\). As \(\sum_{p>w}(p-1)^{-2}\le4/w\), the product in (10) is at most \(\exp(64z^2m^2/w)\le e^m\). Choose the largest even \(m\le\eta w\), which tends to infinity. By Markov, the fraction with \(|S|>\delta/2\) is
\[
 \le 4^{-m}+O\big((2C/\delta)^m WQ^{2m}/h\big).
\]
The second term is \(X^{o(1)}/h\) since \(m=O_A(\log\log X)\) and \(W,Q\) are polylogarithmic. Choose \(D_0\) so the first term is \(\ll L^{-A-1}\). The bound is uniform in \(t\); weighting by the actual number of targets in each class costs no extra factor \(W\). On all remaining even targets \(B^*\ge D_t\delta/2\ge\delta/2\). Together with (7) this proves the lemma. The growing moment is important: a second-moment bound starting at \(w\asymp\log\log X\) alone would not give every log-power saving.

### 4.3. Prime transfer

For each tile of the **output** cover use (3) with \(\omega=a=\Lambda'1_J\), or directly use \(a*b\ge a*\nu\). Formula (5) gives \(a*T(n)=c_\nu Y B_Q(n)\) exactly. The model lemma gives \(a*T(n)\ge c_\nu\delta Y/4\) outside \(O_A(h L^{-A})\) even targets. The local norm from Lemma 3.3 for \(\nu-T\) and (4) bound \(a*(\nu-T)\) by \(Y/L\) outside a further \(O_A(hL^{-A})\) targets: take \(B\) large against the desired precision and the fixed global norm losses. Equivalently use the two errors in (3), controlled by Cor. 4.3 and Lemma 4.2. This proves (1) at \(y>13/25\). All progression moduli used in (6) are at most \(WQ\); the periods \(Q^m\) in (10) concern the **target average**, never the modulus in Li's theorem. The density constant for (1) can be fixed independently of \(A\). This argument uses the short-side \(1/9\) unchanged. [Grimmelt, Prop. 2.1, Lemma 3.3 and Lemma 5.1](https://arxiv.org/pdf/1910.05187v2) · [Li v8, Thm. 3](https://arxiv.org/pdf/2308.04458v8)

## 5. A rational Buchstab density certificate

### 5.1. Four weights with simultaneous short-side estimates

There is also a four-weight realization for which the vector coefficient **itself** is \(\gg Y\) outside the exceptional set of (1). It uses a common long component and a perturbation supported on squares. This permits separate minor-arc estimates without needing separate progression asymptotics for the two long weights. The sieve precision may depend on \(A\); the lower-bound constant in (1) can be fixed independently of \(A\).

On \(J\), sift at \(z_L=X^{2/5}\). Let \(B_L\) indicate the \(z_L\)-rough numbers and \(D_L\) count the subtractions at their least prime divisor up to \(\sqrt m\). Explicitly for a rough \(m\), sum over primes \(z_L<r\le\sqrt m,\ r\mid m,\ P^-(m/r)\ge r\); set the sum to zero elsewhere. Since \(z_L^3>2X\), \(B_L-D_L\) is the complete prime indicator there. Let \(E_L\) indicate the remaining squares of primes \(>z_L\). Zero-extend the two sieve weights
\[
 l(m)=(\log m)(B_L-D_L-E_L)(m),\qquad
 u(m)=(\log m)(B_L-D_L+E_L)(m).
\]
In the proof put \(a=\Lambda'1_J\), \(e=(\log m)E_L(m)\). Then \(l=a-e,\ u=a+e\). The construction retains the long-prime information by complete Buchstab subtraction. Both weights have global squared norm \(O(Y L^2)\), and their difference is supported on at most \(\sqrt{2X}\) sites.

For the short majorant use the elementary square sieve from §4.1 at modulus 1 and level \(R_s=\lfloor h^{1/16}\rfloor\). With its coefficients \(\lambda_j\), put
\[
 s(k)=1_I(k)\log(2Y)\Big(\sum_{j\mid k}\lambda_j\Big)^2,\qquad t=s-\nu .
\]
On each prime in \(I\) the square equals 1; on every composite the minorant \(\nu\le0\). Hence \(s,t\ge0\), and \(s-t=\nu\le\Lambda'1_I\). For every target the vector expression is exactly
\[
 l*s-u*t=a*\nu-e*(s+t).                                                  \tag{11}
\]
There are \(O(\sqrt X)\) possible square indices and \(\|s+t\|_\infty\ll X^{o(1)}\). Indeed \(|\lambda_j|\le j/\varphi(j)\le\tau(j)\), so \(s(k)\ll(\log Y)\tau(k)^4\); the divisor-power bound for \(\nu\) is in Lemma 5.1. Consequently (11) differs from \(a*\nu\) by \(O(X^{1/2+o(1)})=o_A(Y L^{-A})\) **pointwise**. In §3, equations 11–13 of Grimmelt bound \(a*\nu\) itself below by \(\omega*T-O(Y/L)\) on the good set. In §4 the direct comparison is \(a*\nu=a*T+O(Y/L)\) there. Thus (11) proves the positive four-weight lower bound at both thresholds, on the same dyadic support. For the extended \(H>X\) convention in §6 use the local large scale \(U\) on each retained piece.

**Both short terms on minor arcs.** Here are explicit simultaneous estimates, including the arcs near small denominators. Write \(D=R_s^2\le h^{1/8}\). The exact expansion is
\[
 s(k)=1_I(k)\sum_{q\le D}b_q c_q(k),\qquad
 b_q=\log(2Y)\sum_{\substack{d\le D\\q\mid d}}\frac{A_d}{d},
 \qquad A_d=\sum_{[i,j]=d}\lambda_i\lambda_j .
\]
It follows from \(1_{d\mid k}=d^{-1}\sum_{q\mid d}c_q(k)\). The bounds
\(|A_d|\le\tau(d)^4\), \(\sum_{v\le D}\tau(v)^4/v\ll(\log(2D))^{16}\) imply
\(|b_q|\ll L^{17}\tau(q)^4/q\ll L^{17}q^{-1/2}\). For the sum use \(\tau(v)^4\le d_{16}(v)\) and sum its 16-factor Dirichlet convolution harmonically. The prime-power inequality \((j+1)^4\le{j+15\choose15}\) follows by induction in \(j\). The last divisor bound has an absolute implied constant.

Let \(T_s(k)=1_I(k)\sum_{q\le Q}b_q c_q(k)\). The distinct rational centers of denominator up to \(D\) are \(D^{-2}\)-separated on the circle. Each translate of \(\widehat{1_I}\) is bounded by \(\min(Y,O(\|\beta-r/q\|^{-1}))\). On a \(1/h\)-length arc, retain the center nearest its midpoint. The other terms together are \(O(L^{17}D^2\log(2D))\) uniformly: in order of distance the \(j\)-th remaining distance is \(\gg jD^{-2}\), since \(h^{-1}=o(D^{-2})\). This argument also applies to any subset of the centers. The nearest center of the discarded \(q>Q\) terms costs at most \(O(YL^{34}/Q)\) in local squared norm by full-circle Parseval. All the other terms cost \(O(L^{36}D^4/h)\). Choosing the polylogarithmic \(Q\) sufficiently large gives, for any prescribed \(A\),
\[
 \sup_\alpha\int_{\|\beta-\alpha\|\le1/(2h)}
       |\widehat{s-T_s}(\beta)|^2d\beta\ll_A Y L^{-A}.                   \tag{12}
\]
For \(t\) take the model \(T_s-T\); (12) and Lemma 3.3 give the same bound. To obtain bounds for the short transforms **themselves** on minor arcs, exclude \(\|\beta-r/q\|<\Delta=L^{B'}/Y\) for reduced \(q\le Q\). The remaining low-denominator model has local squared norm \(\ll L^{34}/\Delta+O(L^{36}Q^4/h)\) by the same separation bound and \(\int_{\|v\|\ge\Delta}\|v\|^{-2}dv\ll1/\Delta\). This also applies to \(T\), whose individual coefficients are \(c_\nu\mu(q)/\varphi(q)\). Increase \(B'\) to get every fixed log saving. The global short squared norms are \(O(YL^{O(1)})\) by divisor moments on \((Y,2Y]\). Equation (4) now applies separately to \((l,s),(u,t)\) on the common minor set. On the major side, (11) permits the joint evaluation in §§3–4; a separate (29) for each of \(l,u\) is unnecessary.

**Density for these same four weights.** Denote the actual normalized short means of \(s,\nu\) by \(s_0,v_0\) (divide by \(Y\)). Let \(a_0,e_0\) be the normalized means of \(a,e\) (divide by \(|J|\)). For large \(X\),
\[
 a_0\ge1/1000,\quad 0\le e_0\le1/20000000,\quad s_0\le145,\quad v_0\ge1/25.
\]
The long lower bound follows from §3 or (6); \(e_0\ll X^{1/2}L/Y\). The square-sieve expectation in §4.1 gives \(s_0=\log(2Y)(G_1(R_s)^{-1}+O(R_s^4/Y))\le144+o(1)\). Indeed \(G_1(R_s)\ge\sum_{j\le R_s}1/j\) and \(h\ge Y^{1/9}\). For \(v_0=c_\nu+o(1)\), use (22) at \(q=1\), where no characters are excepted. Sum the moving sums over interior starts, whose count is \(Y+O(\sqrt h)\), and apply Cauchy–Schwarz. Each interior coefficient is counted the same \(\asymp\sqrt h\) times, and the boundary of \(O(\sqrt h)\) sites has total mass \(o(Y)\) by the individual divisor bound. Rounding the common window length gives a relative \(O(1/\sqrt h)\) error. Since \(c_\nu>1/20\), the displayed rational floor follows. At the improved exponent the imported long-side Buchstab losses are aggregated in §5.2.

These four means have the positive difference
\[
 (a_0-e_0)s_0-(a_0+e_0)(s_0-v_0)
   =a_0v_0-e_0(2s_0-v_0)\ge 51/2000000>0.                               \tag{13}
\]
This verifies the density test for the actual Fourier-controlled split. Positivity on short target windows uses (11)–(12) and the model estimates in addition to (13). [Grimmelt, Lemmas 3.3 and 5.1](https://arxiv.org/pdf/1910.05187v2) · [Lean sparse convolution loss](../../lean/VectorSieveShort1Plus1/VectorSieveShort1Plus1/Goldbach.lean) · [Exact coefficient margins](results.json)

### 5.2. A separate one-cell Buchstab integral

Two different density calculations are relevant. For (3) the published input is simply \(c_\nu>1/20,\ c_\omega>9/100\). There is no subtraction of majorants. These inequalities alone cannot certify a four-weight difference. On a singleton take \(a=b=1,\ l=1/10,\ u=2,\ s=2,\ t=19/10\). All sandwich and positivity conditions hold, both lower means exceed Grimmelt's numerical floors, and \(ls-ut=-18/5\).

Here are actual sieve weights for which the **four-weight density test** can be certified on both scale ranges. The computation exposes the distinction between density and the Fourier hypothesis. Take
\[
 \alpha=99999/200000,\quad z=Y^\alpha,\quad
 S(n)=1_{\{n\in I,\ P^-(n)>z\}},\qquad
 D(n)=1_{\{n\in I,\ n=pr,\ z<p\le r,\ p,r\ {\rm prime}\}}.
\]
The smallest prime factor is denoted by \(P^-\). For large \(Y\), \(z^3>2Y\); thus the one-step Buchstab subtraction \(S-D\) is exactly the prime indicator on \(I\). Each rough product of two primes, including a square, occurs once by the ordering. Set \(s=(\log Y)S,\ t=2(\log Y)D\). Their difference is a true minorant with **negative** weight on these products.

The normalized density of \(D\log Y\) is
\[
 b=\lim_{Y\to\infty}\frac{\log Y}{Y}\sum_n D(n)
   =\int_{\alpha}^{1/2}\frac{du}{u(1-u)}.
\]
To see this, sum the prime count \(\pi(2Y/p)-\pi(Y/p)\) over \(z<p\le\sqrt Y\), and use the prime number theorem and partial summation with \(u=\log p/\log Y\). Its relative error is uniform since \(Y/p\ge\sqrt Y\). The strip \(\sqrt Y<p\le\sqrt{2Y}\) contributes \(O(Y/\log^2Y)\) pairs. The normalized short means are \(c_s=1+b,\ c_t=2b\). On this cell,
\[
 u(1-u)-\alpha(1-\alpha)=(u-\alpha)(1-u-\alpha)\ge0,\quad
 b\le\frac{1/2-\alpha}{\alpha(1-\alpha)}
     =\frac{200000}{9999999999}<\frac1{49000}.                           \tag{14}
\]
The lab also evaluates upper and lower sums on eight rational cells. Lean proves the upper bound for every tagged partition in an arbitrary linearly ordered field. For a nonnegative cell width, the height is the positive solution of \(v\,u(1-u)=1\). The denominator inequality in (14) bounds the weighted height. Summation and the total width \(1/200000\) give \(49000\sum \mathrm{width}\cdot v\le1\). The same bound holds for any value approximated by those sums. The usual Riemann integral has this property by continuity.

Use \(u_1(n)=1_J(n)\log(2X)(\sum_{d\mid n}\lambda_d)^2\) for the large-side majorant with the \(d=1\) progression sieve of §4.1 (here \(d\) inside the sum is a divisor index). It dominates \(\Lambda'1_J\); its normalized mean per site is at most \(10\) for large \(X\). Above \(21/40\) take \(l=\omega\) from §3. Above \(13/25\) one can use an equally explicit Buchstab lower weight for the **density test**. Sift \(J\) at \(X^{2/5}\), subtract each remaining unordered product of two primes once, and subtract each remaining prime square once more. Multiply by \(\log(\min J)\). Since \(X^{6/5}>2X\) for large \(X\), this is the prime indicator minus a prime-square indicator, scaled from below. The extra square mass is \(O(\sqrt X\log X)=o(Y)\). The proof of (6) at modulus 1 gives limiting lower mean at least \(1/250\) per site, so \(1/1000\) is a common conservative lower bound. The weights use only finite Buchstab subtractions and an upper-bound sieve. Their nearly complete sieving can be costly on the Fourier side.

With means normalized separately by \(|J|\) and \(Y\), the lower limit of the factored density obeys
\[
 c_l c_s-c_{u_1}c_t\ \ge\
       (1/1000)(1+b)-10(2b)\ \ge\ 29/49000>0.                            \tag{15}
\]
The published-scale long weight gives the stronger margin \(9/100-20/49000=439/4900\). These lower-limit statements also cover moving large-side means. In particular the total four-weight convolution mass, **summed over its full output support** and divided by \(|J|Y\), has this positive lower limit by finite convolution summation. A lower bound for each typical target in a much shorter window needs frequency estimates as well. Indeed \(s-t/2\) is exactly \((\log Y)1_{\mathbb P\cap I}\): separate model estimates for these two particular short pieces would also approximate the raw prime indicator. Equations (14)–(15) supply a rational certificate without attributing such a result to Grimmelt. Sections 3 and 4 prove the typical-target bound through the model route.

Li's own lower density uses a different, multidimensional decomposition. At \(0.52\) his v8 Appendix 2, Table 1, reports upper losses \(0.241\) (used twice) and \(0.514\), leaving \(1-2(0.241)-0.514=1/250\). The lab and Lean check the sum of the thirteen reported \(C\)-region bounds and this subtraction. They do not recalculate those integrals. The independent enclosure (14) concerns the explicitly defined short-side weights above. [Li v8, Thm. 2 and Appendix 2, Table 1](https://arxiv.org/pdf/2308.04458v8) · [Rational and finite certificates](results.json)

## 6. Exponent and citation audit

For any base \(b\in\{21/40,13/25\}\) and \(b/9<\theta\le1\), choose
\[
 b<y<\min(1,9\theta),\qquad
 0<\epsilon<1/100,\qquad y(1/9+2\epsilon)<\theta.
\]
The strict gaps absorb all floors. Apply (1) with an intermediate \(1/9<\sigma<\theta/y\). For \(\theta\) near 1 the cover in §2 removes any need for \(H\le Y\). The threshold product for the *certified input ranges* is an infimum: \(y\ge b,\ \sigma\ge1/9\) always gives \(y\sigma\ge b/9\). Equality of these limiting exponents does not remove the strict margins in the localized proof. The exact comparison is
\[
 (13/25)/9=13/225=7/120-1/1800
  < (21/40)/9=7/120 < (21/40)(8/33)=7/55 .
\]

If \(\theta>1\) is also included in the question, \(H=\lfloor X^\theta\rfloor\) is then longer than its start. Put \(T=X+H\), choose \(13/25<b<b'<1\) and take \(Y=\lfloor X^{\theta b}\rfloor\asymp T^b\). Discard \(n\le T^{b'}\), at cost \(O(H(\log X)^{-A})\) for every \(A\). In the remaining windows \(U\gg T^{b'}\gg Y\) and \(U^{13/25}=o(Y)\) uniformly; use the upper sieve of §4.1 with \(R=\lfloor U^{1/8}\rfloor\). The same short weight and core proof then give (1), with \(\log T\asymp_\theta\log X\). Here the exponent of \(Y\) relative to **the left endpoint \(X\)** is \(\theta b\), which can exceed 1. The standard short-interval statement at the start uses \(H\le X\).

| Long exponent \(y\) | To beat \(7/120\) one needs \(\sigma<\) | To beat \(13/225\) one needs \(\sigma<\) |
|---|---:|---:|
| \(13/25\) | \(35/312\) | \(1/9\) |
| \(21/40\) | \(1/9\) | \(104/945\) |
| \(53/100\) | \(35/318\) | \(52/477\) |
| \(17/30\) | \(7/68\) | \(26/255\) |

Thus increasing \(y\) alone cannot beat either product with the corresponding certified short input. This calculation does not prove a universal barrier on all sieve decompositions. In particular, (22) is much stronger than positivity of a Buchstab integral. As a concrete counterexample to that implication, restrict \(\log p\) on \(I\) to primes \(p\equiv1\bmod3\). Its normalized density is \(1/2\) by the prime number theorem in a fixed progression. For the nonprincipal character mod 3 the twisted weight is the same nonnegative weight. Summing its moving length-\(\asymp\sqrt h\) sums over starts counts each interior term \(\asymp\sqrt h\) times; the interior has mass \(\gg Y\). Cauchy–Schwarz gives squared sum \(\gg hY\), contradicting the log saving in (22). At \(q=3\) the exceptional-character set in that condition is empty for large \(Y\). Refining a numerical quadrature does not test this condition.

**Source checks, through 2026-11-29.**

- **Endpoint density in the original BHP argument.** Theorem 1 treats \([x-x^{0.525},x]\) for every sufficiently large \(x\). On p. 562 the authors finish the ordinary forward interval count with the explicit residual \(1-.30-.06-.21-.34=.09\). They also describe which regions lose savings as the exponent decreases. Thus their endpoint density has a positive numerical lower bound. The small-modulus, signed and prefix-uniform estimate used here is supplied by Grimmelt (29). [Baker–Harman–Pintz, Thm. 1 and p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf) · [Grimmelt, Lemma 5.1](https://arxiv.org/pdf/1910.05187v2)
- **Reflected minorants.** Alweiss–Luo Thm. 2.3(i)–(iii) gives one common lower arithmetic function and a progression-error sum for \(x^{0.525}\le z\le x,\ Q\le z x^{-0.525+\epsilon_0}\), \(\epsilon_0>0\) absolute. This does not supply the two tight classical densities at \(0.525\). Grimmelt's Lemma 5.1 gives the strictly positive floor \(0.09\) for the long minorant at \(21/40+\epsilon\). It therefore does not force the floor to tend to zero as the positive margin shrinks. [Alweiss–Luo, Thm. 2.3 and §5](https://arxiv.org/pdf/1707.05437) · [Grimmelt, Lemma 5.1](https://arxiv.org/pdf/1910.05187v2)
- **Li.** The first column of v8 Thm. 2 gives lower constant \(>.004\) and upper constant \(<2.874\) for ordinary prime counts at exponent \(0.52+\epsilon\). At \(0.525+\epsilon\) its table gives \(>.249,\ <2.347\). Thm. 3 supplies the small-modulus lower bound used in §4. Thm. 6 states the smaller almost-all binary exponent. Thm. 7 counts the existence of a Goldbach number somewhere in an interval. The remark about ignoring epsilon in §7 is not a tabulated progression theorem at an explicit exponent below \(13/25\). The v8 preprint is dated 16 October 2025. [Li, arXiv version record](https://arxiv.org/abs/2308.04458v8) · [Thms. 2, 3, 6 and 7](https://arxiv.org/pdf/2308.04458v8)
- **Dirichlet polynomials.** Guth–Maynard Cor. 1.3 treats raw prime asymptotics uniformly from \(x^{17/30+\epsilon}\) to \(x^{0.99}\). Their Cor. 1.4 starts at \(X^{2/15+\epsilon}\) for almost all starts in \([X,2X]\). Neither supplies (22) below \(1/9\). Li's October 2026 Thm. 1 improves trilinear ranges under a prime-factored hypothesis and factor-length conditions; its ensuing remark changes the relevant parameter at \(\theta=.52\) from \(2/25\) to \(19/225\). That parameter is a bound on a Dirichlet-polynomial factor length, not a new output exponent for (1). [Guth–Maynard, Thm. 1.1 and Cor. 1.3–1.4](https://arxiv.org/pdf/2405.20552) · [Li, Thm. 1 and subsequent remark](https://arxiv.org/pdf/2610.18923)
- **Short-side prime theorems.** Li's almost-all prime Thm. 1.1 at exponent \(1/21.5+\epsilon\) counts primes in ordinary short intervals at almost all starts in a dyadic block. Its Goldbach-gap application, Thm. 7.1 in the inspected arXiv PDF, concerns at least one Goldbach number per interval. Neither conclusion provides the twisted mean squares (22), even with substitution \(\sigma/2=1/21.5\). MRT Prop. 3.4(ii), (63), applies to the raw dyadic von Mangoldt or divisor function at \(\sigma\ge8/33\), with a shift range and minor-arc reference fraction specified there. Its localized energy method is reusable at other scales only after providing the corresponding estimates for the chosen weights. [Li, Thms. 1.1 and 7.1](https://arxiv.org/pdf/2407.05651) · [MRT, Prop. 3.4, (62)–(63)](https://arxiv.org/pdf/1707.01315)
- **Long averages over moduli.** Li's November 2026 Thm. 1.1 gives an estimate for a fixed nonzero residue, averaged over products of two moduli in its region (5), with divisor-bounded bilinear weights. Its prime count runs up to \(x\) and its error is \(O_A(x\log^{-A}x)\). Prefix subtraction at endpoints separated by \(X^y\) leaves an error too large for (6) at \(y<1\). [Li, Thm. 1.1 and (5)](https://arxiv.org/pdf/2611.29075)
- **Other inputs and citation correction.** Matomäki–Merikoski–Teräväinen Thm. 1.2 gives an ordinary prime-count lower bound at exponent \(39/40\). Starichkova Thm. 2.3 assumes specific zero-free and density estimates and a relation on their parameters. Neither gives (6) below \(0.52\) or the short-character condition here. The identifier 1707.05164 in the brief belongs to a signal-analysis paper. The Matomäki–Shao paper referenced in Grimmelt's introduction is arXiv:1512.03213, about a ternary problem. [MMT, Thm. 1.2](https://arxiv.org/pdf/2401.17570) · [Starichkova, Thm. 2.3](https://arxiv.org/pdf/2411.01845) · [arXiv identifier check](https://arxiv.org/abs/1707.05164) · [Matomäki–Shao, Thms. 1.1–1.2](https://arxiv.org/pdf/1512.03213)

The smaller audited product comes from the long factor, via a preprint that already states the unrestricted result. No independently verified short-character input below \(1/9\) or claim of priority is made here.

## 7. Computational and formal evidence

The Python lab enumerates 3,201 distinct pairs of supports and every attainable target for each. It checks the true, mixed and four-weight coefficients by direct integer convolution, including their exact nonnegative slack. There are **208,001** interval/target pairs, including **104,792** even targets. All satisfy the four-weight inequality. For the §5.1 construction it tests 140 exact Selberg–Ramanujan expansions and 439 convolution identities with a finite test minorant. It also checks both rational density certificates, historical margins, and the threshold table. On a correlated distribution on reduced residues mod 210 it verifies (8), the rectangular cutoff correction, coordinate centering and the singleton-prime cancellations. [Lab](vector_sieve_short_lab.py) · [Exact output](results.json)

The zero-dependency Lean package proves (2), the specialization to Harman, the lower bound (3), the \(770\) calculation, finite Bessel and Parseval, the localized two-product bound from the smoothed kernel inequality, the Euler-product incidence bound in (10), the sparse convolution identity (11), and both rational margins. The block theorem for (11) gives both a positive vector coefficient and a count of actual prime pairs on the same exceptional-set complement. The window cover and the bound by the binary logarithm give a count expressed entirely in natural numbers. An unconditional finite instance verifies at least two ordered pairs with \(35<p\le70\) for each even \(100<n\le132\). The infinite specialized Lean theorems take the analytic input as an argument. The smoothing-kernel estimate, external prime-distribution results and construction of the asymptotic inputs remain outside the Lean package. [Lean package and exact build commands](../../lean/VectorSieveShort1Plus1/README.md)
