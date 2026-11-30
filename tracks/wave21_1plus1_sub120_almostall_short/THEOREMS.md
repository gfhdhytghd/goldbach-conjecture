# Twisted short-interval dispersion and a parity obstruction in binary Goldbach

Wave 21, Track AO6 · 30 November 2026

## 1. Statements and scope

Write \(H=\lfloor X^\theta\rfloor,\ Y=\lfloor X^y\rfloor,\ I=(Y,2Y]\), and \(L=\log Y\). The counting function throughout is
\[
r_Y(n)=\#\{p:Y<p\le2Y,\ p\text{ prime},\ n-p\text{ prime}\}.
\]
For \(0<y<1\), the two prime ranges are disjoint for all sufficiently large \(X\). The following are the strongest full-window conclusions certified here. The strict inequalities matter.

| Analytic inputs | Range of \(y\) | Range of \(\theta\) | Infimum over \(y\) |
|---|---:|---:|---:|
| Published results | \(21/40<y<1\) | \(y/9<\theta\le1\) | \(7/120\) |
| Including Runbo Li v8, Theorem 3 | \(13/25<y<1\) | \(y/9<\theta\le1\) | \(13/225\) |

**Theorem A (inherited full-window result).** For each fixed pair in the corresponding row, some \(c>0\) works in every sufficiently large window. For every fixed \(A>0\), all except \(O_A(H(\log X)^{-A})\) even \(n\in(X,X+H]\) satisfy \(r_Y(n)\ge cY/(\log X)^2\). For a specified \(\theta\) above an infimum choose \(b<y<\min(1,9\theta)\), where \(b\) is the long-side exponent in that row. The proof with localization of both the targets and the small summand is AM6, §§1–4. It uses Grimmelt's *same* minorant in both the mean and the Fourier comparison. The preprint supplies the long-prime progression bound. [AM6, Theorems 1–2](../wave19_1plus1_sub055_almostall_short/THEOREMS.md) · [Wave 12](../wave12_1plus1_vector_sieve_short/THEOREMS.md) · [Grimmelt, Lemmas 3.3 and 5.1](https://arxiv.org/pdf/1910.05187v2) · [Li v8, Theorem 3](https://arxiv.org/html/2308.04458v8#S7)

The Type I estimate in §2 reaches \(M\le Y^{(1+a)/2-\eta}\) with divisor-bounded coefficients, uniformly in the full modulus range. Section 3 handles two smooth unrestricted factors with a polynomial multiplier. An explicit Buchstab minorant has ordinary density above \(0.117\) and admits twisted estimates on specified trilinear recoveries. At the sifting cutoff \(z=\lceil Y^{1/5}\rceil\), all two-prime length profiles in \([1/3,1/2]\) defeat the available direct strict-power monomial tests at some amplitude. Replacing their negative rows by level-limited divisor upper bounds instead forces the normalized mean below \(-0.13\), even with every positive leaf retained. Theorem H proves this without a parity or character-sum conjecture. The optimal almost-all Goldbach exponent remains open in this analysis.

To specify the missing implication, put \(h=Y^{2a}\), \(q\le Y^a\), \(\ell=\lfloor qY^a/3\rfloor+1\), and \(w_t=\#\{n\in I:t-\ell<n\le t\}\) for integer \(t\). A single \(Y^a\)-rough short weight \(\nu\le 1_I\Lambda'\), with suitable divisor norms, must satisfy, for some \(c_\nu\gg1\) and every precision \(B\),
\[
 \sum_{\chi\bmod q,\ \chi\notin E_q}\sum_{t\in\mathbb Z}
 \left|\sum_{t-\ell<n\le t}\nu(n)\chi(n)
             -1_{\chi=\chi_0}c_\nu w_t\right|^2
 \ll_B Y\ell^2 L^{-B-1},\qquad |E_q|\ll_B \sqrt q\,L^{-2B}.                 \tag{1}
\]
The constant used for centering may be the calibrated density at \(Y\), bounded below independently of \(Y\), as in the reduction. At \(q=1,2\) the exceptional sets are empty for large \(Y\). Here \(\Lambda'(p)=\log p\) on ordinary primes and is zero elsewhere. A proof of (1) would yield the strict ranges \(\theta>2ay\). Values \(21/400,\ 13/250\), and the entries below \(1/20\) in the ledger are conditional products at the indicated \(a\). [AM6, (6) and §4](../wave19_1plus1_sub055_almostall_short/THEOREMS.md) · [Grimmelt, (20)–(24)](https://arxiv.org/pdf/1910.05187v2)

## 2. Dispersion with one unrestricted integer

**Theorem B.** Fix \(0<a<1/2\), \(1\le M\le Y\), and coefficients on the half-open dyadic interval \(M\le m<2M\) satisfying \(|a_m|\le L^C\tau_j(m)\) for fixed \(j,C\). Take integer \(M\) for simplicity, or round the endpoints with a constant change in the counting bound. Let \(S_\chi(t)\) be the sum in the question. Put
\[
 A_q=\frac{\varphi(q)}q\sum_{(m,q)=1}\frac{a_m}{m}.
\]
Then, with no characters removed, the energy of \(S_\chi(t)-1_{\chi=\chi_0}A_q w_t\), divided by \(Y\ell^2\), is at most
\[
 Y^{o(1)}\left[\frac{q}{\ell}\left(1+\frac{M^2}{Y}\right)+\frac{\ell}{Y}\right].
                                                                            \tag{2}
\]
In particular each fixed \(\eta>0\) gives all logarithmic precisions for \(M\le Y^{(1+a)/2-\eta}\). Quantifiers in \(Y^{o(1)}\) permit a positive power smaller than the fixed margins \(\min(a,2\eta,1-2a)\).

*Proof.* On the interior \(Y+\ell\le t\le2Y\) use real \(t\). Let \(b\) be a unit modulo \(q\). The count with \(mr\equiv b\pmod q\) is a sum over \((m,q)=1\) with \(r\equiv b\bar m\pmod q\). For fixed \(m\) this last box count is a periodic function of \(t\) with period \(qm\). Its mean is \(\ell/(qm)\). Its \(k\)-th nonconstant term equals
\[
 c_{m,k}\,e(kt/(qm))\,e(-kb\bar m/q),\qquad
 c_{m,k}=\frac{1-e(-k\ell/(qm))}{2\pi i k}.
\]
This holds in \(L^2\) and away from the jumps with the ordinary Fourier convention. Multiplicative character orthogonality gives exactly \(\varphi(q)\) times the sum of the squared centered reduced-class counts. Its zeroth Fourier term in the principal character is \(A_q\ell\), including \(q=1\). Every other character kills that term. Enlarge the **centered squares** from the units to all additive residues, using the displayed polynomial for the extension. Additive orthogonality then imposes
\[
 k\bar m=l\bar n\pmod q \quad\Longleftrightarrow\quad q\mid kn-lm.
\]
The multiplicative and additive orthogonality factors together are \(\varphi(q)q\). This treatment includes induced characters of every conductor, all incomplete periods, and \(q=2\).

For \(K\le |k|<2K\), \(K\) dyadic, the coefficient is
\(\ll\ell(qM)^{-1}\min(1,K_0/K)\), \(K_0=qM/\ell\). Majorize the \(t\) interval by \(\Phi(t/Y)\) with \(\Phi\) nonnegative Schwartz, at least one on \([1,2]\), and with compactly supported Fourier transform. A suitable rescaling and translate of the square modulus of an inverse smooth bump gives such a function. Its Gram integral vanishes unless \(|kn-lm|\le CqM^2/Y\). Its absolute size is \(O(Y)\).

Fix \(m,k\) and put \(g=(m,|k|)\). Write \(kn-lm=qj'\). Since \((g,q)=1\), \(g\mid j'\). There are at most \(1+2CM^2/(gY)\) choices of \(j'\). For each choice, \(n\) lies in one residue class modulo \(m/g\), and \(l\) is then unique. A half-open interval of length \(M\le m\) supplies at most \(g\) choices. In particular the diagonal \(j'=0\) is counted even when nontrivial collinear multiples occur. Summing gives
\[
 \#\{(m,k,n,l)\}\ll MK(\log(2M)+M^2/Y).
\]
Indeed \(g\le\sum_{d\mid m,\ d\mid k}d\). For \(d\le 2\min(M,K)\) the two numbers of multiples are \(O(M/d)\) and \(O(K/d)\), also for signed \(k\). Divisor-bounded coefficients cost \(Y^{o(1)}\) in the resulting absolute bound. Thus the squared shell norm divided by \(Y\ell^2\) is
\[
 \ll Y^{o(1)}\frac{K}{M}\left(1+\frac{M^2}{Y}\right)\min(1,K_0/K)^2 .
\]
Sum square roots by Minkowski. The square of \(\sum_K\sqrt K\min(1,K_0/K)\) is \(O(K_0)\), also when \(K_0<1\). The dyadic tail converges, justifying passage from Fourier polynomials to the box count. The \(q\) factors above have used \(\varphi(q)/q\le1\).

For either clipped end there are \(O(\ell)\) integer endpoints. At each endpoint the recorded coefficient at a site has absolute value at most \(Y^{o(1)}\). Residue orthogonality and Cauchy give family energy \(O(\varphi(q)(1+\ell/q)\ell Y^{o(1)})=O(\ell^2Y^{o(1)})\). The single principal reference satisfies the same bound. Interior counts are constant for \(t\) between successive integers, with constant principal reference. Their integral therefore gives the interior integer sum up to an endpoint already covered. This proves (2).

**Smoothing and conductors.** If a transition of width \(\Delta=\ell L^{-2B}\) is desired, let \(b_n=\sum_{m\mid n}|a_m|\). For an endpoint error supported on \(O(\Delta+1)\) consecutive sites with multipliers of absolute value at most one, residue orthogonality and Cauchy first cost \(\varphi(q)(1+O(\Delta/q))\) times the sum of \(b_n^2\) in the transition. Summation over endpoints counts each \(n\) at most \(O(\Delta+1)\) times. The global divisor second moment is \(\sum_{n\asymp Y}b_n^2\ll YL^{C_0}\), from \(\tau_j*\mathbf 1=\tau_{j+1}\) and the usual fixed-divisor-power bound. Since \(\Delta/q\gg Y^a L^{-2B}\to\infty\), the total is \(O(Y\Delta^2 L^{C_0})\), including repeated and incomplete residue blocks. The periodic proof already accepts sharp windows. The primitive-character kernel itself is not a congruence delta (at \(q=3\) its value at \(1,2\) is \(-1\)). For modulus \(q_1>1\) the zeroth primitive Fourier mode vanishes. For conductor one, excluding the primes dividing \(q\) gives exactly \(A_q\). The residue proof performs these operations before any absolute-value estimate and requires no truncation of divisors of \(q\).

**A counterexample to discarding large conductor divisors before centering.** Fix any positive integer \(K\), write \(Z=cL\) with \(0<c<\min(a,1)/2\), and take \(q\) to be the product of the primes in \([Z/2,Z]\). The PNT gives \(q\le Y^a\). In the principal row \(m=1,\ a_1=1\), expanding \(1_{(r,q)=1}\) and keeping \(e\mid q,\ e\le L^K\) keeps exactly the squarefree products of at most \(K\) of these primes for all large \(Y\). Write \(s_j\) for the \(j\)-th elementary symmetric sum of their reciprocals. For each fixed \(j\), \(s_j\asymp_j(\log L)^{-j}\) by the PNT and \(p\asymp L\). Also \((j+1)s_{j+1}\le s_1s_j\) and \(s_1\to0\). Thus the omitted principal zero mode has absolute value \((1+o(1))s_{K+1}\gg_K(\log L)^{-(K+1)}\). On every complete period of integer endpoints the mean omitted window sum equals \(\ell\) times that zero mode. An interior union of complete periods has length \((1-o(1))Y\). Cauchy gives normalized squared error \(\gg_K(\log L)^{-2(K+1)}\), larger than \(L^{-B}\) for every fixed \(B>0\). This disproves a uniform log-power truncation of the **uncentered** tail, even when \(K\) was chosen after \(B\). If the full principal term is kept separately the counterexample concerns only the discarded zero mode. An individual \(1/e^2\) energy bound cannot on its own pay for the coherently added principal means. Formula (2) retains all of them.

**Sharpness of the hypotheses and of the counting argument.** With only \(\sum|a_m|\ll ML^C\), as in AM6's elementary row, (2) fails. At \(q=1\) put the single coefficient \(a_m=m\), for \(m>\ell\). On each complete period the error \(m1_{\text{hit}}-\ell\) has squared sum \(m\ell(m-\ell)\). The full periods alone give normalized energy at least \((1-O((m+\ell)/Y))(m/\ell-1)\) when \(m=o(Y)\). Already \(m\sim Y^a\) disproves log saving. For \(M\le Y^{a-\eta}\), subtract full periods. A remainder shorter than \(q\), including its centered principal coordinate, has character-family norm \(O(q)\) per \(m\). Minkowski gives relative energy \(O(M^2Y^{-2a}L^{O(1)})\), also for clipped intervals. The sharp limiting exponent under this \(L^1\) hypothesis is \(a\).

For bounded coefficients there is a different sharpness statement. Set \(q=1\), take \(a_m=1\), and use \(k\asymp cM/\ell\) with a small fixed \(c>0\). There are \(\asymp M^2/\ell\) such pairs at the critical scale, all with \(|c_{m,k}|\gg \ell/M\). All \(k/m\) lie in an interval of length \(O(1/\ell)\). Partition it into \(O(Y/\ell)\) bins of sufficiently small length \(\asymp 1/Y\). Near zero \(|\widehat\Phi|\) is bounded below. Cauchy gives \(\gg M^4/(Y\ell)\) same-bin ordered pairs. Their **absolute Gram majorant**, after normalization, is \(\gg M^2/(Y\ell)\). Thus \((1+a)/2\) is the exact limiting power for this near-frequency absolute counting proof. The signed or complex correlations may cancel. This argument makes no upper limit claim for other dispersion methods.

**Common centering.** Each Type I row has its own \(A_q\). The single row \(m=1,\ a_1=1\) has \(A_1=1,\ A_2=1/2\). Comparing two sequences termwise only centers the difference if their row main terms match to the required accuracy. For a completed weight supported on numbers with all prime factors \(>Y^a\), \(\nu\chi_0=\nu\) for every \(q\le Y^a\). For such a divisor-bounded weight, a calibrated principal estimate at \(q=1\) does propagate to all these principal characters. Indeed \(\ell_q=q\ell_1+O(q)\). Tile by \(q\) shifted intervals of length \(\ell_1\), handling the \(O(q)\) extra or missing sites with the pointwise \(Y^{o(1)}\) bound. Translation and Minkowski multiply the initial norm by at most \(q\), while the normalized remainder is \(O(Y^{-2a+o(1)})\). A positive ordinary limiting mean alone does not give the calibration at arbitrary log precision.

## 3. Two unrestricted smooth factors

**Theorem C.** Let the coefficient polynomial be \(A_\chi(s)F_{1,\chi}(s)F_{2,\chi}(s)\), where \(A_\chi\) is dyadically supported on \(m\asymp M=Y^{m_0+o(1)}\) with divisor-bounded coefficients, and \(F_{i,\chi}(s)=\sum_n w_i(n/N_i)\chi(n)n^{-s}\). Each \(w_i\) is a fixed smooth compactly supported function on \((0,\infty)\). Allow fixed log factors by differentiation or partial summation with the same derivative bounds. Suppose \(MN_1N_2\asymp Y\) and \(N_i\ge Y^\eta\). Put \(q=Y^r,\ T=(Y/\ell)L^C\) for a fixed large \(C\). In the range \(T\ge q^{3/5}\), form the continuous principal comparison by retaining \(A_{\chi_0}\), and using the two measures \((\varphi(q)/q)w_i(u/N_i)\,du\) in multiplicative convolution. The character-family integral on \(\Re s=1/2\), after subtraction of this model, divided by \(Y\), is
\[
 \ll Y^{o(1)}\{Y^{-a}+Y^{(1-a)/2+2m_0+r/2-1}+Y^{-\eta}\}.                \tag{3}
\]
In particular \(m_0\le1/4-\eta\) works uniformly at the \(a\)'s of this paper. This includes the \(M^2N^4\) mean square when the two free factors coincide. The letters in that notation refer to the powers of the polynomials in the integrand.

*Proof.* At \(s=1/2+it\), Mellin inversion of \(w_i\), followed by a shift to \(\Re z=0\), writes \(F_i=P_i+R_i\). Here
\[
 P_i=1_{\chi=\chi_0}\,(\varphi(q)/q)N_i^{1-s}\widetilde w_i(1-s),\qquad
 R_i=(2\pi)^{-1}\int_{\mathbb R}\widetilde w_i(iv)N_i^{iv}L(s+iv,\chi)\,dv .
\]
The Mellin kernels decay faster than any power. The model is exactly \(A P_1P_2\). In the two mixed terms there is only one principal character. On bounded or growing heights \(|R_i|\ll q^{o(1)}(1+|t|)^{O(1)}\) for that character, by the zeta functional equation and the missing Euler factors. Using \(|A|\ll M^{1/2}Y^{o(1)}\) and the rapid decay of \(P_i/N_i^{1/2}\), these squared integrals cost \(Y^{o(1)}M(N_1+N_2)\ll Y^{1-\eta+o(1)}\).

For \(A R_1 R_2\), use Cauchy in the two kernels and then Cauchy on \(|L(t+u)|^2|L(t+v)|^2\) with measure \(|A(t)|^2dt\) summed over characters. Translate each resulting fourth moment, rephasing the coefficients of \(A\) by a unit complex number. Apply Harman–Watt–Wong, Theorem 1, at \(T'=T+|v|+1\). For polynomial coefficients \(b_m\) in the convention \(m^{-it}\) its bound is
\[
 \ll \varphi(q)(T')^{1+\epsilon} M\max |b_m|^2
                 (1+q^\vartheta(qT')^{-1/2} M^2).
\]
The estimate includes all characters of the fixed modulus. We weaken the admissible spectral exponent to \(1/2\). On the half-line used here \(M\max |b_m|^2\le Y^{o(1)}\). Integrating the rapidly decreasing kernels and using \(qT=Y^{1-a+o(1)}\) gives (3). Quantities \(Y^{o(1)}\) from published bounds with \(\epsilon\) mean that \(\epsilon>0\) may be chosen after the strict margins. For the pilot slab \(19/100\le m_0\le21/100\), all four vertices in \((r,m_0)\), including the condition \(3r/5<1-a-r\), are recorded for each \(a\). [Harman–Watt–Wong, *Quarterly Journal of Mathematics*](https://doi.org/10.1093/qmath/hah004) · [Watt's statement of Theorem 1, p. 2480](https://publications.mfo.de/bitstream/handle/mfo/2865/OWR_2004_46.pdf#page=58)

Petrow–Young's Duke Theorem 1.4 with its subgroup parameter equal to the conductor gives the unamplified fourth moment \(O_\epsilon((qT)^{1+\epsilon})\). For a modulus without a primitive character use its primitive conductors, restoring omitted Euler factors at cost \(q^{o(1)}\) and using \(\sum_{d\mid q} d\le q\tau(q)\). With the trivial bound for \(A\) this gives a rigorous Type \(I_2\) row for \(m_0<a\) with a fixed margin. Deriving the mixed range of (3) uses the extra polynomial in the Harman–Watt–Wong theorem. [Petrow–Young, Theorem 1.4](https://arxiv.org/pdf/1908.10346) · [Petrow–Young, 2020 *Annals* paper](https://annals.math.princeton.edu/2020/192-2/p03)

For the moving additive interval, Mellin Plancherel and averaging the intermediate endpoint give the weight \(\ll\min(\ell^2,Y^2/(1+|t|)^2)\). On dyadic tails \(V\ge T\) the full uncentered polynomial has integral \(\ll(qV+Y)L^{O(1)}\) by the fixed-modulus hybrid mean value and the global squared divisor norm. The continuous model decays by either Mellin factor. The relative tail is \(O(L^{O(1)}[(q/\ell)L^{-C}+L^{-2C}])\). Sharp clipping to \(I\) affects only \(O(\ell)\) additive endpoints when the interior uses the uncut polynomial. Their cost is as in §2. The model density is \(Y^{o(1)}\) on its support since the continuous convolution at \(x\) is \(\ll\sum_{m\asymp M}|a_m|/m\). Moving its endpoints by a unit gives a negligible relative error. This also reconciles real and integer endpoints for the continuous reference. Thus (3) gives the additive mean square for this explicitly centered row. [AM6, proof following (6)](../wave19_1plus1_sub055_almostall_short/THEOREMS.md) · [Matomäki–Radziwiłł–Tao, hybrid mean-value lemma](https://arxiv.org/pdf/1707.01315v3)

## 4. A pointwise comparison on actual factorizations

Set \(\sigma=1/5,\ z=\lceil Y^\sigma\rceil\) and \(R(n)=1_{(n,\prod_{p<z}p)=1}\). For \(n\in I\), let \(d_1<\cdots<d_k\) be its distinct proper prime divisors with \(d_i^2\le2Y\). The list is empty exactly when \(n\) is prime, since a composite has a prime divisor at most \(\sqrt n\). For any subset of the \(k-1\) positive leaves after the least divisor, let \(J(n)\) be the number retained. Take \(J=0\) if \(k=0\). Then
\[
 b(n)=1_I(n)R(n)(1-k+J(n))\le 1_{I\cap\mathbb P}(n).                      \tag{4}
\]
This is the two-step Buchstab identity with chosen positive terms discarded. The complete recovery is \((k-1)_+\). In the usual notation the negative first row is \(-S(\mathcal B_p,z)\) and its corrections are \(+S(\mathcal B_{p\,p_2},p_2)\) for \(z\le p_2<p\). The least divisor \(p_2\) gives the unique positive correction for a fixed \(p\). This also handles repeated prime factors. The weight \(\nu_{\rm raw}=Lb\) lies below \(1_I\Lambda'\). The order comparison applies to the real integer \(b(n)\) before inserting characters. A complex twisted sum has no corresponding order relation.

For a divisor level \(D\) take a lower envelope \(l_D\le R\). For each \(z\le p\le\sqrt{2Y}\), use an upper envelope \(u_p\ge R\) with level \(D_p\). A second pointwise minorant on \(I\) is
\[
 F(n)=l_D(n)-\sum_{\substack{z\le p\le\sqrt{2Y}\\p\mid n}}u_p(n/p)+R(n)J(n).
                                                                            \tag{5}
\]
Here \(R(n/p)=R(n)\). For rough \(n\), the subtracted sum bounds \(k\) from above. For nonrough \(n\), the first term is nonpositive and each subtracted term is nonnegative. Therefore \(F\le b\). An external roughness mask on all of (5) would change its Type I expansion.

For explicit envelopes, order the primes below \(z\). On the empty list both values are one. When the next prime \(s>D\), stop with 0 for the lower envelope, 1 for the upper envelope. Otherwise use the same sign on the tail at level \(D\), minus \(1_{s\mid n}\) times the opposite sign on the tail at level \(\lfloor D/s\rfloor\). Induction with the exact rough-sift recursion proves both inequalities. This is a concrete signed truncation. Its quality is not assumed to equal that of optimal linear-sieve weights. Expanding gives sums of divisor indicators supported on \(d\le D\) for \(D\ge1\). Each branch selects distinct primes, so each product has at most one contribution for the chosen ordering. For \(p\ge z\) every tested divisor is coprime to \(p\), hence evaluating at \(n\) or \(n/p\) makes no difference when \(p\mid n\). The argument in §7 applies also to other upper and lower linear-sieve envelopes at these levels. [Finite factorization and envelope inequalities](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/Harman.lean) · [Divisor expansion and level](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/DivisorLevel.lean)

## 5. Trilinear recoveries and the binary test

For \(1/25<a\le1/18\) set
\[
 e=\min(10^{-4},(a-1/25)/10),\quad t_0=(1-a+e)/3,\quad u_0=(1-a+e)/2 .
\]
Retain both leaves on a factorization \(n=P_1P_2P_3\) with the factors prime in increasing order and
\(P_1\ge Y^\sigma,\ P_2\ge Y^{t_0},\ P_3\ge Y^{u_0}\). Use no other leaves. If \(a\le1/25\), keep none. The length triples, in increasing order, lie in the triangle \(s\ge\sigma,\ t\ge t_0,\ u=1-s-t\ge u_0\) up to \(O(1/L)\) boundaries. On this triangle \(s<t<u<1/2\) with fixed margins. For \(Y\) large each recovered integer has all three primes in the tested divisor list. The independent lower bounds thus realize the specified leaves without a nonrectangular cut in the Dirichlet polynomial. The final product is restricted to \(I\) in physical space.

**Proposition D (a full-height family test on the retained triangles).** In each independent dyadic triple, center the principal contribution by the continuous product of three prime densities \(dx/\log x\), with the same factor cutoffs. For any fixed log precision the centered family on that triple satisfies the scale of (1), allowing \(O_B(\sqrt q L^{-2B})\) exceptional nonprincipal characters. This assertion concerns the positive recovered terms. The other terms of (4) have separate estimates to satisfy.

*Proof.* At line 1 write \(P_i(t,\chi)=\sum_{p\in I_i}\chi(p)p^{-1-it}\), where \(I_i\) is a dyadic prime interval cut by the independent lower bounds. On a parent interval of length scale \(N_i\), the fixed-modulus hybrid mean-value inequality gives
\[
 \sum_{\chi(q)}\int_{-T}^T |P_i(t,\chi)|^{2k}\,dt
       \ll_k L^{O_k(1)}(1+qT/N_i^k).
\]
This follows by raising to the integer power and using the divisor second moment. It also holds at separated points per character by the differentiated-polynomial bound. For \((k_1,k_2,k_3)=(5,3,2)\) all three lengths \(N_i^{k_i}\) exceed \(qT\) with fixed power margin after dyadic constants. Their reciprocal sum is \(S=31/30\). Take \(\alpha=1/S<1\). Hölder bounds the integral of \(\prod |P_i|^{2\alpha}\) by the product of these moment bounds to the powers \(\alpha/k_i\). The remaining powers are \(\prod |P_i|^{2(1-\alpha)}\). Trivial suprema are \(O(1)\). A saving \(L^{-D}\) in one factor with arbitrary \(D\) absorbs all fixed log costs.

Here are details of the needed supremum. For \(q\ge L^K\), choose an integer \(k'\) so large that \(N_1^{k'}>q(2T+2)\) by a fixed power. For each character attaining \(|P_1|>L^{-D}\), choose an ordinate realizing this inequality. The preceding mean-value estimate for \(P_1^{k'}\) and its derivative bounds the sum of the individual maxima to the power \(2k'\) by \(L^{O_{k'}(1)}\). Indeed on a unit neighborhood the value squared is bounded by the integral of \(|G|^2+2|G G'|\), and a differentiated polynomial has an extra \(O(L)\) in coefficient size. Thus only \(L^{O_{D,k'}(1)}\) characters are exceptional. Union over all \(O(L^3)\) dyadic boxes and take \(K\) sufficiently large after fixing \(D\). Always treat the principal character separately.

For \(q\le L^K\) there is no need to remove any character. For nonprincipal characters, the dyadic prime polynomial at length \(N_i\ge Y^\sigma/O(1)\) is \(O_{D,K}(L^{-D})\) uniformly for \(|t|\le Y^{O(1)}\). For the principal character the same bound holds for \(|t|\ge L^{D'}\), with \(D'\) chosen sufficiently large. One derivation smooths the two factor endpoints on relative width \(L^{-J}\). On line 1 the endpoint error is \(O(L^{-J})\) even if all integers are counted. Apply Mellin inversion to the von Mangoldt sum, shift within the zero-free strip for \(-L'/L\) to \(\Re s=1-cL^{-2/3}(\log L)^{-1/3}\), and truncate the smoothing ordinate at a sufficiently large power of \(L\). For large ordinates Khale's region applies uniformly for \(q\le L^K\). At bounded ordinates the classical zero-free region with the Siegel bound \(1-\beta\gg_{K} L^{-1/3}\) suffices. Use a slightly narrower strip for the logarithmic derivative, which has a polynomial-in-\(L\) bound there by the local zero count. Initially truncate on the line \(1+1/L\). Rapid decay makes the discarded tail arbitrarily small, so no estimates at unbounded height are needed. The power saving in the log on the new line absorbs the smoothing derivatives. Remove prime powers by \(O(N_i^{-1/2}L^{O(1)})\), and remove the prime logarithm by partial summation uniformly in subsidiary endpoints. The principal pole yields the transform of \(dx/\log x\). Integration by parts or the sharp endpoint bound makes it \(O(L^{O(1)}/(1+|t|))\). For \(q>L^K\) the principal prime sums are still the untwisted ones, since all these primes exceed \(q\). At \(|t|\le L^{D'}\) ordinary PNT with the classical remainder and partial summation approximate all three by their continuous prime measures to arbitrary log precision, even after integration over these heights. [Khale, uniform Vinogradov–Korobov zero-free region](https://doi.org/10.1093/qmath/haae010) · [Grimmelt, small-conductor and exceptional-character estimates](https://arxiv.org/pdf/1910.05187v2)

This proves the required mean-square bound on line 1 away from the principal low-frequency model. On \(\Re s=1/2\) the same argument uses coefficients multiplied by \((p/N_i)^{1/2}\), which have bounded variation on each dyadic interval. Restore the factor \((N_1N_2N_3)^{1/2}\asymp Y^{1/2}\) for boxes meeting the product window. The additive transfer and tail bound are those of §3. Apply the product restriction at the moving endpoints. The uncut dyadic product has coefficients bounded by a fixed divisor function on its support, and only \(O(\ell)\) endpoints cross the clipping boundary. Polylogarithmically many boxes and the fixed factor \(L\) in the weight are paid for by increasing \(D\).

**Sharp length threshold for this test.** Consider just three individually prime factors with exponents \(s_i\in[1/5,1/2]\), \(\sum s_i=1\), certified by integer moments \(k_i s_i>1-a\) and strict Hölder surplus \(\sum1/k_i>1\). Each \(k_i\ge2\). Replace \(k_i>5\) by 5 since \(5/5>1-a\) when \(a>0\). Exhaust the twenty nondecreasing triples from \(\{2,3,4,5\}\). At \(a=1/18\) only \((2,3,5)\) has positive area. Monotonicity excludes all other profiles throughout \(0<a\le1/18\). Increasing its 5 to 6 already gives reciprocal sum 1. Its minimum sum of exponents is \(1/5+(1-a)/3+(1-a)/2\), which drops below one exactly for \(a>1/25\). At equality the triangle collapses to a point. Thus \(2/25\) is the sharp boundary for positive **area of these recoveries**. It gives no full-minorant exponent.

**Why direct evaluation of a balanced negative row fails with the proposed monomial tests.** For \(p=Y^v,\ .47\le v\le.49\), \(S(\mathcal B_p,p)\) in the interior has one residual prime (the cofactor is below \(p^2\) and has no smaller prime factor). Both length exponents are in \([.47,.53]\). On each factor take a gap \(g=1/8\) between length exponent and raw amplitude exponent. At \(r=a\) the count of large samples requires an exponent strictly below \(1/2\). Every monomial of total degree at least two gives diagonal term \(2kg\ge1/2\), where \(k\) is its total degree. For degree one of length \(m\in[.47,.53]\) the following obstructions apply.

| Test | One count term, or failed length condition |
|---|---|
| Hybrid mean value | \(1-a+2g-m>1/2\) |
| Huxley | \(1-a+6g-2m>1/2\) |
| Per-character Guth–Maynard | \(1-a+4g-8m/5>1/2\) |
| Jutila, parameter 1 | \(1-a+8g-2m>1/2\) |
| Jutila, parameter \(h\ge2\) | \(h(1-a+4g-2m)\ge2(1-a+4g-2m)>1/2\) |
| Chen–Gupta–Li v2, Theorem 1.1 | The full-conductor range requires \(3m\ge2(1-a)\), which fails |

These inequalities hold on the entire slab for \(0<a\le1/18\). Primitive characters of moduli near \(Y^a\) are among the required inputs. Shorter induced conductors do not remove the full-conductor test. Chen–Gupta–Li v2, Theorem 1.2, does apply to this \(T\)-smooth modulus. Its \(30/13\) density exponent inserted in the absolute diagonal zero sum gives \(\big((30/13)(1-a)-2\big)(1-\sigma')>0\) for \(1/2<\sigma'<1\). A strict saving from that substitution would need \(a>2/15\). These are failures of the displayed certificates. The argument does not require actual Dirichlet polynomials to attain the selected gap. Interchanging the two prime roles preserves the slab. [Guth–Maynard, Theorem 1.1](https://arxiv.org/html/2405.20552v2) · [Jutila's estimate, Evans Lemma 7.11](https://doi.org/10.1017/S0305004122000251) · [Chen–Gupta–Li v2, Theorems 1.1–1.2 and (1.2)–(1.3)](https://arxiv.org/html/2507.08296v2)

**Proposition E (the complete semiprime region for these tests).** In fact the direct two-prime test fails somewhere in amplitude on **every** length profile \((v,1-v)\), \(1/3\le v\le1/2\), for all \(0<a\le1/18\). Allow all nonnegative integer monomials in the two polynomials, the hybrid mean value, Huxley, Jutila with arbitrary fixed positive integer parameter, per-character Guth–Maynard, and Chen–Gupta–Li Theorem 1.1 with every allowed divisor. Success here means a strict saving in the count exponent as in AM6 §7. The following witnesses were found by an exact mesh search and certified on the entire closed cells.

| Smaller length \(v\) | Gap of smaller factor | Gap of larger factor |
|---|---:|---:|
| \([1/3,3/8]\) | \(1/10\) | \(1/6\) |
| \([3/8,5/12]\) | \(13/120\) | \(17/120\) |
| \([5/12,1/2]\) | \(7/60\) | \(7/60\) |

*Proof.* Denote the two gaps by \(s,b\) and the critical count exponent by \(D=2(s+b)\). For a selected monomial denote its grouped gap by \(g\) and its grouped length by \(m\). The common diagonal term is at least \(2g\). The mixed product of degree two already gives \(2g=D\). Because \(s\le b\le2s\), every monomial of total degree at least three has \(2g\ge6s\ge D\). Only the individual factors and their individual squares remain. Test them at \(r=a\). For instance choose prime moduli between \(Y^a/2\) and \(Y^a\), which have the stated limiting exponents. Put \(x=17/18\le1-a\). The following are lower bounds for terms in the **upper estimates** for the number of large samples. A lower bound at least \(D\) prevents certification by the corresponding estimate.

- Hybrid mean value and Huxley provide the terms \(x+2g-m\) and \(x+6g-2m\), respectively.
- The maximum of \(4g-2m/5\) and \(x+4g-8m/5\) is a lower bound in the Guth–Maynard test.
- In Jutila put \(b_0=x+4g-2m,\ s_0=8g-2m\). For parameter one use \(\max(b_0,x+s_0)\). For all parameters \(k\ge2\), either \(2b_0\ge D\), or \(s_0\ge0\) and \(x+s_0\ge D\). These two checks imply \(\max(kb_0,x+ks_0)\ge D\).
- At \(r=a\) and divisor exponent \(d\in[0,a]\) the three nondiagonal CGL terms have exponents \((1-d)/2-m+4g,\ 1-a+d/3-2m+4g,\ 1-a-8m/5+4g\). If \(3m<2x\) the length hypothesis fails even at maximal \(a\). Otherwise bound the maximum below by \(\max(x/2-m+4g,x-2m+4g,x-8m/5+4g)\).

Each expression decreases or stays constant with \(m\). Insert the larger length endpoint of each of the four monomials on each cell. In each case either \(2g\ge D\) or every indicated test fails its strict threshold. The ledger records each bound and CGL applicability. This covers the interior too. For \(v>1/3\) away from the endpoints this applies directly to \(S(\mathcal B_p,p)\). At \(v=1/3\) extra factorizations can occur, and the proposition applies to the two-prime component. The result explains why a successful comparison must treat negative terms through additional Buchstab structure or different estimates. [Full rational witness](results.json) · [Kernel verification of all three slabs and unbounded powers](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/Binary.lean)

## 6. Exact density enclosure

**Proposition F.** The ordinary normalized mass \(Y^{-1}\sum_{n\in I}Lb(n)\) has limit \(c_{\rm raw}\). Uniformly over the tested rows,
\[
 c_{\rm raw}\ \ge\ 146560229/1250000000\ >0 .
\]
For example at \(2a=1/10\) the rational enclosure is
\([597105761/5000000000,\ 103429663/312500000]\).

*Derivation.* For a squarefree rough product distinguish its least exponent \(v\) and the exponent \(u\) of a different outer prime at most \(1/2\). This marks exactly one lost leaf. In products of three or four primes every remaining factor is at least \(v\). Order the remaining pair in the four-prime case. With \(j=3,4\) and \(d=j-1\), the full leaf integrals \(I_j\) have domains
\[
 \sigma\le u\le \min(1/2,1-d\sigma),\qquad
 \sigma\le v\le\min(u,(1-u)/d).
\]
For \(j=3\) the profile is \((u,v,1-u-v)\). For \(j=4\) take \(v\le t\le(1-u-v)/2\) and profile \((u,v,t,1-u-v-t)\). The integrand in each case is the reciprocal product of the profile coordinates with measure \(du\,dv\) or \(du\,dv\,dt\). Let \(J_3\) integrate \(1/(stu)\) on the retained triangle. Then
\[
 c_{\rm raw}=1-I_3-I_4+2J_3.                                                \tag{6}
\]
For justification of the limit, for the first \(j-1\) fixed primes of product \(d'\), the last prime lies in a subinterval of \((Y/d',2Y/d']\) cut by the ordering. All contributing primes are a fixed power of \(Y\) or larger. The PNT with its uniform dyadic error permits replacement of the last factor by \(dx/\log x\). Summing the reciprocal products of the other primes costs \(O(1)\) since the exponents stay bounded away from zero. Partial summation for each remaining prime gives logarithmic measure \(dt_i/t_i\). Equivalently enclose the domain by a fixed rectangular partition and then shrink its mesh after taking \(Y\to\infty\). Its boundary has zero measure. The last logarithmic denominator tends uniformly in the interior to \((1-\sum t_i)L\). Products with a repeated prime \(\ge Y^{1/5}\) occupy \(O(Y^{4/5})\) sites by the square-divisor bound (the \(O(\sqrt Y)\) rounding also fits). Two tested semiprime factors both lie below \(\sqrt{2Y}\), giving \(O(Y/L^2)\) pairs. Five rough factors all lie between \(Y^{1/5}\) and \(2Y^{1/5}\), giving \(O(Y/L^5)\) tuples. Higher multiplicity is impossible for large \(Y\). The normalized contributions of all these boundary cases tend to zero. This derivation asserts a limiting density. The error here has no role in (1).

*Certified integration.* Split the \(u\) interval at \(1/j\). On each half let \(U(u)=u\) or \((1-u)/d\) as appropriate, \(w=U(u)-\sigma\), and set \(v=\sigma+xw\). For four factors set \(t=v+y(1-u-3v)/2\), where \(x,y\in[0,1]\). The coordinate profiles are multi-affine in the independent parameters \(u,x,y\). Each coordinate lies between its corner values by successive linear interpolation. The Jacobian is \(w\) or \(w(1-u-3v)/2\), nonnegative, affine in \(x\) and at most quadratic in \(u\). Its integral over a cell is exactly the midpoint rule in \(x\) and Simpson's rule in \(u\), times the \(y\)-width if present. For a cell of volume \(V\), with coordinate hulls \([l_i,h_i]\), take the ticks
\[
 \left\lfloor\frac{10^{10}V}{\prod h_i}\right\rfloor,\qquad
 \left\lceil\frac{10^{10}V}{\prod l_i}\right\rceil .
\]
All endpoints are strictly positive. A grid of six per axis gives 72 triangle cells and 432 four-factor cells. On the retained triangle use \(s\in[\sigma,1-t_0-u_0]\), \(t=t_0+y(1-s-u_0-t_0)\) with a four-by-four grid. The affine Jacobian integrates exactly. The script checks its total area is \((1-\sigma-t_0-u_0)^2/2\), and checks all \(5s,\ 3t,\ 2u\) margins and order constraints at every corner. The continuous enclosures follow by pointwise bounding the integrand and integrating the nonnegative Jacobian.

| Integral | Lower ticks | Upper ticks |
|---|---:|---:|
| \(I_3\) | 6,323,492,049 | 8,317,239,977 |
| \(I_4\) | 388,985,461 | 510,278,191 |

| \(2a\) | \(J_3\) lower ticks | \(J_3\) upper ticks | Published product if (1) holds | Preprint product if (1) holds |
|---:|---:|---:|---:|---:|
| \(1/9\) | 26,199,425 | 27,138,249 | \(7/120\) | \(13/225\) |
| \(3/28\) | 19,980,000 | 20,603,266 | \(9/160\) | \(39/700\) |
| \(1/10\) | 10,864,845 | 11,113,363 | \(21/400\) | \(13/250\) |
| \(2/21\) | 6,296,299 | 6,405,527 | \(1/20\) | \(26/525\) |
| \(1/11\) | 3,206,565 | 3,246,136 | \(21/440\) | \(13/275\) |
| \(1/12\) | 276,551 | 277,563 | \(7/160\) | \(13/300\) |
| \(2/25\) | 0 | 0 | \(21/500\) | \(26/625\) |
| \(1/13\) | 0 | 0 | \(21/520\) | \(1/25\) |
| \(1/15\) | 0 | 0 | \(7/200\) | \(13/375\) |

The first line of the product columns is available as a limiting range from Grimmelt's different weight. The new candidates on every row have only the distribution results stated in §§2–5. [Fraction verifier](sub120_almostall_short_lab.py) · [Individual enclosures and vertex slacks](results.json) · [Kernel comparison of every charge](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/CellData.lean)


## 7. Negative density for the divisor-envelope comparison

**Theorem G.** Fix \(0<a\le1/18,\ \gamma=(1+a)/2,\ z=\lceil Y^{1/5}\rceil\). Consider weights of the form (5) with \(D\le Y^{\gamma+o(1)}\) and \(pD_p\le Y^{\gamma+o(1)}\) uniformly. The assumptions concern divisor coefficients and positive recoveries.

1. The initial lower and all subtracted upper envelopes are divisor sums at their stated levels and satisfy the pointwise envelope inequalities for all positive arguments, including 1. The resulting divisor part \(g=F-RJ\), restricted to \(I\), has an expansion \(\sum_{d\mid n}\alpha_d\) with \(\sum|\alpha_d|/d\ll L^{C_0}\) for fixed \(C_0\).
2. Positive recoveries are actual second-step leaves gated by \(R\). On products with three distinct prime factors, allow all recoveries in the strict Hölder class of §5, even up to its boundary. On even numbers of prime factors allow any positive leaves from the identity. Any other odd recoveries are restricted to the repeated-prime or five-rough-factor exceptions of §6.

Then
\[
 \limsup_{Y\to\infty}\frac{L}{Y}\sum_{Y<n\le2Y}F(n)
 \le \frac{49}{8670}-2\frac{200}{29841}
 =-\frac{668597}{86240490}<-\frac1{200}.                                  \tag{7}
\]
For the stopped divisor envelopes in §4, the squarefree truncation coefficients from a fixed ordered list have absolute value at most one, and summing over the extra prime costs at most a fixed divisor function. A log-power number of rows with analogous uniform divisor bounds is also allowed. The result is a sign obstruction for a specified comparison. The exact global optimum among Harman decompositions with other estimates or other positive recoveries has not been determined.

*Proof.* Let \(\lambda(n)=(-1)^{\Omega(n)}\). The classical PNT with a zero-free remainder implies \(\sum_{x<n\le2x}\lambda(n)\ll_B x(\log x)^{-B}\) for each \(B\). For example use \(\lambda(n)=\sum_{d^2\mid n}\mu(n/d^2)\) and the corresponding bound for the summatory Möbius function. Splitting at \(d=x^{1/4}\) handles the tail trivially. Complete multiplicativity gives
\[
 \sum_{n\in I}\lambda(n)g(n)
 =\sum_{d\le Y^{\gamma+o(1)}} \alpha_d\lambda(d)
       \sum_{Y/d<m\le2Y/d}\lambda(m)=o(Y/L).
\]
The remaining cofactor is a fixed power of \(Y\), and \(B>C_0+2\) suffices uniformly. Divisor expansion of \(u_p(n/p)\) contributes \(pd\) at level \(pD_p\). No individual prime-row errors are multiplied by the total number of outer primes in this step.

Put \(R_+=RJ\). For integers with even \(\Omega\), \(F\le0\) by the pointwise minorant. There is a set of positive normalized mass on which \(F\le-1\). Write \(n=pst v\) for four primes, this time using the letter of the prime itself, with exponents for \(p,s,t\) in
\[
 [47/100,49/100]\ \times\ [8/100,14/100]\ \times\ [16/100,18/100].
\]
Here \(\log_Y v=1-\log_Y p-\log_Y s-\log_Y t+O(1/L)\). The limiting hull for the fourth exponent is \([19/100,29/100]\). There are fixed gaps in \(s<t<v<p<\sqrt{2Y}\) and \(s<z\). All prime divisors of \(n/p\) exceed \(D_p\), because
\[
 \gamma-\log_Y p\le 19/36-47/100<8/100.
\]
Consequently every level-\(D_p\) divisor test at \(n/p\) agrees with its value at 1. Thus \(u_p(n/p)=u_p(1)\ge R(1)=1\). The initial lower term is nonpositive, all other subtracted terms are nonnegative, and \(R_+=0\) because \(s<z\). Each product is counted once, as its roles are ordered and disjoint. The limiting normalized count, by the PNT integration used in §6, is at least
\[
 E=\frac{(2/100)(6/100)(2/100)}
          {(49/100)(14/100)(18/100)(29/100)}
   =\frac{200}{29841}.
\]
Dyadic endpoint perturbations have zero limiting measure.

To bound the total normalized recovery on odd \(\Omega\), primes themselves have no positive leaves. The only leading case is three primes in the triangle enlarged to \(a=1/18,\ e=0\). Put \(t_*=(1-1/18)/3,\ u_*=(1-1/18)/2\). Its area is \((1-\sigma-t_*-u_*)^2/2\). Using the reciprocal of the three lower endpoints and allowing **both** leaves gives the upper bound
\[
 O_*=\frac{(1-\sigma-t_*-u_*)^2}{\sigma t_*u_*}=\frac{49}{8670}.
\]
The finite identity
\[
 \sum F=2\sum_{\Omega\ {\rm even}}F-\sum\lambda g
        -\sum_{\Omega\ {\rm even}}R_+ +\sum_{\Omega\ {\rm odd}}R_+
\]
now gives (7). Additional recoveries on even \(\Omega\) cannot cancel the forced deficit on nonrough products. [Exact parity calculation](results.json) · [Kernel parity identity and aggregate inequality](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/Binary.lean)

**Consequence for the proposed Fundamental Lemma step.** Theorem B permits \(p\) beyond \(Y^{1/2}\) as an outer coefficient in isolation. To sieve its cofactor, however, the dispersion level applies to the product \(pd\). At \(p=Y^u\) a divisor that detects a prime near \(Y^s\) requires \(u+s<\gamma\) with a strict margin for (2). At \(u=1/2\) the remaining exponent is \(a/2\), already less than any sifting exponent \(s\ge a\) ensuring the desired rough support. More generally the ratio \(\log D_p/\log z\) is bounded for fixed power choices. A fundamental-lemma error decaying in that ratio supplies a fixed error, and multiplying by an outer prime count gives no arbitrary \(L^{-B}\). One can use pointwise envelopes to absorb a fixed error if the resulting weight has enough positive density. Theorem G gives the opposite sign for the complete replacement tested here. A change of roles or more general Type II recoveries would require a new certification for the resulting weight.

**Theorem H (failure even with complete positive recovery).** At the same \(\sigma=1/5\), suppose only the rows with \(Y^{1/3}\le p\le Y^{1/2}\) are replaced by upper divisor envelopes at \(pD_p\le Y^{(1+a)/2+o(1)}\). The initial term may be the exact rough indicator or any lower envelope. The other subtracted rows may be exact or upper envelopes. Permit **every** positive second-step Buchstab leaf, or any pointwise lower approximation to the retained leaves. For every \(0<a\le1/18\), the resulting \(F\) satisfies
\[
 \limsup_{Y\to\infty}\frac{L}{Y}\sum_{Y<n\le2Y}F(n)
 \ \le\ -\frac{266632657}{2000000000}\ < -\frac{13}{100}.                \tag{8}
\]
No condition on \(\sum|\alpha_d|/d\), trilinear test, or Liouville cancellation is needed here. This is an obstruction already in the mean at modulus one. Together with Proposition E it identifies a whole family of negative rows that cannot be disposed of by either of the two specified direct operations at this sifting cutoff.

*Proof.* Write \(c=19/36+1/1000,\ u=\log_Yp,\ d=c-u\). For \(1/3\le u\le1/2\) one has \(0<d<\sigma\) and, for sufficiently large \(Y\), \(D_p<Y^d\). Count each occurrence \(n=pm\) for which the least prime factor of \(m\) belongs to \([Y^d,Y^\sigma)\). Such \(n\) is nonrough. All true positive leaves vanish there. All tested divisors of \(m\) up to \(D_p\) except 1 are absent, so \(u_p(m)=u_p(1)\ge1\). Other subtracted terms are nonnegative. The initial term is nonpositive. Consequently at every site
\[
 F(n)\le 1_{\mathbb P}(n)-
   \#\{p:Y^{1/3}\le p\le Y^{1/2},\ p\mid n,\;
                       Y^{c-\log_Y p}\le P^-(n/p)<Y^\sigma\}.
\]
Two such outer primes dividing the same \(n\) give two different negative summands. The formal pointwise inequality checks this addition explicitly for the implemented envelopes.

For a cofactor \((x,2x]\), \(x=Y/p\), Buchstab's rough-number formula gives
\[
 \#\{x<m\le2x:P^-(m)\ge Y^d\}
 =\frac{x}{dL}\left(\omega\!\left(\frac{1-u}{d}\right)+o(1)\right)
\]
uniformly in the indicated compact range. The same formula holds for \(d=\sigma\). In both cases \((1-u)/d\ge2\). For instance apply the uniform \(\Phi(t,z)\) formula at both \(x\) and \(2x\). The change in its argument at \(2x\) is \(O(1/L)\) and \(\omega\) is Lipschitz on this compact set. The choice of a weak or strict cutoff changes the count by at most \(O(x/Y^d+1)\) for a fixed \(p\), which is negligible after summation. Prime partial summation in \(p\) now gives, after multiplication by \(L/Y\), limiting occurrence mass
\[
 \int_{1/3}^{1/2}
   \left(\frac{\omega((1-u)/(c-u))}{u(c-u)}
          -\frac{\omega((1-u)/\sigma)}{u\sigma}\right)\,du .
\]
The cofactor error is uniform since \(c-u\) is bounded below, and \(\sum_{Y^{1/3}\le p\le Y^{1/2}}1/p=O(1)\). The published uniform rough-number estimate suffices without a power-saving remainder. [Fan, *Numerically explicit estimates for the distribution of rough numbers*](https://arxiv.org/abs/2306.03347) · [Fan–Pomerance, uniform rough-number formula](https://www.sciencedirect.com/science/article/pii/S0022314X23001543)

We use the two bounds
\(\omega(v)\le3/5\) for \(v\ge2\) and \(\omega(v)\ge13/24\) for \(v\ge3\). For \(2\le v\le3\), \(\omega(v)=(1+\log(v-1))/v\). It is at least \(1/2\) by integrating \(1/t\ge1/2\) on \([1,v-1]\). For its upper bound minimize \(3v/5-1-\log(v-1)\) at \(v=8/3\). \(\log(5/3)\le((5/3)-(3/5))/2<3/5\), by integration of the convex function \(1/t\) under its endpoint chord. The relation \((v\omega(v))'=\omega(v-1)\) propagates this upper bound one unit at a time. For \(3\le v\le4\), the same relation gives \(v\omega(v)\ge v/2+\log2-1/2\ge v/2+1/6\), since \(\log2\ge2/3\) by the midpoint lower bound. The resulting \(13/24\) lower bound propagates from \([3,4]\) in the same way.

On our interval \(3(c-u)\le1-u\) and \(2\sigma\le1-u\). The occurrence mass is therefore at least the integral of
\[
 f(u)=\frac{13}{24u(c-u)}-\frac3u .
\]
On each of 128 equal cells \([l,h]\subset[1/3,1/2]\), an outward lower bound for this last integral is
\((h-l)\{13/[24h(c-l)]-3/l\}\). Retain the sign even where this elementary lower bound is negative. Round each cell down to ticks of \(10^{-10}\). Their sum is \(11333163285\) ticks. The corresponding upper ticks for the *integral of \(f\)* are \(11897919895\). Finally the normalized prime mass tends to one by PNT, giving (8). [All 128 signed cells](results.json) · [Pointwise penalty and kernel certificate](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/Invisible.lean)

**Theorem I (varying the initial sifting power).** Let \(0<a\le1/18,\ a\le\sigma\le1/3\), and use \(z=\lfloor Y^\sigma\rfloor+1\) to ensure strict roughness even when \(Y^a\) is prime. Take the divisor-part hypotheses of Theorem G. On odd \(\Omega\) allow every three-prime recovery passing the individual integer-moment test of Proposition D, and only these recoveries up to \(o(Y/L)\) total unscaled mass. On even \(\Omega\) allow every positive leaf. Then the normalized mean has limsup at most \(-21a/968<0\), for each fixed \(\sigma\) in the stated range. At the smallest permitted cutoff, \(\sigma=a\), the sharp open-triangle boundary for the recovery test is \(a>1/31\), or \(2a>2/31\). A smaller cutoff therefore changes the local threshold while the specified full comparison still fails.

*Proof.* For any rough three-prime recovery a length is at most \(1-2a\), so no admissible moment power is one. Two powers of two would require two lengths strictly above \((1-a)/2\), while the third is at least \(a\). Three powers at least three have reciprocal sum at most one. The remaining ordered strict-surplus possibilities are \((2,3,3),(2,3,4),(2,3,5)\). The first two need at least \((13/12)(1-a)>1\) in total length. Thus only \((2,3,5)\) contributes. Its least required length sum over the entire cutoff range is \(31(1-a)/30\), attained as an infimum at \(\sigma=a\). Its three proportional minima are then all above \(a\). There is an open ordered triangle with largest length below \(1/2\) whenever \(a>1/31\). The alternative mesh uses \(e=\min(10^{-4},(a-1/31)/10)\) and minima \((1-a+e)/5,(1-a+e)/3,(1-a+e)/2\). It encloses 144 cells across nine active rows. The endpoint \(a=1/31\) and \(a=1/32\) give zero cells. The twisted bounds on the retained triples follow from Proposition D with the new fixed margins. The largest possible normalized odd recovery mass, allowing both leaves throughout the enlarged triangle, is
\[
 R_a\le\frac{(31a-1)_+^2}{30(1-a)^3}\le\frac{3a}{8}.
\]
For the final inequality when \(a\ge1/31\), use \(0\le31a-1\le13a,\ a^2\le a/18\), and \(169/18\le(3/8)30(17/18)^3\).

Use the four-prime proof of Theorem G with three independent exponents in the ranges
\[
 p:\ [1/2-6a/25,\,1/2],\qquad
 s:\ [3a/4,\,a],\qquad t:\ [3/50,\,11/50].
\]
Here \(\log_YD_p\le(1/2+6/25)a+o(1)<3a/4\), the fourth exponent \(v=1-p-s-t\) satisfies \(t<v<p,\ v\le11/25\), and \(p>1/3\ge\sigma\). Also \(s<\sigma\) in the interior. Hence the normalized forced even mass is at least
\[
 E_a=\frac{(6a/25)(a/4)(8/50)}
                 {(1/2)a(11/50)(11/25)}=\frac{24a}{121}.
\]
The parity identity gives \(R_a-2E_a\le-21a/968\). For \(\sigma=1/5\) Theorem H is stronger and permits arbitrary odd recoveries as well. No assertion here covers other positive odd configurations, evaluation of negative multi-factor rows by means beyond the stated tests, or a different pointwise construction. [Variable-cutoff cells and exact vertices](results.json) · [Kernel check](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/Cutoff.lean)

## 8. Formal verification and remaining analytic input

The package is standalone Lean 4.36.0, with an empty Lake package list. Its ordinary-prime predicate is equivalent to the textbook assertion that the only natural divisors of \(p\ge2\) are 1 and \(p\). The finite theorems are separated by their actual hypotheses.

| Module | Kernel-checked conclusion |
|---|---|
| Harman, DivisorLevel and Invisible | Actual prime-divisor lists, complete and partial positive recovery, the concrete three-prime cut, pointwise sieve envelopes, their divisor levels, and the additive penalty for all invisible outer primes at a nonrough site. |
| Dispersion | Cyclic geometric orthogonality, translation on a complete finite character table, the finite Fourier energy identity given separating character translations, modular-inverse equivalence for the determinant, parametrization of every determinant fibre from Bézout, collinear multiples, divisibility of the quotient and spacing. |
| Certificates, CellData, Binary, Invisible and Cutoff | The kernel checks every outward charge in 504 loss cells, 96 fixed-cutoff recovery cells, 128 obstruction cells and 144 alternative-cutoff recovery cells. It also checks the Watt vertices, both Hölder thresholds, the three negative-mass bounds and the obstruction on the entire direct semiprime range. |
| Wheel, Assembly and Window | Incomplete wheel periods, residue-mass and moment estimates, finite Fourier error by a second moment, dominance of the weighted convolution by genuine pairs, progression union and the final partial block. |

More explicitly, **almost_all_window** takes a short weight dominated pointwise by the prime indicator on \(I\), the actual joint residue mass bounds (the wheel sandwich), a finite Fourier discrepancy budget for each progression, and a cover of the blocks. The long weights lie in \([0,1]\) and are multiplied by the genuine-prime indicator. Normalizing logarithmic weights by their cap fits this interface. Markov's inequality supplies the Fourier exceptional list. The proven wheel moment gives its own list. The output has no repeated exceptional target, satisfies \(K\,\#\mathrm{bad}\le2H\), and gives a list without repetitions of distinguished \(p\)'s, with \(Y\le\mathrm{logScale}\cdot\#p\). Every entry satisfies \(Y<p\le2Y\) and has a witness \(q\) with \(\mathrm{Nat.Prime}\ p\land\mathrm{Nat.Prime}\ q\land p+q=n\). Both integer minorants meet the finite pointwise hypothesis. The specialization **almost_all_harman_window** also proves \(p<q\) for every reported pair under \(4Y\le U\). For the exponents in Theorem A the analytic inputs are those of the cited papers and the AM6 reduction. For the new positive raw weights, the twisted bounds for the subtracted rough rows and a common calibrated principal model remain unproved. [Full-window assembly](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/Assembly.lean) · [Ordinary primality](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1/Prime.lean)

The manuscript supplies Poisson summation, character duality for unit groups, the hybrid \(L\)-function moments, the prime number theorem, real integration and its asymptotic passage through the arguments and cited analytic results above. The new exponents would require one short weight with **both** positive density and (1) for the whole required family. The positive raw density and the distribution of separate divisor rows cannot be combined across different weights.

The verifier regenerates the JSON from standard-library integer and Fraction arithmetic and compares the file byte for byte. It also compares all 872 ordered pairs of cell charges with the five Lean tables. The following shell wrapper uses the pinned toolchain with one Lean thread and the required cgroup limit. Run the Python command in the track and the Lean commands in the package.

~~~sh
guard() {
  systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
~~~

~~~text
guard python3 sub120_almostall_short_lab.py --verify
guard lake build
guard lake env lean VerifyAxioms.lean
guard lake env leanchecker --fresh Sub120AlmostAllShort1Plus1
~~~

The audit traverses package-owned declarations by module, including private and generated declarations and the primality predicate in the Nat namespace. It rejects transitive dependencies outside the standard three of propositional extensionality, classical choice and quotient soundness. [Audit implementation](../../lean/Sub120AlmostAllShort1Plus1/VerifyAxioms.lean) · [Package root](../../lean/Sub120AlmostAllShort1Plus1/Sub120AlmostAllShort1Plus1.lean)

On 30 November 2026 all four commands above exited successfully under the 10 GiB limit. The audit checked 568 theorems and all 743 declarations owned by the package. The independent fresh kernel check also exited successfully.

