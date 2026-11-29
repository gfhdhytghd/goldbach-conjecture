# AE3 · Centering the critical Vaughan tail for two true primes

On every critical **prime** modulus, ordinary RH for the Riemann zeta function gives
\(\lvert F_q-M_q\rvert\ll_\epsilon N^{1/2-v/2+\epsilon}\). The normalized signed prime-modulus tail is \(O_\epsilon(N^{1-v/2+\epsilon})\) at each target and \(O_B(N/\log^B N)\) unconditionally for every fixed \(B\). At \(v=15/64\) the conditional exponent is \(113/128\).

For a **composite** \(q=kp\), the proposed nonzero main term for \(k>U\) is false. That entire exceptional branch is \(O_\epsilon(N^\epsilon)\), unconditionally. The opposite main terms in the \(r=1\) and completion-zero slices occur at \(G<k\le U\). After they cancel, the aggregate of \(r=1\) and the completion zero, centered by \(M_q\) and using prime multipliers, saves a power on ordinary RH. Section 5 identifies the remaining nonconstant prime sums at reduced moduli. The all-even theorem in §6 is a finite implication with an explicit outstanding margin.

## 1. Which pole is being transferred?

Fix \(0<\rho<v=1/4-\delta_0/2<1/4\), \(U=V=\lfloor N^v\rfloor\), \(G=N^\rho\) (an integer part gives the same mask), \(Q=\sqrt N\), \(L=\log(2N)\). Let \(Q/L^4\ll D\le Q,\ q\asymp D,\ q\le Q,\ T=N/q\). Take a fixed real nonnegative smooth \(w\) of compact support in \((3/8,5/8)\), positive at \(1/2\), and \(J=\int w\). All asymptotic constants may depend on the fixed cut exponents and tests. The left and right additive samples at \((j,q)=1\) are built from
\[
 S_q(j)=\sum_n\Lambda(n)w(n/N)e_q(jn),\qquad
 F_q(j)=\sum_{\substack{a>U,\ t>V,\ z\ge1\\(at,q)> G}}
          \mu(a)\Lambda(t)w(atz/N)e_q(jatz),\qquad
 M_q=\frac{\mu(q)}{\varphi(q)}NJ ,
\]
where \(e_q(x)=\exp(2\pi i x/q)\). Let \(I\) denote all Type I terms and \(K\) the complementary Type II gcd region, so \(S=I+K+F\). On the top block the pairing is \(N^{-1}\sum_q W_q\sum_j^*e_q(-Nj)\) applied to a product of samples, with bounded \(W_q\). All inequalities concern a specified target \(N\). The local files fix the definitions of the delta kernel and completion. [AD2, §§1–2, 6](../wave10_1plus1_topedge_duality/THEOREMS.md) · [Track M, (M0)–(M7)](../wave3_kloosterman_gl2_attack/THEOREMS.md)

**Direct Type I.** Vaughan's identity follows by expanding the two cuts in \(\log=\Lambda*1,\ \mu*1=\mathbf1_{\{1\}}\). Its Type I terms are \(\Lambda_{\le V}\), \(\mu_{\le U}*\log\), and \(-(\mu_{\le U}*\Lambda_{\le V})*1\). The first vanishes on the support. The free-variable multiplier \(d\) in the other two satisfies \(d\le U\) and \(d\le UV\), respectively. For sufficiently large \(N\), \(d<q\). With \(r=q/(q,d)>1\), Poisson summation in the free integer gives frequencies \(h\equiv \pm jd/(q,d)\pmod r\), all nonzero. Their Fourier arguments satisfy
\[
 \frac{N|h|}{dr}\ \ge\ \frac{N|h|}{UVQ}\ \ge\ N^{\delta_0}|h|.
\]
The logarithmic test becomes \((\log(N/d)+\log y)w(y)\). Integrating by parts arbitrarily often, retaining a summable \((1+|h|)^{-2}\), absorbs the multiplier count, logs and every polynomial exterior factor. Thus \(I_q(j)=O_A(N^{-A})\) directly, for all primitive \(j\), prime and composite \(q\). Both the absence of the zero frequency and the power gap in its neighbors enter this proof.

**One endpoint and two endpoints.** Write \(\mathcal C=F-M\). Scalar pole transfer is the exact identity \((I-M)+F=I+\mathcal C\). The critical singular-series pole in the *bilinear* physical identity is the **pole pair**. At a single sample, possibly with different tests on the two ends, the exact formula is
\[
 S_L S_R-M_LM_R=(I_L+K_L)S_R+(F_L-M_L)S_R+M_L(S_R-M_R). \tag{1}
\]
In particular an estimate for \((F-M)S\) alone does not price \(FS-M^2\). With identical tests there is also the exact factorization
\[
 S^2-M^2=(I+K+F-M)(S+M). \tag{2}
\]
The right sample in (2) still has squared norm \(O(N^2L^C)\) on a critical block, by the large sieve below and \(\varphi(q)^{-1}\ll L/q\). All other rows using (2) must use that same right sample. The Lean criterion in §6 uses (1) and retains its right correction explicitly.

**Lower smooth blocks.** Compactly extend \(y\mapsto K_\Delta(q/Q,y)\) from the support of \(y=m/N+n/N-1\). In the kernel sum over integers \(b\ge1\) the two bumps have arguments \(xb\) and \(|y|/(xb)\), and prefactor \(1/(xb)\), \(x=q/Q\). For \(x\gg L^{-4}\), \(O(1/x)\) indices suffice. Derivatives of fixed order cost \((1+1/x)^{O(1)}\), and each reverse bump vanishes near \(y=0\). Hence the Fourier transform has every fixed weighted \(L^1\) seminorm bounded by a power of \(L\), even with the supremum over \(q\) taken inside the frequency integral (integrate by parts pointwise). At frequency \(\beta\) use the *same* \(w_\beta(y)=w(y)e(\beta y)\) on both ends, the factor \(e(-\beta)\), and \(M_{q,\beta}=\mu(q)N\int w_\beta/\varphi(q)\). Fourier inversion reconstructs the exact continuous AP pole pair including the smooth kernel. Every fixed seminorm of the separated test costs a polynomial in \(1+|\beta|\). The proofs below integrate these costs. A fixed power of \(L\) can be absorbed by choosing a larger log exponent in an all-\(B\) estimate. In particular the unmodulated top-block constant is not inserted into a nonconstant lower-block kernel.

## 2. Every critical prime modulus

For prime \(q>U,V,G\) only \(q\mid at\) occurs. Every sample phase equals one. Write the physical index as \(q\ell\). If \(q\nmid\ell\), the branches \(q\mid a\) and \(q\mid t\) are disjoint. In the first, write \(a=qb\) and use \(\mu(qb)=-\mu(b)\) and \(\mu*1=\mathbf1_{\{1\}}\); the result is \(-\Lambda(\ell)\) on the support \(\ell>V\). In the second, prime-power support forces \(t=q\) and the result is
\(-(\log q)\sum_{a\mid\ell,a\le U}\mu(a)\) since \(\ell>1\). For \(q\mid\ell\) there are \(O(1+N/q^2)\) folded indices. Their original and model coefficients are \(O_\epsilon(N^\epsilon)\) by the divisor bound, including all powers of \(q\) and all overlaps. Consequently, uniformly down to \(q\gg Q/L^4\),
\[
 \mathcal C_q=-(\Psi_w(T)-TJ)
 -(\log q)TJ\,m_1(U)-(\log q)\Delta_w(T,U)
 +E_q+\frac{NJ}{q(q-1)}, \tag{3}
\]
where \(\Psi_w(T)=\sum_\ell\Lambda(\ell)w(\ell/T)\),
\(m_b(x)=\sum_{a\le x,(a,b)=1}\mu(a)/a\), and
\[
 \Delta_w(T,U)=\sum_{a\le U}\mu(a)
       \left(\sum_z w(az/T)-TJ/a\right).
\]
A one-dimensional Riemann sum gives \(\lvert\Delta_w\rvert\ll_w U\), with a bounded-variation seminorm for general tests. The edge \(E_q\ll_\epsilon (1+N/q^2)N^\epsilon\) also satisfies \(O_\epsilon(N^\epsilon)\) on this range after changing epsilon. The last sign in (3) is positive for nonnegative \(w\). The grid, edge and totient corrections together are \(O_\epsilon(N^{1/4+\epsilon})\).

On ordinary \(\zeta\)-RH, partial summation of \(\psi(x)=x+O(\sqrt x\log^2(2x))\) gives \(\Psi_w(T)-TJ=O_\epsilon(T^{1/2+\epsilon})\). The RH bound \(\sum_{n\le x}\mu(n)\ll_\epsilon x^{1/2+\epsilon}\) gives \(m_1(U)\ll_\epsilon U^{-1/2+\epsilon}\) by summation of the tail at \(s=1\). The whole convergent series equals \(\lim_{s\downarrow1}1/\zeta(s)=0\). Thus the second term costs \(O_\epsilon(T U^{-1/2}N^\epsilon)\). These inputs involve only the Riemann zeta function. [Schoenfeld, Theorem 10](https://doi.org/10.2307/2005976) · [Soundararajan, *Partial sums of the Möbius function*](https://arxiv.org/abs/0705.0723)

Unconditionally the estimates for \(\psi(x)-x\) and \(\sum_{n\le x}\mu(n)\) each save every fixed power of \(\log x\) over \(x\). Partial summation at \(s=1\) loses one power of the logarithm; the factor \(\log q\) loses another. Since \(U\) and \(T\) are on fixed positive power scales, (3) gives \(\mathcal C_q=O_B(T L^{-B})\) for **every** \(B\). The polynomial edge estimate in (3) is smaller than this bound. [Johnston–Yang, *Some explicit estimates for the error term in the prime number theorem*](https://arxiv.org/abs/2204.01980) · [Lee–Leong, *New explicit bounds for Mertens function and the reciprocal of the Riemann zeta-function*](https://arxiv.org/abs/2208.06141)

There are \(O(D^2)\) primitive samples even before restricting to primes. Their separation modulo one is \(\gg D^{-2}\). The right large sieve gives
\(\sum_{q,j}^*|S_q(j)|^2\ll(N+D^2)\sum_{n\ll N}|\Lambda(n)w(n/N)|^2\ll N^2L^2\), also after a common separated twist. The factor \(1/N\) in the signed pairing is essential. On each critical block and on their union we obtain
\[
 \begin{array}{c|ccc}
 &|\mathcal C_q| &\sum_{q\ {\rm prime},j}^*|W_q\mathcal C_q|^2
 &\left|N^{-1}\sum_{q\ {\rm prime},j}^*W_q\mathcal C_q S_q(j)e_q(-Nj)\right|\\ \hline
 \zeta\text{-RH}&N^{1/2-v/2+\epsilon}&N^{2-v+\epsilon}&N^{1-v/2+\epsilon}\\
 \text{unconditional}&T L^{-B}&N^2L^{-B}&N L^{-B}
 \end{array} \tag{4}
\]
Entries are upper bounds up to constants. The sample norm here uses the bounded top weight; on a lower block it applies to separated samples, with the integrable kernel cost described in §1 for the signed result. Logarithmically many blocks are harmless. Centering removes AD2's top-block lower bound \(\gg N^2/\log N\) for the uncentered norm. For \(B>2\), the signed unconditional bound is \(o(N/\log^2 N)\) on this component. The Mangoldt-weighted full main term itself is on the scale \(N\). [Montgomery–Vaughan, *The large sieve*, Theorem 1](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

## 3. The composite \(r=1\) row

For this decomposition first price the entire physical contribution from \(t=p^e>V,\ e\ge2\). Its signed price is \(O_\epsilon(N^{1+\epsilon}V^{-1/4})\). On a dyad \(t\asymp B\) there are \(O(\sqrt B\log N)\) such powers and \(O_\epsilon(N^{1+\epsilon}/\sqrt B)\) triples. To see the lifting step, open the exact gcd mask by \(m=gd\mid at,\ m\mid q\). The polynomial in \((at/m)z\) has length \(O(N/m)\); its squared coefficient norm is bounded by \(N^\epsilon\) times the selected triple count. The unit lifts and reduced-fraction large sieve cost at most \(m(N/m+D^2/m^2)\ll N\). Cauchy over divisor pairs of each \(q\) costs \(N^\epsilon\), and each triple is counted by divisor-many \(m\mid at\) and \(g\mid m\). Thus the entire left squared norm is \(O_\epsilon(N^{2+\epsilon}B^{-1/2})\). Sum the dyads and use the right sieve. This prices the physical mask before any projection. Sections 3–4 now take \(t=p>V\) prime. The original right endpoint still uses \(\Lambda\).

Let \(\mathcal H_q=\{\ell\ge1:\ p\mid\ell\Rightarrow p\mid q\text{ for each prime }p\}\). For all positive \(\ell\),
\[
 \sum_{b\mid\ell,(b,q)=1}\mu(b)=\mathbf1_{\ell\in\mathcal H_q},\qquad
 \sum_{\ell\in\mathcal H_q}\ell^{-1}=\prod_{p\mid q}(1-p^{-1})^{-1}=q/\varphi(q). \tag{5}
\]
The first product is over the distinct prime factors of \(\ell\) outside \(q\) and has a factor \(1-1\) for each. The empty product equals one. For any fixed \(\sigma,\eta>0\), \(\prod_{p\mid q}(1-p^{-\sigma})^{-1}\ll_{\sigma,\eta}q^\eta\): each sufficiently large local factor is at most \(p^\eta\). In particular \(\#\{\ell\le N^C:\ell\in\mathcal H_q\}\ll_\epsilon N^\epsilon\) and
\[
 \sum_{\ell\in\mathcal H_q,\ell>Y}\ell^{-1}
       \ll_{\sigma,\epsilon} Y^{-1+\sigma}N^\epsilon \quad (0<\sigma<1).
 \tag{6}
\]
At exponent 1 one also has \(q/\varphi(q)\ll L\), by bounding the \(i\)-th smallest prime factor below by \(i+1\).

**A.** If \(q\mid a\), then \(a=qb\), and the cutoff on \(a\) is automatic. The identity \(\mu(qb)=\mu(q)\mu(b)\mathbf1_{(b,q)=1}\) holds also for nonsquarefree \(q\), when both sides vanish. Folding \(bz=\ell\) gives exactly
\[
 A_q=\mu(q)\sum_{\ell\in\mathcal H_q}\sum_{p>V}\log p\,w(\ell p/T)
       =M_q+O_\epsilon((\sqrt T+V)N^\epsilon)\quad(\zeta\text{-RH}). \tag{7}
\]
Here and below \(p\) denotes a genuine prime in sums indexed by \(p\). More generally replace \(T\) inside the sum by any \(X\in[T,CN]\). Apply the smoothed RH prime estimate at \(X/\ell\) up to \(Y=cX/V\), with \(0<c<\inf\operatorname{supp}w\). The lower prime cutoff then has no effect. The sum of errors is \(O_\epsilon(\sqrt X N^\epsilon)\) by the Euler product at \(1/2\). Beyond \(Y\), both the actual prime sum and the missing continuous mass cost \(O_\epsilon(V N^\epsilon)\) by (6) and the trivial weighted prime bound. Truncating instead at \(T^\eta\) for arbitrarily small \(\eta\) would leave up to order \(T^{1-\eta+\epsilon}\) by this argument; (7) keeps those intermediate terms. On the top block the error in (7) is \(O_\epsilon(N^{1/4+\epsilon})\). Without RH the same sum is \(XJq/\varphi(q)+O_B(XL^{-B})\): split at \(c\sqrt X\), use the unconditional prime estimate below the split, \(q/\varphi(q)\ll L\), and (6) above it. The unconditional statement here has logarithmic accuracy.

**B.** To avoid overlap with A, require \(q\nmid a,\ q\mid ap\). Then \(p\mid q\), \(k=q/p\mid a\), \(a=kb\), and \(p\nmid b\). For nonzero \(\mu(a)\) the remaining \(b\) satisfies \((b,q)=1\), also when \(p\mid k\). Put \(x=U/k\) and \(m_q(x)=0\) for \(x<1\). The exact formula is
\[
 B_{q,p}=\mu(k)\log p
 \left[\sum_{\ell\in\mathcal H_q}w(\ell/T)-
   \sum_{b\le x,(b,q)=1}\mu(b)\sum_z w(bz/T)\right].                 \tag{8}
\]
It follows by adjoining all \(b\ge1\), applying (5), and then subtracting precisely the excluded initial segment. Hence
\[
 B_{q,p}=-\mu(k)\log p\,TJ\,m_q(x)+O_\epsilon((1+x)N^\epsilon).
 \tag{9}
\]
The restricted reciprocal sum satisfies \(m_q(x)\ll_\epsilon N^\epsilon x^{-1/2}\) on RH for \(1\le x\le N^C\). Indeed
\(m_q(x)=\sum_{\ell\le x,\,\ell\in\mathcal H_q}m_1(x/\ell)/\ell\)
by the local Euler factors. Apply §2 and the product at \(1/2\). Unconditionally \(m_q(x)\ll_{B,\kappa}L^{-B}\) when \(x\ge N^\kappa\): split this convolution at \(\sqrt x\), use \(q/\varphi(q)\ll L\) and (6). For bounded \(x\) the short sum can have constant size.

For \(k>U\), (8) has **no** subtracted initial segment. Its full size is \(O_\epsilon(N^\epsilon)\). At \(N=24576,\ q=143,\ p=13,\ k=11,\ U=10\), the experimental test has folded support on integers \(76,\ldots,96\). None belongs to \(\mathcal H_{143}\), so \(B_{143,13}=0\) exactly. The proposed constant evaluates to \(30.2282\). There are arbitrarily large counterexamples to a nonzero leading asymptotic: take primes \(p<k<1.02p\) by the PNT, \(q=kp\), and \(N\) the nearest even integer to \((q/0.85)^2\). Eventually \(k,p>U\). Every single prime factor in \(\mathcal H_q\) is below the folded support, and every product of two or more is at least \(p^2>\sup(\operatorname{supp}w)T\). Thus (8) vanishes on this family, whereas the proposed expression has order \(T\log p\). This failure does not depend on RH.

## 4. The completion zero at every \(G<g<q\)

Use \(g=(ap,q),\ r=q/g,\ u=ap=gb'\). After summing all Poisson frequencies \(h\), the AD2 completion zero acts on a physical triple as the constant \(c_r(z)/r\), where \(c_r\) is the Ramanujan sum. More explicitly, put \(L'=N-n\). The unit lift at a divisor \(d\mid g,\ (d,r)=1,\ t=g/d,\ t\mid L'\) has weight \(\mu(d)t\). At \(s=0\) its inner physical kernel is
\[
  \frac1r\sum_{v(r)}^* c_r((L'/t)\bar v-z)
       =\frac{c_r(L'/t)c_r(z)}r .
\]
Expand \(c_r\) in primitive additive characters and permute the units to get this identity. The sum \(\sum_d\mu(d)t\,\mathbf1_{t\mid L'}c_r(L'/t)=c_q(L')\) follows by sieving the unit lifts modulo \(q\). Equivalently, in AD2's Poisson formula (5),
\(\sum_{(h,r)=1}\widehat w(Nh/(ur))=(u/N)\sum_z w(uz/N)c_r(z)\), by Poisson on the residue classes of \(h\). The same identity applies with the smooth kernel inserted in the test. Thus the constant below, multiplied by \(N^{-1}W_q\sum_j^* S_q(j)e_q(-Nj)\), is exactly the \(r=1\) physical term plus the AD2 completion zero for \(r>1\):
\[
 Z_q=\sum_{\substack{a>U,p>V,z\\g=(ap,q)>G}}
       \mu(a)\log p\,w(apz/N)\frac{c_{q/g}(z)}{q/g}.                    \tag{10}
\]
At \(r=1\) the factor is 1 and **all** \(h\) are included. At \(r>1\) the AD2 completion uses the Fourier normalization \(1/r\). Averaging only over primitive samples uses \(1/\varphi(r)\), a different normalization discussed below.

Write \(k=(a,q),\ a=kb,\ R=q/k\). Only \((b,q)=1\) matters for \(\mu(a)\ne0\), with \(\mu(a)=\mu(k)\mu(b)\). Put \(h_0=(p,R)\): then \(g=kh_0,\ r=R/h_0\). The following two cases exhaust (10).

**Exceptional primes \(p\mid R\).** Here \(g=kp>G\). If \(r=1\), the answer is (8). If \(r>1\), the full \(b\)-sum, before the lower cutoff on \(b\), equals
\[
 \mu(k)\log p\sum_{d\mid r}\frac{d\mu(r/d)}r
      \sum_{\ell\in\mathcal H_q}w(kpd\ell/N)
       = O_\epsilon(N^\epsilon).
\]
This uses \(c_r(z)=\sum_{d\mid(r,z)}d\mu(r/d)\) and (5). The subtracted \(b\le U/k\) terms are rapidly small: each primitive additive phase in \(z\) has nonzero frequency and length divided by its modulus \(N/(kbpr)=T/b\gg N^{1/2-v}\). In fact the entire **physical** exceptional \(r>1\) row has size \(O_\epsilon(N^\epsilon)\) per \(q,k,p,j\). For the full \(b\)-sum fold \(bz=\ell\), retaining \(e_r(j\ell)\); for its head use the same Poisson test with unit \(jb\). This also prices its \(s\ne0\) part. Each \(q\) has only divisor-many choices of \(k,p\).

**Generic primes \(p\nmid R\).** Here \(g=k>G,\ r=R\). At \(R=1\) this is A. Suppose \(R>1\). Set
\[
 H_{q,R}(X)=\sum_{\ell\in\mathcal H_q}\sum_{p>V,\ p\nmid R}
               \log p\, w(\ell p/X).
\]
Completing \(b>U/k\) to all positive \(b\) gives, before subtracting its head,
\[
 Z_{q,k}^{\rm full}=\mu(k)\sum_{d\mid R}\frac{d\mu(R/d)}R
                                      H_{q,R}(N/(kd)).                  \tag{11}
\]
Removing \(p\mid R\) in (7) costs \(O_\epsilon(N^\epsilon)\) for each \(X\le CN\), by (6)'s smooth-integer count. Since \(N/(kd)=TR/d\ge T\), every continuous prime main term in (11) has the common coefficient \(TJ\mu(k)q/\varphi(q)\) times \(\mu(R/d)\). Their sum is zero. On RH the error is \(O_\epsilon((\sqrt T+V)N^\epsilon)\), using \(\sum_{d\mid R}\sqrt{d/R}\le\tau(R)\). Unconditionally it is \(O_B(T\tau(R)L^{-B})\) by (7).

**The subtracted head.** For each \(b\le U/k,\ (b,q)=1\), temporarily include all prime powers in place of the selector \(p>V,\ p\nmid R\). Let \(X_d=N/(kbd)\). The inner \(p,z\) sum with \(c_R(z)/R\) becomes
\[
 \sum_{d\mid R}\frac{d\mu(R/d)}R\sum_m\log m\,w(m/X_d)
   =-\frac{T}{b}\,J\,\Lambda(R)+O_A(N^{-A}).                           \tag{12}
\]
Indeed \(\sum_{v\mid m}\Lambda(v)=\log m\). The continuous grid value is \(X_d(J\log X_d+\int w(y)\log y\,dy)\), with rapid error because \(X_d\ge T/b\). The constants in \(\log X_d=\log(N/(kb))-\log d\) cancel, leaving \(-\sum_{d\mid R}\mu(R/d)\log d=-\Lambda(R)\).

Restoring the genuine-prime restriction in (12) costs \(O_\epsilon(N^\epsilon\sqrt{T/b})\), with the following three disjoint corrections.

1. For proper powers, the unrestricted grid
\[
 \sum_{v=p^e,\,e\ge2}\log p\sum_z w(vz/X)
       =XJ\sum_{p,e\ge2}\frac{\log p}{p^e}+O(\sqrt X\log^C(2X)).
\]
There are \(O(\sqrt X\log(2X))\) such powers up to \(CX\). Apply the grid estimate with error \(O_w(1)\) to each and partial summation to the reciprocal tail. The linear terms cancel in the \(d\)-sum of (12); the errors sum to \(O_\epsilon(N^\epsilon\sqrt{T/b})\).
2. For the remaining primes \(p\le V\), use \(c_R(z)/R\) as a sum of nonzero primitive phases divided by \(R\). The length divided by \(R\) is \(T/(bp)\ge T/(UV)\gg N^{\delta_0}\). Their total error is rapidly small.
3. For \(p>V,\ p\mid R\), the individual grid \(\sum_z c_R(z)w(z/Y)/R\) is \(O_w(\tau(R))\), uniformly in \(Y>0\). Expand divisors, use \(\sum_z w(dz/Y)=YJ/d+O(1)\), and cancel \(\sum_{d\mid R}\mu(R/d)\). There are at most \(\omega(R)\) such primes.

The **negative** of the head in (12), including \(\mu(k)\mu(b)\), supplies the positive term
\[
                  +\mu(k)TJ\Lambda(R)m_q(U/k).                        \tag{13}
\]
For \(q=kp,\ G<k\le U\), (9) and (13) have exactly opposite leading coefficients. This is a cancellation between B at \(g=q\) and the generic \(g=k,r=p\) completion zero, whose prime variable is **coprime to \(p\)**. Any other exceptional primes feeding that same exact \(g=k\) row have the small bound above. For \(k>U\) both head coefficients vanish. For \(k\le G\) the generic \(g=k\) partner is outside the large-gcd mask and (9) must be priced there without this cancellation. The finite sums B and \(Z_{q,k}\) have their own remainders; even for \(G<k\le U\) their exact sum need not vanish.

**Combined bound.** For large \(N\), \(k\le U\) implies \(R=q/k>V\). On ordinary RH the complete constant after subtracting the pole is
\[
 \begin{split}
 Z_q-M_q = TJ\bigg[
 &\sum_{\substack{k\mid q,\ G<k\le U\\q/k=p^e,\ e\ge2}}
       \mu(k)(\log p)m_q(U/k)\\[-2pt]
 -{}&\sum_{\substack{k\mid q,\ k\le G\\q/k=p\ {\rm prime}}}
       \mu(k)(\log p)m_q(U/k)\bigg]
 + O_\epsilon\!\left(N^\epsilon
    \left(\sqrt T+U+V+\sqrt{TU/G}\right)\right).                     \tag{14}
 \end{split}
\]
Here the total head error for an individual generic \(k\le U\) is \(O_\epsilon(N^\epsilon\sqrt{TU/k})\). Formula (14) retains also nonsquarefree \(q\) and \(k\); the zero Möbius factors perform the exclusions.

The second sum has size \(O_\epsilon(N^\epsilon\sqrt{G/U})\) before \(TJ\). The first is supported on at most \(O_\epsilon(N^\epsilon\sqrt{DU})\) moduli in a block: count \(k\le U\), then count the proper powers up to \(O(D/k)\). On that support the whole first contribution is \(O_\epsilon(TN^\epsilon)\). Its sample norm is \(O_\epsilon(N^{1+\epsilon}(U/D)^{1/4})\) because each \(q\) has \(O(D)\) unit samples. Thus the normalized fixed-target signed price for \(Z_q-M_q\), even over all composite moduli, is
\[
       O_\epsilon\!\left(N^{1+\epsilon}
           \left(\sqrt{G/U}+(U/D)^{1/4}\right)\right) \qquad(\zeta\text{-RH}). \tag{15}
\]
The same bound holds for its left sample norm, up to the arbitrary epsilon. In particular both exponents save for the specified cuts. This uses the sparsity of \(q/k=p^e\), not a uniform power bound on that exceptional coefficient.

Unconditionally the signed price for this constant is \(O_B(NL^{-B})\). In the non-sparse terms of (14) replace the RH error from (11) by \(O_A(T\tau(q)^2 L^{-A})\), summing the divisors \(k\); use the unconditional (7) for A. Keep the polynomial head errors from (12). Use the unconditional bound for \(m_q(U/k)\) when \(k\le G\), since \(U/G\gg N^\kappa\) for some fixed \(\kappa>0\). At most divisor-many such terms occur. After squaring, any fixed divisor moment costs only a power of \(L\) **on average**: for an integer \(j\ge1\), evaluation at \(s=1+1/L\) bounds \(\sum_{q\ll D}\tau(q)^j\ll_j D L^{2^j}\), by the Euler product with local linear coefficient \(2^j\). Choose \(A\) large before applying the right sieve. The sparse part already has a polynomial saving unconditionally. An unspecified \(N^\epsilon\) multiplying \(NL^{-A}\) would not prove this claim.

## 5. The surviving \(s\ne0\) rows

Before any further transformation the exact remainder in the genuine-prime tail is
\[
 \sum_{\substack{a>U,p>V,z\\G<g=(ap,q)<q}}\mu(a)\log p\,w(apz/N)
 \left[e_r(j(ap/g)z)-\frac{c_r(z)}r\right],\qquad r=q/g<Q/G.         \tag{16}
\]
This expression includes all nonzero completion frequencies, and all Poisson frequencies allowed by the unit condition. Equations (10) and (16) reconstruct the original prime-multiplier tail exactly. The preceding exceptional-row argument prices the \(p\mid q/(a,q)\) part of (16) at \(O_\epsilon(N^\epsilon)\) per \(q,j\). The generic terms have \(k=(a,q)>G,\ k<q,\ R=q/k,\ a=kb,\ (b,q)=(p,R)=1\), and \(r=R\).

One can specify precisely which part of (16) depends on \(j\). Averaging over the primitive \(j\bmod q\) gives \(c_r(z)/\varphi(r)\) for the raw phase because the reduction to units modulo \(r\) has equal fibers. The difference of this constant from (10) is \((r/\varphi(r)-1)\) times its row in (10). All estimates above still apply to the combined centered primitive mean. Indeed \(r/\varphi(r)\ll L\), and for a matched generic \(R=p\) the mismatch of the two head coefficients has the extra factor \(1/(p-1)\). Here \(p=q/k\gg D/U\), so the resulting row costs \(O_\epsilon(TU N^\epsilon/D)\). The proper-power levels remain on the same sparse support. Thus (15) and its unconditional log version apply also to this mean. Up to the already priced errors, the remaining physical expression is exactly the generic sum in (16) with \(c_R(z)/\varphi(R)\) in place of \(c_R(z)/R\). It has zero primitive mean for each modulus.

**Reduction to nonprincipal prime sums.** The latter expression can be simplified further. For \(G<k<q,\ k\mid q\) and \(R=q/k\), define the following directly evaluable sum:
\[
 \mathcal D_q(j)=\sum_{\substack{k\mid q\\G<k<q}}\mu(k)
       \sum_{\ell\in\mathcal H_q}\sum_{\substack{p>V\\p\nmid R}}
       \log p\,w(k\ell p/N)
       \left[e_R(j\ell p)-\frac{c_R(\ell)}{\varphi(R)}\right].        \tag{17}
\]
Only finitely many \(\ell,p\) occur. Terms with \(R\mid\ell\) vanish identically. Other terms have reduced denominator \(f=R/(R,\ell)>1\), with \(f\le Q/G\). Formula (17) has no \(b\)-sum or free \(z\)-sum.

To prove the reduction, extend the Möbius sum over \(b>U/k\) to all \(b\ge1\) with \((b,q)=1\). Fold \(bz=\ell\) by (5). Since \(b,p\) are units modulo \(R\), \(c_R(z)=c_R(bpz)=c_R(\ell)\); this gives exactly (17). For the subtracted head write the primitive-mean projection of a polynomial as its difference from its average in \(j\). It contracts the squared sample norm, by orthogonal projection, including a weight depending only on \(q\). Before projection the head with **all** Mangoldt powers is
\(\sum_m\log m\,w(kbm/N)e_R(jbm)\). For \(R>1\) it is rapidly small by Poisson, since \(T/b\gg N^{1/2-v}\). Removing all \(t\le V\) is rapidly small as well: \(R=q/k>V\) when the head exists, and the minimum nonzero Fourier argument is at least \(T/(bt)\gg N^{\delta_0}\). For the remaining primes \(p\mid R\), either \(R=p\), when their projected phase is identically zero, or the reduced modulus is \(R/p>1\), when the minimum argument is \(T/b\). Their projected head is rapidly small. These arguments hold uniformly in \(j\) and hence for its mean too.

The remaining correction consists of the head's proper powers \(t>V\), projected after summing the physical coefficients. Its squared norm over the block is \(O_\epsilon(N^{2+\epsilon}/\sqrt V)\). Apply the sparse lifting proof in §3 with the mask \((a,q)>G,\ a\le U\), opening \(m=gd\mid a\) instead of \(m\mid at\). Here \(k=(a,q)=q\) is impossible since \(a\le U<q\). The reduced index is \((a/m)tz\); each triple has divisor-many possible \(m\mid a\). The projection contracts the resulting full-block norm. This additional argument is needed because a bound for the earlier physical mask alone does not bound arbitrary projected subbands.

Combining this correction, the original stripped powers in §3 and (15) proves, on ordinary RH,
\[
 \frac1N\left|\sum_{q,j}^*W_q e_q(-Nj)
        \left[(F_q(j)-M_q)-\mathcal D_q(j)\right]S_q(j)\right|
 \ll_\epsilon N^{1+\epsilon}
     \left(V^{-1/4}+\sqrt{G/U}+(U/D)^{1/4}\right).                    \tag{18}
\]
There is also an unconditional \(O_B(NL^{-B})\) in (18). The same estimates hold for the left sample norm before pairing, with the log exponent chosen freely. Formula (17) is empty on prime \(q\); (4) gives their sharper power. The small reduced denominator by itself supplies no estimate for the nonprincipal prime sums in (17) on ordinary RH. The signed correlation of (17) with the right endpoint is the unpriced part of this **large-gcd** decomposition. Small-gcd Type II rows remain a separate problem for Goldbach.

For comparison, **Dirichlet GRH** does give a power for (17). Fix \(q,k,\ell\), \(X=N/(k\ell)\). Expand \(x\mapsto e_R(\ell x)\) on the finite unit group modulo \(R\). Its principal Fourier coefficient is \(c_R(\ell)/\varphi(R)\), and the sum of the squared normalized Fourier coefficients is 1. For each nonprincipal \(\chi\bmod R\),
\(\sum_{p>V,\ p\nmid R}\log p\,w(p/X)\chi(p)\ll_\epsilon N^\epsilon\sqrt X\) on the contributing range \(X\gg1\). This follows from the character explicit formula on Dirichlet GRH and partial summation, also with the sharp endpoint \(V\). Passing from primitive characters to induced characters deletes the primes of \(R\); deleting proper powers in a character sum costs \(O_\epsilon(\sqrt X N^\epsilon)\). Orthogonality in \(j\) and equal unit fibers give mean square \(O_\epsilon(XN^\epsilon)\) at fixed \(q,k,\ell\). Minkowski and \(\sum_{\ell\in\mathcal H_q}\ell^{-1/2}\ll_\epsilon N^\epsilon\) yield \(O_\epsilon((N/G)N^\epsilon)\) mean square per \(q\), since \(k>G\) and \(k\mid q\). Summing the \(O(D^2)\) samples and pairing gives \(O_\epsilon(N^{1+\epsilon}/\sqrt G)\) for (17). With (18) this prices the full centered large-gcd component on Dirichlet GRH. It imposes a stronger zero hypothesis than (4), (14) or (18). [Ernvall-Hytönen–Palojärvi, character estimates under GRH](https://arxiv.org/abs/2003.01925)

Since \(UV<D\) eventually, \((U/D)^{1/4}\le V^{-1/4}\). For this large-gcd component alone, taking \(G=N^{v/2}\) balances the Dirichlet-GRH price of (17) and \(\sqrt{G/U}\) in (18), up to the integer parts. The resulting signed bound is \(O_\epsilon(N^{1-v/4+\epsilon})\), or \(O_\epsilon(N^{241/256+\epsilon})\) at \(v=15/64\). This choice does not price the complementary small-gcd component.

A related check of the constants in (17) is
\(\sum_{\ell\in\mathcal H_q} c_R(\ell)/\ell=(q/\varphi(q))\sum_{d\mid R}\mu(R/d)=0\) for \(1<R\mid q\). Indeed every prime of \(d\mid R\) divides \(q\), so the change \(\ell=dm\) preserves \(\mathcal H_q\) in the divisor expansion. The lab evaluates this infinite Euler series exactly by grouping the finitely many possibilities for \((\ell,R)\).

## 6. An effective all-even implication

Let \(R_\Lambda(N)=\sum_{m+n=N}\Lambda(m)w(m/N)\Lambda(n)w(n/N)\), \(0\le w\le W\), \(I_w=\int w(y)w(1-y)\,dy\), and let \(C_2\) be the twin-prime product. The proper-power endpoint allowance is \(C_{\rm pp}=2W^2\lfloor\sqrt N\rfloor\log^2 N\). The even singular series is at least \(2C_2\). In the upstream finite split keep the same pole, small-modulus, short small-gcd, completion-zero, lower-row and matching prices. Price the **direct** Type I sum by \(c_I\). With \(R_{\rm upper}\) the signed upper small-gcd rows, set
\[
 V=2C_2NI_w+R_{\rm upper}-
 \big(C_{\rm pp}+c_{\rm pole}+2c_{\rm mixed}+c_{\rm double}
     +c_{\rm local}+c_I+c_{\rm short}+c_{\rm zero}+c_{\rm lower}+c_{\rm trunc}\big).
\]
The zero price here concerns the completed **small**-gcd rows. Equations (10)–(18) are internal to the large-gcd column.

Concretely, let \(P_n=\Lambda(n)w(n/N)\), \(T_n\) be the original physical large-gcd column of AD2, and \(B_n\) the matching one-sided continuous pole column. With critical mask \(1-\psi_q\), delta normalization \(c_*\), and the kernel \(K_\Delta\), its analytic value is
\[
 B_n=\frac{c_*}N\sum_q(1-\psi_q)c_q(N-n)\,
       \frac{\mu(q)N}{\varphi(q)}
        \int w(x)K_\Delta(q/Q,x+n/N-1)\,dx .
\]
Let \(\mathcal P_{\rm crit}\) be the continuous *two*-endpoint critical pole, with the same masks, kernels and normalization. The signed margin is
\[
 0<V+\underbrace{\sum_nP_n(T_n-B_n)}_{\text{centered tail}}
       +\underbrace{\sum_n P_n B_n-\mathcal P_{\rm crit}}_{\text{right correction}}. \tag{19}
\]
Finite distributivity and the kernel identity bound the right side by
\(R_\Lambda(N)-C_{\rm pp}\). This holds for any supplied column \(B\), so the analytic choice can be inserted without approximating an integral inside Lean. The corpus's other effective bounds and exact row matching remain explicit premises. A strictly positive (19) supplies two primes \(p_1,p_2\ge2\) with \(p_1+p_2=N\) at the specified target. An alternative analytic decomposition can use (2) throughout, with corresponding prices for its other rows.

The standalone all-even theorem specializes the upstream cut to \(v=15/64\). It requires the finite two-prime statement through \(4\cdot10^{18}\), the stated bounds and a positive margin for each larger even integer. The finite precedent is a published computation; the package does not replay it. Equations (4) and (18) do not establish (19) for every remaining target. Neither an unconditional proof of strong binary Goldbach nor a proof under ordinary RH follows here. [Oliveira e Silva–Herzog–Pardi, published finite verification](https://sweet.ua.pt/tos/bib/4.12.html) · [Formal theorem and direct Type I premise](../../lean/CenteredTailCancellation1Plus1/CenteredTailCancellation1Plus1/Transfer.lean)

## 7. Reproducible finite checks

The lab uses \(v=15/64,\ \rho=1/8\) and the compact AD2 test \(w(x)=\exp(1-1/(1-(16x-8)^2))\) for \(|16x-8|<1\), zero elsewhere. The table shows ratios of **squared** norms after and before subtracting \(M_q\), with every \(q\in[Q/2,Q]\) and every primitive \(j\), before applying the external block weight. At the first four sizes it builds the actual signed Vaughan triples including all proper powers. It evaluates the physical polynomial by a discrete Fourier transform and independently by primitive-character Parseval. The four larger sizes use the exact prime fold including all \(q\)-power edge indices, checked against the original triples on the overlapping sizes.

| \(N\) | Prime moduli | Prime centered/raw | Composite moduli | Composite centered/raw |
| ---: | ---: | ---: | ---: | ---: |
| 1,024 | 5 | 0.221695 | 12 | 0.413024 |
| 4,096 | 7 | 0.188446 | 26 | 0.658065 |
| 16,384 | 13 | 0.074915 | 52 | 0.415100 |
| 65,536 | 23 | 0.568568 | 106 | 0.558555 |
| \(2^{20}\) | 75 | 0.005879 | — | — |
| \(2^{24}\) | 255 | 0.038393 | — | — |
| \(2^{28}\) | 872 | 0.051088 | — | — |
| \(2^{32}\) | 3,030 | 0.015719 | — | — |

The ratios fluctuate with \(U\) and the prime grid. At \(2^{32}\) centering retains \(1.572\%\) of the raw prime energy. At \(N=65536,\ q=133,\ k=7,\ p=19\), the B and generic \(s=0\) terms are \(109.441570\) and \(-109.384598\); their main terms are exactly opposite and their finite sum is \(0.0569723\). At the same \(N,\ q=238,\ k=14>U\), the corresponding finite values are \(4.589523\) and \(-11.479029\), with **both** head coefficients zero. These measurements distinguish the exact signed coefficients from the errors surviving at finite scale.

The integer/rational checks cover 65,536 restricted divisor identities, 128 Euler products with exact finite truncation factors, 720 squareful multiples, 645 smooth Ramanujan means, 45,612 unit lifts and 6,929 completion-zero identities. The program also reconstructs the A and B branches, the pole-pair algebra, and a nonprincipal folded polynomial at each of the four full sizes. Recorded raw and centered energies, both grids and reconstruction errors are in the JSON. Run from the workspace root:
 
~~~sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 tracks/wave11_1plus1_centered_tail_cancellation/centered_tail_lab.py --verify
~~~

The Lean library proves the finite divisor identity, squareful vanishing, the exact B coefficient, the prime-row decomposition on the actual masked Vaughan coefficients (including an explicit edge), the finite norm implication, both pole-transfer formulas, and the conditional all-even theorem. The analytic estimates, including all RH and GRH uses and the completion estimates, are mathematical proofs in this report. [Verification program](centered_tail_lab.py) · [Numerical results](results.json) · [Lean package, proof map and verification commands](../../lean/CenteredTailCancellation1Plus1/README.md)
