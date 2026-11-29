# AC3. Effective binary Goldbach exceptions and character conductors

Let \(E_{\mathbb P}(Y)=\#\{4\le n\le Y:2\mid n,\ \nexists p,p'\in\mathbb P,\ n=p+p'\}\). The primes may coincide. In older papers the count starts at 2 and both primes must be odd. For even \(n>4\) these conventions agree and \(4=2+2\).

| Result | Bound or identity | Status |
|---|---|---|
| AC3.1 | \(E_{\mathbb P}(Y)\ll_{\epsilon,\mathrm{eff}}Y^{16/17+\epsilon}\) | Deduction in §§2–4 from effective Dirichlet estimates and Pintz I's explicit formula. A concrete exponent is \(471/500=0.942\). |
| Width used by Li | \(Y^{9569/10000+\epsilon}\), in particular \(Y^{957/1000}\) effectively | Same independent proof with width \(431/5000\). Li's own proof uses a stronger, ineffective real-zero inequality. |
| AC3.2 | Exact absolute Euler product and complete-period Gram matrix | §5 proves the conductor and Gauss identities. §6 gives the exact weighted-window replacement. |
| Pintz II and Zhao v2 | \(Y^{18/25}\) and \(Y^{7/10}\) | Published/preprint conclusions with ineffective constants in the cited versions. The grouped zero estimates are additional analytic information. |
| Lean | Gram matrix, weighted cross term, two-error transfer and rational inequalities | The analytic estimates of Dirichlet zeros and the circle integrals enter the transfer through its hypotheses. |

Here “effective” means that for each specified rational slack one can compute a constant and a starting point. No numerical value for the starting point is supplied. The analytic theorem is a synthesis of the cited theorems, with its parameter choices and estimates below. The rational certificates alone concern the choice of parameters.

## 1. Audit of Li, Chen–Pan and the real zero

Li takes \(Y=x^{0.0862}\), \(Q=x/Y\), and \(|\alpha-a/q|\le1/(qQ)\). The sum (4.1) uses two actual primes. His references [5] and [6] are two articles in *Quarterly Journal of Mathematics*, volume **50** (1999). The latter is on pp. 471–482. The lemma numbers below are those Li reproduces or cites in 2000. The two 1999 proofs could not be independently checked in full. His [3] is the 1980 *Scientia Sinica* paper, with a longer 1979 Shandong account. The Shandong numbering applies to that version only. [Li, original pp. 71–88](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf) · [Li 1999, zero-free regions](https://doi.org/10.1093/qjmath/50.197.13) · [Li 1999, exceptional set](https://doi.org/10.1093/qjmath/50.200.471) · [CAS author bibliography, entries 14 and 25–27](https://www.amss.cas.cn/ryszl/cjr/lwzz/)

| Li 2000 | Input and use | Effectivity audit |
|---|---|---|
| Lemma 1, p. 72 | Li [5], Lemma 2.4. Local logarithmic derivative above 1, with a \(3/8\) growth coefficient. | Used in local zero counts. The statement requires large \(q\) and a \(\delta(\epsilon)\). It gives no exceptional-real-zero lower bound. |
| **Lemma 2, p. 72** | Li [6], Lemma 2.3. At most one exceptional primitive function in the hybrid \(0.239/\log Y\) region. Also \(\widetilde\delta=1-\widetilde\beta\ge c\widetilde q^{-10^{-8}}\). | **The second clause is the Siegel-strength input.** The Page bound is \(c/(\sqrt{\widetilde q}\log^2\widetilde q)\). Neither uniqueness nor repulsion of the *other* zeros proves this second clause. Pintz I (1.5) explicitly classifies Li's final starting point as ineffective. |
| Lemma 3 | Li [5], Lemma 3.2, a lower bound on the distance of the next zero when the first zero is real. | A spacing statement. Its formulation uses no size bound of Siegel type on the first gap. |
| Lemma 4, pp. 72–75 | Polynomial positivity and cases as in Heath-Brown, Lemmas 8.3 and 9.1. Results \(\lambda_2>0.575,\lambda_3>0.618\) for a single nonprincipal character. | Numerical separation, inherited local estimates. No use of the last clause of Lemma 2 is specified here. |
| Lemma 5 | Lemma 1 and positivity give occupancy bounds for three short rectangles. | The parameters 8.4, 5.8, 24 and 23.4 occur before counting. These bounds concern multiplicity in rectangles. |
| Lemma 6, (3.1)–(3.15), Tables 1–2 | Modified Liu–Liu–Wang §3, especially their (3.17), and Lemmas 4–5. \(N^*\) counts \(A<d\le Y\), height \(D/d\). \(N_1^*\) also requires \([d,d_0]\le D^\epsilon(d,d_0)\). Tables 1–2 supply two-zero exclusions. | Numerical, conductor-sensitive zero detection. Counting \(d\le A\), the lower end of the closest-zero interval, and the tails outside Lemma 6's range need separate justifications in (5.3). A numerical coefficient in this lemma is insufficient to certify a starting point for (5.4). |
| Lemma 7, p. 81 | Chen–Pan [3], Lemma 8. Count of large minor-arc coefficients. | The proof via a prime exponential-sum bound and Bessel is effective, also given in §4 below. It can be applied at a different height by dividing by that height squared. |
| Lemma 8, p. 85 | W. Wang [9], Theorem 2. Common-modulus real-zero repulsion with exponent \(3/2+\epsilon\) and factor \(1-6\delta\). | It bounds the other zeros relative to the real zero. This audit did not establish the computability of Wang's original \(D_0(\epsilon)\). §3 uses a different published theorem with exponent \(2+\epsilon\) and explicit effectivity provenance. |
| Lemma 9 | Lemma 8 and the argument in Chen [1], Lemma 15, with common modulus \([q,\widetilde q]\). | Inherits the preceding threshold. A bound at modulus \(q\) alone would drop a conductor factor. |

The citation chain for (4.8)–(4.13) consists of the arc expansion, the two arithmetic series and their completion as in Montgomery–Vaughan. It yields the error \(O(x^{1-\lambda+\epsilon}(n,\widetilde q))\). Equation (4.15) quotes (20) of Chen–Pan [3]. Equations (4.17)–(4.19) retain a mixed coefficient, \(W(Y,\widetilde q)\), and \(W(Y)W'(Y)\). In §5, (5.1) uses the constrained-height zero sums and two further tails from Chen–Liu [2], §III. Equation (5.2) uses the method of Chen [1]. Equation (5.5) is the separate small-modulus estimate from Chen [1], (26). The full 1989 §III used in (5.1) remains unverified here. The 1987 one-page announcement states the result without that proof. [Li, §§4–5](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf) · [Chen–Liu announcement](https://doi.org/10.1360/csb1987-32-4-314)

**Chen 1983, (19), (26)–(28) and Lemma 17.** The Chinese original, pp. 335–337, defines the prime on the zero sum after (19). It omits the selected real zero and its reflected zero. Equation (26) bounds the polylogarithmic-modulus norm by **three** zero sums and an absolute power remainder. To obtain (27), Chen cites Prachar, p. 295, Satz 6.2, and integrates the count up to \(1-(\lambda\log X)^{-0.9}\). Equation (28) is the resulting small numerical upper bound. A remaining real zero at distance \(C/\log X\) from 1, just outside the selection region, lies to the right of this upper endpoint for large \(X\). For \(d\le(\log X)^{10}\) the Page conductor gap alone does not rule out that size. The applicability and effective threshold of the quoted cutoff for such a zero remain unverified. Separately, Lemma 17 on pp. 339–340 explicitly requires \(1-\tilde\beta\ge c\tilde r^{-10^{-7}}\) and cites Montgomery–Vaughan, Lemma 4.1, and Prachar, pp. 139–140. This is an identifiable Siegel-strength step in the 1983 exceptional branch. It is distinct from the small-modulus issue in (26)–(28). [Chen, 1983 original, pp. 335–337](https://files.sciengine.com/pdfs/1000-3126/9tspnKWMCfmQzafPe.pdf#page=9) · [Chen, Lemma 17](https://files.sciengine.com/pdfs/1000-3126/9tspnKWMCfmQzafPe.pdf#page=13)

**Chen–Pan, 1980 published version.** Lemma 5 on p. 221 gives the Page gap with the inverse square root of the conductor. On p. 222 Lemmas 6–8 pass from a prime exponential-sum bound to a fourth moment and then to the count of large minor coefficients. Equation (20), p. 227, bounds the mixed principal/regular term through both the small-modulus norm and the full norm divided by a power of the logarithm. It follows from the character coefficient bounds in Lemmas 9 and 11 and a split at \(d=(\log x)^{10}\). Equations (35)–(39) retain the latter norm while splitting by the conductor gcd. These statements verify the two particular citations in Li's Lemma 7 and (4.15). [Chen–Pan, original pp. 221–222](https://files.sciengine.com/pdfs/1000-0001/K9Ck4hdQviRd8Zb7h.pdf#page=3) · [Chen–Pan, (20)](https://files.sciengine.com/pdfs/1000-0001/K9Ck4hdQviRd8Zb7h.pdf#page=9)

**What (5.4) verifies.** Conditional on Li's sixteen displayed upper bounds, their largest product is case 13, \(0.372\cdot0.835=0.310620\). Even \((1+2\cdot10^{-5})^2\cdot0.310620<0.311\). The no-exceptional-character margin after subtracting \(10^{-9}\) is \(0.013313299>0.01\). These are exact rational comparisons. The full passage to (5.6) also uses (5.1)–(5.3). A threshold for every transitive input to (5.4) has not been certified. The elementary multiplication needs no Siegel bound. [Li, pp. 83–86](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf)

**What fails in a final-step substitution.** Equation (5.14) assumes \(x^{-\lambda/10^5}\le\widetilde\delta\) and includes \(O(x^{1/2-0.01})\) in the residual norm. Equation (6.1) also contains \(x^{1/2}W(Y)/\log^6 x,\ W(Y)x^{(1-\epsilon)/2}\), a mixed-character-square term and the other displayed \(W\) terms. The factor \(x^{1/2}\) on the \(4.1594W(Y,\widetilde q)\) contribution is present in (4.18) and (6.2). For \(\widetilde q\asymp x^{0.0431}\), Page allows gaps of order \(x^{-0.02155}/\log^2 x\). Even \(x^{1-0.01}\) is larger than the guaranteed main margin \(x\widetilde\delta\log x\) at that scale. Equation (6.3) covers large gcds, (6.4)–(6.5) cover gaps bounded below on the logarithmic scale, (6.6) uses (5.12)–(5.13), and (6.7) explicitly invokes Lemma 2 to enter (5.14). Thus changing only the last use of Siegel leaves both a domain failure and an uncontrolled error. [Li, pp. 85–88](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf) · [Pintz I, (1.5)](https://arxiv.org/pdf/1804.05561)

**Chen–Pan, 1979, printed pp. 1–27.** Lemma 1 separates real primitive characters using nonprincipality of their product. Lemma 2 gives family uniqueness. Lemma 3 is the one-modulus zero-free region. Lemma 4 gives the family density estimates. Lemma 5 uses Lemmas 2–3 and Montgomery–Vaughan Lemma 4.1 and explicitly gives the inverse-square-root conductor gap. Lemma 6 bounds the prime sum near rationals. Lemmas 7–8 integrate its square and count large Fourier coefficients. Lemmas 9–11 reduce and bound the local arithmetic coefficients. Lemma 12 quotes common-modulus Jutila repulsion. Lemma 13 induces to a common multiple. The residual estimate (48) has a conductor-dependent height and a second, taller sum. The sum in the derivation of (57), printed pp. 22–23, has a prime on the zero sum and cites Prachar, p. 295, Satz 6.2. Khale now gives an explicit high-height Vinogradov–Korobov region. At bounded height the possible real zero for the small moduli must be tracked: removal under a global cutoff of order \(1/\log x\) does not automatically remove a real zero just outside that cutoff. A zero at distance \(C/\log x\) with fixed \(C\) contributes a constant-sized normalized weight. The full deduction of (57), including the original Prachar passage, is unverified here. The conductor/gcd split in (61) and the final use of Lemma 5 do not introduce a Siegel-strength gap. This accounts for the cited minor-arc argument without asserting that every historical version has the same numbering or a certified threshold. [Chen–Pan, original scan, PDF pp. 9–35](https://lxbwk.njournal.sdu.edu.cn/CN/article/downloadArticleFile.do?attachType=PDF&id=180#page=9) · [Montgomery–Vaughan](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Khale, explicit Vinogradov–Korobov region](https://arxiv.org/abs/2210.06457)

## 2. AC3.1 when all real zeros have a fixed normalized gap

Work on \(Y/2<n\le Y\), and put \(X=2Y\) when using Pintz's formula. Fix \(f=1/2,\ B>17/2,\ w=1/B,\ \eta=wf,\ P_s=Y^w\). It suffices to take \(17/2<B\le12\) for all stated conclusions. Section 3 fixes a computable \(h>0\) independent of \(Y\). Call a real quadratic primitive zero of conductor \(r\le P_s\) very close if \((1-\beta_1)\log P_s<h\). We first assume that there is no such zero. The alternatives cover each block, with constants uniform in its choice.

**One common modulus.** The fixed-modulus estimate we use is the following consequence of Maynard's proof. Fix \(R\ge1,\ b>0\). Let \(\mathcal Z\) consist of zeros with multiplicity of all nonprincipal characters modulo \(q\) in \(|\gamma|\le R,\ 0\le\lambda_\rho=(1-\beta)\log q\le R\). If all these zeros have \(\lambda_\rho\ge b\), then, for all \(q\ge q_0(b,R)\) with an effective threshold and all \(M\ge8\),
\[
  \sum_{\rho\in\mathcal Z}e^{-M\lambda_\rho}\le e^{-(M-8)b}.                    \tag{1}
\]
Indeed (5.43), (6.1)–(6.3) use any prescribed fixed rectangle. The bounds in §§6–7 depend on its size in the threshold. In the range \(b\le\lambda_1\le0.35\), (7.18) bounds the sum at \(M=7.5\) by \(e^{-7.5\lambda_1}+2.38\lambda_1^{1.08}\). Convexity and the two endpoint values at 0 and 0.35 give a strict margin on this compact range. For \(\lambda_1\ge0.35\), (7.42)–(7.44) and Table 2 bound the sum at \(M=7.8\) by 0.99. The finite error tolerances can be chosen with \(b,R\) fixed. The proof uses effective log-derivative, sieve and zero-spacing estimates of Heath-Brown and Xylouris. Proposition 3.5 explicitly specifies effective thresholds for the two alternatives. Its dependent ineffective corollary, Theorem 3.3, is unused. Monotonicity gives (1), including the empty sum. This uses the intermediate **sum over zeros** and does not invert a prime number theorem in progressions. [Maynard, Oxford manuscript, §§5–7](https://ora.ox.ac.uk/objects/uuid%3Af34a2af4-c36d-4f9b-bad7-016a7a989203/files/m22685a8edf2e5142a452f7a8fd0f6ea3) · [Xylouris, Theorem 1.2 and §3](https://doi.org/10.4064/aa150-1-4)

Choose a fixed \(0<e_P<w-\eta\). Pintz I, Theorem 1, applied with \(P_0=X^w\), supplies a single \(X^{w-e_P}\le P\le X^w\) on the block. Its arcs have half-width \(P/(qX)\). The lower prime cutoff is \(X^{1-\epsilon_0}\). We are in the additional range \(X/4\le n\le X/2\) of (2.12). The finite main expression has pole-pole term \(\mathfrak S(n)n\), and the omitted terms cost
\[
 O_{e_P}(\mathfrak S(n)X e^{-c_{e_P}H})+
 O(\mathfrak S(n)X\log U/\sqrt U)+O_{e_P}(X^{1-\epsilon_0}).                   \tag{2}
\]
The remaining terms have \(|\gamma_i|\le U,\ 1-\beta_i\le H/\log X,\ [d_i,d_j]\le P\), and \(U(\chi_i,\chi_j,n)\le U\) in (1.22). This includes \(d_i/(d_i,n)\le U\) and \(d_i^2/(d_i,d_j)^2\le U\) in both slots. The absolute completed coefficient is at most \(\mathfrak S(n)\), by Main Lemma 1, (7.7). For the pole in one slot the other conductor is \(\le\sqrt U\). No zero there survives for effectively large \(X\), by fixed-height zero exclusion and the effective conductor bound for the one real zero. The same observation removes the zeros of \(\zeta\). All constants here belong to the explicit formula of Theorem 1, including the effective starting point specified before (2.9). Siegel's Lemma 4.14 is used for the *separate* very-close-zero lower bound of Theorem 2 in §11. [Pintz I, (1.22), (2.8)–(2.12), (7.7), §§10–11](https://arxiv.org/pdf/1804.05561) · [Thorner–Zaman, Lemmas 2.1–2.4 and Theorem 2.6](https://arxiv.org/pdf/2208.11123)

There are at most \(K(H,U)\) candidate zeros, effectively, by Jutila's (1.8) at \(D=X^w,\ T=\max(2,U),\ \sigma=1-H/\log X\). Let \(L=\operatorname{lcm}(1,\ldots,\lfloor U\rfloor)\). For each \(n\), take the candidate conductors dividing \(Ln\) and form their lcm \(D_n\), with empty lcm 1. This includes every remaining slot because \(d_i/(d_i,n)\mid L\). There are at most \(2^K\) subsets. A fixed subset whose lcm \(D>X^\eta\) costs at most \(X(D,L)/D\le LX^{1-\eta}\) integers. For each other subset pad the common modulus to \(q=D\lfloor X^\eta/D\rfloor\). Then \(X^\eta/2\le q\le X^\eta\), and \(q\le P_s\) eventually. Distinct primitive characters inducing to \(q\) remain distinct. All their nontrivial zeros lift with multiplicity, since the missing Euler factors have zeros only on \(\Re s=0\). This is the conductor grouping of Pintz II (2.26)–(2.30), with our smaller discard cutoff. [Jutila, Theorem 1](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Pintz II, pp. 6–8](https://arxiv.org/pdf/1804.09084)

For a fixed \(R\), Thorner–Zaman Lemma 2.3 at this \(q\) gives \(\lambda_\rho>0.04\) for large \(q\), with at most a real quadratic exception. A real exceptional zero has \(\lambda_\rho\ge h\log q/\log P_s\) by the case assumption. Thus \(b=\min(1/50,h\eta/(2w))\) works, independently of \(R\) apart from the starting point. In (1) take \(R\ge\max(H,U)+1,\ M=\log X/\log q\ge1/\eta>8\). The total \(X^{\beta-1}\) of the remaining individual slots is at most \(a=e^{-(1/\eta-8)b}<1\). The absolute gamma ratio for two zeros is bounded by the real beta integral \(B(\beta_i,\beta_j)=1+O(H/\log X)\) uniformly. Also \(n^{-u_i}\le (1+O(H/\log X))X^{-u_i}\), \(u_i=1-\beta_i\), since \(n\ge X/4\). Summing all remaining pairs, and allowing all cross terms, bounds their loss by \((1+o(1))a^2\mathfrak S(n)n\). Choose \(H\), then \(U\), large enough to put (2) below one fourth of the fixed margin \(1-a^2\) in units of \(\mathfrak S(n)n\). Then increase the effective \(X_0\) to pay the beta-integral and fixed-conductor errors. This order of choice avoids dependence of the margin on \(H,U\). We get \(R_{\mathfrak M}(n)\gg_{\rm eff}X\) outside the \(O_{\rm eff}(X^{1-\eta})\) discarded integers.

Vaughan's bound, partial summation for the lower prime cutoff, and Bessel yield \(\sum_n|R_{\mathfrak m}(n)|^2\ll X^3P^{-1}\log^C X\) at \(P\le X^{2/5}\). The sum here contains only primes, so a missing representation forces \(|R_{\mathfrak m}(n)|\gg X\) on the retained subset. Its cost \(O(X^{1-w+e_P}\log^C X)\) is smaller than the conductor discard. Primes between the lower cutoff and \(X\) suffice to prove existence in the unrestricted binary problem. [Vaughan, Chapter 3](https://www.cambridge.org/core/books/hardylittlewood-method/5B45E102D5AFAD6FADDD66E4B510E7FA) · [Pintz II, (2.2)–(2.6)](https://arxiv.org/pdf/1804.09084)

## 3. A very close real zero and uniform relative error

Use the block variable \(Y\) throughout this case. Write \(P=P_s=Y^w,\ Q=Y/P,\ \delta_1=1-\beta_1,\ \Delta=\delta_1\log P<h,\ g=\min(1,B\Delta)\). Take \(h<\min(1/B,1/100)\). Page gives a unique possible zero in this range, and its primitive quadratic conductor \(r\) satisfies
\[
 400000<r\le P,\qquad
 \delta_1\ge 100/(\sqrt r\,\log^2r).                                            \tag{3}
\]
Use the conductor split \(r\le P^f\) or \(r>P^f\). On the first branch \(\Delta\gg P^{-f/2}/\log P\). On the second a constant relative error will suffice after a discard. Thorner–Zaman's family in this argument already consists of ordinary Dirichlet characters over \(\mathbb Q\). In AB2 their \(1/20\) is the excluded width, \(198\) the counting exponent and \(10^{103}\) the prefactor. Kadiri's numerical \(5.60\) in the cited 2018 paper is for \(3\le q\le400000\), outside the possible conductor range in (3). It is a zero-free region with an exception, not a numerical count for all conductors. We use (3) and effective uniqueness from Thorner–Zaman, a fixed-modulus zero sum in §2, and Jutila's classical Dirichlet **family** estimates below. [Thorner–Zaman, Theorem 2.6, Propositions 6.2–6.4](https://arxiv.org/pdf/2208.11123) · [Kadiri, abstract and range](https://www.cambridge.org/core/journals/mathematika/article/abs/explicit-zerofree-regions-for-dirichlet-l-functions/D291D5E4BC8C4D277847D2DEF054AEFD)

**The zero sum.** Fix a small \(s>0\) and a large integer \(J_0\) independently of \(P\). For each primitive conductor \(d\le P\) retain heights
\[
 T_d=16\max(P/d,P^s).
\]
Divide the conductors into the \(J_0\) power intervals with ends \(P^{j/J_0}\), putting \(d=1\) in the first interval. In interval \(j\) use \(D_j=P^{(j+1)/J_0}\) and \(T_j=16\max(P^{1-j/J_0},P^s)\). Then \(D_j^2T_j\le16P^{2+s+2/J_0}\) and individually \(d(1+T_d)\le 17P^{1+s}\). The number of intervals is fixed, even at \(u=1-\beta\asymp1/\log P\). Choose rational parameters so that \(c>(2+e)(2+s+2/J_0)\), where \(e>0\) is Jutila's slack. His (1.8) bounds the cumulative number of retained nontrivial zeros with \(1-\beta\le v\le1/5\), including multiplicities, by
\[
 N(v)\le C_{e,J_0}P^{cv}.                                                       \tag{4}
\]
The constant is effective, though it can be very large. For all these heights \(\beta_1\) is the rightmost zero whenever \(h\) is sufficiently small. Indeed \(T_d\le16P\) and Thorner–Zaman Theorem 2.6 with \(Q=P\) excludes every other zero within \(c_7/\log(16P^2)\) of 1. This also covers \(\zeta\). [Jutila, Theorem 1 and p. 47](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Thorner–Zaman, Theorem 2.6](https://arxiv.org/pdf/2208.11123)

Choose \(0<u_0<1/6\). For any retained zero other than \(\beta_1\), with \(u\le u_0\), induce both characters to a common multiple \(m\) of \([r,d]\). Jutila's Theorem 2 (1.10) gives
\[
  \delta_1\ge\frac{1-6u}{8\log D}\,D^{-(2+e)u/(1-6u)},\qquad
  D=m(1+|\gamma|)\ge D_0(e).                                                     \tag{5}
\]
The imprimitive Euler factors preserve these zeros with multiplicity. For \(r\le P^f\), take any fixed \(z>1+f+s\). For \(r>P^f\), take \(z>2+s\). The natural size \(\operatorname{lcm}(r,d)\,(1+|\gamma|)\) is \(\le17rP^{1+s}<P^z\) eventually. Take the least positive multiple of that quantity at least \(P^z\), so \(P^z\le D\le2P^z\). This handles small natural common moduli and bounds all constants in (5) uniformly. Hence, for \(k>(2+e)z/(1-6u_0)\), all sufficiently large \(P\) satisfy
\[
        \Delta\ge c_*P^{-ku}                                                     \tag{6}
\]
with computable \(c_*>0\), independent of \(h\). For example use \(D\le2P^z\), \(1-6u\ge1-6u_0\) and \(\log P/\log D\ge1/(2z)\), absorbing \(2^{-(2+e)u_0/(1-6u_0)}\) in \(c_*\). Use separate \(k_s,k_l\) in the small and large conductor cases. [Jutila, p. 47, (1.10)](https://journals.msp.org/mscand/article/download/1943/1942/1974)

Let \(t=u\log P\). For the zeros with \(u\le u_0\), (6) makes \(t\ge t_*=\log(c_*/\Delta)/k\). Take \(h<c_*\). The count restricted to this strip is bounded by \(Ce^{ct}\) for all \(t\ge0\), by freezing (4) at \(u_0\) above that endpoint. Tonelli applied to \(e^{-Bt}=\int_t^\infty B e^{-Bx}\,dx\) now gives
\[
 \sum_{0<u\le u_0}'Y^{-u}\le \frac{CB}{B-c}
       (\Delta/c_*)^{(B-c)/k}.                                                   \tag{7}
\]
The prime omits exactly the extracted zero. For \(u_0<u\le1/5\) the same integral, cut at \(u_0\log P\), is \(O(P^{-(B-c)u_0})\). In the small-conductor case require
\[
                   B-c>k_s,\qquad (B-c)u_0>f/2.                                \tag{8}
\]
The first inequality makes (7) arbitrarily small relative to \(\Delta\) by choosing \(h\) small enough *after* \(C,c_*,k_s\). The second makes the intermediate sum \(o(\Delta)\) by (3). In the large-conductor case \(B>c\) suffices for (7) to be arbitrarily small absolutely, irrespective of \(k_l\).

For \(1/5\le u\le1/2\), Montgomery's classical large-sieve density theorem gives \(O((D_j^2T_j)^{3v/(1+v)}\log^9(2D_jT_j))\) up to \(u=v\). Thus for small enough padding the cumulative count *on this strip* is \(O(P^{5.01v}\log^9 P)\). Freeze it at \(1/2\), integrate as above, and obtain \(O(P^{-(B-5.01)/5}\log^9 P)\). For \(u>1/2\) the unit-height count over the boxes gives \(O(P^{2+s+2/J_0-B/2}\log P)\) after weighting. Both are \(o(P^{-1/4}/\log P)\) for \(B>8.5,\ f=1/2\) and small padding. Montgomery's proof uses effective large-sieve and mean-value estimates. At Li's width even the total count suffices for all \(u\ge1/5\), since \(B/5>2+1/4+s+2/J_0\). [Pintz I, Lemma 4.16, citing Montgomery, Theorem 12.2](https://arxiv.org/pdf/1804.05561) · [Thorner–Zaman, Lemma 2.8](https://arxiv.org/pdf/2208.11123)

**From zeros to the regular major-arc norm.** Fix an effectively specified smooth cutoff \(0\le v\le1\), supported in \([1/8,1]\), equal to one on \([3/16,3/4]\). Only finitely many derivatives are needed. For example, rescale the transition \(\int_0^x[t(1-t)]^{j+1}dt/\int_0^1[t(1-t)]^{j+1}dt\), extended by 0 and 1, to each of the two transition intervals. Take \(j\) so that \(s(j-1)>3\). On arcs centered at \(a/q\), \(|\xi|\le P/(qY)\), the primitive zero transform is
\[
 M_\rho(\xi)=Y^\rho\int v(y)y^{\rho-1}e(Y\xi y)\,dy,\qquad e(t)=e^{2\pi it}.
\]
Plancherel gives \(\|M_\rho\|_2/\sqrt Y\le8Y^{-u}\). For \(|\gamma|\ge16\max(1,Y|\xi|)\), integration by parts \(j\) times in \(\log y\) gives \(\ll_{v,j}Y^\beta|\gamma|^{-j}\), since the full phase derivative has size at least \(|\gamma|/2\). Shift the smooth Mellin integral for \(-L'/L\) to \(-1/2\). The residues are the pole and the negatives of the zero transforms. A residue at zero costs \(O(1)\). The functional equation and two integrations by parts give \(O(Y^{-1/2}(1+P)^2\log(2d))\) on the shifted line. The usual horizontal lines can be chosen effectively by the unit-height zero count, and the smooth sum converges absolutely. After summing the residual \(L^2(|\xi|\le P/(dY))\) norms over primitive characters and dividing by \(\sqrt Y\), the high-zero tail costs
\[
 O_{v,j}(P^{5/2-s(j-1)}\log Y).
\]
The line and zero-residue errors cost \(O(P^{5/2}Y^{-1}(1+Y^{-1/2}(1+P)^2\log Y))\). All are \(o(P^{-1/4}/\log P)\). These bounds follow by using at most \(P^2\) characters and interval length \(2P/Y\). Equations (4)–(8) now bound the sum \(W\) of the normalized residual norms after removing the pole and \(\beta_1\). Choose \(h\) effectively, then \(Y_0\), to obtain
\[
 W\le 2^{-16}g\quad(r\le P^f),\qquad W\le2^{-16}\quad(r>P^f).                   \tag{9}
\]
For instance first require \(8\) times (7) to be at most \(2^{-18}g\) or \(2^{-18}\), respectively, and then pay the power-decaying errors. This is possible with computable constants even if none of Jutila's implicit constants has been numerically evaluated. [AB2, §§2–4, smooth expansion and contour estimates](../wave8_1plus1_twozone_zerodensity/THEOREMS.md)

More explicitly, put \(p_i=(B-c)/k_i\) and \(D_i=8CBc_{*,i}^{-p_i}/(B-c)\) for \(i=s,l\). A positive rational \(h\) can be chosen by successive halving until
\[
 h<\min(1/B,1/100,c_7/4,c_{*,s},c_{*,l}),\quad
 D_s h^{p_s-1}<2^{-18}B,\quad D_l h^{p_l}<2^{-18}.
\]
This search terminates since \(p_s>1\) and \(p_l>0\). All other error terms in (9), after division by the required margin, have an effective bound of the form \(C'(\log Y)^aY^{-b'}\) with \(b'>0\). Choose \(Y_0\) beyond the maximum of these functions, then double it until the desired tolerances hold. The constants in these instructions are supplied by the cited effective estimates. The corresponding values of \(h,H,U,Y_0\) can be large.

## 4. Completing the very-close-zero case and optimizing the width

For completeness, the conversion from (9) to two primes uses the following arithmetic estimates. Expand \(S(\alpha)=\sum_m\Lambda(m)v(m/Y)e(m\alpha)\) in characters on \(q\le P\). Removing nonunits and passing to primitive characters changes each sum by \(O(\omega(q)\log Y)\). The factor \(|\tau_q|\le\sqrt q\) and arc measure \(O(P^2/Y)\) give a coefficient error \(O(P^{5/2}\log^C Y)\) in the square. For each primitive pair the sum of absolute coefficients over all \(q\) is \(\le16\mathfrak S(n)\) for even \(n\). This follows from the local factors of §5. At a fixed \(p^b\Vert[d_1,d_2]\), if \(p\mid n\) use \(|G|\le\varphi(p^b)\) and \(|\tau_1\tau_2|\le p^b\). If \(p\nmid n\), division by the pole factor costs at most \(p^{1-b/2}/(p-2)\), at most 1 for \(p\ge5\) and less than 2 at 3. For free primes the ratio is 1 at \(p\mid n\), and \(1+2/(p(p-2))\) elsewhere. Their product is at most \(e^{3/2}\) by comparison with the telescoping sum over all integers \(p\ge3\). Each actual arc is contained in each inducing character's norm interval. Cauchy–Schwarz and the pole and real-zero norms \(\le\sqrt Y\) therefore bound the total regular coefficient by \(16\mathfrak S(n)Y(4W+W^2)\). [Montgomery–Vaughan, §5](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [AB2, (3)–(4)](../wave8_1plus1_twozone_zerodensity/THEOREMS.md)

Put \(J=\int v(y/Y)v((n-y)/Y)\,dy\) and \(A=\mathfrak S(n)J\). The interval \(|y-n/2|\le Y/32\) gives \(J\ge Y/16\), and the binary singular series is \(\ge1\) on even \(n\). Inserting \(y^{-\delta_1}\) in one slot or in both gives \(0\le J_{01},J_{11}\le J\) and \(J-J_{11}\ge gJ/2\). The latter follows from \(y(n-y)\ge Y\) on the support for \(Y\ge64\). The signed completed model is \(A-2\mathfrak S_{01}J_{01}+\mathfrak S_{11}J_{11}\). Write \(r^*=\prod_{p\mid r,\ p\ge5}p\). The mixed term vanishes unless \(r\) is odd and \((r,n)=1\). There both the mixed and square coefficient ratios in absolute value are \(1/\prod_{p\mid r}(p-2)\le\sqrt{3/r}\). This follows from the local Ramanujan factors in §5 and \((p-2)^2\ge p\) for \(p\ge5\). For \((n,r)>1\), or for even \(r\), the mixed term vanishes and the absolute square ratio is \(\le1\), and \(\le1/3\) if \(r^*\nmid n\). At a missing \(p\ge5\) the local ratio is \(1/(p-2)\). The 2-factor has ratio at most 1. Thus the main model is \(\ge gA/2\) everywhere and \(\ge2A/3\) off multiples of \(r^*\). Formula (9) charges less than \(gA/32\) or \(A/32\), respectively. [Montgomery–Vaughan, §§5–6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [AA2, signed local products](../wave7_1plus1_montgomery_vaughan/THEOREMS.md)

Truncating the three completed terms to the arcs costs \(O_\kappa(Y^{1+\kappa}(n,r)/P)\) for any fixed \(\kappa>0\). Indeed the omitted integral or modulus has weight \(O(Y\min(1,q/P))\) by integration by parts on the two transforms. Majorize the minimum by \((q/P)^{1-h'}\) for small fixed \(h'>0\). At the fixed conductor the absolute square coefficient is \(\le r(n,r)/\varphi(r)^2\) and the mixed one, when nonzero, is \(\le r/\varphi(r)^2\). The weighted free Euler factors are \(1+O(p^{-1-h'})\) away from \(n\) and bounded by an absolute constant on prime divisors of \(n\). An effective elementary divisor bound absorbs these, the totient ratio and \(P^{h'}\) into \(Y^\kappa\). The pole-pole argument is the same with \(r=1\). For \(r\le P^f\) this is \(o(Yg)\) since \(3f/2<1\). For \(r>P^f\) discard all multiples of \(r^*\) and all \((n,r)>P^f\). Since \(r\le24r^*\) for a quadratic primitive conductor, their total number is
\[
 O(Y/r)+\sum_{\substack{d\mid r\\d>P^f}}\lfloor Y/d\rfloor
       \ll_\kappa Y^{1+\kappa}P^{-f}.
\]
Completion on the remaining integers costs \(o(Y)\). Proper powers in the full \(\Lambda\)-convolution cost \(O(\sqrt Y\log^3 Y)\) for each \(n\), since either slot can be a \(p^j\) with \(j\ge2\) and the other slot is determined. Both stripping and the initial induction error are \(o(Yg)\) on small conductors and \(o(Y)\) on large conductors at all the widths used here. [AB2, (5) and §5](../wave8_1plus1_twozone_zerodensity/THEOREMS.md)

On the minor arcs Vaughan gives \(\sup |S|\ll(Y/\sqrt P+Y^{4/5})\log^4 Y\), while \(\int|S|^2\ll Y\log Y\). Bessel for \(S^2\) restricted to the minor arcs gives energy \(\ll Y^3P^{-1}\log^9Y\). A genuine missing representation after stripping forces a minor coefficient of magnitude \(\gg Yg\) on small conductors and \(\gg Y\) on the retained large-conductor set. By (3) the former branch costs \(O_\kappa(Y^{1+\kappa}P^{-1+f})\). The latter costs \(O_\kappa(Y^{1+\kappa}P^{-f})\), including its discard. Together with §2 the saving before slack is \(w\min(f,1-f)\).

**Parameter optimization.** Sending only the padding parameters to zero, (8) is feasible precisely when one can choose \(u_0\) with
\[
 \frac{f}{2(B-4)}<u_0<\frac{1-2(1+f)/(B-4)}{6},
 \qquad\text{equivalently}\qquad B>6+5f.                                       \tag{10}
\]
Choose an interior rational \(u_0\), then \(c>4\) close to 4, then sufficiently small \(s,e,1/J_0\), and \(k_s\) strictly between the repulsion exponent in (5) and \(B-c\). At \(f=1/2\), each \(B>17/2\) close enough to \(17/2\) is admissible, with \(1/\eta>8\) in §2. The supremum of \(\min(f,1-f)/(6+5f)\) is \(1/17\), by monotonicity on either side of \(1/2\). Equality in (10) is excluded. This optimizes this particular uniform strip budget. Taking a fixed rational width inside the endpoint for any prescribed slack gives
\[
                         E_{\mathbb P}(Z)\ll_{\epsilon,\mathrm{eff}}
                                     Z^{16/17+\epsilon}.                         \tag{11}
\]
Sum the blocks down to an effective threshold by a geometric series, bounding the finite initial part by length. Real cutoffs follow by taking floors. All choices have strict slack and the two alternatives use common computable bounds. Deciding in advance whether any exceptional zero exists is unnecessary.

For both \(w=7/60\) and \(w=431/5000\) one may take \(f=1/2,\ u_0=1/18,\ e=s=1/10000,\ J_0=10000,\ c=4.01,\ k_s=4.53,\ k_l=6.1,\ j=40001\). Take \(z=1.505\) or \(2.005\). Even at \(B=60/7\), \(B-c-k_s=11/350\) and \((B-c)u_0-1/4=43/12600\). The pre-slack exponents are \(113/120\) and \(9569/10000\), strictly below \(471/500\) and \(957/1000\). Thus both fixed exponents have effective constants with no appended epsilon. In particular one can use \(0.95695\) at the second width for a strict sub-\(0.957\) example. The size of the improvement here comes from the separate fixed-modulus and very-close-zero arguments. The unrestricted no-exception test mass in AB2 still obeys the weaker family bounds it was constructed for.

## 5. AC3.2. The primitive product and the absolute Euler product

Write \(U_q=(\mathbb Z/q\mathbb Z)^\times\). Characters are zero off \(U_q\), with \(U_1\) the trivial group. Define \(G_q(\xi;k)=\sum_{a\in U_q}\xi(a)e(ak/q)\), \(\tau_q(\xi)=G_q(\xi;1)\). Let \(\ell=[d_1,d_2]\), and let \(\psi^*\) of conductor \(d=d_{12}\) induce the product on \(U_\ell\). For \(q\) divisible by \(\ell\), use the induced characters in
\[
 C_q(n)=\frac{\tau_q(\bar\chi_1)\tau_q(\bar\chi_2)G_q(\chi_1\chi_2;-n)}
                 {\varphi(q)^2}.
\]

For \(p^b\Vert\ell\), the kernels of \(U_{p^b}\to U_{p^a}\), \(0\le a\le b\), form a chain. The kernel for \(a=0\) is the whole group. The least \(a\) on which the local character factors determines its conductor exponent. CRT and surjectivity give one and only one inducing primitive character. The product factors at the maximum of the two local exponents, so \(d\mid\ell\). The principal product means that the two lifted homomorphisms are inverses on every unit. A character and its inverse are trivial on exactly the same reduction kernels, hence the same least exponents at every prime. Surjectivity then identifies the primitive values. Conversely conjugate primitive characters multiply to 1 on units. This proves
\[
 d_{12}=1 \quad\Longleftrightarrow\quad
 d_1=d_2\ \text{and}\ \chi_2^*=\overline{\chi_1^*}.
\]
A nonprincipal product can still have much smaller conductor than \(\ell\).

**One induced sum.** If \(\xi\bmod q\) has primitive inducing character \(\psi^*\bmod d\), put \(g=(q,k)\), \(t=q/g\). There is an exact formula
\[
 G_q(\xi;k)=
 \begin{cases}
  \displaystyle\frac{\varphi(q)}{\varphi(t)}
       \mu(t/d)\psi^*(t/d)\overline{\psi^*(k/g)}\,\tau_d(\psi^*),&d\mid t,\\
  0,&d\nmid t .
 \end{cases}                                                                    \tag{12}
\]
Each fiber of \(U_q\to U_t\) has the same size. The sum over the kernel vanishes unless the character factors on \(U_t\). The remaining frequency \(k/g\) is a unit modulo \(t\) and can be removed by a permutation. For the unit-frequency sum at \(t=dm\), insert \(\sum_{h\mid(a,m)}\mu(h)\) to impose the extra unit condition on \(a\). Terms with \((h,d)>1\) vanish. For \((h,d)=1\), summing the remaining exponential over lifts modulo \(t/h\) cancels unless \(h=m\). This leaves \(\mu(m)\psi^*(m)\tau_d(\psi^*)\). For a primitive character at \(d\), the same fiber argument makes \(G_d(k)=0\) for \((k,d)>1\). Parseval (14) below and the equal unit-frequency magnitudes give \(|\tau_d|=\sqrt d\), also at \(d=1\). Thus a primitive nonprincipal Gauss sum has full magnitude **at the coprime frequencies**. For instance it has full magnitude at every nonzero residue of a prime conductor. [Pintz I, Lemmas 4.5–4.8 and Main Lemma 1](https://arxiv.org/pdf/1804.05561)

**Exact sum over all moduli.** Check whether each \(\ell/d_i\) is squarefree and coprime to \(d_i\). If either check fails, all \(C_q\) vanish. Otherwise the two \(\tau_q\) factors can survive simultaneously exactly at \(q=\ell s\), \(\mu^2(s)=1,\ (s,\ell)=1\). Both then have magnitudes \(\sqrt{d_i}\). For each \(p^b\Vert\ell\), put \(c_p'=v_p(d)\), and put \(D_0=\prod_{c_p'=0}p^b,\ R_1=\prod_{c_p'>0}p^{b-c_p'}\). With \(c_m(n)=\sum_{a\in U_m}e(an/m)\), write
\[
 B_\ell(n)=
 \frac{\sqrt{d_1d_2d}\,R_1|c_{D_0}(n)|}{\varphi(\ell)^2}
 \prod_{p^b\Vert\ell,\ c_p'>0}\mathbf 1_{v_p(n)=b-c_p'} .
\]
In fact at \(c_p'>0\) the sum in (12) is supported exactly at that valuation and has magnitude \(p^{b-c_p'}\sqrt{p^{c_p'}}\). At \(c_p'=0\) it is the Ramanujan sum, equal to \(\varphi(p^b),-p^{b-1},0\) according as \(v_p(n)\ge b,\ v_p(n)=b-1,\ v_p(n)<b-1\). CRT multiplies absolute values, since all phase twists from the other primes are units. For every integer \(n\ne0\) we obtain
\[
 \boxed{\quad \sum_{\ell\mid q}|C_q(n)|
       =B_\ell(n)\prod_{p\nmid\ell}\left(1+\frac{|c_p(n)|}{(p-1)^2}\right).\quad} \tag{13}
\]
For \(p\nmid n\) the increment is \(1/(p-1)^2\), and \(p\mid n\) gives only finitely many factors \(1+1/(p-1)\). This proves convergence. At \(n=0\) the unrestricted absolute series can diverge, for example for two trivial characters. This affects no positive Goldbach target.

A uniform consequence of (13) is
\[
 \sum_{\ell\mid q}|C_q(n)|
 \ll_{\epsilon,\mathrm{eff}} |n|^\epsilon
    \frac{\sqrt{d_1d_2d}}{\varphi(\ell)}
    \frac{\gcd(\ell/d,n)}{\varphi(\ell)} .
\]
Indeed the supported local factors give \(R_1|c_{D_0}(n)|\le(\ell/d,n)\). The product over \(p\nmid n\) is bounded absolutely and that over \(p\mid n\) is \(O_\epsilon(|n|^\epsilon)\) by an effective finite-prime split. When \(d_1=d_2=m,\ d=1\), the fixed factor is \(m|c_m(n)|/\varphi(m)^2\). It equals \(m/\varphi(m)\) when \(m\mid n\), and can be much smaller elsewhere. Even \(m/\varphi(m)\) has no absolute upper bound for arbitrary \(m\). Formula (13) also describes nonprincipal products and the local vanishing suppressed by a conductor-only upper bound.

## 6. What averaging over the Goldbach integer does

For two characters on the same \(U_q\), expand the sums and take the finite Fourier transform of the constant function 1:
\[
 \sum_{n\bmod q}G_q(\xi;-n)\overline{G_q(\xi';-n)}
   =q\sum_{a\in U_q}\xi(a)\overline{\xi'(a)}
   =q\varphi(q)\,\mathbf 1_{\xi=\xi'}.                                           \tag{14}
\]
The inner exponential sum is \(q\) exactly when \(a=b\), and zero otherwise, by a finite geometric series. If \(\xi\bar\xi'\) is nonprincipal, shifting \(a\) by a unit on which it is not 1 annihilates its sum. In particular \(\sum_n|G_q(\chi_1\chi_2;-n)|^2=q\varphi(q)\) for every pair, primitive or induced. In a Hermitian product this selects **equal** product characters. The quartic character modulo 5 is different from its inverse and has self Gram entry 20.

More generally write \(R(n)=\sum_j A_j I_j(n)G_{q_j}(\psi_j;-n)\), where \(j\) includes the conductors, moduli, prime characters and zero ordinates. Take a finite truncation, or pass to a limit justified in the relevant norm. Put \(F_{jk}(n)=w_0(n/X)I_j(n)\overline{I_k(n)}\) including the interval indicator and, if desired, the even indicator. For \(\widehat F(t)=\sum_n F(n)e(-nt)\) the exact answer is
\[
 \sum_n w_0(n/X)|R(n)|^2
 =\sum_{j,k} A_j\overline{A_k}
   \sum_{a\in U_{q_j}}\sum_{b\in U_{q_k}}
       \psi_j(a)\overline{\psi_k(b)}
       \widehat F_{jk}(a/q_j-b/q_k).                                             \tag{15}
\]
With constant profiles and an unweighted full common period, equality of reduced frequencies forces equal denominators and equal numerators. Character orthogonality then gives (14) with the appropriate number of periods. Neither a dyadic interval nor the \(n\)-dependent beta kernels have that Fourier transform. At \(q=3,n=2\), the principal and quadratic Gauss sums are \(-1,i\sqrt3\), giving cross term \(i\sqrt3\). This persists on arbitrarily long even dyadic windows: for \(X=12j+2\), \(n=2m\) with \(X/2\le n\le X\) corresponds to \(3j+1\le m\le6j+1\), a union of complete periods and one extra residue \(m\equiv1\). Its cross term is again \(i\sqrt3\). Every even integer coprime to 3 has a cross term of magnitude \(\sqrt3\), a positive proportion of the block. The weights can even align the signs. Take \(I_1(n)=1\) and \(I_2(n)=\chi_3(n)\) for the quadratic character. Since \(G_3(\chi_3;-n)=-i\sqrt3\,\chi_3(n)\), the weighted cross term on even integers is then exactly \(-i\sqrt3\sum_{2\mid n,\,3\nmid n}w_0(n/X)\). Its magnitude has order \(X\) for a fixed nonnegative smooth cutoff positive on an interior subinterval. This example concerns general profiles in (15). For the actual Goldbach profiles, smooth weights can suppress distant frequencies as quantified by their Fourier transforms. A mean-square bound for an actual sum of kernels needs estimates for those transforms and for the coefficients. Equation (14) alone does not contradict the AB2 example.

**How the exponents enter.** Pintz I restricts the singular series using its arithmetic factors and the conductor condition in (1.22). After a subset/lcm discard, Pintz II takes complex conjugates in the set of zeros so that the condition on a product becomes a condition on a quotient. On each common modulus he joins characters with small quotient conductor by chains. A chain of length \(\le K\) still gives a bounded quotient conductor at its endpoints by submultiplicativity. Equations (2.39)–(2.44) bound the relevant signed terms by \(\sum_i(\sum_{\rho\in Z_i}\exp(-A\lambda_\rho))^2\), with \(\lambda_\rho=(1-\beta)\log q\). The square is a sum **within each group of zeros**. It arises after absolute values and arithmetic restriction. The minor-arc coefficients are separately charged in mean square. Pintz's zero estimates at \(A=25/7\) support a saving \(7/25=0.28\). His proof obtains positive room at the endpoint for the losses in \(P\), then uses his ineffective very-close-zero Theorem B. Zhao v2, Theorem 1.2, treats disjoint sets \(K_i\) of characters on one \(q\), \(\operatorname{cond}(\chi\bar\chi')\le c_0^{-1}\) within each set, \(\min\lambda\ge c_0\), and fixed height and width \(H\). For sufficiently large \(q(H,c_0)\),
\[
 \sum_i\left(\sum_{\rho\in Z_i}e^{-(10/3)\lambda_\rho}\right)^2\le1-c_1,
 \qquad c_1=c_1(c_0)>0.
\]
This weighted zero estimate and its margin support \(1/A=3/10\) in the Goldbach argument. Zhao labels his resulting Theorem 1.1 ineffective. The powers compare exactly as \(7/10<18/25<19/24\). Neither published derivation asserts that the averaged analytic kernels force equality of two product characters. [Pintz I, (1.20)–(1.22)](https://arxiv.org/pdf/1804.05561) · [Pintz II, (2.16)–(2.46) and Theorem 1](https://arxiv.org/pdf/1804.09084) · [Zhao v2, Theorems 1.1–1.2](https://arxiv.org/html/2511.05631v2)

**Joint energy transfer.** On a finite block let the even genuine-prime exception set be counted after discarding \(D\) integers. Write the real convolution as \(M(n)+R(n)+m(n)\), with regular major and minor errors \(R,m\). If \(M(n)\) minus the mass involving a proper prime power is at least \(H>0\) on retained even integers, every retained exception satisfies \(H\le-(R(n)+m(n))\). Therefore
\[
        (\#\{\mathrm{exceptions}\}-D)H^2
               \le 2\sum_n |R(n)|^2+2\sum_n|m(n)|^2.                            \tag{16}
\]
The factor two covers coherent errors. In particular a bound of order \(X^{3-\sigma}\) for the sum of both energies and a gap of order \(X\) would give \(O(X^{1-\sigma})\) exceptions plus the discard. In (11) the regular term is absorbed using the pointwise estimates proved in §§2–4. Equation (16) also permits other, genuinely mean-square, estimates for that term.

## 7. Reproducible exact checks

The [Python laboratory](char_quotient_lab.py) enumerates every character of \(U_q\) for \(1\le q\le40\) by extending characters one cyclic quotient at a time. It verifies multiplication, least conductors by all reduction fibers, the primitive inverse identity, the norm from (12), the fixed and free factors in (13) at finite moduli, and every ordered Gram entry by direct Gauss sums. It also certifies the sixteen printed products and the rational margins in (8)–(11). The [certificate](results.json) is regenerated without external libraries. Run <code>python3 char_quotient_lab.py --verify</code> to recompute and compare it byte for byte.

For exact arithmetic let \(L=\operatorname{lcm}(q,\varphi(q))\). Compute \(\Phi_L\) by monic polynomial division and \(H_L=\max_{i<L}\|x^i\bmod\Phi_L\|_\infty\). A difference tested by the lab has a unique reduced polynomial of degree less than \(m=\deg\Phi_L\), with coefficient magnitudes bounded by \(D=H_L(q\varphi(q)^2+q\varphi(q)+2\varphi(q)^2)\). Evaluate at an integer base \(b>4D\) modulo \(\Phi_L(b)\). The lab checks \(D(b^m-1)<(b-1)\Phi_L(b)\). Thus a vanishing residue forces a zero integer evaluation, which forces every reduced coefficient to vanish by reducing successively modulo \(b\). Formal conjugation replaces the root by its inverse. This certifies cyclotomic equalities without floating point, a probabilistic prime modulus, or a positivity assumption in a finite field.

The [standalone Lean package](../../lean/CharacterQuotientExceptional1Plus1/README.md) proves (14) for normalized unitary characters and a primitive additive phase, the full finite weighted-kernel identity (15), (16), the all-cutoff transfer and the rational budgets. It audits every package declaration transitively. The kernel constructs the least conductor, proves surjectivity on units and verifies the principal-product criterion on the original primitive moduli, including the lcm divisibility and the necessary conductor condition for a nonzero induced Gauss sum. The infinite product in (13) and the analytic estimates in (1)–(11) are mathematical arguments in this manuscript. No computational check over small moduli supplies an estimate for zeros.
