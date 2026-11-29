# AD4. A common Buchstab lower weight at \(17/30\)

Let \(H=\lfloor X^\theta\rfloor\), with \(X\) an integer tending to infinity. The output window is \((X,X+H]\). The summand interval is \(I=[X/2-H,X/2+H]\cap\mathbb Z\). Write \(x=\max I\), \(W=|I|\), \(L=\log x\), \(e(t)=\exp(2\pi it)\), \(V_I(\beta)=\sum_{k\in I}e(k\beta)\). In short-window arguments \(\theta<1\). All log powers in error terms are allowed to be fixed independently of \(X\).

**Manuscript theorem.** For each fixed \(17/30<\theta<1\) and \(A>0\), all but \(O_{A,\theta}(H(\log X)^{-A})\) even integers \(N\in(X,X+H]\) have a representation \(N=p+q\) with \(p,q\) primes and \(|p-N/2|,|q-N/2|\le H\). The construction gives \(\gg_\theta H/(\log X)^2\) ordered representations on the same set. The analytic proof and its published inputs appear below. The Lean package checks the arithmetic lower inequality, the rational geometric and density budgets, and the implication from a mean-square bound to this conclusion. Deriving that mean-square bound in Lean remains open.

**Minorant theorem.** Put \(s_b=11333/20000\). For each fixed \(\theta\in(s_b,1)\), the construction below gives a single real weight \(\rho\le(\log k)1_{\mathbb P}(k)1_I(k)\). Its major-arc coefficient is \(c_*=1/80\). On the complement of sufficiently large logarithmic major arcs its exponential sum is \(O_{J,\theta}(WL^{-J})\) for every fixed \(J\). In particular the minorant works at \(\theta=17/30\). For \(s_b<\theta\le17/30\) the same binary argument works if the raw-prime major-arc estimate of §6 is supplied. Here \(17/30-s_b=1/60000\). The lower endpoint \(s_b\) describes the fixed rectangular certificate and its stored groupings. We make no optimality claim for other groupings, meshes or sieves.

The density estimate is computed from the actual omitted terms of this weight. Baker and Harman's \(u(A_0)>1/4\) at \(4/7\) and their remark about \(9/16\) motivate the question. Neither number is used in the proof. Their Theorem 1.2, (2.4) and §3 concern their specified weights and parameter choices. [Baker–Harman (1998)](https://doi.org/10.1098/rsta.1998.0184) · [AC4, §§1–2](../wave9_1plus1_asymmetric_harman_short/THEOREMS.md)

## 1. Arithmetic definition and sign

Let \(D=60000\), \(Z=7990\), \(\delta=Z/D=799/6000\), \(z=\lceil x^\delta\rceil\), \(y=\lfloor\sqrt x\rfloor+1\). Let \(\psi(n,t)\) indicate that \(n\) has no prime divisor strictly below \(t\), with \(\psi(1,t)=1\). All divisor indices \(p,q,r,v\) below are primes. The identity
\[
 \psi(k,B)=\psi(k,A)-\sum_{\substack{A\le p<B\\p\mid k}}\psi(k/p,p)\qquad(1\le A\le B,\ k\ge1)                                      \tag{1}
\]
counts the least prime factor on the difference set. This convention also counts squares. For \(y\le k\le x\), \(\psi(k,y)=1_{\mathbb P}(k)\). Applying (1) twice gives
\[
 1_{\mathbb P}(k)=\psi(k,z)-\sum_{\substack{z\le p<y\\p\mid k}}\psi(k/p,z)
  +\sum_{\substack{z\le q<p<y\\pq\mid k}}\psi(k/(pq),q).                         \tag{2}
\]
Retain the first two terms in full. In each term of the last sum let \(h=k/(pq)\), \(a=\log_xp,\ b=\log_xq\). Use the half-open square partition encoded by the tree in the certificate, starting at \([Z,Z+32768)^2/D\). Points outside the root have zero recovery. The letters below are the tree's actual leaf tags. All comparisons with endpoints in the arithmetic weight use exact integer powers.

| Leaf | Replacement for \(\psi(h,q)\) |
|---|---|
| d | \(\psi(h,q)\) in full. |
| p or o | Zero. An o leaf has \(a\ge1/2\), \(b\ge a\), or \(a+2b\ge1\) throughout its interior. |
| e | \(\psi(h,z)-\sum_{z\le r<q,\ r\mid h}\psi(h/r,z)\). Every negative \(r\)-slab is covered. |
| s | For composite \(h>1\) with \(\psi(h,q)=1\), recover one if the slab containing \(\log_x P^-(h)\) has a group witness. All other cases recover zero. |

In an e leaf a further pair of applications of (1) gives the exact omission
\[
 \sum_{\substack{z\le v<r<q\\rv\mid h}}\psi(h/(rv),v)\ \ge 0.                   \tag{3}
\]
Consequently each replacement is at most \(\psi(h,q)\). Call the resulting weight \(w_x(k)\) on \(y\le k\le x\), and set it to zero elsewhere. It satisfies \(w_x(k)\le1_{\mathbb P}(k)\) at every integer. All nonzero terms are supported on \(z\)-rough integers. Hence \(|w_x(k)|\ll_\delta1\), since such integers have at most \(1/\delta+O(1)\) prime factors. Deleting a negative term fails already at \(k=15,A=3,B=4\), where the positive initial sift equals one and its subtracted term equals one. Retaining the initial sift alone gives one on a composite. [Arithmetic proof](../../lean/BuchstabCenteredShort1Plus1/BuchstabCenteredShort1Plus1/Arithmetic.lean) · [Actual tree-selected weight](../../lean/BuchstabCenteredShort1Plus1/BuchstabCenteredShort1Plus1/Goldbach.lean)

## 2. Length regions on both parts of the circle

Choose a fixed \(s_b<s<\min(\theta,7/12)\), and set \(\tau=1-s\), \(T=x^\tau\). Length exponents in the following inequalities sum to one. Finite dyadic lengths of products meeting \(k\asymp x\) perturb exponents by \(O(1/L)\). A polylogarithmic modulus or a fixed multiple of \(T\) perturbs the exponent of \(qT\) by \(O(\log L/L)\). All uses have fixed positive slack.

**Far denominators.** Write \(Q_0=W^2x^{-1}L^{-5A_0}\). On a Dirichlet approximation with \(L^{5A_0}<q\le Q_0\) and \(|\alpha-a_0/q|\le1/(qQ_0)\), a Type I coefficient \(a*1\) is admissible if its weighted variable has length exponent \(m<s\). A convolution of divisor-bounded polynomials is admissible if a nonempty proper group has length exponent \(1-s<f<s\). Use that group and its complement for Type II. The proofs apply on a sharp interval by partial summation, or on the smooth cutoff in §4, with its bounded total variation. The parameter \(A_0\) absorbs the number of dyadic pieces and the requested saving. [Matomäki–Maynard–Shao, Lemmas 5.4–5.5](https://arxiv.org/pdf/1610.02017)

**Small denominators and shifted heights.** For a Type I convolution the same condition \(m<s\) suffices, with the pole of the principal character extracted. For a three-polynomial convolution write the group lengths as \(M=x^m,N=x^n,R=x^\ell\). Each coefficient is divisor bounded. On the sample set require the last polynomial on \(\Re s'=1/2\) to satisfy \(|R(s',\chi)|\ll_K R^{1/2}L^{-K}\) for every fixed \(K\). In this construction it contains a prime polynomial for which this holds at the heights specified in §4. Any remaining factors in that group have trivial bounds with a fixed log loss.

Here are the two alternative tests used by the certificate. The far test must also hold for the same arithmetic term. The far group can be different from the three groups used in this mean value estimate.

\[
 \begin{split}
 \mathrm{P}:\quad & |m-n|<2s-1,\qquad
 \ell<\gamma(s)=\min(4s-2,(20s-9)/11,(72s-37)/11).\\
 \mathrm{C}:\quad &
 [m>\tau\ \lor\ n>\tau\ \lor\ (\tau<9/20\ \land\ 7\ell<7-12\tau)]\\
 &{}\land U(m,n,\ell)\land U(n,m,\ell),\\
 U(m,n,\ell):\quad &
 n>\tau\ \lor\
 [3n>2\tau\ \land\
 (4m+n<4s\ \lor\ 5m<6s-1\ \lor\ 12m+n+4\ell<12s)] .                \tag{4}
 \end{split}
\]

P is Theorem 4 of Baker, Harman and Pintz, with (3.1), (3.2), and \(1/2+\varepsilon<s<7/12\). It bounds the sum of the absolute values of the product at well-spaced ordinates by \(O_K(\sqrt{x}L^{-K})\). To derive C, use the proof of their Lemma 4 **before** its last numerical specialization. In their large-value classes write \(c(\sigma)=1\) for \(\sigma\le3/4\), \(c(\sigma)=4\sigma-2\) above \(3/4\). Call a factor \(M\) long in its class when \(M^{c(\sigma_M)}\ge qT\). Thus \(m>\tau\) forces it long for sufficiently large \(x\). The same applies to \(N\). The inequalities below permit the factor \(L^{O(1)}\) from sorting values. [Baker–Harman–Pintz, Theorem 4, pp. 11–15, and proof of Lemma 4, pp. 18–19](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf)

1. When both factors are long, their Theorem 4, Case 1 uses the small supremum of \(R\) to give the required log saving.
2. When both are short, the two bounds on p. 18 combine to give
   \[
   (qT)^{3/4}x^{1/16}R^{7/16}
    +qT(MN)^{1/16}\min(1,R^{1/6}(MN)^{-1/24}).
   \]
   Use \(\min(1,u)\le u^{3/10}\) to bound the second term by \(qT x^{1/20}\). The two powers are below \(x^{1/2}\) when \(7\ell<7-12\tau\) and \(\tau<9/20\), respectively. If either factor is forced long this case cannot occur.
3. When \(M\) is long and \(N\) is short, the first line on p. 19 gives
   \[
   (qT)^{1/4}M^{1/2}N^{1/8}R^{1/2}
   +(qT)^{1/2}M^{1/2}\min(N^{1/8},N^{1/24}R^{1/6}).
   \]
   The first power is \(<x^{1/2}\) when \(3n>2\tau\). Either side of the minimum or their geometric mean gives the three upper tests in \(U\). The geometric-mean term is \((qT)^{1/2}x^{1/12}M^{5/12}\). If \(n>\tau\) this case cannot occur. Swapping \(M,N\) covers the fourth case.

These estimates apply on a translated interval of length \(O(T)\). For each fixed \(\chi\), translate the ordinate and twist every coefficient by the corresponding unit phase. Condition (3.2) is checked at the original ordinates. To pass from samples to integrals, divide into unit intervals, take a maximum of the continuous product on each allowed part, and split the intervals into three residue classes so the selected samples in each class are more than one apart. A sum over \(q\le L^B\) costs fixed log powers.

**Free last variable (Type I/II or Type \({\rm I}_2\)).** For completeness an additional sufficient small-denominator test for \(a*b*1\) is
\[
 \tfrac12\max(m,\tau)+\tfrac14\max(2n,\tau)+\tau/3<\tfrac12,                    \tag{5}
\]
also with \(m,n\) exchanged. Intersect this with \(m+n<s\) for a far Type I estimate or with a far balanced-subproduct test. For the narrow estimate smooth the free factor on the dyadic scale, extracting its pole as in MMS Lemma 5.8. On a length \(T\) interval starting at height \(T'\ll T^2\), the proof of Harman's Lemma 7 combines the second moment of \(M\), the second moment of \(N^2\), and Jutila's shifted fourth moment of the Dirichlet \(L\)-function. The bound is \((M+T)^{1/2}(N^2+T)^{1/4}T^{1/3+\varepsilon}x^{o(1)}\) for polylogarithmic \(q\). Smoothing the free polynomial amounts to convolution in height with a rapidly decreasing Mellin kernel. Its fixed-power tails can be made negligible. This gives (5) after choosing \(\varepsilon\) smaller than the slack. The stored grid uses Type I and (4) alone. The union specified here is a sufficient region for these estimates. [Harman (2016), Lemmas 4 and 6–9, especially the proof on pp. 13–14](https://pure.royalholloway.ac.uk/ws/files/26615648/BeattyprimesinshortsMathematikav2.pdf) · [MMS, Lemmas 5.7–5.9](https://arxiv.org/pdf/1610.02017)

## 3. Why every signed arithmetic piece has a common estimate

**Base reduction.** We need \(\sum_{dv=k}a_d\psi(v,z)\), with divisor-bounded \(a_d\) supported on \(d\le x^{1/2+o(1)}\) and \(P^-(d)\ge w_0=\exp(L^{9/10})\). The convention includes \(d=1\). This covers the first two terms in (2). It covers the positive base term in each e leaf since \(a_{\rm hi}+b_{\rm hi}<1/2\). For a negative slab tagged zero the test is \(a_{\rm hi}+b_{\rm hi}+r_{\rm hi}<1/2\). All prime order restrictions can be put into \(a_d\) before applying this reduction.

Partition \([w_0,z)\) into disjoint dyadic bins, truncating the end bins. Write \(P\) for the lower endpoint of a bin \(J=[P,P')\), with \(P'\le2P\). The exact expansion of \(\psi(v,z)\) is \(\psi(v,w_0)\) times the alternating sum over squarefree divisors of \(v\) composed of primes in these bins. Order each selected divisor's primes in descending order. Put \(b_0=(1-\delta)/2\). If the next selected prime belongs to \(J\), use the following rule. For the already selected primes set \(D_0=d\prod_i P_i\), using their bin representatives. Stop on this selection if \(D_0\sqrt P\ge x^{b_0}\). This stopping rule is solely a device to analyze the same coefficient on every arc.

For an unstopped selection \(d\prod p_i\le x^{b_0+\delta/2+o(1)}=x^{1/2+o(1)}\). Use the failed check just before the last selection. The empty selection satisfies the same bound by the hypothesis on \(d\). Indeed \(\prod p_i/\prod P_i\le2^{O(L^{1/10})}=x^{o(1)}\). Combine all unstopped terms into a single divisor-bounded coefficient times a remaining \(w_0\)-rough sift. For large \(x\) the prefix is \(w_0\)-rough and has length \(<x^{\theta-2\epsilon}\) for sufficiently small fixed \(\epsilon\). MMS Lemma 5.2 replaces the remaining sift by \(\sum_{j\mid v,\ j\mid\prod_{p<w_0}p,\ j<x^\epsilon}\mu(j)\), with absolute error \(O_K(WL^{-K})\) on the summation interval. This produces a Type I coefficient of length \(x^{1/2+\epsilon+o(1)}\). Choose the level so this exponent is \(<s\). The lemma's divisor-counting proof works with a left-facing interval, changed constant width, or on the longer reference interval used below. For the last assertion one can also tile the reference interval by short intervals, enlarging the last partial one in the absolute error. Fixed power margins allow the same parameters throughout. [MMS, Lemma 5.2 and the stopping construction in the proof of Lemma 5.3](https://arxiv.org/pdf/1610.02017)

For a stopped prefix, sum all alternating continuations after the crossed prime. The remaining integer then has no smaller prime divisor. Ordered prime comparisons in its bin require some care because twisting a prime polynomial by an independent Perron parameter can move its principal-character peak. The following exact counting device keeps the distinguished prime untwisted.

First restrict to squarefree integers in the stopped terms. For fixed \(d\) and earlier selected primes in strictly larger bins (their product is \(e_0\)), let \(j\) be the number of earlier selections in \(J\). Let \(k_J\ge j+1\) be the total number of \(J\)-primes in the original remaining integer after removing \(d e_0\). Its crossed prime must be the smallest of its \(k_J\) bin primes because the \(j\) earlier ones are larger and the final residual has no smaller factor. There are exactly \(\binom{k_J-1}{j}\) valid choices. The sign is \((-1)^{\nu(e_0)+j+1}\), where \(\nu(e_0)\) here counts distinct prime divisors. One obtains the very same count by distinguishing an unrestricted one of the \(k_J\) primes, choosing \(j\) others, and dividing by \(k_J\). The earlier no-stop conditions and final crossing depend only on \(d,e_0,j,P\). They are constant under this exchange. The remaining primes outside \(J\) must be at least \(P'\).

This gives a convolution \(M*N*P\) for each \(J,j,k_J\). The first coefficient counts \(d e_0\) times the \(j\) selected bin primes, including the signed weight and prefix tests. The second counts the other \(k_J-j-1\) bin primes times an unrestricted \(P'\)-rough residual, with the \(1/k_J\) factor. The third is the ordinary prime indicator on \(J\). Given the product in the first coefficient, the choices of its divisors \(d,e_0\) give divisor-power bounds. The product of the remaining \(j\) primes specifies it uniquely as a squarefree set. The same bound holds for the second coefficient. Removing the global squarefree restriction introduces only repeated primes \(\ge w_0\). On these integers the total absolute multiplicity, including all possible initial divisors and all counted selections, is \(\exp(O(L^{1/10}))\). The number divisible by some such \(p^2\) on an interval of length \(W\) near \(x\) is \(O(W/w_0+\sqrt x)\), by summing \(W/p^2+1\). Their total contribution is \(O_K(WL^{-K})\), also on the longer interval. This justifies using the now independent convolution factors. The unstopped terms can equally be obtained directly by coefficient aggregation on all integers, since extracting primes \(\ge w_0\) preserves the residual \(w_0\)-rough condition.

Split the two nonprime group lengths dyadically. There are \(O(L^{O(1)})\) choices including \(J,j,k_J\). The crossing yields \(M\sqrt P\ge x^{b_0-o(1)}\). Multiplying the preceding failed check by at most \(\sqrt{P_{\rm prev}P}\,x^{o(1)}\) gives \(M\sqrt P\le x^{b_0+\delta+o(1)}\). On a first-step crossing the same upper bound follows from \(d\le x^{1/2+o(1)}\). Since \(MNP\asymp x\),
\[
 |\log_x(M/N)|\le\delta+o(1),\qquad \log_xP\le\delta+o(1).
\]
The larger of \(M,N\) has exponent between \((1-\delta)/2-o(1)\) and \((1+\delta)/2+o(1)\). Thus it passes the far test. The pair and the distinguished prime pass P in (4) because \(\delta<2s_b-1\) and \(\delta<\gamma(s_b)\). These four comparisons are exact rational facts. The length tests in §2 are also sufficient for other \(1/2<s\le4/7\) whenever all their strict hypotheses hold.

**Direct and remaining nested pieces.** A d leaf uses the triple \(p,q,h\) and the condition \(P^-(h)\ge q\). A nonzero witness in an e leaf uses the quadruple \(p,q,r,h/r\) with the original **negative** sign and \(P^-(h/r)\ge z\). A nonzero witness in an s leaf uses \(p,q,r,h/r\) with \(r=P^-(h)\) and \(P^-(h/r)\ge r\). In all three, split the residual into its bounded number of prime factors. An exceptional residual \(h=1\) in (2) forces \(p,q\le\sqrt{x}\) and \(pq\in[x-W+O(1),x]\). There are \(O((1+W/\sqrt x)^2)\) such pairs, negligible at any log precision, both on the short and the long interval. In an e leaf \(2(a_{\rm hi}+b_{\rm hi})<1\) excludes a unit final residual in (3) near \(x\). In an s leaf the final residual is at least \(r\).

Refine a common partition of prime lengths by dyadic endpoints, all the finitely many tree endpoints \(x^{j/D}\), and \(z,y\). Truncate bins at these endpoints. For an assignment of roles to bins, inequalities between primes in different bins are automatic or impossible. For distinct primes in the same bin, permutation of labels leaves their product and the integer weight's summation variable unchanged. The fraction of the orders satisfying the inequalities is the number of linear extensions divided by the factorial of the number of labels in that bin. This counts the convolution with constant coefficients times independent prime polynomials. Sorted residual prime lists supply the usual factorial if roles are symmetrized. Repeated factors have total absolute contribution \(O_\delta(Wx^{-\delta}+\sqrt x)\), up to a constant, by the square-divisor count. Each actual term is a combination of \(L^{O_\delta(1)}\) products. Its groups have the closed-box bounds in (4) with errors \(O_\delta(1/L)\). Each dyadic prime factor with positive length in these pieces is at least \(x^{\delta}/2\). Grouping several prime sums simply convolves their coefficients. Thus the small polynomial in each stored narrow witness contains an untwisted prime, and the far witness is available for precisely the same term.

For the AC4 triple with exponents \((0.43,0.30,0.27)\), no proper nonempty subproduct passes the far test at \(17/30\). Every ordered positive recovery of that triple in (2) has prime \(h\). Its two smallest exponents already sum to \(0.57>1/2\), which rules out an e leaf. It therefore contributes to the charged prime-residual or plain loss. No common-witness leaf attempts to retain it.

## 4. The intermediate band and the major coefficient

For \(w=w_x\), choose once a smooth nonnegative reference bump \(g_1\) supported on \([x-W_1,x]\), \(W_1=x\exp(-3\sqrt L)\), with \(\int g_1\asymp W_1\), derivatives of order \(j\) bounded by \(O_j(W_1^{-j})\). Put
\[
 C_x=\frac{\sum_k w_x(k) g_1(k)}{\int g_1}.
\]
The bin endpoints, stopping rule and every arithmetic coefficient remain based on \(x\) for both intervals. For \(q\le L^B\), \((a_0,q)=1\), and \(|\beta|\le xW^{-2}L^{B_1}\) we prove the uniform estimate
\[
 S_{w1_I}(a_0/q+\beta)=C_x\,\frac{\mu(q)}{\varphi(q)}
 V_I(\beta)+O_{B,B_1,K,\theta}(WL^{-K}).                                      \tag{6}
\]

Smooth the short cutoff over edges of width \(WL^{-K_1}\) inside \(I\), with \(0\le g\le1\) and derivatives \(O_j((WL^{-K_1})^{-j})\). The absolute error for the original bounded weight is \(O_\delta(1+WL^{-K_1})\). For \(G_\beta(s')=\int g(u)u^{s'-1}e(\beta u)\,du\),
\[
 |G_\beta(1/2+it)|\ll_j (W/\sqrt x)
 \left(1+\frac{|t+2\pi\beta x|}{(x/W)L^{O(K_1+B_1)}}\right)^{-j}.
\]
This follows by removing the linear term of \(\beta u\) in \(\log u\) and integrating by parts, as in MMS Lemma 5.7. Since \(s<\theta\), one can neglect \(|t+2\pi\beta x|>T\) to any power accuracy by taking \(j\) large. The maximum height of the translated interval is \(O(T+x^2W^{-2}L^{B_1})=O(T^2)\). Long-interval comparison uses \(g_1\) and \(\beta=0\). Reflection handles negative heights. [MMS, Lemmas 5.7–5.11](https://arxiv.org/pdf/1610.02017)

For Type I use the reflected free polynomial and principal-character pole extraction of MMS Lemma 5.8. The integral over the translated interval after removing the pole is at most \(qT^{1+o(1)}+q M^{1/2}T^{1/2+o(1)}\), with \(q\) polylogarithmic. This is \(O(x^{1/2-\epsilon'})\) for fixed positive slack, since \(\tau<1/2\) and \(m+\tau<1\). The pole gives \(\delta_{\chi_0}\varphi(q)q^{-1}\sum_{(d,q)=1}a_d/d\) times \(\int g(u)e(\beta u)\,du\). The same constant multiplies \(\int g_1\) on the reference interval. Dyadic localization of \(d\) permits a smooth cutoff on the free variable identically one on both relevant product ranges. [MMS, proof of Lemma 5.9](https://arxiv.org/pdf/1610.02017)

For (4), the prime polynomial on a possibly truncated dyadic segment of length parameter \(P\ge w_0/2\) satisfies the required supremum bound for every nonprincipal character modulo \(q\le L^B\) at \(|t|=O(x^{O(1)})\), and for the principal character at \(T_0\le |t|\ll x^{O(1)}\), where \(T_0=\exp(\sqrt L)\). This is the prime-polynomial bound (5.6) and its principal-character counterpart in MMS. In the latter a term of size \(O(P^{1/2}/(1+|t|))\) from the pole is harmless. The zero-free-region error beats every \(L^{-K}\) since \(\log P\gg L^{9/10}\). The truncated-segment version follows by taking differences of two partial sums with comparable upper endpoints. For the other factors of a grouped residual the sum of the absolute coefficients on the half-line is \(O(R_{\rm other}^{1/2} L^{O(1)})\). Now §2 and \(\sup|G_\beta|\ll W/\sqrt{x}\) bound every such integral by \(O_K(WL^{-K})\), also when the translated interval intersects a boundary of the low-height range. [MMS, (5.6) and the principal-character estimate in the proof of Lemma 5.11](https://arxiv.org/pdf/1610.02017)

For the principal character at \(|t|\le T_0\), replace \(u^{-1/2+it}\) by \(x^{-1/2+it}\) inside \(G_\beta\). After multiplying by the trivial polynomial bound \(O(\sqrt{x}L^{O(1)})\) and integrating, the error is \(O(W(W/x)T_0^2L^{O(1)})\). With \(W_1\) in place of \(W\) it still saves every log power. The remaining multiplier of \(\int g e(\beta\cdot)\) is independent of the choice of test function and frequency. Therefore comparison with \(g_1\) identifies the principal constant for the sum of all pieces with its actual mean on the reference interval, restricted to units modulo \(q\). The original \(w\) is \(z\)-rough, so this is exactly \(C_x\) for all the moduli in question. All decomposition errors from §3 are absolute on both intervals. Orthogonality of characters on the units gives the factor \(\mu(q)/\varphi(q)\). Bounding all character coefficients trivially costs at most polynomial factors in \(q\), absorbed by the arbitrary log precision. Finally the difference between \(\int_I e(\beta u)\,du\) and \(V_I(\beta)\) is \(O(1+W|\beta|)\), negligible here since \(x/W^2=x^{1-2\theta+o(1)}\). Increasing \(K_1\) gives (6).

On \(q\le L^{5A_0}\) with \(L^{B'}/W<|\beta|\le1/(qQ_0)\), (6) and \(|V_I(\beta)|\ll|\beta|^{-1}\) give \(O_J(WL^{-J})\) after choosing \(B'\) and \(K\). A Dirichlet approximation with \(q\le Q_0\) exists for every point of the circle (integer rounding changes constants). Outside the union of logarithmic major arcs it is either in this intermediate band or in the far range of §2. The arithmetic weight and its normalization are independent of \(\alpha,A_0,B',J\). On the major arcs themselves (6) holds for arbitrary fixed \(B,B',K\), since \(L^{B'}/W\) lies within its range for \(\theta<1\).

## 5. Long-interval density and outward rational bounds

Normalize long-interval counts by \(L/\int g_1\). Write \(\omega_B\) for Buchstab's function and put \(c=1-a-b\). The prime-normalized mass of (2) before discards tends to one. The losses in (2) and (3) consist entirely of prime factors \(\ge x^\delta\). Their limiting integrals can be obtained directly as follows.

Resolve all rough residuals into ordered primes. The number of factors is bounded in terms of \(\delta\). In a tuple with all but the last prime fixed, the last prime ranges over a smoothed interval at size \(Y\gg x^\delta\), of relative length comparable to \(W_1/x=\exp(-3\sqrt L)\). Subdivide the last-prime interval into blocks of length \(Y^{3/4}\). Guth–Maynard Corollary 1.3 applies uniformly to each complete block at scale \(Y\gg x^\delta\) and gives error \(O(Y^{3/4}\exp(-c_0(\log Y)^{1/4}))\). A partial block of length at most \(Y^{3/4}\) is negligible against \(Y\exp(-3\sqrt L)L^{-K}\). Within the full interval the variation in the main density \(1/\log Y\) also saves every log power. This gives the required local prime number theorem on the reference scale. Partial summation applies to the smooth weight and to truncations at endpoints. Its absolute error on a truncated last-prime sum can be measured against the full-length scale. Summing these errors adds at most a fixed power of \(L\) by the reciprocal-divisor bound. For the other primes, PNT and partial summation give the limiting measure \(d\alpha/\alpha\) on every fixed subinterval of \([\delta,1]\). The last prime contributes \(1/(1-\sum\alpha_i)\). One may first impose rectangular inner and outer approximations to all order and tree conditions on this simplex. Its integrands are bounded for fixed \(\delta\), and the finitely many affine faces have measure zero. Squeezing the two finite sums gives the integrals with their exact indicator conditions. Lattice points on external faces are included in this argument. A unit residual \(h=1\) was bounded separately in §3. [Guth–Maynard, Corollary 1.3](https://arxiv.org/pdf/2405.20552)

For a residual of exponent \(c\) with least factor exponent \(\ge b\), summing these prime-tuple measures gives \(\omega_B(c/b)/b\) for \(c\ge b\). On \(1\le c/b\le2\) the density is \(1/c\). Above that, separating the least prime gives
\[
 \frac{\omega_B(c/b)}b=\frac1c+\int_b^{c/2}
      \frac{\omega_B((c-r)/r)}{r^2}\,dr .
\]
The substitution \(t=c/r-1\) is the integral form of \((u\omega_B(u))'=\omega_B(u-1)\). This also proves the identification by induction on the maximum number of residual primes. We use \(\omega_B\le1\) on \(u\ge1\) and \(\omega_B\le4/7\) on \(u\ge2\). For the second bound, on \([2,3]\) use \(\omega_B(u)=(1+\log(u-1))/u\). The minimum of \(4v-3-7\log v\) on \(1\le v\le2\) occurs at \(v=7/4\) and is positive since \(1+4/7+(4/7)^2/2+(4/7)^3/6>7/4\). For \(u\ge3\) integrate the delay equation inductively over unit intervals. These estimates do not use numerical values of \(\omega_B\).

Let \(\mathcal D=\{\,\delta\le b\le a\le1/2,\ a+2b\le1\,\}\). Disregarding faces, the exact limiting loss is the sum of the following integrals over the corresponding leaves intersected with \(\mathcal D\). The case \(h=1\) contributes zero in the limit.

| Leaf | Exact loss integrand in \(da\,db\) |
|---|---|
| p | \(\omega_B(c/b)/(a b^2)\). |
| o or d | Zero. |
| e | \(\displaystyle\int_{\delta\le v<r<b,\ c-r-v\ge v}\frac{\omega_B((c-r-v)/v)}{a b r v^2}\,dv\,dr\). |
| s | \(\displaystyle\frac1{abc}+\int_{b\le r\le c/2,\ {\rm slab\ rejected}}\frac{\omega_B((c-r)/r)}{a b r^2}\,dr\). |

There is a boundary condition for the e row. An e leaf could in principle contribute outside \(\mathcal D\) when a signed replacement for a zero recovery is negative. In this particular cover every e leaf has \(a_{\rm hi}+b_{\rm hi}<1/2\). For \(b\le a\) this implies \(a+2b<1\). For \(b>a\) the pair does not occur in (2). Hence the row above includes all four-step losses.

Here are the rational enclosures. Denote the closed outer cell by \([a_0,a_1]\times[b_0,b_1]\), its area by \(V\), \(c_0=1-a_1-b_1\) and \(c_1=1-a_0-b_0\). Positive denominators are checked. The root contains \(\mathcal D\). Half-open cells define the arithmetic weight, and closed cells are used for bounds.

* For p use \(V/(a_0b_0c_0)\) wherever \(c\le2b\), and \(4V/(7a_0b_0^2)\) wherever \(c\ge2b\). On a crossing cell use the larger possible bound. A d cell recovers its entire mass.
* For e set \(u=\max(\delta,\min(b_1,c_1-2\delta))\). Bound \(\omega_B\le1\) and enlarge the domain to \(\delta\le v\le r\le u\). After integrating \(1/v^2\), the remaining integrand is \((r-\delta)/(r^2\delta)\). It is at most \((r^2-\delta^2)/(2r^2\delta^2)\) since \((r-\delta)^2\ge0\). Its upper integral is \((u-\delta)^2/(2u\delta^2)\). Equivalently the latter majorant has constant density \(1/(2\delta^2)\) in the coordinate \((r-\delta)^2/r\). Multiply by \(V/(a_0 b_0)\). This is an outward rational envelope even when \(u=\delta\).
* For s charge \(V/(a_0 b_0 c_0)\) for prime \(h\). For an omitted slab \([l,u]\) charge \(V/(a_0 b_0)\) times an upper sum for \(\int_l^u r^{-2}dr\). Attach the multiplier \(4/7\) only if \(c_0\ge3u\), otherwise one. The upper endpoint \(c_1/2\) can be rounded up in grid units. Subdivide the interval into \(n=\max(1,\lceil1024(u-l)/l\rceil)\) equal rational parts. On each \([v,w]\) its upper sum is \((w-v)/v^2=(w/v)(1/v-1/w)\le(1025/1024)(1/v-1/w)\). The right sides telescope. The certified rational charge is \(V(1025/1024)(1/l-1/u)/(a_0b_0)\) times the stated multiplier. Using full uncut outer areas throughout gives upper sums.

Round each charge upwards to units \(10^{-12}\). The machine-readable tree contains each outer subdivision, all inner endpoints, and group codes. The low-level checker consumes all of every inner negative interval and rejects a missing or invalid slab. Code \(f+16m+256n\) stores a far mask and two disjoint narrow masks. The unmasked factors are the nonempty small group. It computes the sharp extrema for each mask by complementing the omitted coordinates when it contains the last factor. In (4), positive and negative coefficients are bounded at the appropriate ends of these intervals. Every retained witness passes strict tests at \(17/30\) and weak tests at \(s_b\), all of which become strict as \(s\) increases. The cost is
\[
 \begin{split}
 {\rm lost\ density}&\le 987016240712/10^{12},\\
 \lim_{x\to\infty}L C_x&\ge 1-987016240712/10^{12}
 =1622969911/125000000000>1/80.                                             \tag{7}
 \end{split}
\]
There are 2,704 internal splits and 8,113 outer leaves. The latter include 1,577 direct, 1,562 expanded, 2,595 partially recovered, 1,826 wholly discarded and 553 outside leaves. There are 9,834 common-arc witnesses. The interval at which the fixed witnesses lose strictness has coordinates \([17334,17366],[8246,8278],[7990,8278]\) in units \(1/60000\), code 391. Its \(N\)-group is the first coordinate. The active mixed test is \(3\cdot17334/60000>2(1-s)\), giving the strict lower endpoint \(11333/20000\). The independent rational audit solves every disjunction of (4) for the threshold of its recorded group and takes their maximum. [Complete certificate](results.json) · [Independent replay and generator](centered_buchstab_lab.py) · [Kernel-checked cost](../../lean/BuchstabCenteredShort1Plus1/BuchstabCenteredShort1Plus1/Certificate.lean)

For all sufficiently large \(x\), (7) implies \(0<c_*/C_x\le\log(\min I)\). Define \(\rho(k)=(c_*/C_x)w_x(k)1_I(k)\) for these \(x\), and take zero whenever the scaling condition fails. This gives \(\rho(k)\le(\log k)1_{\mathbb P}(k)1_I(k)\le\Lambda(k)1_I(k)\). The deterministic scale is \(O(L)\) and independent of the desired precision. Equation (6) gives the model with exactly \(c_*\), and the intermediate and far estimates survive the scaling by increasing their input log powers by one. This normalization avoids replacing the arithmetic mean by its limit at an unproved log-power rate.

## 6. Centered binary conclusion

Use the raw prime sum \(F=\sum_{k\in I}\Lambda(k)e(k\alpha)\) and \(S_\rho\). For \(\theta>17/30\), AB3 (4)–(5) gives \(F(a_0/q+\beta)=\mu(q)V_I(\beta)/\varphi(q)+O_K(WL^{-K})\) on \(q\le L^B,\ |\beta|\le L^{B'}/W\). For an independent character-family density source, Chen–Gupta–Li Theorem 1.2 gives exponent \(30/13\) for \(T\)-smooth \(q\). At a truncation \(T=x^\eta\), \(1-\theta<\eta<13/30\), every \(q\le L^B\) is \(T\)-smooth. For \(1/2<\sigma\le9/10\) the fixed slack in the exponent absorbs their \(o(1)\). At \(1/2\) the ordinary zero count suffices. In the strip \(9/10\le\sigma<1\), use the log-factor Montgomery estimate and the Vinogradov–Korobov region with Siegel's exceptional-zero bound as in AB3 §2. This retains the factor \(1-\sigma\) in the saving and allows ineffective constants. Abel summation is applied only on the logarithmic major arcs for this raw factor. [AB3, (4)–(5)](../wave8_1plus1_guth_maynard_short/THEOREMS.md) · [Chen–Gupta–Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296) · [Guth–Maynard, Theorems 1.1–1.2 and §13.2](https://arxiv.org/pdf/2405.20552)

Let \(\mathfrak m\) be the complement of these major arcs, with \(B,B'\) sufficiently large in terms of the final precision. Write \(r_{\mathfrak m}(N)\) for the Fourier coefficient of \(1_{\mathfrak m}FS_\rho\). Bessel and Parseval give
\[
 \sum_N |r_{\mathfrak m}(N)|^2
 \le \sup_{\mathfrak m}|S_\rho|^2\sum_{k\in I}\Lambda(k)^2
 \ll W^3 L^{2-2J}.
\]
On the major arcs the main coefficient is \(c_*K(N)\mathfrak S(N)\) up to total square error \(O_D(H^3L^{-D})\) on the actual output window. Here \(K(N)=(1_I*1_I)(N)\), and \(\mathfrak S(N)\) is the binary Goldbach singular series. To see the truncation explicitly, sum \(\mu(q)^2 c_q(N)/\varphi(q)^2\) to \(L^B\), and extend the \(V_I^2\) integral to the whole circle at cost \(O(WL^{-B'}\log^2(2L^B))\). The absolute series tail is
\[
 \ll_\eta\sum_{d\mid N}d^{-1+\eta}\min(1,(L^B/d)^{-1+\eta}),\quad 0<\eta<1/2 .
\]
Large divisors \(d>H^{1/4}\) cost \(H^{-(1-\eta)/4}X^{o(1)}\) pointwise. Each smaller divisor costs at most \(L^{-B(1-\eta)}\). Their squared count sums to \(O(H\log^3(2H))\) by grouping \(d,e\le H^{1/4}\) by their gcd and counting multiples of \([d,e]\le H^{1/2}\). Increase \(B,B'\) and the major-arc model precision to reach \(D\). The Euler product gives \(\mathfrak S(N)\gg1\) uniformly for even \(N\), and elementary interval overlap gives \(K(N)\ge H\) in the target window. [AC4, (1)–(3) and (8)](../wave9_1plus1_asymmetric_harman_short/THEOREMS.md)

Chebyshev now gives the asserted exceptional count and a mixed coefficient \(\gg H\) outside it. Since the first side is nonnegative and \(\rho\le(\log k)1_{\mathbb P}(k)1_I\), a positive contribution from a composite second summand is impossible. The first side can include proper powers, whose absolute total cost at a single output is \(O(\sqrt X L^3)=o(H)\) by the trivial count over bases and exponents. Each true pair contributes \(O(L^2)\). Both primes are in \(I\) and at most \(X/2+H\le N/2+H\). Reflecting either about \(N/2\) gives both lower bounds. This proves the manuscript theorem. If exponents \(\theta\ge1\) are included, the midpoint condition is automatic as \(N\le2H\). Covering by consecutive shorter windows with any fixed exponent in \((17/30,1)\) gives the same exceptional estimate.

For the exact unweighted integer coefficient in Lean, on \(I\) one has \(\log p=\log x+O(W/x)\) uniformly. Removing proper powers on the first side and replacing the surviving log by \(\log x\) changes the mixed coefficient by \(O(\sqrt{x}L^3+W^2L/x)\), using \(|w|\ll_\delta1\) and \(c_*/C_x\ll L\). This is \(O_D(HL^{-D})\) for every fixed \(D\). Divide by the positive scalar \((c_*/C_x)\log x\asymp L^2\), then round the real main term to an integer. The rounding error is absorbed since \(H/L^2\) exceeds all fixed log powers. This is the analytic input to the package's energy theorem, uniformly on any closed exponent bracket strictly inside \((17/30,1)\). For \(s_b<\theta\le17/30\), §4 still supplies both estimates on the sieve side, while the raw major-arc hypothesis is needed in this argument.

## 7. Reproducibility and verification boundary

The Python verifier replays the exported tree, recomputes both rational bounds and the exact endpoint, checks the generated Lean source byte for byte, and separately factors every integer from 2 through 100,000. The 336 disjoint windows have length \(\lfloor x^{17/30}\rfloor\) at their right endpoint (with the initial window truncated to 2). Across 99,999 integers it found zero pointwise violations, including prime powers, and tested every leaf kind. All 9,592 primes had weight one. The smallest observed weight was \(-4\). A second implementation checks every right endpoint from 2 through 100,000, including all overlaps. It compared 43,437,070 endpoint–integer pairs across 99,999 windows, verified the full two-step identity for each, and found zero lower-inequality violations. All 4,003,756 occurrences of prime integers had weight one. The computation encloses logarithms with integer interval arithmetic and resolves ambiguous bins by exact powers.

The kernel checks the universal two-step and nested lower inequalities, the actual weight, the full tree and its outward rational costs, the affine box implication for every rational exponent above \(s_b\), the limiting corner, the telescoping upper Darboux bound, and the true-prime extraction and exceptional-count implication for the actual coefficient. The package also combines separately bounded major and minor errors into its mean-square hypothesis. The applications of prime distribution, the mean values on shifted intervals, Mellin inversion, the identification of the limiting density with the Buchstab integrals, and the derivation of the energy estimate in §6 are mathematical proofs in this manuscript. The package has no unconditional declaration of the asymptotic centered Goldbach result. [Standalone package and commands](../../lean/BuchstabCenteredShort1Plus1/README.md)
