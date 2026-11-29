# An explicit Chen threshold below log log N = 10

**Theorem (Dirichlet GRH).** Every even integer \(N\) with \(\log N\ge10777\) is the sum of a prime and an integer that is prime or a product of two primes. Repeated prime factors are allowed. The exact threshold satisfies

\[
  9.2851695125968317<\log 10777<9.2851695125968318.
\]

Thus \(\log\log N\ge9.28517\) is sufficient. All logarithms are natural. The normalized lower bound exceeds \(0.000001228981980\) uniformly. Using Schoenfeld alone in the sieve dimension estimate gives \(\log N\ge15262\), or \(\log\log N\ge9.633122\). Fixing the level exponent at \(\theta=0.480\) gives a further Schoenfeld witness at \(\log N\ge16119\).

The analytic proof below invokes published results. The accompanying Lean theorem takes their **componentwise finite consequences** as an explicit hypothesis. Its kernel proof constructs the positive sieve bound and concludes an actual prime representation. The implication from the zero-location statement of GRH to those finite inputs is proved here on paper. It remains outside the Lean package. Section 8 gives the exact boundary.

| Parameter | Primary witness | Schoenfeld dimension witness | Fixed \(\theta\), Schoenfeld dimension |
|---|---:|---:|---:|
| \(L_0\) | 10777 | 15262 | 16119 |
| \(\ell,w,m_0\) | \(29/2,31,8\) | \(21,23,10\) | \(22,53,10\) |
| \(a,b\) | \(4703/50000,1/3\) | \(9387/100000,1/3\) | \(467/5000,1/3\) |
| \(\theta\) | \(1204291/2500000\) | \(4812391/10000000\) | \(12/25\) |
| \(K,\eta\) | \(6,1/1000\) | \(6,3/4000\) | \(6,1/1000\) |
| BJS Table 1 row | \(1/10000\) | \(1/2000\) | \(1/10000\) |
| Strict dimension input \(\bar\epsilon\) | \(97039/10^9\) | \(10327/10^8\) | \(32709/(5\cdot10^8)\) |

## 1. The finite sequences and their common scale

Write \(L=\log N,\ z=N^a,\ y=N^b,\ u=e^\ell,\ D=N^\theta,\ H=\sqrt N/L^K\). All sieve primes are coprime to \(N\). Use \(g(p)=1/(p-1)\) and \(g(d)=1/\varphi(d)\) on their squarefree products. Put \(V(v)=\prod_{p<v,\,p\nmid N}(1-g(p))\), \(M=\pi(N)\), \(G=2e^\gamma\) and \(T=GMV(z)\).

The base sequence is \(N-p\), for primes \(p<N,\ p\nmid N\). Count rows with no prime divisor below \(z\). Subtract half the count for each medium divisor \(z\le q<y\), using the same sieve cutoff \(z\). Also subtract half the count for a triple with precisely one medium prime and two primes at least \(y\). Three primes at least \(y\) would have product at least \(N\). Consequently a squarefree rough row with at least three prime factors has total weight at most zero. A prime or semiprime has weight at most one. The unit and rough rows with a repeated factor cost at most \(1+N/(z-1)\), by summing \(N/n^2\) over integers \(n\ge\lceil z\rceil\).

For the triples, partition \([z,y)\) into rectangles with \(Z\le p<Y=\min(y,(1+\eta)Z)\). The second variable is \(n=q_2q_3\le N/Z,\ y\le q_2\le q_3\). Its coefficients are 0 or 1 by prime factorization. Sift \(N-pn\) at \(y\). A genuine complementary prime below \(y\) costs at most one row per such prime, by uniqueness of factorization of \(N-p_{\rm comp}\). The resulting loss is at most \(y\). Endpoints, repeated large primes and products above \(N\) are allowed in the upper count. A common multiple of all sieve primes can be added to rectangle entries to give positive integer rows with the same divisibility tests. The number of rectangles satisfies
\[
   \left\lceil (b-a)L/\log(1+\eta)\right\rceil
   \le n_\eta L,\qquad
   n_\eta=\left\lceil(b-a)/\log(1+\eta)+1/L_0\right\rceil .
\]
For the primary witness \(n_\eta=240\). The rational inequality \(\log(1+\eta)\ge2\eta/(2+\eta)\) also certifies this value.

The scale satisfies \(T>8N/L^2\). Indeed the local factor for each odd prime is \((1-1/p)(1-1/(p-1)^2)\). The product of the second factors exceeds \(1/2\), using \(\prod_{n=2}^k(1-n^{-2})=(k+1)/(2k)\). Dropping the prime 2 from the first product contributes a factor 2. Rosser–Schoenfeld (3.29) now gives \(V(z)>1/(4\log z)\). Their (3.5) gives \(M\ge N/L\). Finally \(7/2<G<4\) and \(8a/7<1/8\). The Lean normalization encloses Euler's constant through its harmonic series and the exponential Taylor bounds. [Rosser–Schoenfeld, §§3 and 6](https://doi.org/10.1215/ijm/1255631807)

## 2. Prime endpoints and the middle sieve dimension

With \(k(t)=1/(t\log t)\), integrate \(k\,d\vartheta\) by parts. Schoenfeld's RH bound for \(\vartheta(x)-x\) holds for \(x>599\). On every interval with lower endpoint \(e^v,\ v\ge 14\), the discrepancy between the prime reciprocal sum and \(d\log\log t\) has absolute value at most
\[
 A(v)=(4v+6)e^{-v/2}/24.
\]
The two boundary terms cost at most \(2v e^{-v/2}/(8\pi)\). The integral costs at most \(2(v+3)e^{-v/2}/(8\pi)\). Left limits obey the same endpoint bounds. The function \(A\) decreases for \(v\ge14\). Already at the exploratory domain \(a\ge0.08,\ L\ge4000\), \(aL\ge320,\ A(320)<10^{-65}\) and \(e^{-aL/8}\le e^{-40}<5\cdot10^{-18}\). The latter quantity must still be multiplied by the polynomial in the normalized distribution budget. For the primary witness \(aL_0=1013.68462\). [Schoenfeld, Theorem 10 and Corollary 1](https://www.ams.org/mcom/1976-30-134/S0025-5718-1976-0457374-X/S0025-5718-1976-0457374-X.pdf)

The dimension condition needs **only an upper bound** on that discrepancy. Büthe's Theorem 2 gives \(-1.95\sqrt t\le E(t)=\vartheta(t)-t<0\) on \([1423,10^{19}]\). Up to \(e^{40}\), both the upper boundary term \(kE\) and the integral \(-\int k'E\) are nonpositive. Only the lower boundary can increase the prime sum. Split a crossing interval at \(e^{40}\) and use \(A(40)\) above it. An interval entirely above the split also costs at most \(A(40)\). For any two endpoints above \(u\), the one-sided discrepancy is therefore at most \(1.95 e^{-\ell/2}/\ell+A(40)\). Moreover \(\log((p-1)/(p-2))-1/p\le2/[p(p-2)]\), whose sum over integers \(p\ge u\) is less than \(3/(u-2)\). This gives
\[
 \epsilon_{\rm hyb}
 =\exp\{1.95 e^{-\ell/2}/\ell + A(40)+3/(e^\ell-2)\}-1.
\]
If the lower endpoint is below \(u\), start the product at \(u\), which decreases the logarithmic ratio used in the comparison. Removing divisors of \(N\) decreases the inverse product. Thus for every \(1<x<v\) the inverse product over the middle primes in \([x,v)\) is strictly less than \((1+\bar\epsilon)\log v/\log x\). All three witnesses have \(1423<u<e^{40}<10^{19}\). [Büthe, Theorem 2, (1.6)–(1.7)](https://arxiv.org/pdf/1511.02032#page=2)

For \(\ell=14.5\), \(\epsilon_{\rm hyb}<0.000097038219644<\bar\epsilon=0.000097039<1/10000\). BJS Theorem 6 with empty exceptional set then uses \(C_1\le106,C_2\le108\). Set \(d=59887/20000000\ge108\bar\epsilon/(7/2)\). For the two Schoenfeld witnesses use \(\exp(A(\ell)+3/(e^\ell-2))-1\). On the original integer grid this selects the \(1/2000\) row for \(\ell=18,19,20,21\), and \(1/10000\) for \(\ell=22\). The program verifies each comparison strictly. [Bordignon–Johnston–Starichkova, Theorem 6 and Table 1](https://arxiv.org/pdf/2207.09452v6#page=5)

The GRH arithmetic progression bound used below is
\[
 |\pi(x;r,c)-\operatorname{li}(x)/\varphi(r)|\le \sqrt x\log x,\quad
 x\ge4\cdot10^{18},\quad 3\le r\le\sqrt x,\quad (r,c)=1 .
\]
The exact logarithmic cutoff lies in \((42.83282603,42.83282604)\). Ordinary moduli satisfy \(d\le H\le\sqrt N\). For rectangle endpoints \(x\ge Z\ge z\), only small conductors \(r<N^{a/8}\le\sqrt Z\) use this result. Thus both the \(x\) and modulus hypotheses hold. [Bordignon–Starichkova, Lemma 3](https://arxiv.org/pdf/2211.08844#page=3) · [Ernvall-Hytönen–Palojärvi, Theorem 1](https://doi.org/10.1090/mcom/3691)

## 3. Exact removal up to \(w\) and Bonferroni on \(w<p<u\)

Remove the primes \(p\le w\) exactly. Their odd primorial is \(P_w=100280245065\) at \(w=31\). Every intersection after this operation has model \(M'=M_{\rm run}V_{\rm tiny}\) times its remaining density. Its error is bounded by the sum of the absolute original errors over the divisors of \(P_w\) formed from actual sieve primes. This is the full finite inclusion–exclusion identity.

For the remaining small primes, let \(S\) be their total density and \(V_h\) their product of \(1-g(p)\). Using the *full* set of primes to bound this tail gives
\[
 S\le \log\ell+0.27+(2\ell^2)^{-1}
       -\sum_{p\le w}1/p+1/w \le S_* .
\]
Here \(1/w\) bounds \(\sum_{n>w}1/[n(n-1)]\). The subtraction is from the bound for all primes, including 2. It is valid for every factorization of \(N\). Rosser–Schoenfeld (3.18) supplies the reciprocal-prime bound, and (3.17) at 10000 gives their Mertens constant \(<0.27\) by a finite prime sum. Since \(0\le g(p)\le1/w\) in this tail, \((1-g)(1+cg)\ge1\) with \(c=w/(w-1)\). Hence \(V_h^{-1}\le e^{cS_*}\le I_*\). For the primary witness take \(S_*=44159/31250,\ I_*=2153391/500000\). The kernel proves the inverse-product inequality for every finite list, using a finite exponential prefix of degree growing with the list length. [Rosser–Schoenfeld, (3.17)–(3.18)](https://doi.org/10.1215/ijm/1255631807)

For a list of divisibility indicators \(v_i\), write \(T_k(v)=\sum_{h=0}^k(-1)^h e_h(v)\), where \(e_h\) is the elementary symmetric polynomial. For even \(m\ge2\), the even sum \(U=T_m(v)\) and the difference \(B=T_m(v)-T_{m-1}(v)\) are **nonnegative row weights**. They satisfy
\[
 U-B\le {\bf1}_{\rm avoids\ all}\le U .
\]
For independent densities the same bracket holds with \(V_h\) in the middle. Its gap is \(e_m(g)\le S_*^m/m!=\Delta\), by counting the \(m!\) ordered copies of every distinct-factor product. Set \(\tau=I_*\Delta\). Then
\[
  V_h\le T_m(g)\le(1+\tau)V_h,\qquad
  0\le T_m(g)-T_{m-1}(g)\le\tau V_h .
\]

Apply BJS to the nonnegative sequence weighted by \(U\). Its exact model after the tiny filter is \(M'T_m(g)\). For a middle modulus \(d\), the observed intersection differs from \(M'T_m(g)g(d)\) by at most \(R_d\), the unsigned sum of original errors over the tiny divisors and tail subsets of size at most \(m\). For the sequence weighted by \(B\), the model is \(M'e_m(g)\) and the discrepancy is at most \(2R_d\), by taking the difference of the two truncations. Each squarefree original modulus determines its tiny, tail and middle parts uniquely. Thus \(\sum_d R_d\le E\), where \(E\) is the original variation up to \(P_w u^mD'\). The modulus \(d=1\) is included.

BJS centers its main term at the observed total. For either surrogate, moving this center to its exact model costs at most \(5R_1\), and recentering its discrepancies costs at most \(\sum_d R_d+R_1\sum_d g(d)\). The multipliers, including the middle Euler product, lie in \([0,5]\) by \(G<4,\ F(s)/G\le1,\ d<0.004\) on the used ranges. The sum of middle densities is at most \(3(1+\log H)\le3L\), as shown in §6. Thus \(10LE\) suffices for \(U\), and \(20LE\) for \(B\).

For an upper run the true count is at most \((1+\tau)\) times its usual main term plus \(10LE\). For the lower base run use the lower sieve on \(U\) at \(s=5\) and the upper sieve on \(B\) at \(s=3\). For the latter one may enlarge the remainder range to the former's level. The true base count is at least its usual lower main term, less \(30LE\) and less \(\tau\) times the upper main term at \(s=3\). In units of \(T\) that upper main term is at most \(1/3+d<17/50\). This placement of the Bonferroni gap removes the factor \(120L^3\) in Track J's factorial charge. It uses BJS only on nonnegative sequences.

BJS Theorem 6 accepts a nonnegative summable arithmetic function. Group the finite row weights by their positive integer entry and use the same multiplicative density for every entry. This preserves the observed total, every intersection and all three BJS inequalities. The case of zero observed total satisfies the weak bounds by direct evaluation. [BJS, Theorem 6 and (3)–(11)](https://arxiv.org/pdf/2207.09452v6#page=4)

## 4. The modulus level on every dyadic block

Let \(X_j=L_0\,2^j,\ X_j\le L<2X_j\), and \(m_j=m_0+2j\). All original moduli fit below \(H\) if
\[
 \log P_w+\ell m_j+K\log L\le(1/2-\theta)L.                 \tag{1}
\]
Use \(D'=z^5\le D\) in the base run, \(D'=D/q\) in the medium run, and \(D'=D\) in each switching rectangle. Recombining with the medium prime \(q\) still gives a modulus at most \(H\).

For the first witness, (1) has slack in \((0.000105570378152,0.000105570378153)\) at \(10777\). With its printed parameters the slack at \(10776\) is less than \(-0.01762\). Within each block the derivative of the slack is \(1/2-\theta-K/L>0\). At consecutive left endpoints the increase in its left side is \(2\ell+K\log2\), strictly less than \((1/2-\theta)X_j\). This includes the jumps of the integer order. Also
\[
 \Delta_{j+1}/\Delta_j
 = S_*^2/[(m_j+1)(m_j+2)] \le 0.022187 <1/32
\]
for the primary parameters. The program checks the same induction inequalities for both Schoenfeld witnesses. No negative power of \(L\) is assumed for the factorial at the start.

The kernel also checks (1) directly in exponential form. Put \(x=(1/2-\theta)t-\ell m_j,\ c=(1/2-\theta)-\ell m_0/L_0\). For every rational \(t\ge X_j\), \(t\ge L_0(j+1)\) gives \(x\ge ct\ge cL_0>0\). Keep terms of degrees 6 through 155 in the exponential. After extracting \(x^6\), the remaining polynomial has nonnegative coefficients and is increasing. The comparison \(P_w<c^6\sum_{k=0}^{149}(cL_0)^k/(k+6)!\) is an exact rational calculation. It gives \(P_w t^6<\sum_{k=0}^{155}x^k/k!\) on the whole block, including its interior. Continuity extends this rational comparison as a non-strict bound to real \(t\). The analytic derivation above already gives strict positive slack for real \(t\).

## 5. Lower, medium and switching main terms

The BJS differential equations use \(G=2e^\gamma\) and \(F(s)/G=1/s\) on \([1,3]\). On \(3\le s\le5\), \(sF(s)/G=1+I(s-3)\), with
\[
 I(r)=\int_0^r\frac{\log(1+x)}{2+x}\,dx,\qquad
 5 f(5)/G=\log 4+\int_0^1 I(r)/(3+r)\,dr .
\]
For \(0\le x,r\le1\) use \(\log(1+x)\ge2x/(2+x)\) and the tangent bounds
\[
 2/(2+x)^2\ge (56-32x)/125,\qquad
 1/(3+r)\ge 8/25-16r/225 .
\]
Clearing denominators gives the nonnegative remainders \((2x-1)^2(8x+26)/125\) and \((4r-3)^2/225\), respectively. Integrating the polynomials gives the double integral lower bound
\[
 C_f=\int_0^1(8/25-16r/225)(28r^2/125-32r^3/375)\,dr
       =6032/421875 .
\]
The same bound holds for each pair of dyadically refined endpoint sums in the kernel: use the right endpoint for the inner logarithm and the left endpoint for the outer reciprocal. The exact quadratic and quartic cell integrals use the positive Simpson and Boole weights. The sampled lower logarithms converge uniformly, since their atanh argument is at most \(1/3\). The other factors are continuous with denominators bounded away from zero. The sampled double sums therefore converge to the displayed integral. At \(s=5,\ e^2h(5)=(3/5)e^{-3}<1/32\). The normalized base term is at least
\[
                  H_c=(\log4+C_f)/5-d/32 .
\]

For medium primes put \(s=(\theta-t)/a,\ t=\log q/L\). All three parameter sets satisfy \(1\le s\le5\). The reciprocal trapezoid bound gives \(\log(1+x)\le x(2+x)/(2(1+x))\). Integration yields \(I(r)\le(r-\log(1+r))/2\le r^2/[2(2+r)]\). Hence
\[
  U(s)=1/s\ (1\le s\le3),\qquad
  U(s)=1/2-7/(2s)+2/(s-1)\ (3\le s\le5)
\]
majorizes \(F(s)/G\). The BJS penalty is at most \(d\) below 3 and \(3d/8\) above 3. For \(v=\theta-3a,\ P=7a/(2\theta),\ Q=2a/(\theta-a)\), integrating these functions against \(dt/(2t)\) gives
\[
\begin{split}
 2M_c={}&(1/2-P+Q+3d/8)\log(v/a)-P\log[(\theta-a)/(\theta-v)]\\
        &+Q\log[(\theta-2a)/(\theta-a-v)]
          +(a/\theta+d)\log(b/v)+(a/\theta)\log[(\theta-v)/(\theta-b)] .
\end{split}
\]
Here \(a<v<b\). The second logarithm takes its lower enclosure when bounding \(M_c\) from above. To replace prime weights by \(dt/t\), the majorant has supremum less than \(1.01\) and total variation less than 3: the upper branch has at most one turning point, the lower branch is monotone, and the penalty has a single jump. Partial summation therefore costs at most \(5A(aL)\), and replacing \(1/(q-1)\) by \(1/q\) costs less than \(3/(z-1)\), including the weight. Their sum is below \(10^{-24}\). This estimate also gives \(\sum_{z\le q<y}1/q<2\) and \(\sum_{z\le q<y}1/(q-1)<2\). [BJS functions and error multipliers, (7)–(8)](https://arxiv.org/pdf/2207.09452v6#page=5)

In the switching rectangles put \(\sigma=\log(1+\eta)/L\). A prime \(q_3\) is at most \((1+\eta)N/(q_1q_2)\). If this endpoint contributes, it is at least \(y\). With \(t=\log q_1/L,\ v'=\log q_2/L\), Rosser–Schoenfeld (3.2) bounds its prime count by
\[
 \big(1+3/(2bL_0)\big)(1+\eta)N/
           [Lq_1q_2(1-t-v')] .
\]
The inner sum runs up to \(v'=(1+\sigma-t)/2\). Its reciprocal weight \(1/(1-t-v')\) is increasing and less than 4, so its prime-measure error is at most \(8A(aL)\). The primitive with measure \(dv'/v'\) is \((1-t)^{-1}\log(v'/(1-t-v'))\). Moving the endpoint back to \((1-t)/2\) costs at most \(2\sigma/[(1-b)(1-b-\sigma)]<7\sigma\). The outer prime reciprocal sum is less than 2. The remaining outer function \(\log((1-t-b)/b)/(1-t)\) is nonnegative and decreasing on \([a,1-2b]\): its logarithm in the numerator is less than 1, whereas \((1-t)/(1-t-b)>1\). Its endpoint value and variation are each below 2. Thus the two prime-measure errors together cost at most \(20A(aL)<10^{-26}\).

Deleting at most \(1/a\) prime divisors of \(N\) from \([z,y)\) gives \(V(y)/V(z)\le(a/b)\exp(A(aL)+1/(az))<(a/b)(1+10^{-28})\). This follows by using \(\log(1-g(p))\le-1/p\) on the retained primes. Using \(M\ge N/L\) and \(1\le\theta/b\le2\) now gives the switched upper main term
\[
 B_c=\frac{(1+3/(2bL_0))(1+\eta)(1+10^{-28})}{2}
       a(1/\theta+d/b)\,[c_{\rm up}+14\eta/L_0+10^{-26}].
\]
Here \(c_{\rm up}\) bounds \(\int_a^{1-2b}\log((1-t-b)/b)\,dt/[t(1-t)]\). For \(b=1/3\) write this as the integral of
\[
 \frac{b-t}{b+\xi(b-t)}\left(\frac1t+\frac1{1-t}\right),
 \qquad a\le t\le b,\quad 0\le\xi\le1 .
\]
Use eight trapezoids in \(\xi\), where the density is convex, and 64 midpoints in \(t\). Before integrating in \(\xi\), the absolute second derivative in \(t\) is at most 5000. Indeed \(b-t\) has absolute value at most \(1/4\), first derivative at most 1, and second derivative zero. The reciprocal of \(b+\xi(b-t)\) has corresponding value, derivative and half-second-derivative bounds \(3,9,27\). The last factor has bounds \(13,125,1339\), using \(a\ge1/11\). Multiplying the bounds by the product rule gives less than 5000 for the full second derivative. Add \(5000(b-a)^3/(24\cdot64^2)\) to the exact rational quadrature. For the primary witness \(c_{\rm up}<0.528252015034589\). The Lean quadrature theorems bound every dyadic refinement and prove a geometric convergence rate in both variables.

As an independent check, the Python certificate evaluates the original single-log integrand on 1024 midpoint cells with directed rounding. For \(h(t)=\log((1-t-b)/b)\) the bounds for \(|h|,|h'|,|h''|\) are \(1,3,9\) on these intervals. Combining them with the bounds for the last factor above gives a second-derivative bound \(2678+750+117<5000\). At the primary parameters the integral lies in \((0.527334631156972,0.527340074575718)\). Its upper endpoint is below the cap supplied to the kernel.

## 6. Distribution with the imprimitive cofactor retained

Two elementary bounds used in summing moduli are
\[
 \sum_{s\le x}1/\varphi(s)\le3(1+\log x),\qquad
 \sum_{s\ge1}1/[s\varphi(s)]<4 .
\]
Use \(s/\varphi(s)=\sum_{h\mid s}\mu^2(h)/\varphi(h)\). For the first sum the remaining Euler product is bounded by \(\exp(\sum_{n\ge2}1/[n(n-1)])=e<3\). For the second sum the double series is \(\zeta(2)\sum_h\mu^2(h)/(h^2\varphi(h))\le\zeta(2)^2<4\).

**Ordinary runs.** For squarefree \(d\le H\) supported on sieve primes, \(|r(d)|\le3\sqrt N L\). The progression count for \(p\equiv N\bmod d\), the ordinary RH bound for \(\pi(N)-\operatorname{li}(N)\), and the deletion of at most \(L/\log2\) prime divisors of \(N\) give this inequality. For \(d=1\) only the deletion remains. The unweighted base variation is at most \(3H\sqrt N L\). For the medium runs the original modulus is \(qd\), with \(q\ge z\) and all prime divisors of \(d\) below \(z\). It determines \(q\) uniquely. Their total variation, including the factor \(1/2\), is at most \(3H\sqrt N L/2\). Section 3 then gives the normalized ordinary charge
\[
 \big(30L\cdot3+10L\cdot3/2\big)H\sqrt N L/T \le 14 L^{4-K}.
\]

**One switching rectangle.** Set \(M'=N/Z,\ R_0=N^{a/8}\) in this paragraph, and let \(M_{\rm rect}\) be its actual mass. Write \(r(d)=|\mathcal B_d|-M_{\rm rect}/\varphi(d)\). The rectangle has \(N^a\le Y\le M'\), \(M'Y\le2N\). Its primes \(p\) lie in \([Z,Y)\) and its second coefficients \(c_n\le1\) in \([1,M']\). Moduli are squarefree, coprime to \(N\), and formed from primes \(<y\). All \(n\) in the sequence are invertible modulo \(d\). The principal character loses at most \(M'\omega(d)/\varphi(d)\) from primes \(p\mid d\). Summation gives at most \(6NL^2/z\).

For a nonprincipal character write \(d=rs\) with primitive conductor \(r>1\). Then \((r,s)=1\) and \(\varphi(d)=\varphi(r)\varphi(s)\). For fixed \(s\), multiply both coefficient sequences by their coprimality indicators for \(s\); these sequences are independent of \(r\). If \(r<R_0\), the primitive prime sum has absolute value at most \(4r\sqrt Y L\). Apply the progression bound at \(Z,Y\) in the reduced classes, cancel the common principal integral, and delete at most \(L/\log2\) primes dividing \(s\). Sum over at most \(\varphi(r)\) characters, then over \(r,s\). This gives at most \(12R_0^2M'\sqrt Y L^2\le24NL^2e^{-aL/4}\).

For \(R=2^iR_0\le H/s,\ R\le r<2R\), Cauchy–Schwarz and the multiplicative large sieve bound the contribution, for this \(s\), by
\[
 \frac{M'Y/R+2M'\sqrt Y+2Y\sqrt{M'}+4R\sqrt{M'Y}}{\varphi(s)} .
\]
Indeed the two coefficient energies are at most \(M'\) and \(Y\). Apply the large sieve with lengths at most \(M',Y\) (the prime sequence can start at 1) and conductor cutoff \(2R\). The factor \(1/R\) comes from the primitive-character weight \(r/\varphi(r)\). This is an estimate for the genuine product congruence \(pn\equiv N\bmod d\). [Montgomery–Vaughan](https://doi.org/10.1112/S0025579300004708) · [Pascadi, Lemma 3.4, explicit multiplicative form](https://www.cambridge.org/core/journals/compositio-mathematica/article/smooth-numbers-in-arithmetic-progressions-to-large-moduli/D8E4EE07BDAA6D41CCD8C5455D81CD7A)

Sum the first term geometrically with \(\sum_R 1/R\le2/R_0\). It gives \(12NL e^{-aL/8}\). The two middle terms together cost at most \(24NL^2e^{-aL/2}\), since there are at most \(1+\log H/\log 2<L\) nonempty intervals. For the last term retain the **individual cutoff** \(H/s\):
\[
 \sum_R R\le2H/s,\qquad
 \sum_s 6\sqrt N\, (2H/s)/\varphi(s)<48N L^{-K}.
\]
The kernel retains the same individual cutoff. If the last nonempty dyadic interval for cofactor \(s\) has index \(k_s\), then \(R_i/(H/s)\le 2^{i-k_s}\). The half-weighted last term is bounded by
\[
 3N t^{-6}\sum_s\frac{1}{s\varphi(s)}\sum_{i=0}^{k_s}2^{i-k_s},\qquad t=\lfloor L\rfloor.
\]
Each inner sum is at most two. The cofactor estimate then gives \(24N/t^6\). The formal statement uses the count of reduced residues to define \(\varphi(s)\). An empty collection of intervals contributes zero. The cofactor is essential to this last sum. Multiplying the last term by a count of conductor intervals, or replacing \(H/s\) by \(H\), loses powers of \(L\).

On the whole interval \(L\ge L_0\), \(Le^{-aL/8}<1\). Combine the principal, small-conductor and three large-conductor bounds. The total unweighted raw variation of one rectangle is at most
\[
     66 NL e^{-aL/8}+48N L^{-K}.
\]
The constants for the exponential term are \(6+24+12+24=66\). After multiplying by \(n_\eta L\), the Chen weight \(1/2\), the recentering factor \(10L\), and \(1/T<L^2/(8N)\), the normalized charge is at most
\[
     42 n_\eta L^5 e^{-aL/8}+30 n_\eta L^{4-K}.              \tag{2}
\]
This replaces the old \(8\cdot10^8 L^6(e^{-aL/8}+L^{-K})\). The powers in (2), as well as the rectangle count, account for the admissible \(K=6\).

Finally \(1+y+N/(z-1)\le4Ne^{-aL}\) since \(a+b\le1,\ z\ge2\). The normalized charge is less than \(200/L^2\) at the start and thereafter; \(L^4e^{-aL}\) decreases. For (2) the polynomial term decreases as \(L^{-2}\). The exponential term decreases because \(aL/8>5\). The kernel bounds it uniformly even inside each block by
\[
 E_*={42 n_\eta L_0^5\over (aL_0/8)^{48}/48!}.
\]
Indeed the corresponding upper bound with variable \(L\) decreases as \(L^{-43}\). For the primary witness \(E_*<2.113\cdot10^{-16}\).

## 7. Closing the estimate and scope of optimization

Let \(U=M_c+B_c\). Subtracting the lower and upper run costs in §3 gives the following sufficient normalized bound throughout block \(j\):
\[
 H_c-U-(17/50+U)\tau_j
  -(14+30 n_\eta)/X_j^2-E_*-200/X_j^2-10^{-24}-6\cdot10^{-23}.       \tag{3}
\]
For the rational model take a common rational scale arbitrarily close to \(T\) from above. There are finitely many runs at each \(N\). Round each BJS multiplier outwards, leaving less than \(10^{-23}\) per normalized aggregate. The base difference has spare room below \(17/50\). Since \(\tau<1/500\), the total rounding and medium prime-measure cost is at most \((4+2\tau)10^{-23}+(1+\tau)10^{-24}<6\cdot10^{-23}+10^{-24}\). These choices preserve the original row counts.

Use the integer \(t=\lfloor L\rfloor\) for recentering and the raw variation bounds. The integer block start gives \(X_j\le t\le L<t+1\le(1+1/L_0)t\). We have \(1+\log H\le t\). Section 1 gives \(T>(7/(8a))N/L^2>8N/t^2\), using the checked inequality \(64a(1+1/L_0)^2<7\). The stronger rectangle count \(\#\mathrm{rectangles}\le n_\eta t\) follows from
\[
 (b-a)\frac{2+\eta}{2\eta}(1+1/L_0)+1/L_0<n_\eta .
\]
The functions \(L^{-5},L^{-6},Le^{-aL/8}\) decrease on this domain. Hence the unweighted base and half-weighted medium raw variations are at most \(3N/t^5\) and \(3N/(2t^5)\). Each half-weighted rectangle costs at most \(N[33t/\operatorname{expTerm}(at/8,48)+24/t^6]\), where \(\operatorname{expTerm}(x,k)=x^k/k!\le e^x\) for \(x\ge0\). The elementary loss satisfies \(\mathrm{loss}\cdot\operatorname{expTerm}(at,6)\le4N\). The inequality \(t^4\le400\operatorname{expTerm}(at,6)\) follows at \(L_0\) by exact arithmetic and then by monotonicity of \(t^2\). The kernel sums the raw variations, applies scale normalization, and proves all three charges uniformly from \(t\ge X_j\).

| Expression at 10777 | One-sided bound |
|---|---:|
| \(H_c\) | \(>0.280024913601292\) |
| \(M_c\) | \(<0.227038805275764\) |
| \(B_c\) | \(<0.051870020461969\) |
| \((17/50+U)\tau_0\) | \(<0.001051024182421\) |
| \((14+30 n_\eta)/L_0^2\) | \(<0.000062112694867\) |
| \(200/L_0^2\) | \(<0.000001722004294\) |
| Full expression (3), evaluated before display rounding | \(>0.000001228981980\) |

The factorial and the reciprocal-square terms decrease with \(j\). For the primary parameters the kernel proves \(\mathrm{margin}(j)\le\mathrm{margin}(j+1)\) and then inducts from block zero. Equation (1) holds at each jump in \(m_j\). Equation (3) is therefore positive for every real \(L\) in the stated range. The integer count of representations is positive. For the other two witnesses, the same derivation gives margins greater than \(8.69639260\cdot10^{-7}\) at 15262 and \(0.000043306675764\) at 16119, respectively. The latter has \(\log 16119<9.687754\) with \(\theta=0.480\). [Directed enclosures for all three witnesses](results.json)

The search varied \(\ell,w,m_0,K,\eta,a,b\) and the induced level \(\theta\). It compared \(K=7.5,8,9\) as well as the smaller exponents enabled by (2). Both \(\eta=0.0002\) and \(0.0005\) were included. The finite grid and the best tuple at the comparison point are printed by the search command. For its selected discrete tuple the program refines \(a\) and varies \(\eta\) while bisecting integer starts. Only the subsequent exact/interval test establishes a theorem. At fixed printed primary parameters (1) fails one integer below 10777. The search does not exclude other parameters, sieve bounds, or orders below that start.

## 8. Kernel boundary and reproduction

The pure Lean 4.36.0 package uses Init and Std. Its central statement has the following type (namespace omitted).

~~~lean
chen_theorem_sub_ten : ExplicitAnalyticInputs →
  ∀ N : Nat, 2 ∣ N → ExpLE 10777 N ∨ AboveLogLog N lambda →
  ∃ p m, Prime p ∧ P2 m ∧ N = p + m
~~~

Here \(\lambda=928517/100000\). The predicate **ExpLE** bounds every positive exponential Taylor prefix by \(N\); for a nonnegative argument its real interpretation is \(e^x\le N\). **AboveLogLog** applies this test to every nonnegative rational \(q\) below an exponential prefix at \(\lambda\). Density and continuity give the usual real interpretation \(e^{e^\lambda}\le N\). The kernel directly proves the displayed two-sided enclosure of \(\log 10777\) in terms of exponential prefixes.

| External finite inputs | Derivation on paper |
|---|---|
| Actual base, medium and rectangle sequences; coverage and losses | The weights and unique factor decompositions in §§1 and 6. |
| Valid densities after exact tiny sieving; tail mass; upper/lower observed-center inequalities | Product condition in §2, Rosser–Schoenfeld in §3 and BJS Theorem 6 on the nonnegative auxiliary sequences. Zero-mass sequences satisfy the weak inequalities directly. |
| Separate base, gap, medium and switched main terms | The BJS differential system and prime integrals in §5. The base and switch inputs accept bounds on refining Riemann sums. |
| Raw base and medium variations, character bounds per cofactor, reciprocal totient sum, rectangle count, raw elementary loss and scale lower bound | Progression estimates, character orthogonality, large sieve and distinct-modulus summation in §6, converted to \(t=\lfloor L\rfloor\) in §7. |

The kernel proves exact prefix transfer, the positive auxiliary weights, their relative factorial error, the tail product lower bound, the dyadic order and level, failure of the same modulus budget at 10776, finite Taylor estimates, both lower-integral polynomial cell identities, the medium enclosure, the switched quadrature and convergence rate, summation over the individual conductor cutoffs, normalization of raw variations and elementary losses, and the final count of actual primes. The theorem parameter **ExplicitAnalyticInputs** supplies the finite data in the table for each even \(N\) and certified block. The package contains no kernel derivation of this parameter from a formal statement about zeros of Dirichlet \(L\)-functions. The certified rational surplus is \(1228981980/10^{15}\), using 48 terms for the main logarithms. Axiom inspection reports logical axioms and does not remove theorem parameters.

From the project root:

~~~sh
python3 -B tracks/wave4_chen_sub10_push/sub10_chen.py --check
python3 -B tracks/wave4_chen_sub10_push/sub10_chen.py --search
python3 -B tracks/wave4_chen_sub10_push/sub10_chen.py --search-schoenfeld
lean/ChenSubTenGRH/verify.sh
~~~

Omit the Python option to regenerate the JSON. Certification uses exact fractions and 65-digit outward-expanded Decimal intervals. The two discovery modes use NumPy. The Lean verification script builds the default target, prints the theorem type and its transitive axioms, and replays each source module in a separate checker process. It also invokes single-thread fresh-environment replay of the root. The manuscript proof and the Lean package reuse the finite Bonferroni, weight and quadrature constructions from Track J. All code needed for the new certificate resides in the two Track S directories.
