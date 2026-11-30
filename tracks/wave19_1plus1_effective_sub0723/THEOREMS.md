# Effective exceptional sets for sums of two primes at the \(5/12\) arc level

Let \(E(Z)\) count the even integers \(4\le n\le Z\) for which there are no primes \(p,q\) with \(p+q=n\). The primes may coincide. Let \(E(X,H)\) count the same integers in \(X<n\le X+H\). All implicit constants and all lower thresholds below are effectively computable. An adjustable positive exponent in an error term has its own effective constant.

**Theorem 1 (allowing an exceptional real zero).** For every \(\epsilon>0\),
\[
                  E(Z)\ll_{\epsilon,\mathrm{eff}} Z^{13/18+\epsilon}.
\]
In particular there is an effectively computable absolute \(C\) with
\[
                 E(Z)\le C Z^{13001/18000}\qquad(Z\ge4).
\]
The fixed exponent is \(0.72227777\ldots\). The proof covers the entire conductor and gap range permitted by the effective class-number lower bound. The endpoint \(13/18\) carries an arbitrary positive loss.

**Theorem 2 (localized, with the same inputs).** Let \(7/12<\theta\le1\) and \(H=\lfloor X^\theta\rfloor\). Then \(E(X,H)\ll_{\theta,d,\mathrm{eff}} X^{\theta-d}\) whenever
\[
              0<d<\min\{2/25,\ (2/3)(\theta-7/12)\}.
\]
Three admissible pairs \((\theta,\theta-d)\) are \((3/5,59/100)\), \((13/20,73/120)\), and \((3/4,27/40)\). One can also take the minimum with the global estimate at \(X+H\).

**Theorem 3 (using the effective real-zero gap of Banks).** One has
\[
 \begin{split}
 E(Z)&\ll_{\mathrm{eff}}Z^{62/87},\\
 E(X,H)&\ll_{\epsilon,\mathrm{eff}}
        H X^{-25/87}+X^{7/12+\epsilon}+1\qquad(1\le H\le X).
 \end{split}
\]
In particular \(62/87=0.71264367\ldots<18/25\). On the windows of Theorem 2 this gives every \(d>0\) satisfying \(d\le25/87\) and \(d<\theta-7/12\). The additional input is the large-conductor assertion of Banks’s October 2026 preprint, Theorem 1.1. It is an external analytic result with explicit constants. Section 3 identifies its only use. [Banks, Theorem 1.1 and Remark 7.1](https://arxiv.org/pdf/2610.15483v1)

The common finite estimate is a coset rectangle with \(M=87/25=3.48\) at the unrestricted Burgess parameter \(\phi=1/3\). The remaining barrier in Theorem 1 is the exterior \(FS\) estimate at the largest inverse gap. An effective lower bound excluding that very gap yields Theorem 3 without any further improvement to a prime exponential sum. The exponents above describe these specific inputs. Zhao already states a \(7/10\) theorem with an ineffective constant, and Pintz and Althöfer separately prove a \(7/12+\epsilon\) implication from a uniform zero-free half-plane for all Dirichlet \(L\)-functions. [Zhao, Theorems 1.1–1.2](https://arxiv.org/pdf/2511.05631v2) · [Pintz and Althöfer, Theorem 1](https://arxiv.org/pdf/2610.15559)

## 1. Circle-method normalization

Work with targets in \(Y/2<n\le Y\), \(L=\log Y\). Take a smooth nonnegative weight \(\omega\le1\), supported on \([1/8,1]\), identically one on \([3/16,3/4]\). Use a fixed effective construction, or polynomial transitions of sufficiently high prescribed order. Write \(e(t)=\exp(2\pi it)\) and
\[
 \mathfrak M(Q)=\bigcup_{\substack{q\le Q\\(a,q)=1}}
       \{a/q+\xi:|\xi|\le Q/(qY)\},\qquad
 S(\alpha)=\sum_m\Lambda(m)\omega(m/Y)e(m\alpha).
\]
For the constant-height argument we use Pintz’s selected prime sum and selected arc level directly. The close-zero argument uses \(S\). Both weights give the same upper bound for genuine exceptions. On a missing prime pair the smoothed convolution has only terms with a proper prime power in one of the two positions. There are \(O(\sqrt Y L)\) such powers and each product weighs \(O(L^2)\). The bound \(O(\sqrt Y L^3)\) applies also when one position is restricted to a subset of the primes and prime powers. It is negligible at every main height used here.

Write \(W=5/12,\ A=12/5,\ A_f=7/3\). MPR’s Theorem 1.1, Dirichlet approximation and partial summation give
\[
       \sup_{\alpha\notin\mathfrak M(Y^w)}|S(\alpha)|
             \ll_\epsilon Y^{1-w/2+\epsilon}\quad(0<w\le W).             \tag{1}
\]
For a partial sum of length \(N\le 2Y\) choose \(q\le\sqrt N\). The rational-approximation parameter \(\max(q,qN|\xi|)\) is \(\gg\min(1,N/Y)Y^w\). The second term \(N^{19/24+o(1)}\) fits through the closed endpoint \(1-W/2=19/24\). The same argument applies to the sharply cut prime sum on Pintz’s minor arcs. The divisor, moment and large-value estimates in MPR and the small-parameter estimate of Kumchev admit effective constants for each positive loss. [Maynard, Pandey and Radziwiłł, Theorem 1.1 and §§2–4](https://arxiv.org/pdf/2608.14777) · [Kumchev, Theorem 2 and §§5–6](https://tigerweb.towson.edu/akumchev/a21.pdf)

On \(\mathfrak M(Y^b)\) write \(S=M_p+M_e+V\). These are the pole, the possible exceptional real zero, and the residual. For \(\rho=1-u+i\gamma\), the regular column has transform
\[
 B_\rho(\xi)=Y^\rho\int\omega(t)t^{\rho-1}e(Y\xi t)\,dt .
\]
Its angular coefficient for a primitive character of conductor \(d\) has absolute value \(\sqrt d/\varphi(q)\) when \(q/d\) is squarefree and coprime to \(d\), and vanishes otherwise. The pole and real columns use \(B_1\) and \(-B_{\beta_1}\). Integration by parts restricts regular heights to \(16\max(Y^\iota,1+Y|\xi|)\) with arbitrary power saving for fixed \(\iota>0\). The transform has size \(\ll Y^{1-u}(1+Y|\xi|)^{-1/2}\). After integration, numerator orthogonality and the Gram row sum \(O(L)\) give a squared norm bounded by \(Y^{1+\epsilon}\) times the sum of \(Y^{-2u}\) with conductor weights. This follows from Plancherel and two integrations by parts in the difference of ordinates. The pointwise and squared integrated induction errors are \(O(\sqrt q L^{O(1)})\) and \(O(Y^{3b-1}L^{O(1)})\). These formulas follow from the smoothed explicit formula column by column, including the nonunits and the contour remainder. All the widths below are \(<4/9\). [Wave 18, §2, including the real angular factors](../wave18_1plus1_effective_sub34/THEOREMS.md)

Test real primitive conductors \(r\le Y^{1/2}\) for a zero \(\beta_1=1-\delta\) with \(\Delta=\delta L<h\). Here \(h\) is a sufficiently small effective absolute constant for the global argument and can depend effectively on the window parameters locally. There is at most one such character and the zero is simple. Put
\[
 c=\log_Y r,\qquad g=\min(-\log_Y\Delta,c/2),\qquad
 r^*=\prod_{p\mid r,\ p\ge5}p .
\]
The classical effective bound \(\delta\gg1/(\sqrt r\log^2 r)\) gives \(\Delta^{-1}\ll Y^g L\), and \(\Delta\le Y^{-g}\). The quadratic conductor shape gives \(r/r^*\le24\). Bounded conductors can be excluded by effectively increasing \(Y\). [Thorner and Zaman, Lemmas 2.1–2.4 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4)

Write \(\kappa\) for the mean of \(\chi_1(x)\chi_1(n-x)\) conditional on both arguments being units mod \(r\). At an odd ramified prime the local factor is \(\chi_p(-1)\) for \(p\mid n\) and \(-\chi_p(-1)/(p-2)\) otherwise. The factor at 2 is a normalized Ramanujan sum with its quadratic sign. On \(r^*\mid n\) the single-character means vanish and \(\kappa\in\{-1,0,1\}\). Only \(\kappa=-1\) attenuates the height. There both \(S^2\) and \(FS\) have completed real main term \(\gg\mathfrak S(n)Y\Delta\), where
\[
 F(\alpha)=\sum_{(m,r)=1}(1+\chi_1(m))\Lambda(m)\omega(m/Y)e(m\alpha)/2 .
\]
For \(FS\) the integrand, apart from the weights, is \((1-y^{-\delta})(1-\kappa(n-y)^{-\delta})/2\). For \(S^2\) it is \(1+\kappa y^{-\delta}(n-y)^{-\delta}\). The singular series is bounded below absolutely on the even targets. The real column of \(F\) has transform proportional to \(B_1-B_{\beta_1}\), which saves \(\Delta\) at every fixed order of decay. The mixed angular coefficient vanishes on this progression. Off the progression the ordinary two single-slot contributions are \(O(r^{-1/2})\) and the real square has magnitude at most \(1/3\) of the principal main term. These statements follow by the prime-power Gauss identities and CRT. [Pintz I, Main Lemma 1 and §7](https://arxiv.org/pdf/1804.05561) · [Wave 18, §2](../wave18_1plus1_effective_sub34/THEOREMS.md)

## 2. An unrestricted coset rectangle at \(M=87/25\)

At common modulus \(q\) put \(\lambda=(1-\Re\rho)\log q\). Work in a fixed rectangle of scaled horizontal width and fixed physical height, partitioned into character cosets of bounded quotient conductor. Include multiplicities. For \(S_i=\sum_{\rho\in i}e^{-M\lambda}\) and any fixed positive lower bound \(b_0\) for the first defect, we prove for effectively large \(q\)
\[
                  \sum_i S_i^2\le1-\min(b_0,1/200).                      \tag{2}
\]
Bounds for the empty list hold directly. One may enlarge the original rectangle to include all small slots used in the argument. To avoid a height boundary in pairwise applications of the explicit formula, take its horizontal cut at least the largest defect needed below, including \((27/25)\log(1/b_0)\) if necessary. Jutila’s log-free fixed-modulus estimate bounds by a constant \(K\) the number of these shallow zeros up to height \(\log q\). Of \(K+1\) disjoint closed ordinate slabs \([T,4T]\) for \(|\gamma|\), with successively fivefold \(T\) starting above the required height, one is empty. The heights are bounded independently of \(q\). All shallow differences of ordinates from below \(T\) are then covered up to \(2T\). One can use the entire character group for determining the first defect and only afterwards restrict to the desired cosets. Nonnegativity permits enlargement of the final sum. [Jutila, (1.7)–(1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974)

For a cutoff \(l\), put
\[
 T_i(l)=\sum_{\rho\in i} e^{-M\max(\lambda,l)},\quad H_i=S_i-T_i(l),
 \quad H=\sum_iH_i,\quad T=\sum_iT_i(l).
\]
If \(H_i\le h_1\) and \(T_i(l)\le t_1\), expansion of the square gives
\[
       \sum_iS_i^2\le H\min(H,h_1)+(2H+T)t_1.                           \tag{3}
\]
In particular, one allowed slot below \(l\) gives \(H_i\le e^{-Ma}-e^{-Ml}\) when the defects in that coset are \(\ge a\).

**Clipped detector and staircase.** Use \(\phi=1/3\) throughout. At physical floor \(a\ge0\) set
\[
 B_a(v)=\frac{\phi(1-e^{-2(l+a)v})}{2(l+a)}
       +\frac{1-e^{-lv}}{l(l+a)}
       +\frac{e^{-2(l+a)v}-e^{-lv}}{(l+a)(l+2a)} .
\]
With \(x_1,y,z>0\), Zhao’s (3.4) bounds the clipped sum by
\[
 \frac{1+\tau}{x_1z}\left(\frac12+\frac{\phi+x_1}{y}\right)
 \sqrt{B_a(\phi+x_1+y)B_a(z)}\,e^{-(M-k)l},\qquad \tau=10^{-6}.        \tag{4}
\]
Here \(k=2(2\phi+3x_1+y+z)\) for an unrestricted character set and \(k=2(\phi+3x_1+y+z)\) in one coset. All witnesses satisfy \(k<M\). The larger coefficient \(2\phi\) enters \(k\) only. The same-character row in the proof uses the zero floor of the characters in the selected family. It is therefore legitimate to use its physical floor in (4).

For the count detector use \(G(v)=\int_0^2(2-t)^3(4+6t+t^2)e^{-vt}\,dt/30\), \(\psi(v)=G((v-a_0)/x)/G(-a_0/x)\), \(\xi=16\phi x/(30G(-a_0/x))\), \(D=\psi(l)-\xi\). Let \(N\) count the slots through \(l\) and \(J=\sum_{\lambda\le l}(\psi(\lambda)-\psi(l))\). For an unrestricted family use \(w=\xi\), for a coset use \(w=0\). Then
\[
 (D^2-w-\tau)N+2DJ\le1-w,\quad
 J\le\frac{1-w}{2(D+\sqrt{D^2-w-\tau})}.                              \tag{5}
\]
The first inequality is Zhao (3.24) or (3.25), respectively. The second retains the square in Pintz (8.2). With \(N'\ge N,\ J'\ge J\), its right-hand side bounds \((N'D+J')^2\) by \((1-w)N'+(w+\tau)N'^2\). At \(N'>0\) divide by \(N'\) and use \((D^2-w-\tau)N'+J'^2/N'\ge2J'\sqrt{D^2-w-\tau}\). The bounded-quotient version follows before dropping the same square, by the bounded off-diagonal estimate in the proof of Pintz’s Theorem I. In (5) we use the absolute floor \(a_0\) for every unrestricted count or head, including when removing early cosets from the head. In one coset all quotient characters have bounded conductor, hence are zero-free at these heights and fixed defects for effectively large \(q\). Its own physical floor is sufficient for the same-character terms. The certificate checks the respective positivity conditions, \(x\ge4a_0/5\), and all denominators. [Zhao, Lemmas 2.2–2.4, 3.1 and 3.3](https://arxiv.org/pdf/2511.05631v2) · [Pintz II, §§7–8](https://arxiv.org/pdf/1804.09084v2)

For \(b_0'=l<b_1<\cdots<b_m\) use integers \(n_j\ge N(b_j)\). Each individual slot increases its clipped weight by at most \(e^{-M b_{j-1}}-e^{-M b_j}\) on a layer, and a slot above \(b_j\) pays zero. Consequently
\[
 T(l)\le T(b_m)+\sum_{j=1}^m n_j(e^{-M b_{j-1}}-e^{-M b_j}).           \tag{6}
\]
Apply (6) both globally and in a coset. Globally \(n_j\) comes from (5) with \(w=\xi\), from (4) divided by \(e^{-M b_j}\), or from a known slot cap. In a coset use (5) with \(w=0\) or the known cap. Round count bounds down before multiplication. Take the smaller of the direct global bound (4) and (6).

**Head estimate.** For \(U(v)=e^{-Mv}-e^{-Ml}\), threshold \(s<l\) and \(\ell=U(s)/(\psi(s)-\psi(l))\), the certificate checks \(2/x<M\). The logarithmic decay rate of \(-\psi'(v)\) is a weighted mean of numbers in \([0,2/x]\). Thus \(U\) is convex as a function of \(\psi\). The chord up to \(\psi(s)\) bounds \(U\) above. On \([\psi(s),\psi(a)]\), the excess over the extended chord is bounded by its larger endpoint value. If at most \(m\) slots have \(\lambda<s\), this gives
\[
 H\le \ell J+
       m\max\{0,U(a)-\ell(\psi(a)-\psi(l))\}.                            \tag{7}
\]
For \(N\ge n\) use the smaller of the two bounds in (5), retaining \(n(D^2-w-\tau)\) in the first. For \(N<n\) use \(\min(n-1,m)U(a)+(n-1-m)_+ U(s)\). Take the larger outcome. When treating the high cosets only, use (5) on the full global list. A known first slot at most the row upper endpoint \(a_+\) already spends at least \(\psi(a_+)-\psi(l)\), which can be deducted from the available \(J\). The small-count alternative is valid whether \(N\) counts the full list or the requested subset.

The global one-slot cuts through \(3.08,1.58,1.29,1.18\) apply at first defects at most \(.10,.30,.40,.44\), respectively. The two-slot cuts through \(.92,.85,.74\) apply at \(.60,.64,.68\), and the cut at \(.702\) is unconditional. Split rows remove every coset containing a slot below the indicated threshold. If two slots occupy the same coset, charge one whole coset bound \(L_2^2\). If they occupy different cosets, charge \(2L_1^2\). Here \(L_j\) is the full coset mass bound for at most \(j\) such slots. With one allowed slot charge \(L_1^2\). Apply (3) to the remaining cosets. This accounting avoids charging two large heads to one coset. [Pintz II, Theorems E–G](https://arxiv.org/pdf/1804.09084v2) · [Zhao, Lemma 2.4](https://arxiv.org/pdf/2511.05631v2)

The cutoff \(l\) is the whole-family or high-family cutoff. A split is labeled by the threshold for removing early cosets. The last column is the upper ceiling of the computed bound in millionths. The certificate gives all 32 profiles, the individual head scales, six to eight global cuts, eight coset cuts, all integer counts, and the terminal detector triples. [Machine-readable rows and witnesses](results.json)

|First defect|Cutoff \(l\)|Split at|Upper bound in millionths|
|---|---:|---:|---:|
|[.010,.025]|3.07| |950848|
|[.025,.050]|3.07| |857213|
|[.050,.100]|3.07| |721120|
|[.100,.150]|1.57| |942975|
|[.150,.200]|1.57| |770548|
|[.200,.250]|1.57| |639307|
|[.250,.300]|1.57| |544335|
|[.300,.350]|1.29|1.29|653991|
|[.350,.400]|1.28| |966282|
|[.400,.440]|1.21|1.18|802972|
|[.440,.460]|1.27|.92|961816|
|[.460,.500]|1.24|.92|987025|
|[.500,.540]|1.24|.92|948247|
|[.540,.600]|1.27|.92|860157|
|[.600,.620]|1.30|.85|835971|
|[.620,.640]|1.30|.85|825069|
|[.640,.680]|1.30| |859507|
|[.680,\(\infty\))|1.33| |781420|

The global staircase improves 16 of the 18 direct bounds. In the maximizing row the eight global cuts go from \(1.241\) to \(1.248\) in steps of \(0.001\). Their certified integer counts are \(114,116,118,121,123,126,128,131\). The global clipped bound drops from \(6.471891\) to \(6.466766\), rounded up. Row subdivision and the distribution of the head between cosets are essential at this value of \(M\).

For \(b_0\le t=\lambda_1\le .01\), Pintz’s Theorem G excludes all other slots below \(l_t=(27/25)\log(1/t)>3.9\) once its triple-log cap exceeds \((27/25)\log(1/b_0)\). Apply the undamped detector at 3.9 with \(a=0,(x_1,y,z)=(.035,.085,.050)\). Its coefficient is \(<110\). For the other slots multiply by \(e^{-(M-k)l_t}\). The exponent \((27/25)(M-k)\) exceeds one globally and two in a coset. Their total mass is at most \(110t\), and at most \(110t^2\) per coset. Isolate the simple first zero and bound the remaining squared mass by total times maximum. This gives \(e^{-2Mt}+220t^2+12100t^3\). This convex function equals one at zero and is less than \(1-.01\) at \(.01\). Its chord proves the bound \(1-t\). Together with the table this proves (2). [Exact verifier](effective_sub0723_lab.py)

## 3. The constant-height contribution and the effective real gap

Use Pintz I, Theorem 1 with \(X'=2Y,\ P_0=Y^W\). The selected \(P\) satisfies \(P\gg P_0(X')^{-\epsilon'}\), where \(\epsilon'>0\) is freely small and \(P_0<(X')^{4/9-\epsilon'}\). Pintz’s major-arc formula has relative error \(O_{\epsilon'}(e^{-c_{\epsilon'}H_0})+O(\log T_0/\sqrt{T_0})+o(1)\) at fixed cutoffs. Write \(D_0=\operatorname{lcm}(1,\ldots,\lfloor T_0\rfloor)\). The conductor of every retained slot divides \(D_0n\). The candidate list has effectively bounded length by log-free density up to the chosen cutoffs. For any desired \(0<\eta\le 1/M\) discard the multiples of \(D/(D,D_0)\) for every conductor-subset lcm \(D>(X')^\eta\). There are an effectively bounded number of periods and each is \(\gg_{T_0}Y^\eta\). Their total contribution in any interval of length \(H\) is \(O(HY^{-\eta}+1)\).

On the remaining targets the lcm \(D\le (X')^\eta\) divides \(q=D\lfloor (X')^\eta/D\rfloor\), with \((X')^\eta/2\le q\le(X')^\eta\). In the absence of a tested real zero the effective fixed-height zero-free region gives every defect at this common modulus a positive lower bound \(b_0\). For example, take the smaller of a sufficiently small absolute zero-free constant and \(h\eta/2\). For fixed height the nonreal region has an absolute coefficient once \(q\) is large. One can therefore fix \(b_0\) before enlarging the cutoffs to make both errors smaller than the gap in (2). Pole/regular pairings of bounded conductor disappear at large \(Y\). Among retained regular pairs, the product character has conductor dividing \(D_0\), so the quotient cosets pair with conjugate cosets. The absolute angular factor is bounded by the singular series. The beta integral is bounded by the integral for the real parts, which is \(1+o(1)\) in the fixed rectangle. Since \(n\ge X'/4\), replacing \(n^{-u}\) by \((X')^{-u}\) incurs \(1+o(1)\). The inequality \(M\log q\le\log X'\) pays each zero weight. Cauchy and (2) leave a positive absolute fraction of \(\mathfrak S(n)n\), also at \(M\eta=1\). [Pintz I, Theorem 1, (1.20)–(1.22) and §7](https://arxiv.org/pdf/1804.05561) · [Wave 18, §3](../wave18_1plus1_effective_sub34/THEOREMS.md)

If the test does find a zero, first fix close-case cutoffs to give small absolute errors, then decrease \(h\) to expel all other zeros in that fixed rectangle by effective repulsion. On the constant-height targets in §1 the real terms leave height \(\gg\mathfrak S(n)Y\). One may discard \(r^*\mid n\) when \(r>Y^\eta\). On either constant-height branch, (1), Parseval and Bessel bound all exceptions from the complement of the selected arcs by \(O_\epsilon(Y^{1-W+\epsilon})\), after choosing \(\epsilon'\) sufficiently small. Indeed the fourth moment there is bounded by \(\sup |S|^2\int|S|^2\ll_\epsilon Y^{3-W+\epsilon}\). This is an absolute count and applies unchanged to a subinterval.

For Theorem 3, Banks gives \((1-\beta)\log r\ge3/1000\) for all real zeros of primitive real characters of conductor \(r\ge10^{10}\). Within the test, \(\log r\le L/2\), so \(\Delta\ge3/500\). For \(r<10^{10}\) the effective class-number bound above an absolute fixed conductor gives a positive numerical lower bound for \(\delta\) on this finite range. The finitely many smaller conductors can equivalently be handled by effective evaluation near \(1\), using \(L(1,\chi)\ne0\) and periodic-tail bounds. Fix \(h<1/1000\) and increase \(Y\) effectively. This excludes every tested zero. The large-conductor assertion alone suffices, including if one does not use the finite computation quoted by Banks. Taking \(\eta=25/87\) proves the interval estimate of Theorem 3, using \(Y=2X\). Since \(W>\eta\), a fixed positive loss in the Fourier count fits \(Y^{1-\eta}\) globally. Summing dyadic blocks gives the stated \(62/87\) power. [Banks, Theorem 1.1, proof in §7](https://arxiv.org/pdf/2610.15483v1)

The rest of the argument proves Theorems 1 and 2 using an admissible exceptional character. Write \(R=5/18,\ G=1/20\). Use \(\eta=R\) globally and the smaller local cutoff \(C\) of §7 in a window. We have \(MR=29/30\) and \(W=3R/2\).

## 4. Density inputs and the ordinary close case

For a fixed modulus with \(qT\ll Y^{b+O(\iota)}\), the shallow, middle and total zero counts through defect \(u\) cost the exponents \(2bu,A_fbu,b\), up to the appropriate small losses. The shallow estimate is log-free for \(u\le1/5\). For the middle estimate Chen–Gupta–Li’s unrestricted fixed-modulus bound is
\[
   (qT)^{o(1)}\{q^{7u/3}T^{2u}+(qT)^{30u/13}\}.
\]
It gives \(A_f=7/3\) uniformly. In the **family of conductors divisible by \(m\)** we retain Huxley’s \((Q^2T/m)^{Au+\epsilon}\) with \(A=12/5\). For shallow scalar sums we use Pintz’s log-free estimate with conductor bound \(D_1\), pairwise quotient bound \(D_2\), and height \(T\), namely
\[
 [D_1^{1/(1-2u)}D_2^{1/((1-2u)(1-4u))}T^{2/(1-4u)}]^{(3/4+\epsilon)u}.
\]
Spacing a repeated character’s ordinates in boxes costs \(O(1+u\log(2QT))\), absorbed by a slope loss. In particular a slope in a logarithmic conductor bin at level \(Y^b\) is at most \(bJ(u)\), where \(J(u)=3(3-4u)/(4(1-2u)(1-4u))\). The height choice is \(T_d\ll\max(Y^\iota,Y^b/d)\). The integral over squared columns also has the shallow slope \(4b\) by Jutila. [Chen, Gupta and Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296) · [Huxley, (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf) · [Pintz, Theorem 1 and §3](https://arxiv.org/pdf/1804.05552)

We use two effective repulsion inequalities. At \(d_\psi T\ll Y^{b+O(\iota)}\), \(c\le C\), Pintz’s Theorem 4 charges \(\Delta^{-1}\ll Y^{(K(C,b)+O(\iota+\epsilon))u/(1-6u)}\) for regular \(u<1/7\) away from the upper endpoint, with \(K(C,b)=3(3C+2b)/8\). This is the published \(3/8\) conductor-product theorem. In a bin with fixed real ramification and coprime conductor part \(Y^t\), it gives the smaller coefficient \(9c/8+3t/4+O(\iota)\) at low heights. Also, if \([r,d_\psi]T\ll Y^{v_0+O(\iota)}\), \(g\ge G'>0\), every regular zero with \(u<1/2\) satisfies
\[
                 u\ge g/(2v_0+2g)-O_{G'}(\iota)-o_{G'}(1).              \tag{8}
\]
Indeed take the actual \(\delta\) in the BGTZ proof, (5.2)–(5.3), at the common modulus \(q_0=[r,d_\psi]\). Its auxiliary number is \(q_0^2 T\delta^{-2}\exp(O((\log q_0)^{3/4}))\log^{O(1)}(2q_0)\) times an effective constant. The repulsion numerator is \(\log(1/(16\delta\log N))\ge gL-O(1)\), and \((\log N)/L\le2v_0+2g+O(\iota)+o(1)\). Lift both characters by Euler factors, which have no zeros with positive real part. Both estimates allow the regular zeros of the principal and exceptional characters, excluding just the exceptional zero. [Pintz, Theorem 4](https://arxiv.org/pdf/1804.05552) · [Benli, Goel, Twiss and Zaman, Proposition 2.3, Theorem 2.7 and (5.2)–(5.3)](https://arxiv.org/pdf/2410.06082) · [Wave 18, §1](../wave18_1plus1_effective_sub34/THEOREMS.md)

On \(r^*\mid n,\ \kappa=-1,\ c\le R,\ g\le G\) retain \(M_p^2\) through \(w_2=.38\), the real pairings with \(M_e\) through \(e=.33\), \(V^2,2M_pV\) as scalar terms through \(w=.285\), and \(2M_eV\) as a scalar term through \(e\). The real completion errors are \(O_\epsilon(Y^{1+\epsilon}(r,n)Y^{-e})\), with the conductor absent for the pole square. They fit since \(e>R+G\). The scalar estimates use \(U=1-\tau,\ \nu=1+2\tau,\ t_0=.001\).

For the Gram norm of \(V\) the three inequalities
\[
 4w+\nu(K(R,w)+6G)<2U,\quad 2Aw+5\nu G<2U,\quad 2w+\nu G<1
\]
sum \(Y^{-2u}\) times the appropriate zero counts after paying \(\Delta^{-\nu}\). Below \(1/5\) use the smaller of \(K/(1-6u)\) and \(G/u\), with crossover \(G/(K+6G)<1/7\). For \(u>t_0\) there is an additional fixed power saving. Cross terms with this portion fit by Cauchy. For the remaining pair use the absolute completed angular weight \(\ll\mathfrak S(n)\). The single-slot test \(wJ(u)+\nu K(R,w)/(2(1-6u))<U\) holds on \([0,t_0]\). Log-free partial summation with this strict slope reserve gives \(\sum_{u\le t_0}Y^{-u}\ll\Delta^{\nu/2}\). These estimates bound the scalar quadratic cost by \(O(\mathfrak S(n)Y\Delta^\nu)\).

For scalar linear terms paired with \(h_1=1,r\), set \(b'=d/(d,h_1)\) and \(t=\log_Y b'\). The real transform restricts heights to \(Y^{O(\iota)}\). A fixed ramified part has zero conductor \(\ll Y^{R+t+O(\iota)}\), quotient conductor \(\ll Y^{2t+O(\iota)}\), and absolute angular cost \(\ll\mathfrak S(n)\min(1,Y^\epsilon/b')\) up to a fixed constant. At \(u\le t_0,\ t\le .01\) use the first bound. The sufficient inequality is
\[
 \tfrac34\left(\frac{R+.01}{1-2t_0}+
 \frac{.02}{(1-2t_0)(1-4t_0)}\right)
 +\frac{\nu(9R/8+.0075)}{1-6t_0}<U .
\]
At \(t>.01\) the conductor saving exceeds \(4et_0+\nu K(R,e)t_0/(1-6t_0)\). For \(u\ge t_0\) put \(x=G/(9R/8+6G),\ z=.152,\ m=1/3\). The six remaining tests are
\[
\begin{array}{c|l}
 [t_0,x]&3R/(4(1-2u))+9\nu R/(8(1-6u))<U,\quad uJ(u)+3\nu u/(4(1-6u))<1\\
 [x,z]&3R/(4(1-2u))+\nu G/u<U,\quad uJ(u)<1\\
 [z,m]&Ae/(2-Au)+\nu G/u<U\\
 [m,1/2]&Ae+\nu G/u<U .
\end{array}                                                            \tag{9}
\]
The first two rows balance the slope from the \(b'\) conductor against its reciprocal angular weight. In the third the weighted count exponent is at most \(\min(t,A(e+t)u-t)\le Aeu/(2-Au)\). In the fourth sum the fixed-modulus bound over conductors with weights \(1/b'\). At \(u>1/2\) use \(e+\nu G<1/2\). Induction fits since \(3e/2+\nu G<1\). Thus the scalar linear terms also cost \(O(\mathfrak S(n)Y\Delta^\nu)\). Choose \(h\) small enough to absorb them. Strict polynomial tests in (9) and all subsequent strips are verified on their full closed intervals as described in §8. [Wave 18, §4, derivation of the scalar transfer](../wave18_1plus1_effective_sub34/THEOREMS.md) · [Ordinary margins and Bernstein coefficients](results.json)

On the consecutive annuli starting at .285 the pairs (upper exponent \(b\), gap power \(\ell\)) are
\[
 (.29,.48),\ (.30,.46),\ (.315,.41),\ (.33,.35),\
 (.345,.30),\ (.36,.24),\ (.375,.15),\ (.38,.08).
\]
With preceding endpoint \(a\), the three bounds \(2b+\ell(K(R,b)+6G)<U,\ Ab+5\ell G<U,\ b+\ell G<1/2\) give \(\sup|V|\ll_\epsilon Y^{1-a/2+\epsilon}\Delta^\ell\). The doubled tests give \(\int|V|^2\ll_\epsilon Y^{1+\epsilon}\Delta^{2\ell}\). The savings against the attenuated height for \(V^2,M_pV\) are \(a-(2-4\ell)G,\ 2a-(2-2\ell)G\), both \(>R\). Beyond \(P_e=Y^e\) the fourth moment of \(M_e\) is \(\ll_\epsilon Y^{3+\epsilon}r/P_e^2\), by summing the rapidly decaying real transform over \(q=rm\). Thus \(2e-c-2g>R\) suffices, and the cross with \(V\) follows by Hölder. From .38 through \(W\) and on the exterior use (1) directly, with saving at least \(.38-2G>R\). This accounts for the entire \(S^2\) integral.

## 5. The deep close case through \(5/12\)

Assume \(G\le g\le c/2,\ 2G\le c\le R\). The split-prime polynomial satisfies
\[
                 \int_0^1 |F|^2\ll Y\Delta L^{O(1)}.                    \tag{10}
\]
Indeed the nonnegative convolution \(1*\chi_1\) is 2 on split primes. Splitting the divisor sum at \(\sqrt{Yr}\) gives \(\sum_{m\le Y}(1*\chi_1)(m)=Y L(1,\chi_1)+O(\sqrt{Yr})\) by periodic cancellation. Partial summation of \(L'\) between \(\beta_1\) and 1 gives \(L(1,\chi_1)\ll\delta\log^2(2r)\). The square-root and proper-power errors fit since \(c+2g\le2R<1\). Parseval proves (10).

Decompose \(FS=FV+FM_p+FM_e\) on the major arcs. On arcs with \(k=(q,r^*)\), set \(j=\log_Y k,\ s=c-j\). For the core take \(b=B(c)-s,\ B(c)=.29+c/5\). For a regular character of conductor \(d\) put \(m=(k,d)\). Its integrated weight is
\[
    \sum_{[k,d]\mid q,\ q\le Y^b}d/\varphi(q)\ll_\epsilon Y^\epsilon m/k ,
\]
and use \(T_{d,k}=16\max(Y^\iota,Y^b/[k,d])\). Then \([r,d]T_{d,k}\ll Y^{b+s+O(\iota)}\). In a narrow bin for \(d\), the divisible-conductor count weighted by \(m/k\) costs \(Y^{2Abu+O(\iota+\epsilon)}m^{1-Au}/k\). Sum the divisors \(m\) and use \(m\le k\) up to \(u=1/A\). The total weighted count is \(\ll Y^{2b-j+O(\iota+\epsilon)}\), since each eligible \(d\) has \(\varphi(d)T_{d,k}\ll Y^{b+O(\iota)}\) and there are \(O(Y^b/m)\) multiples of \(m\). Consequently \(Y^{Afu+O(\iota+\epsilon)}\), \(f=2b-j\), is available throughout \(u\le1/2\).

By (8) and summation of the squared zero weights, the tests for \(\int_{\mathrm{core}}|V|^2\ll Y^{1-\zeta}\Delta\) are
\[
             Af+2(b+s)+2g<2,\qquad f+g<1,\qquad 3b+g<2 .
\]
The last test pays the induction error. Substitute \(s=0,\ g=c/2\) for the worst values and check the two endpoints \(c=2G,R\). The inequalities are uniformly strict. Cauchy with (10) absorbs all the core \(FV\) coefficients at height \(Y\Delta\). The number of divisor sectors is \(Y^{o(1)}\).

**Projection with overlapping images.** For a band of denominators \(D\le q<2D\) at level \(Q\le Y^b\), let \(J_k\) comprise the arcs in that band with fixed \(k\). Under the map \(\alpha\mapsto r^*\alpha\bmod1\) their reduced image centers have denominators \(q/k\); distinct centers have circular spacing at least \(k^2/(4D^2)\). Equal image centers have equal \(q\) and at most \(k\) original numerators. At a given image point the admissible centers lie in an interval of length \(2r^*Q/(DY)\). An individual source arc has length \(<1/r^*\) since \(c+b<1\). The separated-point count, also on intervals wrapping around zero, therefore bounds the number of preimages in \(J_k\) by
\[
 k\left(1+\frac{8r^*QD}{Yk^2}\right).
\]
For any \(A_k\) supported there, apply Cauchy to \(r^{*-1}\sum_{l\bmod r^*}A_k(\alpha+l/r^*)\) and then Parseval. This proves
\[
 \sum_{r^*\mid n}|\widehat A_k(n)|^2
 \ll \left(\frac{k}{r^*}+\frac{QD}{Yk}\right)\int|A_k|^2
 \ll (Y^{-s}+Y^{-(1-2b+j)})\int|A_k|^2 .                              \tag{11}
\]
In particular the proof continues to hold when \(r^*Q^2>Y\). The dyadic denominator bins and the \(k\) divisors cost \(Y^\epsilon\) when the contributions are reunited.

Above each individual core use consecutive annuli \([a,b]\) of exponent length at most \(\mu=.001\), ending exactly at \(W\). Angular and transform bounds supply \(Y^{-a/2+\epsilon}\) because \(q(1+Y|\xi|)\gg Y^a\). The fixed-modulus zero counts and the common modulus \([r,d]T\ll Y^{b+s+O(\iota)}\) give
\[
 |V|\ll_\epsilon Y^{1-a/2-\min\{(1-2b)g/[2(b+s+g)],\ (1-A_fb)/5,\ 1/2-b\}+\epsilon}.
                                                                            \tag{12}
\]
The three savings sum the shallow, middle and total lists, respectively. The pointwise induction error \(\sqrt q L^{O(1)}\) separately fits the squared budget since \(1-W/2-3R/4>0\). The width and the small losses may be chosen in that order.

For the term \(Y^{-s}\) in (11), (10)–(12) require each of the three savings in (12), doubled and added to \(x=a+s\), to exceed \(R+g\). If \(x\le R+g\), a sufficient condition for the first is
\[
       (x-R-g)2(x+\mu+g)+2(1-2(x+\mu))g>0.                              \tag{13}
\]
Here \(b+s\le x+\mu\). The derivative in \(x\) is \(4x+2\mu-2R-4g>0\). At \(x=B(c)\) the expression is concave in \(g\). Both endpoint polynomials \(g=G,c/2\) have positive Bernstein coefficients on \([2G,R]\). For \(x>R+g\) the shallow term is already strictly positive. The middle term gives at least \(2/5+x/15-14\mu/15>3R/2\) by \(x\ge .29\). The total term gives \(x+1-2b\ge1-W-\mu>3R/2\). For the second term of (11), \(a+1-2b+j\ge1-W-\mu>3R/2\) covers all three contributions directly. This proves the required annular bound all the way to \(W\). In particular, replacing \(A_f\) by \(12/5\) on the entire upper sector without further changes would fail the uniform bulk test near \(a=b=.36\). [Folded and crowded-sector polynomial certificates](../../lean/Sub723EffectiveGoldbach1Plus1/Sub723EffectiveGoldbach1Plus1/Schedule.lean) · [Point-spacing and projection arithmetic](../../lean/Sub723EffectiveGoldbach1Plus1/Sub723EffectiveGoldbach1Plus1/Overlap.lean)

**Linear terms on the progression.** Retain \(FM_h\) to exponent \(a_p=.21\) for \(h=1\) and \(a_e=\min(.35,c+.21)\) for \(h=r\), writing \(c_h=0,c\) respectively. The tails save \(2a_h-c_h-g>R\) by rapid decay and (10). Completing the real pair \(M_FM_h\) costs \(O_\epsilon(Y^{1+\epsilon}\Delta(Y^{-a_p}+rY^{-a_e}))\). This follows by summing \(c_m(n)/\varphi(m)^2\) over the extra squarefree coprime modulus, using \(\min(1,q/P_h)\) for the missing width. The residual induction error \(O_\epsilon(Y^{3a_h/2+\epsilon})\) is negligible. It remains to estimate \((F-M_F)M_h\).

Fix one of at most 24 classes mod \(r\) contained in \(r^*\mid n\). For angular conductor \(d=k'b'\), \(k'=(d,r)\), the common inducing modulus has shape \([h,d]m\), \(m\) squarefree and coprime to \([h,d]\). The numerator sum makes the local character at \(p\mid r^*\) principal for the pole pairing or equal to \(\chi_{1,p}\) for the real pairing. This leaves boundedly many ramified choices. The part \(b'\) is squarefree, prime to \(r\), and at most \(Y^{.21}\). At \(p\mid b'\) two Gauss transformations give \(p/(p-1)^2\) times a primitive character of \(n\). The factor at \(m\) is \(c_m(n)/\varphi(m)^2\). Hence the magnitude of the \(b'\)-weight is \(\ll_\epsilon Y^\epsilon/b'\) and the residual dependence on \(n\) is through a primitive character mod \(b'\). Its zero character can be the original angular character or its twist by \(\chi_1\). Both have common modulus with \(\chi_1\) dividing \(rb'\), and distinct characters in a fixed ramified and twisted family remain distinct. The transform of the real slot restricts \(|Y\xi|,|\gamma|\) to \(Y^{O(\iota)}\). [Wave 18, §6, angular identity and dual-sieve derivation](../wave18_1plus1_effective_sub34/THEOREMS.md)

Put \(t=\log_Y b',\ t_*=.015,\ v=g+(R-c)/2+10^{-6},\ D_t=2(c+t+g)\), \(\alpha_0=25/24,\ \beta_0=23/4\). For \(t\le t_*\), (8) excludes zeros through \(v\) by \(g-vD_{t_*}>0\). For \(t\ge t_*\) the restricted shallow count has exponent at most \((\alpha_0 c+\beta_0 t)u\) for \(u\le v\). Indeed the conductor and quotient are \(\ll Y^{c+t+O(\iota)},Y^{2t+O(\iota)}\), and \(\alpha_0,\beta_0\) exceed the two slope coefficients at \(v_{\max}=R/2+10^{-6}<1/5\). The damping \(2-\alpha_0c-\beta_0t\) is positive. With the **squared** conductor weight the required inequality is
\[
 B(t)=(2t-2v)D_t+(2-\alpha_0c-\beta_0t)g>0.                            \tag{14}
\]
Both \(g-vD_{t_*}\) and \(B(t_*)-.001\) are concave in \(g\). For \(g=G,c/2\) the Bernstein coefficients are positive between consecutive knots \(.10,.13,.15,.17,.20,R\). Also \(B(t)-B(t_*)=B'(t_*)(t-t_*)+4(t-t_*)^2\), with \(B'(t_*)=4c+(4-\beta_0)g-4v+8t_*>-1/8\). The maximum possible loss is \(1/1024<.001\). This proves (14).

For fixed \(m,\xi\), the total squared coefficient cost is \(\ll_\epsilon Y^{2-2v+\epsilon}\). For \(u\le v\) this is (14) with depth (8), by partial summation. For \(u>v\) sum \(\varphi(b')/b'^2\ll\log(2Y)\) cumulatively. Cauchy within an individual character costs \(Y^{O(\iota)}L\) for the number of low-ordinate zeros. Write \(n=r^*j'\), freeze its ramified class, and extend the \(j'\)-norm to the full interval of length \(N\ll Y/r+1\). A Gauss expansion of the primitive characters has coefficient square sum at most the corresponding character square sum. Its reduced frequencies at \(b'\le B_0=Y^{.21}\) have spacing \(B_0^{-2}\). The interval Gram matrix has row-sum \(O(N+B_0^2\log(2B_0))\), by the harmonic bound for a geometric progression. Thus it costs \(O(Y/r)\), since \(2(.21)<1-R\). Both arc masks are independent of \(n\). Minkowski in \(m,\xi\) costs \(\sum_{m\le Y}1/\varphi(m)\ll L\) and the bounded \(L^1\)-norm of the real transform. Dividing by the squared height leaves
\[
               \ll_\epsilon Y^{1-c+2g-2v+\epsilon}
                         =Y^{1-R-2\cdot10^{-6}+\epsilon}.                \tag{15}
\]

On the exterior of \(\mathfrak M(Y^W)\), (1), (10) and Bessel give \(O_\epsilon(Y^{1-W+g+\epsilon})\) exceptions. Since \(g\le R/2\) and \(W=3R/2\), this is \(O_\epsilon(Y^{1-R+\epsilon})\). The core, annuli and linear estimates have strictly positive margins at \(R=5/18\). Equations (2)–(15) prove Theorem 1 after dyadic summation. For the fixed exponent one may use the smaller discard threshold \(r_0=4999/18000\) in §3 and hence \(g\le r_0/2\) on the remaining progression. The exterior reserve \(W-3r_0/2=1/12000\) absorbs a fixed positive loss and gives the log-free exponent \(1-r_0\).

## 6. The \(13/18\) barrier with a surviving real zero

At a general proposed saving \(r_0\), the exterior argument can pay at most \(w-g\), where \(w\le 5/12\) in (1). The class-number floor permits \(c\uparrow r_0,\ g=c/2\). A positive uniform reserve therefore requires \(3r_0/2<5/12\). At \(r_0=7/25\) the deficit is exactly \(1/300\). Discarding conductors at the endpoint of the range leaves the same limiting obstruction.

Separating \(q\) and \(1+Y|\xi|\) does improve individual sectors. For instance the \(30/13\) height term in Chen–Gupta–Li is usable where height dominates, and Kumchev supplies a term \(Y^{11/20}B^{1/2}\) in his intermediate-denominator range. Neither covers the generic modulus \(q\asymp Y^{1/2}\) at bounded height with a stronger uniform power. At prime \(q\), bounded \(T\), and \(\sigma=5/7\), the unrestricted \(7/3\) fixed-modulus density exponent is \(2/3\) in \(q\). The classical \(3(1-\sigma)/(2-\sigma)\) gives the same value. In the divisor-optimized CGL bound the only divisors are \(1,q\). At \(q_1=q\) its first term also gives \(2/3\), and at \(q_1=1\) the second term of its first inequality is larger. An absolute sum of zero columns at this depth allows the exponent \(1-2/7-1/4+1/3=67/84>19/24\). The depth estimates used here do not exclude \(u=2/7\) there. This test explains why an improvement confined to small \(q\) and large height leaves an exterior sector uncovered. [Chen–Gupta–Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296) · [MPR, Theorem 1.1 and its comparison with Kumchev](https://arxiv.org/pdf/2608.14777)

The split-prime bound (10) has already saved one entire power of \(\Delta\) in the squared norm. The exponents of (1), (10) and ordinary Parseval alone permit functions with common support of measure \(Y^{W-1}\) and heights \(Y^{1-W/2}\), \(Y^{1-W/2-g/2}\) for \(S,F\), respectively. They have squared norms \(Y,Y^{1-g}\); the squared product divided by \(Y^{2-2g}\) has exponent \(1-W+g\). Even \(|F|\ll Y\Delta L^{O(1)}\) is consistent with these heights when \(g\le W\). This is a sharpness test for those norm inequalities. Further cancellation for actual primes would require an additional input. Theorem 3 bypasses the obstruction by ruling out the corner itself.

## 7. Short intervals while allowing an exceptional zero

Fix \(d,\theta\) as in Theorem 2. Choose \(C\) so that
\[
             d<C<2/25,\qquad 7/12+C/2<\theta-d.                         \tag{16}
\]
These strict inequalities are possible exactly in the range stated there. Work at \(Y=2X\) on the given window. Use §3 for the constant-height classes and for \(r>Y^C\). On the remaining class \(c\le C\) write \(w=W-C/4,\ U_C=1-\tau C,\ \nu_C=1+2\tau C\).

First treat \(g\le C/8\) with \(S^2\). Use the same cutoff \(w\) for all scalar real and regular pairings. Beyond it the cost is \(O_\epsilon(Y^{1-w+2g+\epsilon})\), at most \(O_\epsilon(Y^{7/12+C/2+\epsilon})\). The same shallow Gram estimates below also serve the deep case. For defects \(u\le1/5\) combine the two integrated slopes \(bJ(u)\) and \(4b\). One can drop the weight \(m/k\le1\) in the folded calculation and sum all conductors using \(T_d\). The inverse gap costs at most the smaller of the repulsion slope and \(C/(2u)\). For uniformity in the next three tests let \(C_*=2/25,\ U_*=1-\tau C_*,\ \nu_*=1+2\tau C_*\).

* On \(0\le u\le .06\), use \(WJ(u)+\nu_*K(C_*,W)/(1-6u)<2U_*\).
* On \(.06\le u\le .0975\), use \((W-C/4)J(u)+\nu_* C/(2u)<2U_*\). The worst case is \(C_*\) since \(uJ(u)/4<\nu_*/2\).
* On \(.0975\le u\le .2\), use \(4(W-C/4)+\nu_*C/(2u)<2U_*\), first at \(u=.0975\), then at \(C=0,C_*\).

The cleared first two tests are cubic with positive Bernstein coefficients. In the ordinary bulk the inequality \(2Aw+5\nu_C C/8<2U_C\) is strict for each \(C>0\), by \(A/2>5\nu_*/8+2\tau\). The total-count and induction tests are \(2w+\nu_*C/2<1,\ 3W/2+\nu_*C/2<1\). These give the required strict Gram damping for \(u>t_0\).

For the scalar heads, mark a target if it is divisible by a divisor exceeding \(Y^{.09}\) of a shallow regular conductor \(d'>Y^{.15}\). The number of candidate divisors is \(O(Y^{.002})\) since \(4Wt_0<.002\) leaves room for the divisor and height losses. The count on the actual window is \(O(Y^{.002}(HY^{-.09}+1))\). Off this union \((n,d')\le Y^{.09}\), so a pairing with this slot saves \(Y^{-(.15-.09)/2+\epsilon}\) by Pintz’s angular coefficient. This pays for two lists and the gap, since \((.15-.09)/2>2(.002)+\nu_* C_*/8\). For the smaller conductors put \(a_0=.15,\ D(u)=(1-2u)(1-4u)\). At \(u=t_0\) the single-slot pair and linear slopes are bounded by
\[
 \tfrac34[3a_0/D(u)+2(W-a_0)/(1-4u)]
       +\nu_*K(C_*,W)/(2(1-6u)),\quad
 9a_0/(4D(u))+\nu_*K(C_*,W)/(1-6u).
\]
Both are below \(U_*\), and the bounds increase with \(u\). For the deeper linear terms use (9) with \(C,C/8,w,U_C,\nu_C\) in place of \(R,G,e,U,\nu\). The crossover is \(1/15\). The first four tests are worst at \(C_*\). On \([.152,1/3]\) even replacing \(Aw\) by 1 suffices at \(C_*\). On \([1/3,1/2]\) use \(1-Aw=AC/4>3\nu_CC/8+\tau C\). Above the half line \(w+\nu_CC/8<1/2\). This bounds all the scalar terms by \(O(\mathfrak S(n)Y\Delta^{\nu_C})\) outside the marked progressions. The completion errors fit since \(w>3C/2\). The marking cost is \(O(HY^{-d})\) by (16). [Pintz I, (1.21)–(1.22) and Main Lemma 1](https://arxiv.org/pdf/1804.05561) · [Wave 18, §7, local conductor marking](../wave18_1plus1_effective_sub34/THEOREMS.md)

Now assume \(C/8\le g\le c/2,\ c\le C\). Use \(FS\), the same sectors \(k,j,s\) as in §5 and cores \(b=w-s\). The projection images separate through \(W\) because \(c+2W<1\). The core is above its allowed divisor \(k\) since \(w>c\). The shallow integrated tests above pay \(\nu_C g\) and give a strict slope margin. For fixed \(C\) the minimum regular depth is positive by effective repulsion, so the shallow part also gains a power. In the bulk \(f=2W-C/2-c-s\), and
\[
      2-Af-5g\ge AC/2-(5/2-A)c>0 .
\]
At \(u>1/2\) one has \(f+g<1\). The core thus gives \(\int|V|^2\ll Y^{1-\zeta_C}\Delta\) and every \(FV\) coefficient fits by (10).

Partition \(b\) from this core to \(W\) with mesh \(C/100\). In (12) the shallow denominator may be replaced by \(D=K(C,W)+3C\), by Pintz’s Theorem 4 with \(g\le C/2\). In detail \(u\ge g/(K(C,W)+6g)-o(1)\) in the shallow range unless already \(u\ge1/7\), and \(g/D<1/7\). With \(x=a+s\ge W-C/4\), the three gains in addition to \(x\) must bring the total past \(W-C/2+g\). For the shallow gain, \(2(1-2W)>D/2\) through \(C=C_*\). Thus it adds more than \(g/2\), and \(g/2\le C/4\). For the middle gain use \(2/5+x/15-14C/1500>W\). The total gain follows from \(a+s+1-2b\ge w+1-2W>W\). The exterior cost is \(O_\epsilon(Y^{1-W+g+\epsilon})\). This proves the absolute budget \(O_\epsilon(Y^{7/12+C/2+\epsilon})\) for the outer terms.

Use \(a_p=W/2+.001,\ a_e=(W+c)/2+.001\) in the linear argument. Both are below the individual core, and \(a_e>c\). The omitted terms cost \(O_\epsilon(Y^{1-W+g-.002+\epsilon})\), and \(t=\log_Y b'\le .21\). Put \(z=c/C,\ h'=g/C,\ v=C(h'+(1-z)/2+.001)\). Here \(1/8\le h'\le z/2,\ z\le1,\ v<1/7\). Effective repulsion excludes all low linear zeros through \(v\) if
\[
 [C(9z/8+6h')+3t/4]\,[h'+(1-z)/2+.001]<h'.                            \tag{17}
\]
Increase \(t\) to .21. The second bracket is at most .501. The derivative of the left side in \(z\) is negative because \(9C(.501)/8<3(.21)/8\). At \(z=2h'\), (17) follows from
\((1-(33/4)C(.501))/8>(3/4)(.21)(.501)\). Thus the squared character coefficient cost is \(O_\epsilon(Y^{2-2v+\epsilon})\) also at the larger inverse gaps. The dual sieve now has \(N\ll H/r+1\); its \(Y^{2(.21)}\) contribution fits since \(C+2(.21)<7/12\). The linear exception count is \(O_\epsilon(HY^{-C-.002C+\epsilon})\). Finally (16) absorbs every absolute Fourier cost into \(X^{\theta-d}\). The three sample \(C\)'s are \(11/1000,9/200,31/400\), respectively. This proves Theorem 2.

The coefficient \(2/3\) is the supremum obtained by combining a discard cost \(HY^{-C}\) with an absolute Fourier cost \(Y^{7/12+C/2+\epsilon}\). Optimizing these two powers gives \(3d<2(\theta-7/12)\) for a strict reserve. The independent cap \(2/25\) is a certified choice for the scalar and linear estimates. The distinct cap \(25/87\) in Theorem 3 comes from \(M\eta\le1\).

## 8. Reproduction and scope of the formal proof

For effective constants, first choose the discard saving and the positive losses permitted by the exterior or by (16). Each strict inner test above has a positive computable lower bound on its specified compact parameter range. Choose the conductor-bin and height losses smaller than those bounds. For the ordinary branch take \(h>0\) small enough to absorb the computed scalar constants times \(h^{\nu-1}\), and to exclude the regular slots at the fixed close-case cutoffs. Now choose the no-close error cutoffs after fixing \(b_0\) in §3. The required lower bound for \(Y\) comes from these choices, divisor estimates, powers of logarithms, and the explicit zero-free, repulsion and density estimates. In a bounded conductor range a direct Dirichlet-series evaluation with periodic remainder can be continued until a positive lower bound at 1 is certified. An upper bound for the derivative on a compact neighborhood then supplies a zero-free interval. The finitely many blocks below the resulting threshold are covered by \(E(Z)\le Z\). This ordering avoids a dependence of \(h\) on the cutoffs needed to resolve its own rectangle gap.

The verifier represents every input as an integer or a rational. It encloses \(e^{-y}\) for \(0\le y\le16\) using the degree-13 and degree-14 alternating polynomials at \(y/16\), then squares four times. It encloses \(G(z)\) for \(|z|\le2\) by the degree-24 integrated Taylor polynomial with error at most \((8/9)81(2|z|)^{25}/25!\). The moments are \(2^{j+6}/((j+1)(j+3)(j+4)(j+6))\). Endpoints round outwards and square roots use integer square roots. For each polynomial strip of degree at most three, samples at the endpoints and the two equally spaced internal points determine the four exact Bernstein coefficients. The basis is nonnegative and sums to one, which converts their strict positivity into a uniform certificate. All \(o(1)\) terms used above have effective cutoffs once the parameters are fixed. The argument supplies a procedure for obtaining absolute constants. It does not give a numerical evaluation of the final exceptional-set constant. [Independent rational verifier](effective_sub0723_lab.py) · [Full certificate](results.json)

The standalone Lean 4.36.0 library uses only Init and Std. It defines primality by divisibility and proves that its exceptional set is exactly the complement of \(\exists p\,q,\ \mathrm{Nat.Prime}(p)\land\mathrm{Nat.Prime}(q)\land p+q=n\) among the specified even integers. It checks all 32 detector profiles, the 18 row bounds, the small-first-defect chord, the staircase mass inequality, the square-majorization inequality, and the rational polynomial and overlap estimates. It also proves finite Fourier and Gram inequalities, the progression count in an actual window, and the dyadic/global and local counting implications. [Prime predicate and exact equivalence](../../lean/Sub723EffectiveGoldbach1Plus1/Sub723EffectiveGoldbach1Plus1/PrimePairs.lean) · [Rows and mass inequalities](../../lean/Sub723EffectiveGoldbach1Plus1/Sub723EffectiveGoldbach1Plus1/Rectangle.lean) · [Arc inequalities](../../lean/Sub723EffectiveGoldbach1Plus1/Sub723EffectiveGoldbach1Plus1/Schedule.lean)

In the global Lean theorems, the analytic inputs are pointwise prime-weight decompositions and Fourier-energy and discard budgets on the blocks. The two-class theorem has exponent pair \((18000,13001)\). The uniform-real-gap theorem uses a single height with pair \((87,62)\); its window version retains the exact progression counts and the Fourier count separately. The real-zero theorem, the complex explicit formula, character-sum estimates, and the identification of the analytic weights with those formal inputs are supplied in the manuscript or cited papers. The Lean audit covers every declaration of the library, allowing only the standard propositional extensionality, classical choice and quotient soundness axioms. [Global and local conclusions with hypotheses](../../lean/Sub723EffectiveGoldbach1Plus1/Sub723EffectiveGoldbach1Plus1/Goldbach.lean) · [Window transfer](../../lean/Sub723EffectiveGoldbach1Plus1/Sub723EffectiveGoldbach1Plus1/Localization.lean) · [Axiom audit](../../lean/Sub723EffectiveGoldbach1Plus1/VerifyAxioms.lean)

From the standalone package directory, run the following commands.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B ../../tracks/wave19_1plus1_effective_sub0723/effective_sub0723_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub723EffectiveGoldbach1Plus1
~~~
