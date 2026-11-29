# Sharp RH short intervals for even sums of two primes on the range \(x\ge2\)

## Result and proof status

A Goldbach number here is an **even** integer \(g=p+q\) with both \(p,q\) prime. Repetition is allowed, in particular \(4=2+2\). All logs without subscripts are natural. Write \(L=\log x\).

**Theorem.** Assume the Riemann hypothesis for the Riemann zeta function. For every real \(x\ge 2^{60}\), the interval \((x,x+4L^2]\) contains a Goldbach number. With the published verification of even Goldbach through \(4\cdot 10^{18}\), the least coefficient valid for **every real \(x\ge2\)** is
\[
                 C_*=\frac{2}{\log^2 2}\in
                 [4.162737962011,\;4.162737962012].
\]

The proof below derives the large-\(x\) estimate from published explicit-formula, zero-sum, and prime-counting results. The numerical certificates use rational arithmetic. The Std-only Lean package checks the finite deduction, including its real-endpoint formulation. Its outstanding analytic hypothesis is stated in §9. The theorem in this section is a paper proof, without an end-to-end Lean proof from RH.

## 1. Analytic inputs and related work

All zero sums count multiplicities. Use both signs of the ordinate unless a sum specifies positive ordinates.

* Chirre and Hagen, equation (2.5), applied with \(\sigma=5/2\), gives under RH, for \(t\ne0\),
  \[
  \sum_\gamma\frac{\sigma-\tfrac12}{(\sigma-\tfrac12)^2+(t-\gamma)^2}
  \le \Re\frac{\zeta'}{\zeta}(\sigma+it)+\tfrac12\log|t|-\tfrac12\log(2\pi)
        +\frac{(\sigma+2)^2}{4t^2}+\frac{\sigma-1}{(\sigma-1)^2+t^2}.
  \tag{1}
  \]
  Their Lemma 2.6 gives, for \(T\ge10^{13}\),
  \[
  \sum_{0<\gamma\le T}\log\gamma\le\frac{T\log^2T}{2\pi},\qquad
  \sum_{\gamma>T}\frac{\log\gamma}{\gamma^2}\le
                        \frac{1.028\log^2T}{2\pi T}.
  \tag{2}
  \]
  We also use the fact \(|\gamma|>14\) used in their §3. Equation (2) is the explicit zero-counting input throughout this proof. Their Theorem 1 states 123, and their §5 already obtains 122.75 before rounding. Their Theorem 3 concerns multiplicative intervals and has coefficient 2.5571. We use (1) and (2) directly. [Chirre and Hagen, journal article](https://link.springer.com/article/10.1007/s40993-026-00767-6)
* Put \(\Psi_1(v)=\sum_{n\le v}(v-n)\Lambda(n)\). The integrated von Mangoldt formula of Dudek, Grenié and Molteni, p. 2, gives
  \[
  \Psi_1(v)=v^2/2-\sum_\rho \frac{v^{1+\rho}}{\rho(1+\rho)}
           +c_1v+c_0+R(v),\qquad |R(v)|\le 0.6/v.
  \tag{3}
  \]
  We only use \(v\ge2^{56}\). The integrated formula also applies at integers. The affine constants cancel in our difference. [Dudek, Grenié and Molteni](https://arxiv.org/pdf/1503.05403)
* Under RH, for \(v\ge599\),
  \[
  |\theta(v)-v|<\sqrt v\,\log^2(v)/(8\pi),\qquad
  \theta(v)=\sum_{p\le v}\log p.
  \tag{4}
  \]
  [Schoenfeld, Theorem 10, (6.3)](https://www.ams.org/mcom/1976-30-134/S0025-5718-1976-0457374-X/S0025-5718-1976-0457374-X.pdf)
* The finite input says that every even \(g\in[4,4\cdot10^{18}]\) is a sum of two primes. [Oliveira e Silva, Herzog and Pardi](https://sweet.ua.pt/tos/bib/4.12.html)

For provenance, Vynohradov’s November 2026 unrefereed manuscript already states a stronger large-\(x\) result. Relative pairs, a symmetric first moment, and the use of a positive Fourier transform in a Schur bound also appear there. This proof adapts those ideas with a bandlimited average of an exponential weight, a compact trapezoid on primes, and the published inequalities (1)–(4). It uses no announced Goldbach short-interval theorem to establish the numerical improvement. In particular, the all-\(x\) optimality here also follows as a corollary if the stronger preprint is accepted. [Vynohradov, §§1–4](https://hexagonmath.org/pdf/2611.00885v2) · [Author’s formalization and its hypotheses](https://github.com/anser-software/goldbach-numbers-in-short-intervals)

## 2. Parameters valid on the infinite range

Let \(x\ge X_0=2^{60}\), and allow **any** \(4L^2\le H\le5L^2\). Put
\[
 \delta=H/x,\quad \eta=1/128,\quad d=6/25,\quad I=[x/16,15x/16].
\]
The functions \((\log x)^2/\sqrt x\) and \((\log x)^2/x\) decrease here: their derivative signs are those of \(2-L/2\) and \(2-L\). Using \(0.69<\log2<0.694\) at the left endpoint gives
\[
 L^2/\sqrt x<2\cdot10^{-6},\quad
 0<\delta<10^{-13},\quad H>3,\quad H<\sqrt x/2.
 \tag{5}
\]
In particular \((1+\delta)(15/16)<1\).

For the discretization used in Lean, \(n\ge X_0\), \(k=\lfloor\log_2 n\rfloor\), set \(H=2k^2\). Since \(k\ge60\) and \((k+1)/k\le61/60\),
\[
 4(\log n)^2 <4((k+1)\log2)^2<2k^2
 \le 2(\log_2 n)^2 < 5(\log n)^2.
\]
Thus the same proof applies to this integer-valued width. For the advertised large-\(x\) theorem use \(H=4L^2\) directly, including at noninteger \(x\).

## 3. The two weights and the reflected cover

Define the smoothed prime score on \(I\) by
\[
 \kappa(s)=\frac{\max(0,\min(1,s/\eta,(1-s)/\eta))}{1-\eta},\qquad
 G(y)=\frac{1}{\delta y}\sum_{p}\log p\,\kappa\!\left(\frac{p-y}{\delta y}\right).
\]
The trapezoid integrates to 1 and vanishes at both endpoints. It is the convolution of the two unit-mass boxes of widths \(\eta\) and \(1-\eta\). Its ordinary Fourier transform decays quadratically by the product of the two sinc transforms. A positive score implies an odd prime in \((y,(1+\delta)y)\), since \(y>2\). If both scores at \(y,x-y\) are positive, the two primes have even sum in \((x,x+H)\): their lower endpoints sum to \(x\), their upper endpoints to \((1+\delta)x\). This is the relative-width version of the fixed-width mirror principle, where two widths \(h\) give \(2h\).

For spectral averaging set \(W(v)=e^{-2|v|}\) and center \(z=x\sqrt d\). Put \(t=\min(y/x,1-y/x)\) for \(0<y<x\). The smaller of the two reflected weights equals
\[
 q_d(t)=\min\{t^2/d,\ d/(1-t)^2\}.
\]
Indeed \(W(\log(s/\sqrt d))=\min(s^2/d,d/s^2)\) for either \(s=y/x\) or \(1-y/x\). Both branches of \(q_d\) increase with \(t\).

For \(i=8,\dots,63\) let \(w_i=\lfloor10^4 q_d(i/128)\rfloor/10^4\). Define \(q(y)=w_i\) on the reflected pair of cells where \(i/128\le t<(i+1)/128\), with value \(w_{63}\) at the midpoint. Put \(q=0\) elsewhere. This gives
\[
 0\le q(y)=q(x-y)\le W(\log(y/z)),\qquad q(y)\le (y/x)^2/d.
\]
The normalized total mass and the weighted measure are
\[
 Q=\frac1x\int_I q(y)\,dy=\frac{2}{128}\sum_{i=8}^{63}w_i
 =\frac{211017}{640000},\qquad d\nu=\frac{q(y)}x\,dy.
 \tag{6}
\]
Thus \(Q<1\). Each rectangle and the sum in (6) are rational lower bounds for the corresponding continuous-weight quantities. For the step weight itself (6) is exact.

**Center optimization.** For the *uncut*, unrounded \(W\) family, write \(d=b(1-b)\) with \(0<b\le1/2\). The two branches switch at \(t=b\). The full folded mass is
\[
 D(b)=2\left(\frac{b^2}{3(1-b)}+b(1-2b)\right).
\]
Its derivative has the sign of \((1-2b)(6b^2-10b+3)\). The unique interior maximum is \(b=(5-\sqrt7)/6\); \(d>1/4\) gives \(q_d(t)=t^2/d\) and cannot improve it. For the truncated rational rectangles, exact enumeration over \(b=j/10,\ 1\le j\le5\) chooses \(b=2/5\). The optimizer chooses the widest shoulder passing its component budgets from \(\eta=2^{-j},\,1\le j\le10\). For that shoulder it minimizes the certified bandwidth over \(2^{16},\ldots,2^{24}\), using the best tube radius among \(2^{-6},\ldots,2^{-16}\) at each bandwidth. These are two specified kernel optimization problems. The minimum of the original all-\(x\) **interval coefficient** will be established in §8 independently of the search families.

## 4. Smoothed explicit formula and its zero coefficients

Write \(S_\Lambda\) for the unnormalized score with \(\Lambda(n)\) in place of the prime weights, and let \(S_\theta=\delta yG(y)\). For a function \(F\), use
\[
 D_y F=F((1+\delta)y)-F((1+(1-\eta)\delta)y)-F((1+\eta\delta)y)+F(y).
\]
Expanding the four ramps \((v-n)_+\) gives \(S_\Lambda=D_y\Psi_1/[\eta(1-\eta)\delta y]\). The difference annihilates affine functions and gives \(\eta(1-\eta)(\delta y)^2\) on \(v^2/2\). Consequently (3) gives
\[
 S_\theta-\delta y=A+B-P,\qquad A=-\sum_\gamma c(\gamma)y^{1/2+i\gamma},
 \quad P=S_\Lambda-S_\theta\ge0,
\]
where \(B=D_yR/[\eta(1-\eta)\delta y]\). With \(\rho=1/2+i\gamma\),
\[
 c(\gamma)=\frac{D_1(v\mapsto v^{1+\rho})}{\eta(1-\eta)\delta\rho(1+\rho)}
  =\frac1{\eta(1-\eta)}\int_0^\eta
  \frac{(1+(1-u)\delta)^\rho-(1+u\delta)^\rho}{\rho}\,du.
\]
The first bound below follows by writing the numerator divided by \(\rho\) as \(\int_a^b s^{\rho-1}\,ds\), between \(a=1+u\delta\) and \(b=1+(1-u)\delta\), and integrating its length \((1-2u)\delta\). The second follows by bounding the two endpoint powers separately. The four-corner formula gives the third:
\[
 |c(\gamma)|\le \min\!\left(\delta,\ \frac{E}{|\gamma|},\
 \frac{4(1+\delta)^{3/2}}{\eta(1-\eta)\delta|\gamma|^2}\right),
 \qquad E=\frac{2.000001}{1-\eta}.
 \tag{7}
\]
Here \(2\sqrt{1+\delta}\le2(1+\delta)<2.000001\). By (2), \(\sum_\gamma|\gamma|^{-2}<\infty\) (there are finitely many ordinates below any fixed height). Thus the third bound justifies absolute convergence, including uniformly in the phase of \(y^{i\gamma}\). The first two suffice for the numerical budget.

## 5. Fourier integral with the off-diagonal terms

Our convention is \(\widehat W(s)=\int_{\mathbb R} W(v)e^{-isv}\,dv\). Integrating the exponential on each half-line gives \(\widehat W(s)=4/(4+s^2)>0\). To impose a genuine bandwidth \(D=2^{22}\) in this variable, use
\[
 F_D(v)=\frac{1-\cos(Dv)}{\pi Dv^2},\qquad U=W*F_D.
\]
Take the continuous value at \(v=0\). With this Fourier convention, \(F_D\) is the squared modulus of \(\int_{-D/2}^{D/2}e^{isv}\,ds\), divided by \(2\pi D\). Plancherel and the overlap length of two translated frequency boxes give \(\int F_D=1\) and \(\widehat F_D(s)=(1-|s|/D)_+\). In particular \(\widehat U(s)=4(1-|s|/D)_+/(4+s^2)\) is nonnegative and vanishes for \(|s|\ge D\).

For \(r=1/2048\), \(\int_{|u|>r}F_D(u)\,du\le4/(\pi D r)\). The triangle inequality gives \(W(v-u)\ge e^{-2|u|}W(v)\). Integrating only over \(|u|\le r\) and using \(e^{-2r}\ge 1-2r\) proves, for all real \(v\),
\[
 U(v)\ge c\,W(v),\qquad
 c=(1-2r)\left(1-\frac4{3.14 D r}\right)>0.9984.
 \tag{7a}
\]
Thus the compact detector and the bandlimited spectral taper coexist, with an explicit price \(c^{-1}\) for the latter.

For a finite zero sum, set \(v=\log(y/z)\) and \(a_\gamma=c(\gamma)z^{i\gamma}\), where \(c(\gamma)\) denotes the coefficient from §4. The change of variables \(dy/y=dv\) gives
\[
 \left\|\frac{A}{\delta y}\right\|_{L^2(\nu)}^2
 \le \frac1{c\delta^2x}\int_{\mathbb R}U(v)
             \left|\sum_\gamma a_\gamma e^{i\gamma v}\right|^2 dv.
\]
On the right, expansion gives the full Gram sum
\(\sum_{\gamma,\gamma'}a_\gamma\overline{a_{\gamma'}}\widehat U(\gamma'-\gamma)\).
Since \(2\Re(a\bar b)\le |a|^2+|b|^2\), symmetry bounds this by
\(\sum_\gamma |c(\gamma)|^2\sum_{\gamma'}\widehat W(\gamma-\gamma')\).
The enlargement to all \(\gamma'\) uses positivity and \(\widehat U\le\widehat W\) after bounding each cross term. The infinite-limit step follows by (7) and dominated convergence against the integrable \(U\). Only the finite polynomials were integrated on the full line; the original \(\Psi_1\) formula is needed only on \(I\).

**Row estimate.** Apply (1) and double it. By the absolutely convergent Dirichlet series,
\[
 \Re(\zeta'/\zeta)(5/2+it)\le\sum_{n\ge2}\frac{\log n}{n^{5/2}}
 \le\sum_{n\ge2}n^{-2}\le\frac14+\int_2^\infty s^{-2}ds=\frac34.
\]
Here \(\log s\le\sqrt s\) for \(s\ge1\), by minimizing their difference at \(s=4\). Since \(\log(2\pi)>\log6>5/3\) and \(|\gamma|>14\), the surplus in (1) is negative:
\[
 \frac34+\frac{(9/2)^2/4+3/2}{14^2}<\frac56 .
\]
It follows that \(\sum_{\gamma'}\widehat W(\gamma-\gamma')\le\log|\gamma|\).

**Energy.** Split at \(T=E/\delta\). From (5), \(10^{13}\le T\le x\) since \(E<3<H\). Using both signs, (2) and (7) give
\[
 \begin{split}
 \sum_\gamma |c(\gamma)|^2\log|\gamma|
 &\le 2\delta^2\sum_{0<\gamma\le T}\log\gamma+
           2E^2\sum_{\gamma>T}\log\gamma/\gamma^2\\
 &\le \frac{2.028 E}{\pi}\,\delta\log^2T .
 \end{split}
\]
With \(H\ge4L^2\), \(\pi>3.14\),
\[
 \left\|A/(\delta y)\right\|_{L^2(\nu)}^2
 \le \frac{2.028 E}{4\pi c}< (571/1000)^2 .
 \tag{8}
\]
In particular smoothing does not cancel correlations between different zeros. For frequencies 0 and 1, even the elementary taper \(W\) gives an exact integral \(2+2\widehat W(1)=18/5\), against a diagonal contribution of 2. A nonzero compactly supported prime detector also cannot have compact frequency support: its Fourier transform is entire and would vanish on an open interval, hence identically. The detector used here has explicit Fourier decay. The taper \(U\) has exact frequency support \([-D,D]\).

## 6. Remainder and prime-power \(L^2\) bounds

All four arguments of \(R\) are at least \(y\). From (3), \(y\ge x/16\), \(Q\le1\), and \(H\ge1\),
\[
 \left\|B/(\delta y)\right\|_{L^2(\nu)}
 \le\frac{(12/5)16^3}{\eta(1-\eta) H^2x}<10^{-6}.
 \tag{9}
\]

Let \(P_0(y)=\sum_{k\ge2,\ y<p^k\le(1+\delta)y}\log p\); then \(0\le P\le P_0/(1-\eta)\). Every power counted is at most \(x\). For a fixed exponent \(k\ge2\) and \(m^k>y\), the next integer base gives a gap at least \(k m^{k-1}\ge 2\sqrt{m^k}>2\sqrt y\), by the binomial theorem. This exceeds \(H\) by (5). At most one base per exponent can contribute at a given \(y\). The number of eligible exponents is at most \(L/\log2\le2L\). Each \(\log p\le L/2\). Thus \(P_0(y)\le L^2\).

Independently, for each eligible exponent there are at most \(\sqrt x\) possible bases, and each \(p^k\) contributes on a \(y\)-interval of length at most \(H\). Integration gives \(\int_I P_0\,dy\le HL^2\sqrt x\). Multiplying by the pointwise cap gives \(\int_I P_0^2\,dy\le HL^4\sqrt x\). The factor \(q(y)\le y^2/(dx^2)\) now yields
\[
 \left\|P/(\delta y)\right\|_{L^2(\nu)}^2
 \le\frac{L^4}{d(1-\eta)^2 H\sqrt x}
 \le\frac{2\cdot10^{-6}}{4d(1-\eta)^2}< (15/10000)^2.
 \tag{10}
\]
This bound includes intersections between distinct exponents.

Combining (8)–(10) by the triangle inequality gives the strict upper estimate
\[
 V:=\int_I(G-1)^2\,d\nu < (573/1000)^2=0.328329.
 \tag{11}
\]

## 7. First moment and contradiction

The weight is a finite sum of symmetric interval indicators. More precisely \(q=\sum_{i=8}^{63}(w_i-w_{i-1})\,\mathbf 1_{[A_i,B_i]}\) up to endpoints, with \(w_7=0\), \(A_i=ix/128\), \(B_i=x-A_i\). The coefficients are nonnegative and sum to at most 1.

For one such interval \(J=[A,B]\), use the representation of the trapezoid as the average over \(0\le u\le\eta\) of the box \((a y,b y]\), multiplied by \(1/[\eta(1-\eta)]\), with the \(a,b\) of §4. Endpoint choices in \(u\) have measure zero. Each prime \((1+\delta)A<p\le B\) contributes over the full range \(p/b\le y<p/a\) inside \(J\). Dividing by \(\delta y\) and integrating gives
\[
 \int_J G(y)\,dy \ \ge F\,(\theta(B)-\theta((1+\delta)A)),\qquad
 F=\frac1{\eta(1-\eta)}\int_0^\eta\frac{\log(b/a)}{\delta}\,du.
\]
Integrating \(1/s\) between \(a\) and \(b\) shows \(1-\delta\le(1+\delta)^{-1}\le F\le1\). Both theta arguments in (4) lie between 599 and \(x\). Thus the right-hand side is at least
\[
 (1-\delta)|J|-\delta A-\frac{\sqrt x L^2}{4\pi}
 \ \ge\ |J|-\delta x-\frac{\sqrt x L^2}{4\pi}.
\]
The first bound treats the positive length and the two negative terms separately. After summing the layers and dividing by \(x\), (5) yields
\[
 \mu:=\int_I G\,d\nu \ge Q-\delta-\frac{L^2}{4\pi\sqrt x}>Q-10^{-6}.
 \tag{12}
\]

Suppose \((x,x+H]\) contains no Goldbach number. The endpoint calculation in §3 gives \(G(y)G(x-y)=0\) throughout \(I\). If \(ab=0\), expansion gives
\[
 (a-1)^2+(b-1)^2=2(a+b)-2+(a+b-2)^2.
\]
Integrate with respect to \(\nu\); reflection preserves \(\nu\). This gives \(V\ge2\mu-Q>Q-2\cdot10^{-6}=0.3297120625\), contradicting (11). This proves the large-\(x\) theorem.

## 8. The finite bridge and optimality

For \(2\le x\le4\cdot10^{18}-2\), the integer \(2(\lfloor x/2\rfloor+1)\) lies in \((x,x+2]\), is at least 4, and is within the verified range. At \(x=2\) it equals 4. For \(C=C_*\), \(C L^2=2(\log_2 x)^2\ge2\) on this full range. It overlaps the analytic range because \(2^{60}<4\cdot10^{18}-2\), and \(C_*>4\). Conversely, at \(x=2\) every sum of two primes is at least 4. Hence \(C\log^2 2\ge2\) is necessary. The right endpoint is closed so equality is admissible.

## 9. Numerical certificates and the Lean boundary

Run `python3 optimize_short_gap.py --check` in this directory to recompute the optimizer and compare the entire JSON. All searches, bounds and pass/fail tests use integer or rational arithmetic. Square roots are rounded upward using integer square root. For \(1\le v\le2\), \(z=(v-1)/(v+1)\), the enclosure starts with the first \(m\) terms of \(2\sum_{j\ge0}z^{2j+1}/(2j+1)\) and adds at most \(2z^{2m+1}/((2m+1)(1-z^2))\) on the upper side. Binary range reduction covers every other log evaluated. The bound for \(\pi\) uses Machin’s identity and adjacent alternating arctangent partial sums. The identity follows from the tangent addition formula and \(0<4\arctan(1/5)-\arctan(1/239)<\pi/2\). Exact fractions are retained for comparisons; decimal endpoints are rounded outwards.

Here is the connection between the paper estimates and the finite Lean premise. Fix an integer \(n\ge 2^{60}\), \(H=2\lfloor\log_2 n\rfloor^2\). There are only finitely many primes \(p\le n\) in the relevant scores. Approximate their logs by the range-reduced positive series above. For fixed \(n\) the resulting scores converge uniformly on \(I\): there are finitely many summands, the trapezoid is bounded, and \(\delta y\ge H/16>0\). For fixed series order all scores are continuous on \(I\), including at the detection endpoints because the trapezoid vanishes there. On each of the 56 left cells and its reflection, equally spaced midpoint Riemann sums converge to the integral. The mass stays exactly \(Q\) at every refinement. Choose the log order and then the common mesh refinement using the strict margins in (11) and (12). The resulting rational moments satisfy
\[
       \mu_{\rm grid}\ge Q-10^{-5},\qquad V_{\rm grid}\le 329/1000.
\]
These are precisely the two inequalities in `FinitePrimeMoments`. No prime witness is included in that premise. Lean proves the passage from these moments and the finite verification to the claimed upper endpoint for all real cuts. Lean also checks the finite Schur bound, prime-power inequalities and rational certificates. The implication from RH to the moment premise, including analytic identities (1)–(4) and the convergence arguments, is **not** a kernel-checked theorem in this package.

**Meaning of the formal RH target.** The definition `VonKochRH` uses the classical estimate \(\psi(x)-x=O(\sqrt{x}\log^2 x)\). For each fixed integer \(n\), `psiApprox m n` converges to \(\psi(n)\) because the sum is finite and each logarithm approximation converges. Its eventually bounded squared error with a single constant \(K\) for all \(n\ge2\) is equivalent to the estimate at integers: pass to the limit in one direction, and enlarge \(K\) to obtain strict slack in the other. Here \(1+\lfloor\log_2 n\rfloor\) is comparable to \(\log n\). Taking integer parts extends the estimate to real \(x\ge2\).

For completeness, (4) under RH gives the von Koch estimate after adding the higher prime powers, whose total is at most \(\sqrt{x}\log^2 x\) by the exponent and base count in §6. Conversely, partial summation on \(\Re s>1\) gives
\[
 -\frac{\zeta'(s)}{\zeta(s)}
 =\frac{s}{s-1}+s\int_1^\infty (\psi(u)-u)u^{-s-1}\,du .
\]
The von Koch estimate makes the integral holomorphic on \(\Re s>1/2\) by locally uniform absolute convergence. A zeta zero in this half-plane would give the meromorphic continuation of its logarithmic derivative an additional pole. The functional equation reflects nontrivial zeros across the critical line. This proves the usual equivalence on paper. The Lean declaration `RHShortIntervalGoal` states the desired implication using this criterion.
