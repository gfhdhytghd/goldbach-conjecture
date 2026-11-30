# Two-prime exceptions above 17/150 and the limits of the signed Mellin proposal

For integer \(X,H\ge0\), let \(E(X,H)\) count the even \(n\ge4\) with \(X<n\le X+H\) for which there are no primes \(p_1,p_2\) with \(n=p_1+p_2\). Equal primes are allowed.

**Theorem 1 (written analytic corollary).** Let \(17/150<\theta\le1\). Fix any rational \(0<a\le\min(1/100,\theta-17/150)\). There are computable \(C_a,X_a>0\) such that for all integers \(X\ge X_a\),
\[
 E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta-d_a},
 \qquad d_a=\frac{a}{16\cdot10^{12}}.                                      \tag{1}
\]
In particular (1) holds at \(23/200,\ 7/60,\ 2/17,\ 59/500,\ 3/25\). At \(7/60\) one may take \(d_a=1/(4{,}800{,}000{,}000{,}000{,}000)\). The infimum \(17/150\) is sharp for the two strict **schedule inequalities** in §4. No assertion at equality, or about the optimal exponent of the exceptional set itself, follows.

There is an additional external input to this corollary. OpenAI's preprint, Theorem 1.1, gives the same explicit zero-free half-plane \(\Re s>7/8\) for **all** Dirichlet characters at **all** heights, including zeta and allowing the principal pole. The theorem has no RH hypothesis and no starting height. Its effect here is that the sparse short modes in AM4 are empty. We checked the pinned paper, the scope of its formalization and the statement about the usual Dirichlet \(L\)-function. We use it as a cited theorem in the manuscript. Its external Mathlib development is outside the local kernel run. The other analytic inputs are Chen–Gupta–Li's fixed-modulus density theorem and the AM4 short-window lemma. [OpenAI, Theorem 1.1, p. 4](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/The-Quasi-Riemann-Hypothesis-September-30-2026/paper.pdf) · [external Lean declaration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean) · [Chen–Gupta–Li v2, Theorem 1.2](https://arxiv.org/html/2507.08296v2#S1.Thmtheorem2) · [AM4, §§6–8](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md)

**Outcome of the requested mechanisms.** For five smooth lengths, the fixed-ordinate \(L^4/L^{12}\) estimate saves a power for \(k<(9y-5)/5\). On the whole range \(7/12\le y\le3/5\), the offset \(k=1/4\) gives a lower bound \(\gg YX^{1/40}\) for the positive Fourier–Mellin majorant of an actual five-factor box paired with a single test mode. One or two signed \(B\)-transforms still leave unequal slope ratios with almost identical stationary phases at the same dual frequency. A bound for the fully signed sum across different bins remains open in this calculation. Theorem 1 covers every long box in the **original** Fourier integral by bounding the short prime polynomial on the annulus. It does not prove AM4's stronger long estimate for arbitrary test ordinates. [AN4, Theorems 1–4](../wave20_1plus1_sub325_factored_dual_short/THEOREMS.md)

## 1. Scales and central arcs

Put \(y=17/30+a,\ b=17/150+a,\ Y=X^y,\ H_b=\lfloor X^b\rfloor,\ h=b/y\). Use
\[
 \omega=a/10^5,\quad \lambda=a/10^{12},\quad P_c=\lfloor X^\omega\rfloor,\quad
 P=\lfloor X^\lambda\rfloor,\quad Q_0=\lfloor X^{b-4\lambda}\rfloor .
\]
Fix AM4's nonnegative smooth weights, short \(W_F(m)=w_F(m/Y)\) and long \(W_G(m)=w_G((X-m)/Y)\). Their scaled supports are \([1/4,3/4]\) and \([1/8,7/8]\). The unit plateaux give \(J(n)=\int W_F(s)W_G(n-s)\,ds\ge Y/4\) in the block for large \(X\). Write \(S_i(\alpha)=\sum\Lambda(m) W_i(m)e(m\alpha)\), \(e(s)=\exp(2\pi i s)\). Use \(R_D(n)=\int_D S_F S_G e(-n\alpha)\,d\alpha\). Complex conjugation in a different sign convention leaves the absolute estimates below unchanged.

At reduced fractions \(a_0/q\) write \(\xi=\alpha-a_0/q\). Define \(C\) by \(q\le P_c,\ |\xi|\le P_c/(qY)\), \(M\) by \(q\le P,\ |\xi|\le1/(qQ_0)\), \(A=M\setminus C\), and \(\mathfrak m=\mathbb T\setminus(C\cup M)\). Fraction spacing makes the central intervals internally disjoint, the wide intervals internally disjoint, and prevents intersection between arcs at distinct centers of the two families. Indeed \(2P_c^2<Y,\ 2P<Q_0,\ P_c/Q_0+P P_c/Y<1\) eventually. The three coefficient sets are symmetric.

Write \(V_i(\xi)=\int W_i(s)e(\xi s)\,ds\). On each central arc,
\[
 S_i(a_0/q+\xi)=\frac{\mu(q)}{\varphi(q)}V_i(\xi)+O_a(Y X^{-a/4}).          \tag{2}
\]
Here and below bounds on sums over zeros count multiplicities. To prove (2), expand on the units modulo \(q\). The coefficient of an induced character is a Gauss sum divided by \(\varphi(q)\), of modulus at most one. Its pole coefficient for the principal character is \(\mu(q)/\varphi(q)\). Prime powers of primes dividing \(q\) and the changes on induction cost \(O(q\log^2 X)\). For each primitive antecedent the smooth explicit formula contains the pole and terms
\[
 M_{\rho,i}(\xi)=\int W_i(s)s^{-u+i\gamma}e(\xi s)\,ds,\qquad u=1-\Re\rho .
\]
The trivial residues and the shifted contour cost \(O(1)\) per character as in AM4 §2. On \(C\) truncate at \(T_F=32P_c,\ T_G=32(X/Y)P_c\). With \(Z_F=Y,\ Z_G=X\), the integral for an omitted zero is \(O_j(Y Z_i^{-u}(|\gamma|Y/Z_i)^{-j})\) by integration by parts. The ordinate count on each unit interval is \(O(\log(2q(|\gamma|+2)))\) per character. Thus choosing \(j\) in terms of \(\omega\) absorbs the factor \(Z_i/Y\) from summing the tails. All retained zeros have \(u\ge1/8\), including real zeros. Summing induced characters at fixed \(q\) counts at most the zeros of the full character family modulo \(q\) in the critical strip. [AM4, §2, explicit formula and truncation](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md)

For the short central slot ordinary counting gives \(O(q T_F\log(2qT_F))\) zeros with weight \(O(Y^{-1/8})\) after division by \(Y\). For the long slot let \(c=\log_X q,\ t=\log_X T_G\), so \(c\le\omega,\ t\le1-y+2\omega\). For \(1/8\le u<1/2\) the CGL upper count up to deficit \(u\) has the two exponents \((7c/3+2t)u,\ (30/13)(c+t)u\), plus an arbitrary small power. The first base minus the second is \((c-12t)/39\le0\). Weighted partial summation costs \(O(\log X)\). Including a \(4\omega\) allowance for the small power, logarithms and fixed constants, we have
\[
 \left(\frac{30}{13}(c+t)-1\right)u+4\omega
 \le-\frac{30}{13}(a-3\omega)\frac18+4\omega\le-a/4.
\]
At and to the left of the critical line use the ordinary total count. Its normalized weighted exponent is at most \(1-y+4\omega-1/2\le-a/4\). The analogous short bound is \(4\omega-y/8\le-a/4\). These estimates prove (2) uniformly at each center. In particular no exceptional-character main term or arithmetic discard is necessary. [CGL, Theorem 1.2 and §12](https://arxiv.org/html/2507.08296v2#S12)

The total measure of \(C\) is \(O(P_c^2/Y)\). Inserting (2) costs \(O_a(Y X^{-a/4+2\omega})\). In the pole pair, summing the centers at fixed \(q\) gives the coefficient \(c_q(n)\mu(q)^2/\varphi(q)^2\), with \(c_q\) a Ramanujan sum. Both smooth transforms have modulus \(O_j(Y(1+Y|\xi|)^{-j})\), after removing a translation phase from the long transform. Completing \(\xi\) and \(q\) costs at most
\[
 C Y P_c^{-1/2}\sum_{q\ge1}
          \frac{\mu(q)^2 q^{1/2}|c_q(n)|}{\varphi(q)^2}
 \ll_\epsilon Y P_c^{-1/2} X^\epsilon .
\]
Indeed the Euler factor adds \(p^{1/2}/(p-1)^2\) for \(p\nmid n\) and \(p^{1/2}/(p-1)\) for \(p\mid n\). The former series converges effectively. At large primes the latter factor is at most \(p^\epsilon\), and the finitely many small primes give a computable product. Take \(\epsilon=\omega/8\). In the completed singular series an even \(n\) has factor 2 at 2, and has factors at least \(1-1/(p-1)^2\) at odd primes. The product over all integers \(j\ge2\) of \(1-j^{-2}\) equals \(1/2\). Fourier inversion therefore gives \(R_C(n)\ge Y/5\) for all even \(n\) in the block once \(X\) is sufficiently large.

## 2. A bound for the original Fourier pairing on every annulus

For each \(q\le P\) and reduced numerator let \(I\) be its part of \(A\), allowing both signs and the entire offset range. On \(I\),
\[
 X^{\omega-2\lambda}\ll Y|\xi|\ll X^{y-b+5\lambda},
 \qquad y-b=34/75 .
\]
The short principal pole is smaller than \(X^{-10}\) by sufficiently many integrations by parts. Expand just the short prime sum. Truncate *all* short ordinates at \(T_s=32 X^{34/75+8\lambda}\). Beyond this height the derivative after scaling by \(Y\) has magnitude \(\gg|\gamma|\). The unit-interval count bounds the integrated tails to arbitrary power accuracy. These estimates apply to every subinterval of \(I\).

For one primitive character \(\chi\) and its retained zeros \(\mathcal Z_\chi\), Plancherel on the line gives
\[
 \int_I \left|\sum_{\rho\in\mathcal Z_\chi} M_{\rho,F}(\xi)\right|^2d\xi
 \ll Y\log^{O(1)}X \sum_{\rho\in\mathcal Z_\chi}Y^{-2u}.
\]
To see this, extend the squared integral to the line. In the scaled physical variable the absolute Gram entry is bounded by
\(C Y^{1-u-u'}(1+|\gamma-\gamma'|)^{-2}\), uniformly in both deficits. Integrate by parts twice in the logarithm of the scaled variable. The last kernel has row sums \(O(\log(2qT_s))\) for each character. Apply \(2ab\le a^2+b^2\). This argument retains the oscillation inside each short transform.

Use the same CGL estimate at the common height \(t\le34/75+9\lambda\) and \(c\le\lambda\). For \(1/8\le u<1/2\) the weighted normalized exponent satisfies
\[
 \left(\frac{30}{13}(c+t)-2y\right)u+1/1000\le-1/125 .                    \tag{3}
\]
At \(a=\lambda=0\) the slope before \(u\) is \(-17/195\). The budget \(1/1000\) pays the density epsilon and the partial-summation logarithms. For \(u\ge1/2\) use \(c+t-y+1/1000\le-1/125\). In particular the fixed strip matters at exactly the step where a weighted density saving proportional to \(u\) becomes a fixed positive power. Cauchy over the at most \(q\) characters costs \(q\) in the squared norm. The total weighted count already includes the character sum. The unit, contour and pole errors have squared integral \(O(q^2\log^4 X)\) or less. Thus, uniformly,
\[
                    \|S_F(a_0/q+\cdot)\|_{L^2(I)}
                         \ll_a \sqrt Y\,X^{-1/300}.                        \tag{4}
\]

Let \(S_B\) be **any** long box polynomial from the order-six Heath–Brown identity at \(2X\), including its translation weight. Its coefficient at an integer is bounded by \(O(d_{12}(m)\log(2X))\). Its support has \(O(Y)\) integers. Periodic Parseval gives \(\|S_B\|_{L^2(\mathbb T)}\ll\sqrt Y X^{1/10000}\), also for nonunit integers. There are \(O(\log^{12}X)\) boxes and \(O(P^2)\) centers. Cauchy on each \(I\) gives
\[
 \sum_{\text{centers},B}\int_I |S_F(a_0/q+\xi)S_B(a_0/q+\xi)|\,d\xi
                         \ll_a Y X^{-1/400}.                              \tag{5}
\]
This covers the low and high annuli simultaneously. It includes three-, four- and five-smooth cells, positive Möbius remainders and every bilinear cell, even for \(y<7/12\). In deriving (5) we never assigned a pointwise saving to a long box with an adversarial short logarithmic phase. On actual zeros there is no sparse term \(u\le v\) for any \(v<1/8\).

## 3. Far arcs, prime powers and effectivity

In AM4 Lemma 5 take \(p=\lambda/y,\ V=Y^p\). The lemma bounds the integral of \(|S_F|^2\) over radius \(1/(2H_b)\) around any center outside \(M\) by \(O_a(Y V^{-1/2}\log^{O(1)}X)\). Its proof in §§6–7 is in relative short-slot units. Here \(1/5<h<1/4,\ b-y/5=4a/5>10^6\lambda\), and the Dirichlet approximation uses the same \(Q_0\). Constant factors due to the floor of \(H_b\) fit the strict slack. In the occupied triple the variance and reflection inequalities imply \(15h\le3+1615p\) upon failure, which contradicts these parameters. The lemma applies **only to the far-arc centers** in this use. The estimate on \(A\) was proved separately in (4). [AM4, Lemmas 5–6 and (16)–(24)](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md) · [MRT, Proposition 5.1](https://arxiv.org/pdf/1707.01315#page=42)

For clarity, majorize the target block by a constant times a translated squared sinc of scale \(2H_b\). Its periodic Fourier kernel is bounded by \(O(H_b)\) and supported where \(\|\alpha-\beta\|\le1/(2H_b)\). In the resulting double integral over \(\mathfrak m^2\), twice the product of the four absolute values is at most \(|S_F(\alpha)S_G(\beta)|^2+|S_F(\beta)S_G(\alpha)|^2\). Each outer center lies outside \(M\). The short-window lemma and Parseval for the translated long prime polynomial give
\[
 \sum_{X<n\le X+H_b}|R_{\mathfrak m}(n)|^2
          \ll_a H_bY^2 X^{-\lambda/2}\log^{O(1)} X .
\]
The full coefficient counts nonnegative weighted pairs of prime powers. On an exception to two genuine primes, some slot in each nonzero summand is a proper prime power. That slot determines the other integer. There are \(O(\sqrt X\log X)\) such powers up to \(2X+1\). The cost \(O(\sqrt X\log^3 X)\) is \(o(Y)\) effectively. Equations (2)–(5) force \(|R_{\mathfrak m}(n)|\gg Y\) on every even exception. Dividing the energy by the squared gap gives the block estimate. Tile \((X,X+\lfloor X^\theta\rfloor]\) by consecutive blocks of length \(\lfloor z^b\rfloor\) starting at \(z=X\). The final block may overshoot once. There are \(O(1+X^{\theta-b})\) blocks, their starts are between \(X\) and \(2X\), and \(b\le\theta\). Absorbing logarithms proves (1).

**Computable constants.** The uniform \(7/8\) input contributes the number \(1/8\), with no ineffective minimum over exceptional characters. CGL enters through its zero-count theorem. Here are details concerning its implicit constants. Use rational epsilon less than \(\min(\omega/10,10^{-5})\). One may subdivide the compact deficit interval into a finite rational mesh of width \(\epsilon\) and use the count at the upper end and the weight at the lower end, with the total count on the final slice near \(1/2\). Decrease the mesh width again if necessary to fit the displayed allowances. The detector in §12.1 has Gamma tails and uses Dirichlet polynomials of length at least \((qT)^\epsilon\). The power \(k\) in §12.3 is selected by an integer crossing and is bounded in terms of \(1/\epsilon\). Class II uses the critical-line fourth moment. The classical outer-strip density estimates (Ingham and Huxley) use a zero detector and polynomial mean/large-value inequalities. They have no \(L(1,\chi)^{-1}\) input. For the new middle-strip bound the truncations in §§4–10 use integrations by parts, divisor and gcd sums, character orthogonality, mean values and finite Cauchy inequalities. Proposition 8.1 makes the epsilon iteration explicit. At loss \(\epsilon'\) it uses loss \(3\epsilon'/2\), with trivial base 100. Its recursion ends after at most \(\max(0,\lceil\log(100/\epsilon')/\log(3/2)\rceil)\) steps. At each step products, sums, square roots and absorption of fixed log powers give computable upper bounds starting with effective bump seminorms. Bounded-modulus or bounded-height ranges can use the ordinary effective zero count. These operations give an effective interpretation of the subpower factor. [CGL, §§1.1, 4–10 and 12](https://arxiv.org/pdf/2507.08296v2) · [Huxley, Large values of Dirichlet polynomials III](https://doi.org/10.4064/aa-26-4-435-444)

For the dyadic divisor loss use \(d_j(p^v)=\binom{v+j-1}{j-1}\le j^v\) on large primes. On the finitely many small primes maximize the polynomial times \(p^{-\epsilon v}\) past its computable turning point. The AM4 short-window proof uses the effective Dirichlet polynomial mean value, the fourth moment, finite spacing and derivative tests. Fixed smooth compact bumps can be chosen with computable derivative bounds. Truncate all transforms with an integer order chosen from the displayed strict power gaps. For each remaining inequality of the form \(C(1+\log X)^B\le X^\delta\) with computable \(C,B,\delta>0\), doubling \(\log X\) beyond its derivative turning point gives a terminating upper-threshold search. Taking the largest threshold and the finite products of constants gives \(X_a,C_a\). The rate is explicit. The starting heights are specified by this extraction procedure.

## 4. Boundary certificate and the order-six simplex

At \(q=1,\ u=3/10\), \(y=17/30\) gives \(((30/13)(1-y)-1)u=0\). The Ingham slope \(3/(1+u)\) agrees there. The fixed \(7/8\) strip still permits this deficit. On the independent far-arc piece AM4's closed short tests have their common witness \(h=1/5,\ m_i=1/3,\ \tau=14/15,\ f_i=1/10,\ R=2/5\). Thus the central and far tests used in the proof require \(y>17/30,\ b>y/5\). Their projection is exactly \(b>17/150\). In the closed system \(b\le17/150\) forces \(y=17/30,\ b=17/150\). The two witnesses are in different integrals. This boundary certificate is about the displayed proof schedule. [AM4, §9](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md) · [Lean projection](../../lean/Sub325SignedMellinShort1Plus1/Sub325SignedMellinShort1Plus1/Schedule.lean)

We now test the two proposed long transforms **without** using the fixed strip to delete a test mode. Work in \(7/12<y\le3/5\). In a size proof use \(7/12<\beta<y\), \(l=1-\beta,\ w=2\beta-1\). Normalize exponents by the log product of the dyadic scales, so they sum to 1. Changing to base \(X\) changes comparisons by \(O(1/\log X)\). An order-six Möbius length has exponent at most \(1/6+O(1/\log X)<w\) beyond a computable threshold. Write \(x_1\ge\cdots\ge x_r>w\) for the remaining *large* lengths, all smooth. Combine all other exponents in a total \(s\), retaining the labels. In the order-six identity the \(i\)-th term has \(i\) truncated Möbius variables and \(i\) smooth-weighted variables, one carrying the logarithm, \(1\le i\le6\).

A factor bigger than \(\beta\) is smooth and gives physical length \(X^{y-1+x_i}\). A subset of total size in \([l,\beta]\) gives a bilinear split with both sides at most \(X^{\beta+o(1)}\). The difference range in AM4 §4 has exponent at least \(y-\beta>0\). For a remaining smooth pair \(x_i,x_j\) the positive-length hyperbola test is
\[
 r_0=1-x_i-x_j<(3y-1)/2,\qquad
 \log_X B'_0=(3y-1-2r_0)/4+o(1).
\]
The two largest smooth lengths minimize \(r_0\). These physical tests save with a fixed margin from their faces and an ordinate \(G\ge X^\kappa\) for any fixed \(\kappa>0\). Use the derivative order in terms of the smaller of the length and ordinate margins, as in AN4 §5. The per-cell inequalities alone do not give a uniform saving arbitrarily close to an open face. The pairing (5) has a uniform margin there too. [AM4, §4](../wave19_1plus1_subeighth_powersaving_short/THEOREMS.md) · [AN4, §5](../wave20_1plus1_sub325_factored_dual_short/THEOREMS.md)

**Exact residual cells.** For every subset of the large positions let \(v\) denote its sum. A bilinear split exists if and only if, for at least one such \(v\), \(v\le\beta\) and \(v+s\ge l\). Indeed, if \(v<l\), append small factors until the first crossing of \(l\). Its last increment is at most \(w\). The crossing lands at or below \(\beta=l+w\). The converse follows by removing the selected small factors from any successful split. In particular the exact no-split test is \(v+s<l\) or \(v>\beta\) for every \(v\).

After the direct and bilinear tests fail, every individual exponent is \(<l\). There are at most five large exponents since \(6w>1\). For zero large exponents the crossing succeeds. With one or two, the no-split inequality on the empty set or a singleton contradicts total mass 1 and the bound \(x_i<l\). The complete remaining alternatives are

| \(r\) | Necessary and sufficient no-split test, after the individual tests | Upper bound on \(s\) |
|---|---|---|
| 3 | \(x_1+s<l\) | \(s<1-3\beta/2\) |
| 4 | \(x_1+s<l,\ x_1+x_4>\beta\) | \(s<1-5\beta/3\) |
| 5 | \(x_1+x_2+s<l\) | \(s<1-5\beta/3\) |

For three, complement the largest singleton. For four, if \(x_1+x_4\le\beta\), its complement \(x_2+x_3\) must exceed \(\beta\). Each of the three pairs from \(x_1,x_2,x_3\) then exceeds \(\beta\), forcing \(x_1+x_2+x_3>3\beta/2\). Adding \(x_4>w\) gives a sum greater than 1 since \(\beta>4/7\). Thus the large pairs are precisely the three pairs through \(x_1\). The singleton and pair tests in the table and their complements suffice. Summing the three large-pair bounds gives \(2x_1+1-s>3\beta\). Substitute \(x_1<l-s\). For five, the three smallest exponents sum to more than \(3w>1/2\), so no pair exceeds \(\beta\). Test the largest pair and complement. Its sum is at least \(2(1-s)/5\). The triple mass bound follows from \(x_1\ge(1-s)/3\). To attain each supremum in the limit, take the equal triple, the \(2:1:1:1\) quadruple, or the equal quintuple, scale the large lengths to mass \(1-s\), and approach the displayed bound from below. At a fixed interior \(\beta\) these large factors remain strictly above \(w\) near the face.

In particular, positive Möbius mass can remain after the size test. At every \(7/12<y<3/5\), three smooth factors \(3/10,3/10,3/10\) with one Möbius exponent \(1/10\) miss the bilinear interval and leave \(r_0=2/5\) in the hyperbola test. Examples with four or five smooth factors use \(s=3/5-y\) on one Möbius variable, and distribute \(1-s\) in the proportions \(2:1:1:1\) or \(1:1:1:1:1\). Every subset is at most \(2(1-s)/5+s<1-y\) or at least \(3(1-s)/5>y\). Each comes from the indicated \(i=r\) term by padding other Möbius positions with 1. The pure equal quintuple also occurs. This explains the limit of the no-Möbius-crossing observation. [Kernel-checked full list projection and residual cells](../../lean/Sub325SignedMellinShort1Plus1/Sub325SignedMellinShort1Plus1/Geometry.lean)

## 5. Fixed-ordinate Mellin and the Fourier sweep

Let \(q=1\) when testing an obstruction, \(G=|\gamma|\asymp X^k,\ R=X/Y,\ T=GR,\ t_0=\log_X T=1-y+k\). In the upper estimates for characters put the restriction to units on the original von Mangoldt sum before expanding in characters and applying the identity. The discarded terms are powers of primes dividing \(q\). This avoids discarding nonunit terms separately from arbitrary boxes. At polynomially large \(G\) all cutoff-tail constants can be made effective.

In the fixed-ordinate test remove \(Y^{-\nu+i\gamma}\) and put \(x=(z-m)/Y\). On a fixed compact interval of positive \(x\), the Mellin transform at \(1/2+it\) has phase \(\gamma\log x+t\log(z-Yx)\). Stationarity requires \(t=\gamma(z-Yx)/(Yx)\). On this band the second derivative has size \(\asymp G\) and a constant sign. The transform is \(O(Y/(\sqrt X\sqrt G))\), with arbitrary integration-by-parts decay outside an enlarged dyadic band \(|t|\asymp T\). All integrals below include the decaying tails.

For a smooth factor \(D_j(t)=\sum w_j(n/N_j)\chi(n)n^{-1/2-it}\), Mellin inversion and a shift in the auxiliary variable give a signed average of \(L(1/2+i(t+v),\chi)\) with kernel \(N_j^{iv}\widetilde w_j(iv)/(2\pi)\). For a principal character add the residue \((\varphi(q)/q)N_j^{1/2-it}\widetilde w_j(1/2-it)\). The supports make all Schwartz seminorms computable. A logarithmic factor costs a fixed power of \(\log X\). The pole term is negligible at \(|t|\asymp T\). Use the whole integrable kernel, or truncate at \(X^\eta\ll T\) for fixed \(\eta>0\) with enough derivatives to get \(O_A(X^{-A})\). Smoothness alone at a truncation of \((\log X)^2\) gives inverse log powers for a fixed derivative order. It would require additional quantitative Fourier decay to infer arbitrary inverse powers of \(X\) at exactly that cutoff.

The fourth and twelfth moments cost \(q^{O(1)}T^{1+\epsilon}\) and \(q^{O(1)}T^{2+\epsilon}\). At conductor one these are the classical fourth and Heath–Brown twelfth moments. The original Meurman monograph is from 1984. The fixed-character bound recorded in Kaneko has \(q^{3+\epsilon}T^{2+\epsilon}\). Kaneko's sharper Corollary 1.6 itself assumes prime \(q\). The Jutila–Motohashi family bound also suffices for polynomial conductor losses. An imprimitive Euler product costs at most \(q^{O(1)}\). Hölder in the individual shifts is permitted because their kernels are integrable. [Heath–Brown, 1978](https://doi.org/10.1093/qmath/29.4.443) · [Jutila–Motohashi](https://doi.org/10.1515/crll.1995.459.61) · [Kaneko, (1.10)–(1.12) and discussion following Corollary 1.6](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/motohashis-formula-for-the-fourth-moment-of-individual-dirichlet-lfunctions-and-applications/5DCDC7B095189BEA1CA5D67F30993508)

For five smooth factors the first absolute time moment of their product costs \(T^{9/8+\epsilon}q^{O(1)}\). The weights in the integral bound for the fifth moment are \(7/8\) and \(1/8\). After division by \(Y^{1-\nu}\) the exponent before tiny losses is
\[
 f_5=-\frac{1+k}{2}+\frac98(1-y+k)
     =\frac{5+5k-9y}{8}.
\]
This saves with strict slack for \(k<(9y-5)/5\), which is \(1/20\) at \(y=7/12\). With at most four pure smooth factors the cost is \(T^{1+\epsilon}q^{O(1)}\), giving \(f_0=(1+k)/2-y\). In particular the test covers the very low offsets but leaves an interval below \(k=34/75\).

The residual small group \(Q_s\) of §4 is a normalized arbitrary divisor-bounded polynomial of length \(X^{s+o(1)}\). Its normalized time \(L^{2j}\) norm costs \(X^{(js-t_0)_+/(2j)+\epsilon}\), by the mean square of its \(j\)-th power, for each fixed integer \(j\ge1\). For an \(L^p\) norm of the entire product, let \(b'=1/p-1/(2j)>0\). Give each of the \(r\) smooth factors moment order \(r/b'\le12\). The resulting normalized norm costs \(q^{O(1)}X^{\epsilon+\ell}\), where
\[
       \ell=\frac{(js-t_0)_+}{2j}
                    +\frac{(r-4/p+2/j)_+}{8}\,t_0 .                       \tag{6}
\]
One may instead bound \(Q_s\) pointwise at cost \(X^{s/2+\epsilon}\), leaving all the Hölder budget to the smooth factors. For \(r=3,\ p=1,\ j=2\), both terms in (6) vanish on the residual triple. For \(r=4,5\), \(s<1/36\) and \(t_0\ge2/5\), so \(j=14\) is admissible for \(p=1\) and \(js<t_0\). The formula tracks the small factor without replacing a Möbius polynomial by an \(L\)-function. At fixed \(k\) we may additionally split a box at any actual subset sum \(v\). Cauchy and the polynomial mean square give normalized first-moment loss \(((v-t_0)_++(1-v-t_0)_+)/2\). For the equal quintuple at \(2/5\le t_0\le3/5\), the split \(2/5+3/5\) gives total fixed-mode excess \((3/5-y)/2\). The lower bound below even tests an ideal normalized first moment of constant order.

**Sweep with its transverse width.** At fixed \(\xi\asymp G/Y\) the long-slot Mellin kernel is
\[
 K_\xi(t)=\int W_G(m)m^{-1/2}\exp(i(2\pi \xi m+t\log m))\,dm .
\]
Its center is \(t=-2\pi X\xi\), up to \(O(G)\) from the location in the support. Put \(D=GY/X,\ W=R\max(1,D)=\max(R,G)\). The effective width is \(W\), and the amplitude is \(K_0=(Y/\sqrt X)\min(1,D^{-1/2})\). Indeed the derivative across the unit scaled interval has size \(\asymp |t+2\pi X\xi|/R\) outside the central band. The second derivative inside it is of size \(D\) when \(D\ge1\). The second-derivative bound and repeated integration by parts give an integrable translated majorant of mass
\[
                             K_0 W=\sqrt X\max(1,\sqrt D).                 \tag{7}
\]
More explicitly one can use \(C_j K_0(1+|t+2\pi X\xi|/W)^{-j}\) after increasing the comparison constant for the central band. At distance comparable to \(T\) or greater, arbitrary powers of \(\min(G,R)\) are available. Thus the time moments are needed only on a fixed enlargement of \(|t|\asymp T\), up to negligible tails.

Write \(\Xi=G/Y\). In the positive Mellin majorant apply Young's convolution inequality in the center coordinate, then \(dt_{\rm center}=2\pi X\,d\xi\). For \(1\le p\le12/5\), five pure smooth factors give
\[
 \|S_B\|_{L^p(I)}
 \ll_{\epsilon} q^{O(1)} X^\epsilon\,K_0W\,\Xi^{1/p}\,
                T^{(5-4/p)/8}.
\]
Here the normalized \(p\)-moment of the product uses the \(5p\)-moment of a single factor. A sparse test mode with \(\nu=0\) has
\(\|M_{\gamma,F}\|_{L^{p'}(I)}\ll YG^{-1/2}\Xi^{1/p'}\) for \(1/p+1/p'=1\), by stationary phase in the short coordinate. At \(p=2\) this short norm is \(O(\sqrt Y)\), also the global Parseval scale for the short prime polynomial up to logs. At \(p=4/3\) the short mode uses its fourth norm. Thus the projected excess over \(Y\) is
\[
         f_0+\tfrac12(k+y-1)_+ + (5-4/p)t_0/8.                           \tag{8}
\]
The last term is \(t_0/8,\ t_0/4,\ 3t_0/8\) for \(p=1,\ 4/3,\ 2\), respectively. For mixed boxes insert (6) in place of that term. Each center is traversed once. For a fixed \(t\) the interval of contributing frequencies has width \(\asymp W/X\). Dropping this width, or setting \(K_0W=K_0\), loses the convolution normalization. AM4's local saving for centers **outside** \(M\) gives no uniform estimate on this inner annulus. For the actual short prime polynomial (4) supplies the missing \(L^2\) gain while retaining the long sum intact.

Placing the fifth factor in a pointwise bound \(q^{O(1)}T^{\delta+\epsilon}\) and the other four in the fourth moment gives fixed-mode excess \(f_0+\delta t_0\). Even the ideal value \(\delta=0\) leaves a positive excess at the following ordinate.

**A lower bound on the majorant for real polynomial coefficients.** Take \(q=1,\ k=1/4,\ z=X,\ \nu=0\), and five equal dyadic lengths \(B=X^{1/5}\). Choose the same nonnegative smooth cutoff with a positive plateau around 1 in the variable \(n/B\) for the five variables, with a logarithm in the fifth slot. Write the product as \(A(t)^4 A_{\log}(t)\), where \(A\) has coefficients \(w(n/B)n^{-1/2}\) and \(A_{\log}\) has the extra factor \(\log n\). On any interval \(J\) of a fixed positive proportion of \(T\), at either sign of time,
\[
                        \int_J |A|^4|A_{\log}|\,dt\gg T\log B .            \tag{9}
\]
The diagonal of \(\int_J A\overline{A_{\log}}\) is \(\gg T\log B\). Integration of each off-diagonal frequency costs \(O(B/|n-m|)\), giving total error \(O(B\log^2 B)\). The same argument gives \(\int_J|A_{\log}|^2\ll T\log^2 B\). Since \(T\ge X^{13/20}\), both hold with room. On the subset \(|A|<c\), the first integral in absolute value is at most \(c\,O(T\log B)\). For small fixed \(c\), the rest has \(\int |A A_{\log}|\gg T\log B\), and multiplying by \(|A|^3\ge c^3\) proves (9).

Fix the sign and constant in \(\gamma\) so the short saddle lies inside its plateau on a subinterval of length \(\asymp\Xi\). There \(|M_{\gamma,F}|\gg Y/\sqrt G\). Throughout this witness \(D=GY/X=o(1)\). In \(|t+2\pi X\xi|\le cR\) the phase variation in the long kernel, after removing a constant, is \(O(c+D)\). The positive cutoff gives \(|K_\xi(t)|\gg Y/\sqrt X\). Every \(t\) in a slightly shorter interval \(J\) of length \(\asymp T\) sees a full \(\xi\)-interval of length \(\asymp1/Y\). Tonelli and (9) prove
\[
 \int_I |M_{\gamma,F}(\xi)|\int_{\mathbb R}|K_\xi(t)|\,|A(t)|^4|A_{\log}(t)|\,dt\,d\xi
     \gg \frac{Y}{\sqrt G}\frac{Y}{\sqrt X}\frac1Y\,T\log B
     \asymp \sqrt{XG}\log B .                                             \tag{10}
\]
For the fixed-mode positive Mellin majorant the saddle on a common plateau likewise gives \(\gg Y/(\sqrt{XG})\) in the kernel on a band of length \(\asymp T\). Equation (9) gives the same scale. At this offset \(f_0\ge1/40\) and \(f_5\ge17/160\) throughout \(7/12\le y\le3/5\). Even perfect control of large values of the individual factors cannot remove the contribution (9) to this **absolute interior integral**. The signed Mellin integral, the integral of \(|M_{\gamma,F}S_B|\), and the prime exceptional count have no such lower bound from this argument. In particular the unexpanded pairing also has the elementary Parseval upper bound \(Y X^\epsilon\). The test uses an admissible arbitrary ordinate of the proposed long estimate and asserts no zero of deficit zero.

## 6. The signed second \(B\)-process

Use the quintuple, \(q=1\), \(u=n_1n_2,\ v=n_3n_4,\ U=V=B^2,\ M=B^4,\ z=X,\ B=X^{1/5}\). The first Poisson transform is AN4 (3). Work with \(\gamma<0,\ h'>0,\ H^*\asymp GM/Y,\ r=h'/u\). After the first stationary phase the leading summand has amplitude of scale \(A_0=Y/(M\sqrt G)\), times nonnegative smooth cutoffs and a common signature factor, and phase in cycles
\[
                  -\frac{Xr}{n_3n_4}
                       +c\log(n_3n_4)-c\log r,\qquad c=\gamma/(2\pi).
                                                                            \tag{11}
\]
A logarithmic cutoff is nonnegative on the chosen large box. Lower-order terms of AN4's stationary expansion have a further inverse power of \(G\). We analyze the leading term. Distinct phases are kept through the second transform.

**Reflecting one coordinate.** Fix \(n_4\). Set \(C=Xr/n_4\) and \(f_r(x)=-C/x+c\log x\). Poisson in \(n_3\) produces the integer \(d=f'_r(x_*)=C/x_*^2+c/x_*\). On a common interior band \(d\asymp T/B>0\). The positive saddle is
\[
 x_*=\frac{c+\sqrt{c^2+4dC}}{2d}.
\]
The leading dual amplitude has size \(B/\sqrt T\) relative to \(A_0\), from \(|f''|\asymp T/B^2\). Its phase is \(f_r(x_*)-dx_*+c\log n_4-c\log r\). At \(c=0\) its variable part is \(-2\sqrt{Cd}\). We retain the logarithm at nonzero \(c\). Its absolute phase can still be large.

**Reflecting two coordinates.** In scaled variables the Hessian of \(-Xr/(x_3x_4)\) has size \(T\) in each direction. Its determinant is \(3(Xr)^2/(x_3^4x_4^4)\) in the original coordinates. The log terms change the rescaled Hessian by \(O(G)\), and \(G/T=Y/X=o(1)\). On a sufficiently small fixed interior rectangle the gradient thus maps onto a region containing a rectangle of side lengths \(\asymp T/B\) at the central \(r\). By continuity and uniform nonsingularity, sufficiently close fixed relative intervals of \(r\) share a smaller such rectangle. The full gradient equations actually give
\(d_i x_i=Xr/(x_3x_4)+c\), so the positive saddle is unique for \(c<0,\ d_i>0\) because its common value \(L>0\) solves \(L^2(L-c)=Xr d_3d_4\). At \(c=0\) the dual phase is \(-3(Xr d_3d_4)^{1/3}\). The dual amplitude is \(\asymp B^2/T\) relative to \(A_0\). These stationary formulas are uniform on the smaller interior rectangle. For example, rescale coordinates by \(B\), divide the phase by \(T\) and use the quadratic stationary phase formula at the nondegenerate saddle. The compact rescaled amplitudes have bounded seminorms, the Hessian is uniformly negative definite and its inverse is bounded. Cutting off the saddle and Taylor expanding the Gaussian Fourier multiplier gives a relative \(O(1/T)\) absolute-scale error in each leading formula. Off the saddle use integration by parts. A fixed logarithmic weight costs \(O(\log X)\) in the differentiated amplitudes. [First stationary term and its uniform expansion, AN4 §§1 and 5](../wave20_1plus1_sub325_factored_dual_short/THEOREMS.md)

For **either** signed transform, differentiate the full stationary phase with respect to \(r\), holding the dual integer(s) fixed. The derivatives of the saddle coordinates cancel by the stationary equations. With the untransformed coordinate fixed in the one-coordinate case, the result is
\[
     \partial_r\Phi_{\rm dual}=-X/(x_3x_4)-c/r,\qquad
     |\partial_r\Phi_{\rm dual}|\ll X/V+G/r\ll X/V.                      \tag{12}
\]
Indeed \(r\asymp GV/Y\). Hence all pairs with \(|r-r'|\le c_0 V/X\) have phase difference \(O(c_0)\) at each common dual frequency. This includes the factor \(r^{-i\gamma}\). It also holds along the interval between the two slopes, by stability of the saddle. On the common positive plateau the leading amplitudes have the same Gaussian signature. Distinct fractions therefore can add with positive real inner product **after** either nonlinear transform.

There is a quantitative normalization cost if one next applies Cauchy in the reflected outer variables and takes absolute Gram entries. Restrict the inner indices to the fixed relative subbox in AN4 §2. It contains \(\asymp U H^*\) labelled \((u,h')\). Bin \(r\) on mesh \(c_0 V/X\). There are \(O(T)\) bins, so they contribute \(\gg(UH^*)^2/T\) ordered pairs. Exact equalities contribute only \(O_\epsilon(UH^*X^\epsilon)\), by factoring \(h'_1u_2\) and bounding tuple multiplicities. Since \(UH^*/T\asymp UM/X=B\), unequal fractions suffice. For \(j=1,2\) reflected coordinates, there are \(\asymp V(T/B^2)^j\) outer tuples on a common band, and the amplitude multiplier is \((B/\sqrt T)^j\). Taking one outer factor for Cauchy and the other for the Gram sum gives the leading positive charge
\[
 \gg A_0^2 V^2(T/B^2)^{2j}(B^2/T)^j (UH^*)^2/T
 =\frac{YM^2}{X}(T/B^2)^j .                                               \tag{13}
\]
Here and in (13) one may restrict the outer cutoffs to the common rectangle when testing this positive majorant. Equivalently, where both uncut leading amplitudes are supported the saddles remain in comparable dyadic boxes and the small-bin phase bound still applies, so adding such points introduces no opposite-sign leading contribution. The common summand in the first Poisson variable can be chosen on the plateaux of both original product weights as in AN4.

After division by \(Y^2\) the exponent is \(3/5-y+j(3/5+k-y)\). At \(k=1/4\) it is at least \(1/4\) for a single reflection and \(1/2\) for a double reflection. A successful signed proof using this Cauchy grouping would have to compensate the same-bin contribution by a negative real cross-bin contribution of the corresponding size. The elementary fact that the dual phase is a fractional power provides no such estimate. Equation (13) does not lower-bound the complete signed Gram form.

**Exact common-frequency example.** Take \(X=2^{60},Y=2^{35},B=2^{12},\gamma=-2\pi\,2^{15}\). Use \(n_3=n_4=B\) as the central sizes. Put \(u_1=B^2,\ u_2=(B-1)(B+1)\), \(h'_i=32u_i+1\). The determinant has modulus 1. The slopes lie in the same bin even with mesh \(V/(128X)\). Both first Poisson saddles are in \((3/8,5/8)\). The common reflected frequency \(d=536870905\) yields coordinate saddles in \([4096,4097]\) for each ratio, both for a single reflection at \(n_4=B\) and for a double reflection at \((d,d)\). Substitution in the monotone derivative equations brackets the roots using rational numbers only. Including the term \(-c\log r\), the difference of phases in cycles is at most
\[
 \left(X/B^2+|c|/\min(r_1,r_2)\right)|r_1-r_2|
       =2199023292416/9007198734647295 < 1/800 .
\]
The angle difference is below \(1/100\) radians since \(2\pi<8\). This is an explicit signed pair in the transformed model, independent of the zero-density argument for (1). [Exact bracket and exponents](results.json) · [Lean determinant and derivative brackets](../../lean/Sub325SignedMellinShort1Plus1/Sub325SignedMellinShort1Plus1/Transforms.lean)

For the explicit scalar tests the old boundary also has an exact certificate. On the five-equal box at \(k=1/4\), direct length, bilinear grouping and the frozen-pair strip require respectively \(y>4/5,\ y>3/5,\ y>11/15\). Throughout \(17/30\le y\le3/5\), (9)–(10) still apply and (13) has positive excess after either reflection. Even granting a normalized time mean of constant order leaves \(f_0>0\). The union of these scalar success tests, together with \(y>17/30,\ y/5<b\), projects exactly to \(b>3/25\). Necessity follows from this box. For sufficiency take \(y=3/5+(b-3/25)\) in the bilinear branch. AM4 gives the actual all-box construction above its old boundary. This projection concerns the post-reflection absolute Gram procedure. Genuine inter-bin cancellation remains undecided. [Kernel projection of the scalar tests](../../lean/Sub325SignedMellinShort1Plus1/Sub325SignedMellinShort1Plus1/Transforms.lean)

## 7. Reproduction and formal scope

The Python verifier uses integers and reduced fractions. It recomputes and compares the complete serialized certificate. The 124,497 grid-box incidences cover every sorted partition of the four tested totals at each of three bilinear ranges, with at most 12 factors and at most six forced-smooth factors. Grids are independent checks. The projection on arbitrary lists and the classification of all residual cells in §4 have proofs in the manuscript and in Lean. The verifier also computes the four density vertices (the margins are separately affine in \(a,u\) after the monotone conductor/height reductions), both Fourier-window polygons, nine mixed witnesses, nine schedules, and both stationary brackets of the common dual example. [Verifier](signed_mellin_short_lab.py) · [Certificate](results.json)

The dependency-free Lean 4.36.0 package uses the divisor definition of Nat.Prime. Its pair predicate is exactly \(\exists p\,q,\ {\rm Nat.Prime}(p)\land{\rm Nat.Prime}(q)\land p+q=n\). It checks the exact size projection, density inequalities, signed exponents, AM4 short-window elimination and genuine-prime counting with power floors and a possible final overshooting tile. The new finite energy block derives its signed annular bound from the short and long norm budgets and has an identically empty discard set. Its last theorem explicitly takes a family of analytic energy blocks. The complex integrals, external zero-free and density theorems, and analytic construction of those blocks are inputs to the written proof. The local kernel did not prove (1) end to end. [Energy-to-count theorem](../../lean/Sub325SignedMellinShort1Plus1/Sub325SignedMellinShort1Plus1/Annulus.lean) · [Rational and ordered-field transfers](../../lean/Sub325SignedMellinShort1Plus1/Sub325SignedMellinShort1Plus1/Transfer.lean) · [Axiom audit](../../lean/Sub325SignedMellinShort1Plus1/VerifyAxioms.lean)

Run the first command in the manuscript directory and the other three in the Lean package root.

~~~sh
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 signed_mellin_short_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub325SignedMellinShort1Plus1
~~~

All four commands passed. The audit includes all 93 public named theorems and reports exactly propext, Classical.choice and Quot.sound. The fresh kernel replay passed with an empty external-package list.
