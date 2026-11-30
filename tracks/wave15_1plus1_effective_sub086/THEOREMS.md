# Effective exceptional sets for sums of two primes below exponent 6/7

**Theorem 1.** Let \(E_{\mathbb P}(Z)\) count even integers \(4\le n\le Z\) for which \(p+q=n\) has no solution in primes \(p,q\ge2\). The two primes may coincide. There is an effectively computable absolute constant \(C\) such that
\[
                         E_{\mathbb P}(Z)\le C Z^{50/59}\qquad(Z\ge4).
\]
The fixed exponent is \(0.8474576271\ldots\).

**Theorem 2.** In \(X<n\le X+H\), write \(E(X,H)\) for the count with the same conditions. For \(41/59<\theta\le1\), \(H=\lfloor X^\theta\rfloor\), and \(0<d<(\theta-41/59)/2\),
\[
                         E(X,H)\ll_{\theta,d}X^{\theta-d}
\]
effectively. In particular \(E(X,\lfloor X^{7/10}\rfloor)\ll_{\rm eff}X^{279/400}\). At \(\theta=1\) the global endpoint \(d=9/59\) follows from Theorem 1. The thresholds and implied constants below are computable. No numerical value of the final \(C\) is supplied.

The same parameters give every fixed global exponent \(\alpha>277777/327777=0.8474572651\ldots\), with the constant depending effectively on \(\alpha\). The corresponding open range for the window is \(227777/327777<\theta\le1\) and \(0<2d<\theta-227777/327777\). The displayed theorems choose simple fractions in these ranges.

We use two estimates. For a close real zero, summing the squared norm over arc numerators makes the character matrix diagonal. The Fourier inner product then decays in the **difference of the zero ordinates** of each single character. This costs only a logarithm. For the mixed real–regular terms, a local character must agree with the quadratic character at every prime \(p\ge5\) of its conductor dividing the target. This reduces the conductor in the Deuring–Heilbronn estimate exactly where the real main term can be small. In the other branch we prove a fixed-modulus zero sum with damping \(21/4\), using a clipped moment and at most two initial zeros.

## 1. Effective analytic inputs

All zeros are counted with multiplicity. Write \(\rho=1-u+i\gamma\). Moduli tagged as primitive below are conductors. Write \(e(t)=\exp(2\pi i t)\). Fixed parameters in the estimates may enter both their constants and their starting points.

1. For primitive conductors \(d\le Q\), height \(T\ge3\), and \(0<v<1/5\), Pintz's (2.9) bounds the count in \(u\le v\) by
\[
 \ll_e \left(Q^{1/(1-2v)}K^{1/((1-2v)(1-4v))}
                       T^{2/(1-4v)}\right)^{(3/4+e)v}.
 \tag{1}
\]
Here \(K\) bounds the conductors of pairwise character quotients. The family choice \(K=Q^2\) is his (2.10). His Lemma 1 and (3.10) bound the multiplicity at a point by \(O(1+v\log(2QT))\), absorbed in \((2QT)^{ev}\). Alternatively one can use the stated counting corollary directly. The separation in (3.20)–(3.21) near 1 can be imposed after the single real zero in the explicit region below is removed, with the detection length in (3.45). Including that zero in an ordinary count costs one. The constants in the character estimates, finite weights and large sieve in the proof are effective. [Pintz, Theorem 1 and §3](https://arxiv.org/pdf/1804.05552) · [Published version](https://doi.org/10.4064/bc118-14) · [Heath-Brown, hybrid estimate](https://doi.org/10.1007/BF01578069)

2. On \(0<v\le1/5\), Jutila's log-free estimates (1.7)–(1.8) give \((qT)^{(2+e)v}\) for all characters at one modulus and \((Q^2T)^{(2+e)v}\) for all primitive conductors up to \(Q\), with effective constants. Huxley's (1.1) bounds the primitive count with \(k\mid d,\ d\le Q\) by \(\ll_e(Q^2T/k)^{Av+e}\) for \(0<v\le1/2\), \(A=12/5\). Thus \(k=Q=d\) gives a fixed-conductor bound, and \(Q=kL\) gives base \(kL^2T\). The extra power in Huxley's bound will only be used on intervals bounded away from zero. It comes from subdivision and large values of polynomials with effective constants. At any depth each character has \(O(\log(2d(2+|t|)))\) zeros in \(t\le\gamma\le t+1\), by the argument principle and the functional equation. [Jutila, pp. 45–48 and Theorem 1](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Huxley, (1.1) and Theorems 1–3](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf)

3. Let \(P\) grow, \(c_7=1/9.645908801\), and initially \(0<h<c_7/4\). Among primitive conductors up to \(P\), the explicit zero-free region with denominator \(\log\max(P,P|\gamma|)\) allows a single simple real zero of a primitive quadratic character. If \(1-\delta\) has \(\Delta=\delta\log P<h\), denote its conductor by \(r=P^\vartheta\). Then \(r>400000\), and
\[
 \Delta\ge {100\log P\over \sqrt r\,(\log r)^2}
        \ge {100P^{-\vartheta/2}\over\log P}.                         \tag{2}
\]
All other zeros at \(|\gamma|\le16P\) have \(u>\delta\) eventually. For a regular zero of a primitive \(\psi\) of conductor \(d\), \(u<1/7\), put \(D=(r^2d\,\operatorname{cond}(\chi_1\psi)(|\gamma|+2)^2)^{3/8}\), where \(\chi_1\) denotes the real character. The published version uses \(\chi_1\overline\psi\), the conjugate of \(\chi_1\psi\), which has the same conductor. Pintz's Theorem 4 gives
\[
 \delta \ge (1-e)(1-6u)(\log 2)D^{-(1+e)u/(1-6u)}/\log D.           \tag{3}
\]
It includes the cases of the principal character and \(\chi_1\) (§4, especially (4.15)–(4.16), (4.27)–(4.29)). The proof uses an effective contour estimate, positivity and Heath-Brown's Lemma 8.4. Its threshold \(D_0(e)\) applies because \(D\ge r^{3/4}\) and (2) excludes bounded \(r\) effectively for large \(P\). [Thorner–Zaman, Lemma 2.3 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4) · [Pintz, (2.26)–(2.27) and §4](https://arxiv.org/pdf/1804.05552) · [Heath-Brown, §8](https://doi.org/10.1112/plms/s3-64.2.265)

Two distinctions affect the numerical result. Jutila's (1.9) counts distinct functions having a zero in a unit-height box. It provides no real-gap multiplier. Pintz's density preprint and its published version both have four theorems. Its (2.12) requires \(v<e^3\), which precludes taking arbitrarily small \(e\) on \([1/10,1/5]\). We obtain a gap multiplier by combining (3) with a count on its nonempty support. Above the repulsion range we explicitly pay for (2). The fixed-modulus lemmas and the prime major-arc formula are specified in §§6–7. [Jutila, Theorem 1′](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Pintz, published Theorems 2 and 4](https://www.impan.pl/shop/publication/transaction/download/product/113108)

## 2. Major arcs and their local coefficients

Put \(Y/2<n\le Y,\ B=327777/100000,\ w=1/B,\ P=Y^w\). Choose \(0\le W\le1\), supported on \([1/8,1]\), equal to 1 on \([3/16,3/4]\), with \(j+2\) continuous derivatives. A rescaled normalized integral of \([x(1-x)]^{j+2}\) gives both transitions. Use
\[
 S(\alpha)=\sum_m \Lambda(m)W(m/Y)e(m\alpha),\qquad
 M_\rho(\xi)=Y^\rho\int W(t)t^{\rho-1}e(Y\xi t)\,dt .
\]
The arcs \(a/q+\xi,\ (a,q)=1,\ q\le P,\ |\xi|\le P/(qY)\) are disjoint for large \(Y\), since \(2P^2<Y\).

On the units the multiplier of the \(\chi\)-column is \(\tau_q(\bar\chi)\chi(a)/\varphi(q)\). Nonunits and replacing a character sum by that of its primitive inducer cost \(O(\omega(q)\log Y)\) per such sum. Orthogonality gives \(\sum_\chi|\tau_q(\chi)|^2=\varphi(q)^2\), so the pointwise replacement error is \(O(\sqrt P\log^2Y)\). The arc measure is \(O(P^2/Y)\) and \(|S|\ll Y\log Y\). Each coefficient of its square changes by \(O(P^{5/2}\log^C Y)\).

The primitive column has a pole term \(M_1\) for conductor 1, a term \(-M_{1-\delta}\) for \(\chi_1\), and its regular part. Shift the Mellin integral of \(-L'/L\) to \(\Re s=-1/2\). The regular part is minus the sum of its other nontrivial zero models, up to \(O(1+Y^{-1/2}(1+P)^2\log^C(2PY))\). Indeed the functional equation and the series at \(3/2\) bound the logarithmic derivative on the new line by \(O(\log(2d(2+|t|)))\). Integrating twice in the Mellin transform gives the displayed error. A possible residue at zero is bounded. The unit-interval zero count allows horizontal sides tending to infinity away from zeros. Plancherel gives \(\|M_\rho\|_2\le8\sqrt Y\,Y^{-u}\). For \(|\gamma|>16\max(1,Y|\xi|)\), integrations by parts in \(\log t\) give \(|M_\rho|\ll_j Y^{1-u}|\gamma|^{-j}\), since the phase derivative has modulus at least \(|\gamma|/2\).

Keep \(|\gamma|\le16\max(P/d,P^s)\) in a regular column of conductor \(d\). In a pair with one real model it suffices to keep \(16P^s\) on \(Y|\xi|\le P^s\). Off that interval the real model decays as \(O_j(Y(1+Y|\xi|)^{-j-1})\). Using the original primitive columns bounded by \(O(Y\log Y)\), and the uniform pair coefficient below, the lost linear terms are \(O_j(\mathfrak S(n)Y P^{2-sj}\log^C Y)\). For either truncation the sum over the \(O(P^2)\) primitive characters of the residual \(L^2\) norms, each divided by \(\sqrt Y\), is
\[
 \ll_j\big(P^{5/2-s(j-1)}+P^{5/2-B}+P^{9/2-3B/2}\big)\log^C Y.       \tag{4}
\]
Here each \(\xi\)-domain has length \(O(P/Y)\). Use the unit-interval count to sum the discarded ordinates. The exponents in (4) are strictly below \(-1/4\) for \(s(j-1)>10\), with an absolute power to spare.

For even \(n\) define
\[
 \mathfrak S(n)=\prod_{p\mid n}{p\over p-1}
                 \prod_{p\nmid n}{p(p-2)\over(p-1)^2}\ge1 .
\]
The lower bound follows from \(2\prod_{m\ge2}(1-m^{-2})=1\). For two primitive slots of conductors \(h_1,d\), write \(k=(h_1,d),\ a=h_1/k,\ b=d/k,\ m=ab\). Sum the absolute values of the arithmetic coefficients over all inducing \(q\) after the reduced-numerator sum. This quantity satisfies
\[
                 \mathcal A\ll\mathfrak S(n),\qquad
                 \mathcal A\ll_\epsilon\mathfrak S(n)m^{-1+\epsilon}.
                                                                         \tag{5}
\]
In particular \(\mathcal A\ll\mathfrak S(n)m^{-1/2}\), and one can use \(P^\epsilon/m\) at positive depths. The coefficient at \(q\) is the two unit Gauss sums times the transform at \(-n\) of the product character, divided by \(\varphi(q)^2\). A unit Gauss sum induced from \(d\) vanishes unless \(q/d\) is squarefree and coprime to \(d\). Its nonzero magnitude is \(\sqrt d\), by Möbius inversion and the primitive Gauss identity. Outside the lcm, the absolute Euler factor divided by the pole factor is 1 for \(p\mid n\), and \(1+2/[p(p-2)]\) otherwise. The latter product converges effectively. An unmatched conductor level must be 1 against 0. Its relative magnitude is zero for \(p\mid n\) and \(1/(p-2)\) otherwise. At a shared \(p^j\), the first two Gauss magnitudes give \(p^j\). At \(p\mid n\), the last transform has magnitude at most \(\varphi(p^j)\), giving relative factor at most 1. At \(p\nmid n\) the primitive or level-one principal cases give at most \(p^{1-j/2}/(p-2)\), at most 1 for \(p\ge5\), at most \(\sqrt3\) at 3. These local facts prove (5), since \(\prod_{p\mid m}p/(p-2)\ll_\epsilon m^\epsilon\) by separating finitely many small primes. The bounds apply to truncated \(q\)-sums and variable arc widths by extending absolute integrals. [Pintz I, §§4 and 7](https://arxiv.org/pdf/1804.05561)

**Matching at conductor primes.** Put \(r^*=\prod_{p\mid r,\ p\ge5}p\). A primitive quadratic conductor is squarefree at odd primes, with 2-part at most 8, so \(r/r^*\le24\). Suppose \(r^*\mid n\) and \(h_1=r\). For each \(p\mid r^*\) the inducing modulus has local exponent 1. The additive factor at \(p\) is constant since \(p\mid n\). Summation over the units kills the local coefficient unless \((\chi_1\psi)_p\) is principal. Consequently \(p\mid d\), \(r^*\mid k\), and, on the support of the pair,
\[
                  \operatorname{cond}(\chi_1\psi)
                  \mid [r,d]/r^*,\qquad
                  \operatorname{cond}(\chi_1\psi)\le24b .              \tag{6}
\]
Conjugation of the characters in the Gauss convention gives the same conclusion because \(\chi_1\) is real. The vanishing occurs at each modulus before completing or taking absolute values. For the pole paired with a regular zero we use the ordinary bound \(\operatorname{cond}(\chi_1\psi)\le rd\).

## 3. Character orthogonality and the ordinate Gram matrix

Choose any subset of regular zeros subject to the height of §2. Let \(R_\psi\) be their sum of models in a primitive column and \(V\) the induced arc sum. At fixed \(q,\xi\),
\[
       \sum_{a\bmod q}^{*}|V(a/q+\xi)|^2
       ={1\over\varphi(q)}\sum_{\chi\bmod q}|\tau_q(\bar\chi)|^2
                                      |R_{\chi^*}(\xi)|^2 .
\]
Integrate and extend each nonnegative integral to the entire real line. A primitive column of conductor \(d\) has multiplicative weight at most
\(\sum_{m\le P/d,(m,d)=1}d\mu_{\rm Mob}^2(m)/\varphi(dm)\ll_\epsilon P^\epsilon\).
Indeed \(d/\varphi(d)\ll_\epsilon P^\epsilon\), and \(\sum_{m\le P}1/\varphi(m)\ll\log(2P)\) by expanding \(m/\varphi(m)\) over its squarefree divisors.

For zeros of the **same** primitive character, Plancherel on \(\mathbb R_\xi\) gives
\[
 {|\langle M_\rho,M_{\rho'}\rangle|\over Y}
 \le Y^{-u-u'}\left|\int W(t)^2t^{-u-u'}e^{i(\gamma-\gamma')\log t}\,dt\right|
 \ll {Y^{-u-u'}\over(1+|\gamma-\gamma'|)^2}.
\]
Two integrations by parts in \(\log t\) suffice uniformly for \(0\le u,u'\le1\). The \(Y^{i(\gamma-\gamma')}\) phase has modulus one. The row sum of this kernel without the two depth weights is \(O(\log(2PY))\) by the unit-interval zero count, including repetitions. Summing \(2Y^{-u-u'}\le Y^{-2u}+Y^{-2u'}\) and using symmetry yields
\[
           {\|V\|_{\mathfrak M}^2\over Y}
                \ll_\epsilon P^\epsilon\sum_{\rho}Y^{-2u}.             \tag{7}
\]
Orthogonality is taken before absolute values inside a column. Thus the right side needs a count over the full primitive family only. A variable \(\xi\)-interval for each inducing modulus causes no boundary term.

At depths \(u\le u_0=1/1000\) we will also use a bound with no \(P^\epsilon\) prefactor. For two shallow regular columns, (5) and \(\|M_\rho\|_2\le8\sqrt Y\,Y^{-u}\) bound the absolute Fourier coefficient by \(\ll\mathfrak S(n)Y(\sum_{\rm shallow}Y^{-u})^2\). For one shallow and one deep column use Cauchy–Schwarz on the arcs. The shallow norm is \(\ll_\epsilon \sqrt Y P^\epsilon\sum_{\rm shallow}Y^{-u}\) by the orthogonality identity, and the deep norm will save a fixed power. The inflated norm of the residuals in (4) obeys the same bound after a factor \(P^\epsilon\). Pairing the residual with a single real model can instead be bounded by (5) and Plancherel. This accounts for all regular terms of the square.

## 4. Relative density and the continuous strip estimates

For the full height subdivide \(\log_P d\in[0,1]\) into finitely many intervals \([\alpha,\alpha+1/J]\) and use \(T=16\max(P^{1-\alpha},P^s)\). In (1) insert \(Q=P^{\alpha+1/J}, K=Q^2\) (replace a base below 3 by 3). Up to an adjustable error in the slope, the exponent of \(P\) divided by \(v\) is bounded by
\[
 {3\over4}\left({\alpha(3-4v)\over(1-2v)(1-4v)}
                         +{2(1-\alpha)\over1-4v}\right)\le
 F(v):={3(3-4v)\over4(1-2v)(1-4v)} .                                \tag{8}
\]
The affine expression is maximal at \(\alpha=1\). At linear height \(16P^s\) and \(d\le P^t\) the slope is \(tF(v)+O(e+s)\). In the same full-height slices, \(Q^2T\) has exponent at most \(1+\alpha+2/J+s\). Jutila gives slope \(4+O(e+s+1/J)\) through \(1/5\). Huxley gives exponent \(2Av+O(e+s+1/J)\) through \(1/2\). The total zero count at all depths is \(O_\epsilon(P^{2+s+2/J+\epsilon})\), by counting primitive characters and unit-height boxes in each slice.

**Use of repulsion.** For a nonempty sublevel of regular zeros \(u\le v\), (3) gives, on each of the compact intervals below with \(v<1/7\),
\[
       \Delta\gg_e P^{-(K+O(e+s+1/J))v/(1-6v)}.                       \tag{9}
\]
The ratio \(\log P/\log D\) stays bounded below. The \(K\) in (9) measures the size of \(D\), while the parameter in (1) bounds quotient conductors. At full height \(d(|\gamma|+2)\le18P^{1+s}\), \(\operatorname{cond}(\chi_1\psi)\le rd\), so \(K=3(3\vartheta+2)/8\). In particular \(K\le21/16\) if \(r\le P^{1/2}\), and \(K\le15/8\) for \(r\le P\). At linear height the ordinary choice is \(K=3(3\vartheta+2\log_P d)/8\). If \(N(v)\ll P^{F(v)v}\) up to an adjustable slope error, (9) gives
\[
 N(v)\ll_e\Delta\,P^{[F(v)+(K+O(e+s+1/J))/(1-6v)+O(e+s+1/J)]v}.    \tag{10}
\]
An empty level satisfies this automatically. Any positive power of the support inequality can be used. The square root of (10) supplies \(\Delta^{1/2}\) in (7) at its displayed slope cost. We use (9) directly with the slightly larger powers required below. For the rest of the strip the absolute gap (2), when \(\vartheta\le1/2\), charges \(1/4\) in the exponent of \(P\) per unit power of \(\Delta\), and an absorbable logarithm.

Take \(0<f\le1/2\). Call a target **attenuated** when \(r\le P^f\) and \(r^*\mid n\). For targets with \(r^*\nmid n\) we will use a constant main-term height. Multiples of \(r^*\) for \(r>P^f\) will be counted arithmetically. Put
\[
 \tau=10^{-6},\quad \mu=\tfrac12+\tau,\quad \nu=1+\tau,\quad
 U=B-\tfrac1{200000}=\tfrac{655553}{200000},\quad
 z=\tfrac4{45},\quad v_1=\tfrac{49}{500},\quad x=\tfrac4{33}.
\]
We estimate the shallow unweighted regular sum and the positive-depth norm by \(\Delta^\mu\) on attenuated targets. The scalar linear contribution must be \(\ll\Delta^\nu\). On the other retained targets the shallow sums only need \(\Delta^{1/10}\). The following table gives the slope that must lie below \(U\) in each range. The scalar weights throughout are the coefficient bounds divided by \(\mathfrak S(n)\).

| Quantity | Depth \(v\) | Required slope |
|---|---|---|
| Shallow unweighted regular, attenuated | \([0,u_0]\) | \(F(v)+\mu(21/16)/(1-6v)\) |
| Shallow unweighted regular or linear, constant height | \([0,u_0]\) | \(F(v)+(15/8)/(10(1-6v))\) |
| Shallow linear, attenuated, \(m\le P^{1/20}\) | \([0,u_0]\) | \((11/20)F(v)+\nu(39/40)/(1-6v)\) |
| Shallow linear, attenuated, \(m>P^{1/20}\) | \([0,u_0]\) | \(F(v)+\nu(21/16)/(1-6v)-1\) |
| Regular norm, attenuated | \([u_0,z]\) | \(F(v)/2+\mu(21/16)/(1-6v)\) |
| Regular norm, attenuated | \([z,v_1]\) | \(F(v)/2+\mu/(4v)\) |
| Regular norm, attenuated | \([v_1,1/5]\) | \(2+\mu/(4v)\) |
| Regular norm, attenuated | \([1/5,1/2]\) | \(A+\mu/(4v)\) |
| Linear, attenuated | \([u_0,x]\) | \(A/2+\nu(9/16)/(1-6v)\) |
| Linear, attenuated | \([x,5/24]\) | \(A/2+\nu/(4v)\) |
| Linear, attenuated | \([5/24,1/3]\) | \(3A/2-(1/2-\nu/4)/v\) |
| Linear, attenuated | \([1/3,1/2]\) | \(A+\nu/(4v)\) |

Here are the conductor details behind the linear rows. At shallow depth, \(m\le P^{1/20}\) implies \(d\le P^{11/20}\), even for the pole, and the ordinary linear \(K\) is at most \(39/40\). Count all these conductors by (8). If \(m>P^{1/20}\), (5) supplies \(P^{-1/40}\le P^{-v}\) throughout the shallow range. This accounts for the unit slope subtraction. Each primitive column is counted just once for a specified real slot, with no divisor-bound loss near zero.

At positive depths fix \(a\mid h_1\), \(k=h_1/a\). Put \(\kappa=\log_P k,\ y=\log_P a\) and bin \(\log_P b\) in intervals with left endpoint \(t\) and width \(1/J\). For each such bin Huxley with divisor \(k\) and \(Q=kP^{t+1/J}\), followed by (5), gives weighted count exponent
\[
                            A(\kappa+2t)v-y-t+O(e+s+1/J).
\]
There are \(\ll_\epsilon P^\epsilon\) choices of \(a\), and a fixed number of bins suffices. For \(h_1=r\), (6) gives \(K\le3(2\vartheta+\kappa+2t)/8+O(1/J)\), and for \(h_1=1\), \(k=1\) and the ordinary bound gives \(K\le3(3\vartheta+2t)/8+O(1/J)\). Both imply \(K\le9/16+3t/4+O(1/J)\). For \(u_0\le v\le x\) the coefficient of \(t\) after the relative charge is
\[
                       2Av-1+\frac{3\nu v}{4(1-6v)}\le0.              \tag{11}
\]
Dropping it and \(-y\) gives the first positive-depth linear row. On \([x,5/24]\), \(2Av\le1\) pays for \(t\) with (2). On \([5/24,1/3]\), \(2Av\ge1,\ Av\le1,\ t\le1-\kappa,\ \kappa\le1/2\), so
\(A\kappa v+(2Av-1)t\le2Av-1+(1-Av)\kappa\le3Av/2-1/2\).
For the last row sum \(1/(ab)\) over all \(a,b\le P\) at a cost \(O(\log^2(2P))\), and use Huxley's fixed-conductor bound at height \(16P^s\). For \(u>1/2\) the full-count norm exponent before the charge is at most 1 plus an adjustable loss. For the linear term the fixed-conductor total has exponent at most \(1+s+o(1)\). Here \(U/2>1+\nu/4\). At constant height the regular and linear slopes above \(u_0\) are at most \(A\) up to \(1/2\), without a relative charge, by full-family and fixed-conductor Huxley respectively.

**Continuous certificate and losses.** Clear the positive denominators in each row of the table and in (11). Each difference is a polynomial \(p(v)\) of degree at most three. On a closed interval \([l,h']\) write \(s_i=p(l+i(h'-l)/3)\), \(c=27s_1-8s_0-s_3,\ d'=27s_2-s_0-8s_3\). Its four Bernstein coefficients are \(s_0,(2c-d')/18,(2d'-c)/18,s_3\). They are strictly positive in all 13 cases. For example the last coefficient of the regular repulsion row is \(169729/24300000000\), the first of the following row is \(24247/18225000000\). For the former the polynomial is
\[
 4(1-2v)(1-4v)\big[U(1-6v)-21\mu/16\big]
                -\tfrac32(3-4v)(1-6v).
\]
The two rows meet at \(z\) where \((21/16)/(1-6z)=1/(4z)\). At \(\mu=1/2\) their common budget is \(F(z)/2+45/32=3.2777551258\ldots\). The stored coefficients include the full \(\tau\). The finite identities and nonnegativity of all Bernstein basis functions verify the inequalities also at irrational depths. [Full rational coefficients](results.json) · [Verifier](effective_sub086_lab.py)

For a strip \(l<u\le h'\) use its own cumulative count \(N(v)\), with any fixed nonnegative conductor weights. For \(c=1,2\) the exact upper endpoint term and layer integral are
\[
 P^{-cBh'}N(h')+cB\log P\int_l^{h'}P^{-cBv}N(v)\,dv .
\]
For (7) use \(c=2\) before taking the square root. With slope surplus \(\sigma>0\) the integral is \(O_{B,\sigma}(1)\) at zero and saves \(P^{-c l\sigma/2}\) if \(l>0\), retaining half the surplus. For depths beyond \(1/2\) use the total count with weight at \(1/2\). In shallow rows all adjustable power losses multiply \(v\). In the other rows additive powers divided by \(v\) cost at most \(1/u_0\). For instance take the density and elementary divisor-loss parameters, \(s\), and \(1/J\) equal to \(10^{-18}\), and \(j>20/s+2\). In (8) through \(v_1\) the product denominator exceeds \(0.48\). In (9)–(11), \(1-6v\ge1-6x=3/11\). The family base exponent is at most \(2+2/J+s\). Thus each of the conductor and density substitutions in a row costs less than \(100(e+s+1/J)\) in slope, or in absolute exponent for a non-log-free count. Fewer than thirty such allowances cover induction, divisor counts, the ordinate logarithm, the finite slices and mixed norms. Fixed constants such as 16 and \(J\) enter the multiplicative constant. Powers of a logarithm at positive depth are below \(P^{10^{-18}}\) effectively. These costs even after division by \(u_0\) are below \((B-U)/4\). The surviving positive-depth power also pays for the \(P^\epsilon\) in the mixed shallow/deep estimate of §3.

It follows that on attenuated targets the absolute linear error divided by \(\mathfrak S(n)Y\) is \(O(\Delta^\nu)\), the shallow regular sum is \(O(\Delta^\mu)\) and the deep regular norm divided by \(\sqrt Y\) is \(O(P^{-c}\Delta^\mu)\) for an effective \(c>0\). In particular the regular pairs contribute \(O(\mathfrak S(n)Y\Delta^{1+\tau})\). Formula (4) is small enough even when paired with a real model, by (2) and the strict margin beyond \(-(1+\tau)/4\) in each exponent. On constant-height targets the entire regular error is \(O(\mathfrak S(n)Y(\Delta^{1/10}+P^{-c}))\). The constants to this point are uniform for \(0<h<c_7/4\).

## 5. Real terms, the minor arcs and two genuine primes

The completed pole integral \(J_n=\int W(y/Y)W((n-y)/Y)\,dy\) is at least \(Y/16\) because both arguments lie on the plateau when \(|y-n/2|\le Y/32\). Inserting \(y^{-\delta}\) or \([y(n-y)]^{-\delta}\) defines \(J_{01}\) or \(J_{11}\). On the support \(y(n-y)\ge Y^2/64\), giving \(J_{01}\le J_n\), \(J_{11}\le e^{-G}J_n\), \(G=\delta\log Y=B\Delta<1\) for our final \(h\). The completed real terms are
\[
                   \mathfrak S(n)J_n-2\mathfrak S_{01}J_{01}
                                      +\mathfrak S_{11}J_{11}.          \tag{12}
\]
Their coefficients at primes outside \(r\) are the signed pole factors. The mixed term vanishes unless \(r\) is odd squarefree and \((r,n)=1\). On its support both absolute coefficient ratios to \(\mathfrak S(n)\) are at most \(\prod_{p\mid r}(p-2)^{-1}\le\sqrt{3/r}\). For the square the product character is principal, so its last transform is the Ramanujan sum, taking the values \(\varphi(p^j),-p^{j-1},0\) according as \(p^j\mid n,\ p^{j-1}\Vert n,\ p^{j-1}\nmid n\). Thus the square ratio is always at most 1 and at most \(1/3\) if \(r^*\nmid n\). In particular (12) is at least \((G/2)\mathfrak S(n)J_n\) on \(r^*\mid n\), since \(1-e^{-G}\ge G/2\) and the mixed term vanishes. Off that progression (12) is at least \(2\mathfrak S(n)J_n/3\), by the square estimate if the mixed term vanishes and \(r>400000\) otherwise. [Montgomery–Vaughan, §§5–6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz I, §7](https://arxiv.org/pdf/1804.05561)

Completing the widths and moduli for the real terms costs \(O_\epsilon(Y^{1+\epsilon}(n,r)/P)\). The real-model tails for a modulus \(q\), including \(q>P\), cost \(O(Y\min(1,q/P))\). Bound the minimum by \((q/P)^{1-\lambda}\) with \(0<\lambda<1\). The absolute square coefficient at \(r\) is at most \(r(n,r)/\varphi(r)^2\). The mixed coefficient on its support is at most \(r/\varphi(r)^2\). Thus the \(r^{1-\lambda}\) from \(q=rm\) is absorbed apart from the gcd and the totient factors. For each new prime in squarefree \(m\) coprime to \(r\), the weighted Euler increment is \(O(p^{-1-\lambda})\) off \(p\mid n\) and \(O(1)\) on \(p\mid n\). The finite product of the latter factors is \(O_\epsilon(Y^\epsilon)\) effectively by an elementary prime cutoff. Choose \(\lambda\) small enough to absorb \(P^\lambda\) as well. For the pole alone use \(r=1\).

If \(r\le P^f\), this completion is \(o(Y\Delta)\) by (2), since \(1-3f/2\ge1/4\). If \(r>P^f\), discard multiples of \(r^*\) and integers with \((r,n)>P^{3/4}\). The latter lie on progressions of step \(k\mid r,\ k>P^{3/4}\). Elsewhere the cost is \(o(Y)\). The induction error in §2 is \(o(Y\Delta)\) in the small-conductor case, as \(B>5/2+1/4\). Choose \(h>0\) effectively small using the constants of §4, with \(Bh<1\), so the regular errors consume less than half the corresponding lower bound in (12) for sufficiently large \(Y\). This is possible because their relative powers are \(1+\tau\) on the attenuated targets and \(1/10\) on the constant-height targets. Thus each retained even \(n\) has real major coefficient \(\gg Y\Delta\) if \(r\le P^f\) and \(\gg Y\) if \(r>P^f\).

For an even integer with no representation by two primes, every nonzero term of the *full* \(\Lambda W\) convolution contains a proper power \(p^k,\ k\ge2\). There are \(O(\sqrt Y\log Y)\) such powers, each fixing its partner with weight at most \(\log^2Y\). This is \(o(Y\Delta)\) in the small case by (2) and \(o(Y)\) in the large case. The minor coefficient must therefore have absolute value at least a constant times the indicated height. This step removes all proper prime powers from the exceptional-set conclusion.

Dirichlet approximation on the complementary arcs gives a reduced denominator \(P\ll q\ll Y/P\) with \(|\alpha-a/q|\le q^{-2}\). Vaughan's prime exponential-sum bound and partial summation give the first inequality below. Bessel's inequality, \(\int|S|^2\le Y\log^2Y\), and \(B\ge5/2\) give the second inequality.
\[
 \sup_{\mathfrak m}|S|\ll (Y/\sqrt P+Y^{4/5})\log^4Y,\qquad
 \sum_n\left|\int_{\mathfrak m} S(\alpha)^2e(-n\alpha)d\alpha\right|^2
                          \ll Y^3 P^{-1}\log^{10}Y.                    \tag{13}
\]
The same estimates hold for the prime-only truncated sum in §7 by subtraction of two initial sums, using the same rational approximant. The constants are effective. From (2) and (13) the small-conductor count is \(O_\epsilon(Y^{1+\epsilon}P^{-1+f})\). The large-conductor count away from the specified progressions is \(O_\epsilon(Y^{1+\epsilon}P^{-1})\). [Pintz I, Lemma 4.10 and §5](https://arxiv.org/pdf/1804.05561) · [Montgomery–Vaughan, §3](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf)

## 6. An all-modulus rectangle certificate at damping 21/4

Fix \(R\ge2,\ b_0>0\). For nonprincipal characters modulo \(q\) put \(\lambda=(1-\Re\rho)\log q\). Sum over \(\lambda\le R,\ |\Im\rho|\le R\), counting zeros with multiplicity. Suppose all such zeros in the enlarged rectangle with bound \(R+2\) have \(\lambda\ge b_0\). Then, for effectively large \(q=q(R,b_0)\),
\[
        \sum_\rho e^{-M\lambda}\le1-\min(b_0/2,1/100),
             \qquad M=21/4 .                                          \tag{14}
\]
An empty rectangle contributes zero. The height in (14) is the physical ordinate, independent of \(q\). There is no factor \(\log q\) multiplying the ordinate in the cutoff.

We use Zhao's (1.7), Lemmas 2.2–2.4, 3.1 and 3.3, for one set comprising all characters modulo \(q\). The principal character has no zero here for effectively large \(q\). Use the unrestricted branch of (3.3) with \(\phi=1/3\). For \(\lambda\ge a\) throughout the chosen set, \(x_1,y,z_1>0,\ k_0=2(2\phi+3x_1+y+z_1)\), Lemma 3.1 gives
\[
 \sum e^{-k_0\max(\lambda,L)}
 \le {1+\varepsilon\over x_1z_1}\left({1\over2}+{\phi+x_1\over y}\right)
       \sqrt{\mathcal B(\phi+x_1+y,L,a)\mathcal B(z_1,L,a)},           \tag{15}
\]
where
\[
 \mathcal B(t,L,a)={1-e^{-2(L+a)t}\over6(L+a)}
             +{1-e^{-Lt}\over L(L+a)}
             +{e^{-2(L+a)t}-e^{-Lt}\over(L+a)(L+2a)} .
\]
Multiplying the right side by \(e^{-(M-k_0)L}\) bounds the clipped tail \(\sum e^{-M\max(\lambda,L)}\). Take \(\varepsilon=10^{-6}\), and generally \((x_1,y,z_1)=(9/100,11/50,4/25)\). The complementary head sums \(e^{-M\lambda}-e^{-ML}\) for \(\lambda\le L\). [Zhao, §§1–3, version 2](https://arxiv.org/pdf/2511.05631v2)

Write \(\lambda_1\) for the first zero. If \(0<\lambda_1\le1/10\), every other \(\lambda\) is at least \(L_1=(27/25)\log(1/\lambda_1)>1\), by Pintz II, Theorems E and G. The upper cutoff \((1/3)\log\log\log q\) in Theorem G exceeds this fixed bound eventually since \(\lambda_1\ge b_0\). In (15) use \(a=0,L=1,(x_1,y,z_1)=(1/12,1/4,1/6)\). Then \(k_0=8/3\) and the coefficient in (15) is below 25. For the other zeros multiply their \(k_0\)-sum by \(e^{-(M-k_0)L_1}\). Since \((27/25)(M-8/3)>2\), their total is at most \(25\lambda_1^2\). The function \(e^{-M t}+25t^2+t/2\) is convex. At 0 its value is 1, and at \(1/10\) its value is below 1 by the exponential certificate below. This proves (14) in the first case. [Pintz II, Theorems E–G, (4.12)–(4.15)](https://arxiv.org/pdf/1804.09084v2)

On \([1/10,3/10]\) and \([3/10,2/5]\), Zhao's Lemma 2.4 gives at most one zero through \(L=1.58,1.29\) respectively. With \(a\) the left endpoint, the head is at most \(e^{-Ma}\). For the remaining three ranges use the positive function and its Laplace transform
\[
 g(u)=(2-u)^3(4+6u+u^2)/30\quad(0\le u\le2),\qquad
 F_x(v)=\int_0^2g(u)e^{-vu/x}\,du.
\]
Set \(\psi(v)=F_x(v-a)/F_x(-a),\ \xi=(16x/15)/(6F_x(-a)),\
 D=\psi(L)-\xi\). Here \(x\) is the scale of the transform. Lemma 3.3, (3.24), gives
\[
       \sum_{\lambda\le L}(\psi(\lambda)-\psi(L))\le(1-\xi)/(2D)       \tag{16}
\]
when \(D^2>\xi+\varepsilon,\ D>\sqrt{\xi}+\varepsilon\). We verify these inequalities, \(x\ge4a/5\) and \((L-a)/x<13\) in every row. Let \(s_0\) be a threshold below which at most \(m_0\) zeros occur. At \(a=0.40\), Theorems E and G give \(s_0=1.18,\ m_0=1\) if \(\lambda_1\le0.44\). At \(a=0.44\), Zhao's Lemma 2.4(5) gives \(s_0=0.92,\ m_0=2\) for \(\lambda_1\le0.60\). At \(a=0.60\), Pintz II, Theorem F gives \(s_0=0.702,\ m_0=2\) without an upper condition on \(\lambda_1\). These are bounds on the **number of zeros**, including multiplicity. [Zhao, Lemmas 2.4 and 3.3](https://arxiv.org/pdf/2511.05631v2) · [Pintz II, Theorems E–H and (8.3)](https://arxiv.org/pdf/1804.09084v2) · [Xylouris, zero tables](https://arxiv.org/abs/0906.2749)

For \(U_M(v)=e^{-Mv}-e^{-ML}\), put \(T_0=U_M(s_0)/(\psi(s_0)-\psi(L))>0\). As a function of \(\psi(v)\), \(U_M(v)\) is convex. Indeed \(-\psi'(v)\) is a positive mixture of exponentials with rates at most \(2/x<M\). Hence \(M e^{-Mv}/(-\psi'(v))\) decreases with \(v\), while \(\psi(v)\) decreases. On \([s_0,L]\) convexity puts \(U_M\) below the chord of slope \(T_0\). On \([a,s_0]\) the excess above its extension has maximum at an endpoint. Consequently the head is at most
\[
 T_0{1-\xi\over2D}
       +m_0\max(0,U_M(a)-T_0(\psi(a)-\psi(L))).                       \tag{17}
\]
The nonpositive excess on \([s_0,L]\) makes no contribution to (17).

| First-zero interval | \(L\) | \(x\) | \(s_0\) | \(m_0\) | Head upper, ppm | Clipped tail upper, ppm | Total upper, ppm |
|---|---:|---:|---:|---:|---:|---:|---:|
| \([.10,.30]\) | 1.58 | — | 1.58 | 1 | 591556 | 330145 | 921700 |
| \([.30,.40]\) | 1.29 | — | 1.29 | 1 | 207008 | 737254 | 944261 |
| \([.40,.44]\) | 1.265 | .72 | 1.18 | 1 | 160300 | 774273 | 934573 |
| \([.44,.60]\) | 1.282 | .73 | .92 | 2 | 253630 | 729437 | 983067 |
| \([.60,\infty)\) | 1.34 | .76 | .702 | 2 | 212881 | 592485 | 805366 |

Each column is rounded up **after** evaluation, including the total. To enclose \(e^{-v}\) use alternating Taylor sums of degrees 13 and 14 at \(v/16\in[0,1]\) and take the sixteenth power. For \(G(z)=F_1(z)\) expand under the integral to degree 24. The exact moments are
\[
   \int_0^2 u^j g(u)\,du={2^{j+6}\over(j+1)(j+3)(j+4)(j+6)}.
\]
They follow by integrating \((32-40u^2+20u^3-u^5)/30\). Since \(g\ge0,\ \int g=8/9,\ |z|\le2\) and \(e^4<81\), the remainder has absolute value at most \((8/9)81(2|z|)^{25}/25!\). Use all endpoint products for signed multiplication and positive intervals for inversion. The rational square-root ceiling in the laboratory is certified by integer squaring. Lean bounds the squared tail directly. All five upper bounds are less than \(99/100\), proving (14).

**Uniformity and effectivity of (14).** The rectangle and its parameters are fixed before increasing \(q\). Zhao's lemmas use the effective Burgess estimate, finite weights and Heath-Brown's effective log-derivative estimates (Lemmas 2.5, 5.2–5.3). His (2.7) bounds the number of near-one zeros for fixed height effectively by log-free density. In the log-derivative step at the horizontal edge, choose a slightly larger height from a fixed finite grid. Among heights in \([R+1,R+2]\), one is a fixed positive distance from every ordinate with \(\lambda\le R+3,\ |\gamma|\le R+3\), by that same density bound. For instance divide into \(3N+3\) subintervals where \(N\) bounds that count. An empty cell has midpoint at least half a cell from every such ordinate. Apply the estimates to that enlarged height. Omitted near-center zeros either have \(\lambda\) above the abscissa cutoff (nonnegative real transform) or are at a fixed physical distance, where the transform is \(O_{R}((\log q)^{-1})\). Equivalently remove the latter from Heath-Brown's fixed small disk using this separation before adding the bounded list in the rectangle. The gap hypothesis extends to these heights and only finitely many chosen heights occur. In the smoothed large-sieve proof the gamma integral at bounded physical imaginary shifts is bounded by \(|\Gamma(1+s)|\le\Gamma(1+\Re s)\). The detection lengths and the unrestricted \(2\phi\) charge are those in (15). Pintz II explicitly states the physical-height extension before (4.12) and its unrestricted density theorem H uses \(|\gamma|\le T\). The thresholds in these lemmas involve finite choices of test functions, power and logarithmic errors and the effective prime number theorem for the principal character. No lower bound for an exceptional gap is required in (15)–(17). In the first case \(b_0\) fixes the threshold in Theorem G. This proof uses the lemmas with proofs in Zhao and Pintz, independently of Zhao's statement at damping 5. [Zhao, §§2–3](https://arxiv.org/pdf/2511.05631v2) · [Heath-Brown, §§2,5,8–13](https://doi.org/10.1112/plms/s3-64.2.265) · [Pintz II, §§4–8](https://arxiv.org/pdf/1804.09084v2)

**Comparison with the Maynard calculation.** With \(V(t)=e^{-Mt}/B_1(t)\), the first-slot term in (7.41) is \(mB_1(l)(V(l)-V(p))=m e^{-Ml}-m B_1(l)V(p)\). After keeping the first exponential, the available negative correction is only \(-m B_1(l)V(p)\). On the published repulsion row \(L=s=1.29,\ p=2.10\), subdivided to \([.398,.400]\), the certificate at \(M=7,\ m=1\) gives \(B_1(.398)V(2.10)<4.4710\,10^{-7}\), while the corrected envelope exceeds \(2.103846\). The lab evaluates (7.38)–(7.42) with the original functions and their explicit slack. This particular subdivision and correction leave no margin for positivity. The proof of (14) uses the tabulated repulsion bounds on their full stated intervals. The exponent \(3/16\) is a critical-line subconvexity exponent. Interpolation to the line 1 gives coefficient \(3/8\) multiplying \(1-\sigma\). The \(\phi_\chi\) in the near-one Burgess estimate is \(1/4\) under the cube-free or low-order hypothesis and otherwise \(1/3\). If a common conductor is divisible by a cube, so is every padded common modulus. Our choice \(\phi=1/3\) covers them all. [Maynard, §§6–7](https://www.impan.pl/shop/publication/transaction/download/product/83060) · [Heath-Brown, Lemma 2.5](https://doi.org/10.1112/plms/s3-64.2.265) · [Pintz, (3.1)–(3.3)](https://arxiv.org/pdf/1804.05552)

## 7. Blocks without a close zero

Suppose there is no primitive real zero of conductor \(\le P\) with \((1-\beta)\log P<h\). Put \(X'=2Y\). Fix \(0<\eta<w,\ M\eta\le1\), and \(e'>0\) sufficiently small that \(w-e'>\eta,\ w<4/9-e'\). Apply Pintz I, Theorem 1, with \(P_0=X'^w\). It selects a level \(X'^{w-e'}\le P'\le X'^w\). The block \(Y/2<n\le Y\) lies in the required \([X'/4,X'/2]\). The sum here has weights \(\log p\) on primes \(X'^{1-\epsilon_0}<p\le X'\). Its major coefficient has pole contribution \(\mathfrak S(n)n\). The other terms in (2.10), (2.12) are signed ordered pairs with factors
\(\Gamma(\rho_i)\Gamma(\rho_j)n^{\rho_i+\rho_j-1}/\Gamma(\rho_i+\rho_j)\).
For depth \(H_0/\log X'\), and height and arithmetic parameter at most \(U_0\ge2\), the errors are
\[
 O_{e'}(\mathfrak S(n)X'e^{-c_{e'}H_0})+
 O(\mathfrak S(n)X'\log U_0/\sqrt{U_0})+O_{e'}(X'^{1-\epsilon_0}).
\]
All constants here belong to the effective explicit-formula theorem (see the paragraph before (2.9) and the proof through §10). Its later exceptional-set theorem is not needed. The arithmetic factors in the pairs have absolute value \(\le\mathfrak S(n)\) by the Main Lemma (7.7). Formula (1.22) gives \(d/(d,n)\le U_0\) for each retained conductor and \(d^2\le U_0\) for any zero paired with the pole. Once \(U_0,H_0\) are fixed, zeros of bounded conductors, including zeta, are excluded effectively by the fixed-modulus region and (2). Only pairs of nonprincipal zeros remain besides the pole pair. [Pintz I, Theorem 1, (1.22), (7.7) and §10](https://arxiv.org/pdf/1804.05561) · [Thorner–Zaman, §2](https://arxiv.org/pdf/2208.11123v4)

By (1) the entire candidate list at these depths and heights has cardinality at most an effective constant \(K_0(H_0,U_0,e')\) independent of \(Y\), including multiplicities. Let \(L_0=\operatorname{lcm}(1,\ldots,\lfloor U_0\rfloor)\). Every retained \(d\) divides \(L_0n\). For each subset of the candidate list whose conductor lcm \(D>X'^\eta\) remove the progression \(D/(D,L_0)\mid n\). There are at most \(2^{K_0}\) progressions, each with spacing greater than \(X'^\eta/L_0\). For every remaining \(n\) the lcm \(D\) of its retained conductors is at most \(X'^\eta\) (empty lcm 1). Lift them to
\[
          q=D\lfloor X'^\eta/D\rfloor,\qquad X'^\eta/2\le q\le X'^\eta<P
\]
eventually. Distinct primitive characters induce to distinct characters here. Extra Euler factors only have zeros on \(\Re s=0\). The no-close test was at \(P=Y^w\). It applies to each primitive conductor dividing \(q\), even though \(P'\) in the explicit formula can be larger than \(P\). In any fixed enlarged rectangle at \(q\), all zeros have
\(\lambda\ge b_0=\min(1/50,h\eta/(2w))\) for sufficiently large blocks. The fixed-modulus zero-free region supplies the first bound for regular zeros, and the test with \(\log q\ge(\eta/2)\log X'\) supplies the other for a possible real zero.

Take \(R>\max(U_0,H_0,2)\). Every retained zero is in (14), and \(M\log q\le\log X'\). Hence their sum of \(X'^{-u}\) is at most \(1-\gamma_0\), \(\gamma_0=\min(b_0/2,1/100)\), independent of \(R,H_0,U_0\). The absolute beta factor is at most
\(\int_0^1t^{-u_i}(1-t)^{-u_j}\,dt=1+O(H_0/\log X')\) by the beta integral and differentiation on \(0\le u_i,u_j\le1/4\). Also \((n/X')^{-u_i-u_j}=1+O(H_0/\log X')\) on the block. The whole non-pole contribution is bounded by \(((1-\gamma_0)^2+o(1))\mathfrak S(n)n\) after extending the absolute sum to all ordered pairs. Choose \(H_0\) and \(U_0\) successively large enough to absorb the first two remainders into half the margin, then increase \(X'\) effectively. The major coefficient is \(\gg Y\) on all remaining even integers. Formula (13) at \(P'\) now bounds their two-prime exceptions by \(O_{e',\epsilon}(Y^{1-w+e'+\epsilon})\).

## 8. Global and localized counts

For the global statement choose \(f=1/2,\ \eta=9/59\). We have
\[
 w=\frac{100000}{327777},\qquad \frac{w}{2}-\frac9{59}
       =\frac7{19338843}>0,\qquad M\eta=\frac{189}{236}<1.           \tag{18}
\]
The small-conductor energy in §5 saves \((1-f)w=w/2\). The progression \(r^*\mid n\) in the large-conductor case saves \(fw=w/2\), up to an endpoint. The gcd progressions contribute \(O_\epsilon(Y^\epsilon(YP^{-3/4}+1))\) by the divisor bound. The remaining large-conductor energy saves \(w\). In the no-close case the bounded list of progressions costs \(O(Y^{1-\eta})\) with no logarithmic factor, and its energy saves \(w-e'-\epsilon\). Take \(\epsilon,e'\) strictly inside these gaps, in particular below one tenth of the positive difference in (18) when necessary. Each block costs \(O(Y^{50/59})\) effectively. The maximum of the three effective bounds covers both sides of the zero test and its boundary. Geometric summation and the trivial bound by the length of the finite initial segment prove Theorem 1 for all real \(Z\ge4\).

For Theorem 2 start with integral \(X\), let \(Y=X+H\le2X\), and use the same proof on \(X<n\le Y\subset(Y/2,Y]\), with equality of the lower endpoints allowed. The exact progression cost at step \(D\ge1\) is \(\lfloor (X+H)/D\rfloor-\lfloor X/D\rfloor\le H/D+1\). Put
\[
             g=(\theta-1+w)/2,\qquad f=g/w,\qquad\eta=g.
\]
Since \(\theta>41/59>1-w\), \(0<g\le w/2\) and \(Mg<1\). The large-conductor and the no-close progressions each cost \(O(HY^{-g}+1)\), with constants depending on \(\theta\). The additional gcd progressions cost \(O_\epsilon(Y^\epsilon(HP^{-3/4}+1))\). Full-block energy bounds also bound energy on the window. The three resulting counts are respectively
\[
 O_\epsilon(Y^{1-w+g+\epsilon}),\qquad
 O_\epsilon(Y^{1-w+\epsilon}),\qquad
 O_{\epsilon,e'}(Y^{1-w+e'+\epsilon}).
\]
Here \(1-w+g=\theta-g\), and \(g>(\theta-41/59)/2\) by (18). Thus choosing positive losses within the slack gives Theorem 2, including the progression endpoints. More generally §7 permits any \(0<\eta<w/2\), since \(Mw/2<1\). The global argument above works with each such saving, giving every exponent greater than \(1-w/2=277777/327777\). The window argument itself only requires \(\theta>1-w=227777/327777,\ 0<d<g\). We use strict inequalities to absorb powers of logarithms in the energy. Rational parameters strictly between \(d\) and \(g\) suffice for effective constants at real interior inputs. Rounding a real starting point and its length changes at most two endpoints. In the stated example \(1/400< (7/10-41/59)/2=3/1180\).

## 9. Verification and scope of the formal statements

The laboratory regenerates the five finite rectangle rows, the small-first-zero estimate, the Maynard diagnostic, the 13 polynomial identities and the rational thresholds and transfers. It uses exact fractions, outward decimal-grid endpoints and integer square roots. The stored results include every Bernstein coefficient. [Laboratory](effective_sub086_lab.py) · [Rational results](results.json)

The standalone package uses Lean 4.36.0 with its shipped libraries. It checks the signed interval operations, both Taylor bounds, the polynomial moment identity, the finite rectangle computations and the positivity of the strip polynomials throughout each rational interval. For the Laplace transform the kernel proves that the computed box encloses **every** subsequent integrated Taylor partial sum, for either sign of the argument. Indeed the moment divided by \(2^j\) is at most \(8/9\), and after degree 24 the term majorant \((2|z|)^j/j!\) decreases by at least a factor two. This gives a radius with factor 2 in place of 81, inside the laboratory enclosure. Uniform convergence or the remainder in §6 identifies the real integral. The package also proves the finite ordinate Gram inequality, local character cancellation, matched conductor bound and the transfer from a repulsion support bound to a density factor. The rational coefficient identities yield the same strip inequalities over the reals by the Bernstein formula. [Intervals](../../lean/DeuringHeilbronnEffective1Plus1/DeuringHeilbronnEffective1Plus1/Intervals.lean) · [Rectangle](../../lean/DeuringHeilbronnEffective1Plus1/DeuringHeilbronnEffective1Plus1/Rectangle.lean) · [Schedule](../../lean/DeuringHeilbronnEffective1Plus1/DeuringHeilbronnEffective1Plus1/Schedule.lean) · [Gram bound](../../lean/DeuringHeilbronnEffective1Plus1/DeuringHeilbronnEffective1Plus1/Gram.lean)

The count is executable and equivalent to failure of a genuine two-prime sum on even inputs at least four. The global transfer starts with a Fourier split, the proper-prime-power support, a positive major-arc height, the native squared minor energy, and a discard bound. It charges each retained exception and sums all blocks, including the finite prefix. Its conclusion has integer form \(E(N)^{59}\le C'^{59}N^{50}\). To instantiate its native energy record, take the arc level divided by the logarithmic loss in (13), with absolute block-length factors absorbed in \(C'\). The major-height loss can be taken proportional to \(\Delta^{-2}\) in the attenuated branch and constant elsewhere. The reserve inequality is (18) globally and \(d<g\) locally. In the no-close global branch, its discard scale \(2^{9\lfloor k/59\rfloor}\) permits the exact progression endpoint. The localized theorem uses the exact count of multiples in the floor window and its integer upper scale, which costs only a fixed factor. The analytic estimates on Dirichlet \(L\)-functions, Fourier integrals, and their instantiation in these records are the arguments in §§1–8. The Lean theorems take this analytic data as hypotheses. [Prime pairs](../../lean/DeuringHeilbronnEffective1Plus1/DeuringHeilbronnEffective1Plus1/PrimePairs.lean) · [Global transfer](../../lean/DeuringHeilbronnEffective1Plus1/DeuringHeilbronnEffective1Plus1/Transfer.lean) · [Local transfer](../../lean/DeuringHeilbronnEffective1Plus1/DeuringHeilbronnEffective1Plus1/Localization.lean)

From the package directory run the first three commands. From the track directory run the fourth. The axiom audit traverses the transitive dependencies of every declaration in the eight nonempty package modules, allowing only the three standard logical dependencies listed in the audit file. [Axiom audit](../../lean/DeuringHeilbronnEffective1Plus1/VerifyAxioms.lean) · [Package manifest](../../lean/DeuringHeilbronnEffective1Plus1/lake-manifest.json)

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh DeuringHeilbronnEffective1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 effective_sub086_lab.py --verify
~~~
