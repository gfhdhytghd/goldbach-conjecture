# Two-prime exceptions in intervals of exponent greater than 37/265

Let \(E(X,H)\) count the even integers \(n\ge4\) in \((X,X+H]\) without a representation as a sum of two primes. The summands may coincide.

**Theorem 1.** Suppose \(37/265<\theta\le1\). For every rational
\[
 0<a\le\min(1/100,\theta-37/265)
\]
there are computable \(d_a>0,\ C_a,\ X_a\) such that, for every integer \(X\ge X_a\),
\[
             E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta-d_a}.       \tag{1}
\]
In particular (1) holds at \(7/50,\ 1/7,\ 3/20\). The constants are uniform in \(\theta\) once \(a\) is specified. The two strict inequalities in the proof meet at \((y,b)=(3/5,37/265)\). Section 7 gives the equality witnesses for the estimates.

The new estimate concerns a translated logarithmic phase over primes near \(X\). Poisson summation in one smooth factor works over part of the range. Its dual Cauchy diagonal is too large for the balanced triple. On those boxes we keep **two smooth factors** and partition the lattice points near their product hyperbola. On each resulting progression the argument of the logarithm is quadratic. Its leading coefficient gives an effective derivative estimate even on progressions through a turning point. We use the geometric partition theorem of Matomäki, Shao, Tao and Teräväinen (MSTT). [MSTT, Theorem 8.1 and its proof](https://arxiv.org/pdf/2204.03754#page=74)

## 1. Scales and analytic inputs

Write \(L=\log X,\ e(t)=\exp(2\pi i t)\), \(c=37/159\), and set
\[
 y=3/5+a,\quad b=37/265+a,\quad Y=X^y,\quad H=\lfloor X^b\rfloor,\quad h=b/y.
\]
Write \(a\) in lowest terms with positive denominator \(d\). Our choices are
\[
 j=4(d+1),\quad \eta={a\over1000(j+1)},\quad \omega={a\over10^{12}},
 \quad s_*={\omega\over(j+1)2^j},\quad v={s_*\over10^5},
 \quad \lambda={v\over10^5},\quad g={\lambda\over8},\quad d_a={\lambda\over16}. \tag{2}
\]
In particular \(ja\ge4\). We have \(b-cy=(1-c)a,\ c<h<1/4,\ y\le.61\).

Use the compactly supported \(C^\infty\) weights \(W_F(x)=w_F(x/Y)\), \(W_G(x)=w_G((X-x)/Y)\) of AK4 §1. They take values in \([0,1]\). The supports and plateaux of \(w_F,w_G\) are \([1/4,3/4],[3/8,5/8]\) and \([1/8,7/8],[1/4,3/4]\), respectively. Their derivative bounds are computable. Define \(S_i(\alpha)=\sum_m\Lambda(m)W_i(m)e(m\alpha)\). Let \(P_c=\lfloor X^\omega\rfloor,\ P=\lfloor X^\lambda\rfloor,\ Q_0=\lfloor X^{b-4\lambda}\rfloor\). At the reduced centers \(a_0/q\), use the central set \(C\) with \(q\le P_c,\ |\xi|\le P_c/(qY)\) and the wide set \(M\) with \(q\le P,\ |\xi|\le1/(qQ_0)\), where \(\xi=\alpha-a_0/q\bmod1\). Put \(A=M\setminus C,\ \mathfrak m=\mathbb T\setminus(M\cup C)\). Fraction spacing applies because \(2P_c^2<Y,\ 2P<Q_0,\ P_c/Q_0+PP_c/Y<1\). Denote the Fourier coefficient of \({\bf1}_B S_FS_G\) by \(R_B(n)\). Symmetry makes the three coefficients real.

We use three results with proofs from the preceding manuscripts.

* The conductor-pair Gauss sum and real-mode completion in AH2 §3 use \(H=o(Y),\ Y=o(X)\), the indicated cutoffs, and a bound for the regular central zeros. Section 2 supplies that bound at the new height.
* AH2 §4 proves the signed two-mode curvature estimate for the specified supports on every individual peripheral interval. Section 5 gives the density budgets for the range in which we apply it.
* AK4 §§4–5 prove the short-scale local energy estimate for \(c<h<1/4,\ p=\lambda/y>0,\ h-c>10^6p\), with \(P\asymp Y^p,\ Q_0\asymp H/P^4\). These inequalities in \(Y,H,P,Q_0\) are independent of the position of the other prime sum near \(X\). Section 6 gives the cells, the normalization and a test of the proposed higher moment refinement. Fixed dyadic factors change logarithmic lengths by \(O(1/\log X)\). [AH2, §§1–4](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md) · [AK4, §§4–6](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

## 2. Regular central zeros at height \(32(X/Y)P_c\)

Count zeros of primitive characters of conductor at most \(Q=P_c\), including zeta, with multiplicity. Put \(u=1-\Re\rho,\ M_0=1/(50\omega)\). Select the exceptional real zero \(1-\delta\) with \(\delta L<M_0\) if it exists. Put \(D=\min(1,\delta L)\) in that case and \(D=1\) otherwise. The joint low-height zero-free region and Khale's region above height 10 give \(uL\ge M_0\) for the regular zeros up to \(32(X/Y)P_c\). The height-dependent part of Khale's denominator is \(o(\omega L)\) effectively. The selected conductor \(r\), when present, exceeds 400000 and \(\delta\ge100/(\sqrt r\,\log^2r)\). [Thorner–Zaman, §2](https://arxiv.org/pdf/2208.11123v4) · [Khale, Theorem 1.1](https://arxiv.org/pdf/2210.06457)

**Lemma 2.** For \(T_F=32P_c,\ T_G=32(X/Y)P_c,\ s_F=y,\ s_G=1\),
\[
 \sum_{\substack{\rho\ {\rm regular}\\|\gamma|\le T_i}}X^{-s_i u}
                  \le 10^{-9}D^{21/20}+o(D).                            \tag{3}
\]
The error and its starting point are effective.

**Proof.** Let \(v_c=10^{-9}\). For \(D<1\) induce the regular and exceptional characters to a common modulus \(d'\le Q^2\). On \(u\le v_c\) use Jutila's repulsion formula with \(B=d'(1+|\gamma|)\). Its lower bound for \(\delta L\) is \((1-6u)L B^{-2.01u/(1-6u)}/(8\log B)\). Here \(\log B/L<.401\), or \(<4\omega\) in the short slot. For bounded \(B\) below the effective starting point the individual real gap excludes \(D<1\) eventually. Hence \(D\ge\tfrac14\exp(-.81uL)\) in the long slot and \(D\ge\tfrac14\exp(-.01uL)\) in the short slot. Both hold also for \(D=1\). [Jutila, Theorems 1–2](https://journals.msp.org/mscand/article/download/1943/1942/1974)

We detail the change to the numerical log-free bound because its prefactor enters the main term. In the Graham detector of AH2 §2 use
\[
 h_c=10^{-6},\quad W=X^{.001},\quad U=X^{.015},\quad V_c=UW,\quad
 Z=X^{.035},\quad B_0=U/L^2,\quad K(n)=e^{-n/Z}-e^{-n/B_0}.
\]
The detector weights are \(\Psi(n)=\sum_{i\mid n}\psi_i,\ \Theta(n)=\sum_{i\mid n}\tau_i\). The first coefficient is \(\mu(i)\) for \(i\le U\) and \(\mu(i)\log(V_c/i)/\log W\) for \(U<i\le V_c\). The second is \(\mu(i)\log(W/i)/\log W\) for \(i\le W\). Extend both by zero. Graham's estimate gives \(\sum\Psi(n)^2K(n)/n\le100\) eventually, by the partial summation bound \(1+2(\log(Z/U)+3)/\log W\). The principal residue of \(\sum_{(n,d')=1}\Theta(n)^2n^{-s}\) is nonnegative and at most \(2/\log W\) by comparison with the unrestricted square. These are the two untwisted estimates of AH2 (5). [Graham, *An asymptotic estimate related to Selberg's sieve*](https://doi.org/10.1016/0022-314X(78)90010-0) · [Pintz, §3](https://arxiv.org/pdf/1804.05552)

On the line \(1-h_c\) and up to height \(2T_G+L^2\), the Hurwitz bound in Khale (2.4), summed in residue classes, gives \(|L(s,\chi)|\le X^{.002h_c}\) for moduli \(\le Q^2\). The exponent divided by \(h_c\) before logarithms is at most \(2\omega+4.45(.401)\sqrt{h_c}<.002\). The initial Hurwitz terms have total cost \(O_{h_c}(q^{h_c})\). Bounded heights follow by Euler summation. [Khale, §2.2](https://arxiv.org/pdf/2210.06457#page=4)

For a zero with \(u\le v_c,\ |\gamma|>X^{2\omega}\) shift the Mellin transform of \(\sum\Psi\Theta\chi(n)n^{-\rho}e^{-n/Z}\) to Dirichlet real part \(1-h_c\). The zero cancels the Gamma pole, and the possible zeta residue costs an exponentially small error. The lcm polynomial costs \(O_{h_c}((V_cW)^{h_c})\) by summing first over the gcd. At cutoff \(B_0\) the original sum is \(1+o(1)\) because \(\Psi(n)=0\) for \(1<n\le U\). For the Gram entries \(\sum\Theta(n)^2K(n)\chi_i\bar\chi_j(n)n^{1-\rho_i-\bar\rho_j}\), the corresponding finite factor is \(O_{h_c}(W^{2h_c})\). The difference of cutoffs cancels the Gamma pole at zero. Truncate the two contour shifts at imaginary displacement \(L^2\) using Gamma decay. The respective exponents of the errors, in units of \(h_c\) before log factors, satisfy
\[
 .035(v_c/h_c-1)+.017+.002<-.01,\qquad
 .015(2v_c/h_c-1)+.002+.002<-.01 .
\]
Each detected modulus with weight \(K\) therefore exceeds \(1/2\), and the Gram error per pair is at most \(1/800\) eventually.

For zeros with \(u\le z\le v_c\), write \(m=zL,\ J_0\) for the number of selected high ordinates. Only equal primitive characters give a Gram residue, of modulus at most
\((2/\log W)e^{.07m}\min(\log(Z/B_0),2/|\gamma_i-\gamma_j|)\).
This follows by integrating the two cutoff powers on the log scale and using \(|\Gamma(1+w)|\le1\) for \(0\le\Re w\le2v_c\). Each ordinate bin of width \(1/L\) has at most \(10(1+m)\) zeros per character by the disk bound with radius \(z+2/L\). Summing the reciprocal distances over occupied bins on both sides, including the nearest two by the first entry of the minimum, costs at most \(10^7(1+m)(1+\log(2J_0))e^{.07m}\) per row. Align the phases of the detected sums. Cauchy–Schwarz gives \(J_0^2/4\le100\sum_{ij}|B_{ij}|\), where \(B\) is the Gram matrix. Absorption gives \(J_0\le 10^{11}(1+m)(1+\log(2J_0))e^{.07m}\) for \(J_0\ge1\). Since \(1+\log(2J_0)\le10J_0^{1/10}\), we have \(J_0\le e^{.09m}\) for \(m\ge10^5\) by substitution and differentiation. The low ordinates number at most \(10^{88}(10^{421}X^{198\omega})^z\le e^{.01m}\) for \(m\ge M_0\) eventually. Thus the regular cumulative count is at most \(e^{.10m}\). [Thorner–Zaman, Theorem 1.2 and Lemma 2.9](https://arxiv.org/pdf/2208.11123v4)

On this strip divide by \(D^{21/20}\) and integrate the cumulative count starting at \(M_0\), freezing it above the strip. The net decay in \(uL\) is at least \(1-1.05(.81)-.10=.0495\) in the long slot, and exceeds .48 in the short slot. This gives the numerical term in (3). For the remaining strips use \(t_c=\log_X(Q^2(T_i+1))\). In the long slot \(t_c\le2/5-a/2\) eventually, including at conductor 1. In the short slot \(t_c\le4\omega\). For \(v_c<u\le1/5\) the density slope is \(2.01t_c\). For \(1/5<u\le1/2\) it is at most \(2.5t_c\) by Montgomery. For \(u>1/2\) the total-count exponent is \(t_c\), up to powers of \(L\). The long deficits are at least \((1-2.01t_c)v_c,\ (1-2.5t_c)/5\ge a/4,\ 1/2-t_c\), respectively. Even an extra factor \(Q\) in the first strip leaves a saving greater than \(\omega\). Comparison with \(s_F\ge3/5\) saves more than \(\omega\) on all three short strips. Weighted partial summation gives \(o(D)\) since \(D\gg X^{-\omega/2}/L\). This proves (3). [Jutila, (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Pintz, Lemma 4.16](https://arxiv.org/pdf/1804.05561)

The detector handles the narrow strip adjoining 1. Retuning it alone would not prove (3) at every \(y>1/2\): for example \(y=11/20,\ u=1/4\) gives the Montgomery slope \((1-y)3/(1+u)=27/25>1\) before perturbations. Our proof uses \(y>3/5\) in the long central middle strip.

For use below we record the resulting central coefficient. At each conductor \(d'\) keep heights \(16\max(P_c/d',\sqrt{P_c})\) and \(32(X/Y)\max(P_c/d',\sqrt{P_c})\) in the two slots. Repeated integration by parts saves arbitrary powers of \(P_c\) above these cutoffs. Each regular transform has \(L^2(d\xi)\) norm at most \(4\sqrt Y X^{-s_i u}\). Sum over the numerators of a fixed modulus before taking absolute values. The absolute arithmetic sum over the common conductor multiples is at most \(4\sqrt3\,\mathfrak S(n)\) per primitive pair. Equation (3) bounds all regular contributions by \(\mathfrak S(n)YD/1000\) eventually. The model convolution \(J(n)\ge Y/4\) on the block. In the completed real model a nonzero mixed coefficient gives a gap \(>.99\,\mathfrak S J\). A zero mixed coefficient gives a gap \(\ge D\mathfrak S J/4\), or \(\ge2\mathfrak S J/3\) if some \(p\ge5\) dividing \(r\) does not divide \(n\). Completion costs \(O_\nu(YX^\nu(n,r)/P_c)\), with \(r=1\) if absent. Discard \((n,r)>\sqrt{P_c}\) and, for \(r>X^g\), multiples of \(\prod_{p\ge5,p\mid r}p\). The latter spacing is at least \(r/24\). On the retained even targets
\[
 R_C(n)\gg YD\quad(r\le X^g,\text{ exceptional zero selected}),\qquad
 R_C(n)\gg Y\quad\text{otherwise}.                                      \tag{4}
\]
In the first case \(D\gg X^{-g/2}/L\). The discard count is \(O_\nu(X^\nu(H P_c^{-1/2}+1)+24HX^{-g}+1)\). The induction error \(O(P_c^3 L^{O(1)})\) is below the smaller gap. The arithmetic estimates use exactly the weights and progression counts of AH2. [AH2, §3, (7)–(11)](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

## 3. Poisson summation and the one-factor diagonal

For a peripheral interval with \(Y\Xi=X^k\), the retained short ordinates satisfy \(|\gamma|\asymp X^k\). The long physical sum in AK4 (9) is
\[
 \mathcal P=\sum_\ell\Lambda(\ell)W_G(\ell)e(a_0\ell/q)
          W_F(z-\ell)(z-\ell)^{-u+i\gamma},\qquad z=X+O(Y).             \tag{5}
\]
The support restricts \(z-\ell\) to \([Y/4,3Y/4]\). Write \(G=|\gamma|\) in §§3–4.

Fix the other factors of a Heath–Brown box, of product \(m\asymp M_1\), leaving one smooth variable \(n\asymp N\), \(M_1N\asymp X\). Its smooth dyadic weight may include \(\log n\). Remove the factor \(Y^{-u+i\gamma}\). In \(x=(z-mn)/Y\) denote the resulting smooth amplitude by \(A_m(x)\); it contains \(x^{-u}\), the two cutoffs, and the individual \(n\)-weight. On its fixed compact support every fixed number of \(x\)-derivatives and logarithmic \(m\)-derivatives is \(O_j(1+\log X)\), uniformly for \(0\le u\le1\). Poisson summation on residue classes, followed by the **exact sum over the residues**, gives
\[
 {Y\over m}
 \sum_{\substack{h'\in\mathbb Z\\h'\equiv-a_0m\pmod q}}
 e(-zh'/(mq))
 \int A_m(x)\exp(i\gamma\log x)e(h'Yx/(mq))\,dx.                       \tag{6}
\]
The character orthogonality here is additive, and costs no factor \(q\).

At zero frequency the integral is \(O_B(LG^{-B})\) for any fixed positive integer \(B\). Outside the band \(|h'|Y/(mq)\asymp G\) with sign opposite to \(\gamma\), integration by parts gives \(O_B(L(G+|h'|Y/(mq))^{-B})\), taking the band constants sufficiently wide. Summing that bound in the congruence class costs \(O_B(LG^{-B}(1+Gm/Y))\). In the band the second derivative in \(x\) gives \(O(LG^{-1/2})\), and at most \(O(1+Gm/Y)\) frequencies occur.

Here are also the phase and differentiated error in the stationary range. Set \(\tau=h'Y/(mq\gamma)\), \(x_0=-1/(2\pi\tau)>0\). In this band \(x_0\) stays in a fixed compact subset of \((0,\infty)\), including when the stationary point is outside the support. Substitution \(x=x_0 w\) removes the factor \(\exp(i\gamma(\log x_0-1))\). The remaining phase is \(\gamma(\log w-w+1)\), independent of \(m,h'\). Near \(w=1\) substitute \(s=\operatorname{sgn}(w-1)\sqrt{2(w-1-\log w)}\). This is a smooth coordinate with derivative 1 at 1. The Gaussian integral gives the leading amplitude \((2\pi/G)^{1/2}e^{-i\,\operatorname{sgn}(\gamma)\pi/4}x_0 A_m(x_0)\) and error \(O(LG^{-3/2})\). Indeed Fourier inversion for the compact amplitude bounds the error by \(O(G^{-3/2}\int (1+t^2)|\widehat A(t)|\,dt)\) in the new coordinate. Four bounded derivatives suffice. Away from 1 integrate by parts. Any fixed number of logarithmic derivatives in \(m,|h'|\) **after demodulation** acts only on the smooth amplitude and gives the same orders with computable constants. In the extracted phase \(x_0^{i\gamma}\) the variable factors are \(m^{i\gamma}|h'|^{-i\gamma}\); the other oscillatory factor is exactly \(e(-zh'/(mq))\). We use absolute values in the Poisson cell, so no expansion error is multiplied by a derivative of this last phase.

Summing (6) trivially over \(m\asymp M_1\) with divisor-bounded coefficients gives, up to \(Y^{-u}X^\epsilon\) and fixed logs,
\[
                   Y G^{-1/2}+M_1G^{1/2}.                               \tag{7}
\]
Thus the smooth factor size \(N=X^\nu\) is covered with a strict margin when \(1-\nu+k/2<y\). At the worst ordinate \(k=y-b+O(\lambda)\) the corresponding zero-perturbation condition is \(1-\nu<(y+b)/2\). In the proof we use (7) for \(k\ge1/16,\ \log_X M_1+k/2\le y-a/4\), with harmless constant dyadic factors.

**Why the dual length is insufficient.** At \(q=1\) Cauchy in \(m\) applied to the dual sum has diagonal scale
\[
 (Y/(M_1\sqrt G))^2\cdot M_1^2\cdot(GM_1/Y)=Y M_1 .
\]
Large dual length \(GM_1/Y\) leaves the squared excess \(M_1/Y\) over \(Y^2\). There is also a physical counterexample to a bound uniform in an arbitrary grouped coefficient. Take \(z=X,\ M_1=X^{2/3},\ N=X^{1/3},\ 1/2<y<2/3\). For \(3N/4<n<9N/10\), the constraint \(3Y/8<X-mn<5Y/8\) gives \(\gg Y/n\) integers \(m\in[M_1,2M_1]\). Each such \(m\) occurs for only one \(n=n_m\), since \(m>Y\). For all \(n\) on the full weight support there is likewise at most one per \(m\). Give these \(m\)'s the coefficient \((X-mn_m)^{-i\gamma}\), and set all other coefficients to zero. With nonnegative cutoffs equal to one in the specified ranges the sum is \(\gg Y\) at \(u=0,q=1\). This example explains why we retain the internal smooth factors in the next argument. It makes no assertion about the actual von Mangoldt coefficients.

## 4. The high-offset estimate

**Lemma 3.** Suppose \(1/16\le k\le y-b+8\lambda,\ X^k/10\le G\le32X^k\). Uniformly for \(q\le P,\ z=X+O(Y),\ 0\le u\le1\),
\[
                         |\mathcal P|\ll_a Y^{1-u}X^{-s_*}.              \tag{8}
\]

**Derivative budget.** Let \(D_j=2^j\) and let a sum run over a subinterval of length \(O(B)\). Suppose its real phase in cycles has fixed-sign \(j\)-th derivative with magnitude between constants times
\[
          F X^{-\Delta}/B^j \quad\hbox{and}\quad F/B^j,\qquad
 B\ge X^{a/2},\quad X^{1/32}\le F\le X,\quad 0\le\Delta\le a/100 .
\]
Then its modulus is \(O_a(BX^{-100s_*})\). To see this, the three terms in the explicit derivative test after division by \(B\) are bounded by constants times
\[
 (X^\Delta/B)^{2/D_j},\qquad (FX^\Delta/B^j)^{1/(D_j-2)},\qquad
 (F X^{-\Delta})^{-2/D_j}.
\]
Apply the test with the actual subinterval length; after multiplication by that length all three powers of length are nondecreasing for \(j\ge3\). Lengths at most \(j+1\) cost \(O(j+1)\). The three saving numerators are at least \(3a/10,\ 9/10,\ 1/40\) before multiplying by \(2/D_j,\ 1/(D_j-2),\ 2/D_j\) respectively. This uses \(j\log_X B\ge2\). All three savings exceed \(100s_*\), as do \(\eta,a/4\). Fixed constants in derivative comparisons may depend on \(j\). [Arias de Reyna, inequality (2)](https://arxiv.org/pdf/2407.02094)

**Factor cover.** Apply the order-six Heath–Brown identity at \(2X\):
\[
 \Lambda=\sum_{i=1}^6(-1)^{i-1}{6\choose i}
 (\mu {\bf1}_{n\le(2X)^{1/6}})^{*i}*{\bf1}^{*(i-1)}*\log
 \quad\text{on }[1,2X].
\]
Indeed the error from expanding the binomial has as a factor the sixth convolution power of \({\bf1}_{n=1}-(\mu{\bf1}_{n\le(2X)^{1/6}})*{\bf1}\), whose support starts above \(2X\) after taking that power. Smooth dyadic partitioning retains the Möbius cutoff. Grouped coefficients are \(O_{a,\epsilon}(X^\epsilon)\), including fixed powers of \(L\), for any specified \(\epsilon>0\). There are \(O(L^{12})\) boxes. Normalize each logarithmic size by the log of the product of its dyadic lengths so that the sizes sum to 1. That product is \(\asymp X\). Any size at least \(1/5\) is smooth for large effective \(X\).

Order sizes in decreasing order and call the first two \(x,z_2\), padding by zero if necessary. The following choices use actual disjoint factors.

1. If \(x\ge3/5\), keep this smooth factor. For its complementary exponent \(m_0=1-x\), use (7) whenever \(m_0+k/2\le y-a/4\). Otherwise fix the complement and apply the derivative budget directly in the smooth variable. Its natural length \(B=Y/m\gg X^{1/5+a}\), \(m\asymp X^{m_0}\). The \(j\)-th derivative of \((\gamma/2\pi)\log(z-mn)\) has magnitude \(\asymp_j G/B^j\); the additive linear term vanishes on differentiation. Partial summation removes the smooth amplitudes with cost \(O(Y^{-u}L^{O(1)})\).
2. A factor, pair, or prefix of total size in \([2/5,3/5]\) and its complement give a bilinear box. A single \(x\) in this range suffices. If \(x<2/5\), test \(x+z_2\). When \(x+z_2\le2/5\), every factor after the first has size \(\le1/5\). Start with the first and append factors until the total reaches \(2/5\); it is then at most \(3/5\).
3. In the remaining case \(x\le2/5,\ x+z_2\ge3/5\), both of these factors have size \(\ge1/5\). Freeze the rest, whose total exponent \(r_0\) is at most \(2/5\). The two remaining factors are separately smooth.

One can use either indicated estimate on a shared face. Converting normalized sizes back to \(X\) changes the displayed length comparisons only by fixed factors.

**Bilinear box.** Write the actual sizes \(M_1\ge N_1,\ M_1N_1\asymp X\) and put \(K_1=Y/M_1,\ B=Y/N_1\). Then \(K_1\gg X^a,\ B\gg X^{1/10+a}\). Partial summation in the product reduces the physical weights to a sharp subinterval \(J\) of \(X-Y\le\ell\le X\) where \(z-\ell\asymp Y\), at cost \(O(Y^{-u})\). Cauchy in \(m\asymp M_1\) removes its coefficient. Expand the square in \(n,n+d'\); the common \(m\)-support is an interval of length \(O(B)\) and \(|d'|\ll K_1\). The small differences \(|d'|\le K_1X^{-a/4}\), including the diagonal, cost \(O(X^{-a/4}M_1N_1K_1B)\) before divisor losses. For the other differences the \(j\)-th derivative of the difference phase has fixed sign and size
\[
 B^{-j}G|d'|/K_1
\]
up to constants depending only on \(j\). Indeed the derivative of \(n/(z-mn)\) in \(n\) is \(z/(z-mn)^2\asymp X/Y^2\), and both endpoint ratios have size \(\asymp N_1/Y\). Apply the mean-value theorem to their \(j\)-th powers. The remaining linear twist has zero \(j\)-th derivative. Here \(F=G|d'|/K_1\) lies between \(X^{1/32}\) and \(X\) eventually. Summing the derivative estimate and using \(M_1N_1K_1B=Y^2\) gives the saving after taking the square root. This is the calculation of AK4 (7), with the larger shift supplied by the narrower grouping range. [AK4, Lemma 3](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

**Two smooth variables.** Fix the complementary integer \(r\asymp X^{r_0}\), \(r_0\le2/5\), and put
\[
 X'=(X-Y)/r,\quad H'=Y/r,\quad U_1\asymp X^{z_2},\quad
 B_0'=(H'^3/X')^{1/4},\quad Q_*={U_1\over(H'X')^{1/4}} .
\]
Here \(U_1\) is the smaller smooth length, \(U_1\ll\sqrt{X'}\). We seek cancellation in the sum over \((m,n)\) with \(X'<mn\le X'+H'\), \(m\asymp U_1\). Uniformly
\[
 B_0'\asymp X^{(3y-1-2r_0)/4}\gg X^{3a/4},\qquad
 H'Q_*/U_1=B_0'.                                                       \tag{9}
\]
For three equal physical factors, freezing one gives \(r_0=z_2=1/3\). Already at \(y=3/5\), the exponents of \(Q_*,B_0'\) are \(1/10,1/30\) respectively. This is the balanced triple for which the one-factor dual diagonal in §3 has squared excess exponent \(1/15\).

If \(Q_*<2\), fix \(m\) and sum in \(n\) with natural length \(H'/m\gg B_0'\). The affine-log derivative test in case 1 gives \(O_a(H'Y^{-u}L^{O(1)}X^{-100s_*})\) after summing over \(m\).

If \(Q_*\ge2\), use \(Q=\lfloor Q_*\rfloor,\ B=H'Q/U_1\asymp B_0'\). Then \(H'\ge X'^{1/3}\) and \(U_1/H'\le Q\le U_1/(H'X')^{1/4}\) for large \(X\). MSTT Theorem 8.1 partitions this lattice strip, with the dyadic condition on \(m\), into progressions of spacing \((s,-t)\), \(1\le s\le Q,\ t\asymp X's/U_1^2,\ (s,t)=1\). For each \((s,t)\) there are \(O(U_1^3/(X'Q^2s))\) progressions, each of length \(O(B)\). Their points obey \(|sn-tm|\ll U_1/Q\) by the Farey sectors in the proof, equation (8.10). The number of \(t\)'s for each \(s\) is \(O(X's/U_1^2)\). Consequently the total number of progressions is \(O(U_1/Q)=O(H'/B)\); the total number of points with \(s<QX^{-\eta}\) is \(O(H'X^{-\eta})\), also when that set is empty. All constants in these geometric estimates are effective: the proof uses rational approximation to \(n/m\), intersection with \(sn+tm=\mathrm{constant}\), and integer spacing. [MSTT, Theorem 8.1, (8.5)–(8.10)](https://arxiv.org/pdf/2204.03754#page=74)

On any remaining progression parametrize \(m=m_1+s i,\ n=n_1-t i,\ 0\le i\ll B\), starting at its first point. For \(\zeta=i/B\), write
\[
 (z-rmn)/Y=p_0+p_1\zeta+p_2\zeta^2=:P_2(\zeta).
\]
We have \(|p_0|+|p_1|\ll1\), using the strip for \(p_0\) and the Farey bound for \(p_1\). Moreover
\[
 p_2={rstB^2\over Y}\asymp {r X' s^2 B^2\over Y U_1^2}
       \asymp(s/Q)^2,\qquad X^{-2\eta}\ll p_2\ll1.                     \tag{10}
\]
The last comparison uses \(Q\asymp Q_*\). Restrict to the real subintervals on which \(1/4\le P_2\le3/4\), at most two. The product constraints and the smooth \(n\)-cutoff only introduce a bounded number of subintervals or weights of bounded variation. More explicitly, \(m,n\) vary monotonically and \(mn\) turns at most once, so by partial summation the total cost of the two individual cutoffs, the two product weights and \((z-rmn)^{-u}\) is \(O(Y^{-u}L^{O(1)})\). The additive twist \(a_0rmn/q\) is quadratic in \(i\).

Write \((\log P_2)^{(j)}=R_j/P_2^j\) for the derivative in \(\zeta\). The recurrence \(R_1=P_2',\ R_{l+1}=P_2R_l'-lP_2'R_l\) gives degree \(j\) and leading coefficient \(2(-1)^{j-1}(j-1)!\,p_2^j\). Upper bounds for all its coefficients depend only on \(j\) and the fixed support constants. Remove intervals of radius \(X^{-\eta}\) about the real parts of its at most \(j\) complex roots, counted with multiplicity. They contain \(O_j(1+BX^{-\eta})\) integer parameters. On each remaining component \(R_j\) has constant sign. Factoring \(R_j\) over \(\mathbb C\) bounds its modulus below by \(\gg_j X^{-3j\eta}\). As \(P_2\asymp1\), the derivative of the phase in cycles in \(i\) therefore satisfies the derivative budget with \(F=G,\ \Delta=4j\eta\). The constant \(2\pi\) and the comparison constants fit the spare \(j\eta\). This argument also treats double roots and critical points of \(P_2\).

It follows that each progression costs \(O_a(Y^{-u}L^{O(1)}B X^{-100s_*})\), including removed indices. Sum over progressions and over the small denominators, then over the dyadic \(r\)'s using \(\sum_{r\asymp X^{r_0}}Y/r\ll Y\). This proves a power saving for every two-smooth box. In all cases one may use \(X^{s_*/100}\) for each of the finitely many grouped coefficient bounds. The bilinear square costs at most four such factors; \(\log^{O(1)}X\) and the dyadic sum fit inside the remaining margin. This proves (8).

## 5. Low and high peripheral offsets

**Lemma 4.** Uniformly on the target block, \(R_A(n)\ll_a YX^{-g}L^{O(1)}\) with a strict spare power.

Split the two sides of each annulus into dyadic possibly clipped intervals \(\Xi\le|\xi|\le2\Xi\). Write \(X^k=Y\Xi,\ t=1-y+k\). The endpoints give \(\omega-2\lambda\le k\le y-b+8\lambda\), including the effects of floors. Expand the short polynomial on units and induce primitive characters. The induction error after integration is \(O(YP^2 Q_0^{-1}L^{O(1)})\). In the smooth explicit formula keep short ordinates of sign opposite to \(\xi\) with \(X^k/10\le|\gamma|\le32X^k\). The wrong sign, the pole, a real zero and the other off-band transforms save arbitrary powers of \(X\) by integration by parts in the scaled variable, since \(k\ge\omega-2\lambda>0\). For the long expansion when used below the band is \([X^t/10,32X^t]\), and the frequency in the scaled support is \(\asymp|\gamma|Y/X\). Summing omitted unit-ordinate bins then costs an additional factor \(X/Y\), absorbed by the choice of the differentiation order. The trivial-residue error \(O(1)\) per polynomial times the other polynomial and the arc widths is harmless, also when paired with the short sparse part of supremum \(O(YX^{2v})\). We allow \(O(P^4 L)\) center/character/interval terms. [AH2, §4](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md) · [AK4, Lemma 4](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

For \(u>v\) in the short slot, the squared norm on \(I\) of any subset of the retained transforms for one primitive character is \(\ll YL^{O(1)}\sum Y^{-2u}\). This follows by Plancherel and two integrations by parts in \(\log(x/Y)\); the normalized Gram kernel decays as \((1+|\gamma-\gamma'|)^{-2}\) and has polylogarithmic row sums. The first two density slopes in \(X\)-units are \(2.01(k+2\lambda)\) and at most \(2.5(k+2\lambda)\). Both are \(\le2y-1/25\): for the larger slope the deficit is at least \((5b-y)/2-25\lambda>1/25\). Past \(u=1/2\) the total-count exponent is at most \(k+2\lambda\le y-1/25\). Partial summation yields \(O(X^{-v/25}L^{O(1)})\) for the weighted count. Periodic Parseval gives \(O(\sqrt Y L)\) for the norm of the actual long prime polynomial. Thus the bulk pays for all centers and the target saving, since \(v/50>4\lambda+g\). The remaining short modes \(u\le v\) number \(O_a(X^{2v})\) per character by Jutila and \(2.01(k+2\lambda)<2\). Classical Montgomery and Jutila estimates suffice in both uses.

**Low offsets, \(k\le1/16\).** For two retained modes the same-sign spatial phase \(\gamma_1\log x+\gamma_2\log(s-x)\) has second derivative of magnitude \(\gg\Xi/Y\). The integral over \(x\) therefore costs \(O(YX^{-k/2}Y^{-u_1}X^{-u_2})\). The sharp frequency interval contributes the kernel \(K_I(s-n)=\int_I e((s-n)\xi)d\xi\) of \(L^1\)-norm \(O(1+L)\) on the supporting interval of length \(O(Y)\). This proves the two-mode estimate including clipped pieces. In the long slot use the count exponent at \(s=t+2\lambda\le.47\). After division by \(Y\) and suppression of the short weight, the long exponent is bounded as follows.

* On \(0\le u\le1/5\), it is \((2.01s-1)u-k/2\le-k/2\).
* On \(1/5\le u\le1/2\), put \(f_s(u)=3su/(1+u)-u\). The identity
  \[
  (1+u)\big(f_s(u)-f_s(1/5)\big)=(u-1/5)(5s/2-1-u)
  \]
  bounds \(f_s(u)\) by \(f_s(1/5)\). Thus \(f_s(u)-k/2\le-a/2+\lambda\).
* On \(u\ge1/2\), the total count gives \(s-u-k/2\le-1/16\).

The same exponents apply after weighted partial summation on each strip, up to logarithms. The savings pay \(2v+4\lambda+g\), including the inner edge \(k=\omega-2\lambda\). The restriction on the middle strip matters. For example \(y=.61,\ k=1/5,\ t=.59<y,\ u=1/3\) gives \(f_t(u)-k/2=11/1200>0\). Checking only the critical line in the proposed \(k\le1/5\) split misses this point. [AH2, Lemma 4 and the density calculation in §4](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md)

**High offsets, \(k\ge1/16\).** Keep the long prime polynomial intact. For each sparse short-zero transform, expanding this polynomial and setting \(z=x+\ell\) in the convolution gives, up to a constant of modulus one, \(\int K_I(z-n)\mathcal P\,dz\). All sums are finite or already truncated, and the physical weights are compactly supported. Equation (8) and the kernel norm give \(O_a(YX^{-s_*}(1+L))\) per mode. Here \(s_*>2v+4\lambda+g\). This proves Lemma 4 on both offset ranges.

## 6. The short-slot polytope and the eighth-moment test

For clarity we state the short-scale estimate used in counting. If \(\alpha\notin M\), AK4 Lemma 5 gives
\[
 \int_{\|\xi-\alpha\|\le1/(2H)} |S_F(\xi)|^2\,d\xi
             \ll_a Y X^{-\lambda/2}L^{O(1)} .                            \tag{11}
\]
To check the change of parameters, use \(p=\lambda/y,\ V=Y^p,\ e_0=h-c>10^6p\). Approximation of order \(P\) gives \(q\le P,\ 1/(qQ_0)<w=|\alpha-a_0/q|\le1/(qP)\) and \(qwH\gg V^4\). MRT harmonic localization with parameter \(P^{-1/3}\) has squared relative error \(O(V^{-2/3}L^{O(1)})\). The mean-value integral is (11) of AK4 with \(B=wH,\ wYV^{-1/2}\ll T\ll wYV^{1/2},\ \log_Y T=\tau\in[2/3,1]\) after harmless constant enlargements; the unpadded upper limit is \(O(wYV^{1/3})\). One works on the short scale alone. [MRT, Proposition 5.1(i)](https://arxiv.org/pdf/1707.01315v3#page=42) · [AK4, §§4.1–4.2](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

For the **short** Heath–Brown identity use order five. A grouped size in \([V^2,H/V^2]\) gives the Type II bound. Otherwise greedily group the factors smaller than \(V^2\); they either reach the Type II range or have product \(N\ll V^2\). Each remaining size exceeds \(H/V^2\), hence is smooth, and there are at most four. The one- and two-factor estimates use the selected-interval fourth moment, with \(T_0=V^2\sqrt T\). Its required range \(T^{1/2+\epsilon}\ll T_0\ll T^{2/3}\) holds with a small specified \(\epsilon\), since \(2p<(1-h)/6\). The Type II, smooth pair, and log-ratio diagonal budgets retain their separate \(V^{-2/3}\) leading powers, with at most \(V^{1/12}\) additional cost in the pair estimate. [MRT, Proposition 2.13](https://arxiv.org/pdf/1707.01315v3#page=24) · [AK4, §4](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

For three or four smooth factors take \(m=m_1\le\cdots\le m_l,\ \sum m_i\le1,\ M_1=Y^m,\ K=H/V^3\). Dyadic constants at shared faces cost fixed factors; one may equivalently enlarge the closed tests by \(O(1/\log Y)\). With \(U(t)\) the normalized sum of maximal log-ratio polynomials at shifts \(d'\ll M_1/K\), the two fourth-moment inputs are
\[
 \sum_i U(t_i)^4\ll_a Y^p(M_1^4+T M_1^{5/2}K^{-3/2}),\qquad
 \int_T^{2T} U(t)^4dt\ll_a Y^p(KM_1^4+T M_1^{5/2}K^{-1/2}).
\]
The first uses \(\sqrt T\)-separated ordinates. The second retains \(dt=(M_1/d')\,dz\) for each dyadic shift. The prerequisites \(T\gg M_1^2,\ T/K^5\ll1,\ M_1^2/K^4\ll1\) follow from \(1-h>2/3,\ 5(h-3p)>1,\ 4(h-3p)>2/3\). At fixed character put \(D_l=\sum_{i=2}^l(lm_i-\tau)_+\). The normalized continuous tests and the two discrete tests are
\[
 \begin{aligned}
 C_1&=4m-\tau-3h+D_l,& C_2&=5m/2-9h/2+D_l,\\
 B_1&=4m-4h-\tau/2,& B_2&=\tau/2+5m/2-11h/2.
 \end{aligned}
\]
These follow respectively by Hölder with the complementary \(8/3\)-moment, and by the third moment of the selected interval masses in the Jutila estimate. At low heights the fixed-character smooth sixth moment has a strict saving below \(Y^{3m_i}\). An effective proof splits its raw values at \(M_i^{3/4}\) and applies the classical row-sum estimate to the square polynomial on the upper range. The subinterval length for that estimate is a sufficiently small multiple of the fourth power of the raw squared-polynomial level divided by its squared length. Thus the alternative invocation of a large-values \(o(1)\) in AK4 is unnecessary. [AK4, Lemma 6 and §5](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

| Box | Height cell | Budget |
|---|---|---|
| Three smooth | \(\tau\le49m/20\) | Effective sixth moment for each factor |
| Three smooth | \(49m/20\le\tau\le11c-5m\) | \(B_1,B_2\le-4e_0\) |
| Three smooth | \(11c-5m\le\tau\) | \(C_1,C_2\le-3e_0\) |
| Four smooth | \(\tau\le15c-10m\) | \((\tau-h)/14+5m/7-h\le-15e_0/14\) |
| Four smooth | \(15c-10m\le\tau\) | \(C_1,C_2\le-1/4\) |

The fourth-moment reduction, including the Robert–Sargos estimate after the \(B\)-process, is proved for these exact cells in AK4. For instance on the triple high cell \(D_3\le\max(0,3-6m-\tau,3-3m-2\tau)\). At \(h=c\) the three resulting bounds on \(C_2\) are \(5/6-9c/2,\ 7/2-31c/2,\ 37/6-53c/2\); only the last reaches zero. On triples and quadruples the structural spare powers pay the \(40p\) allowance in the moment argument. Thus (11) holds for the complete short polynomial. The exact certificate enumerates all active positive-part tails, including equal-length faces. [AK4, §§5.2–5.3](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

**Testing the ordinary eighth moment and a different low-height switch.** At \(m_i=1/3,\ \tau=142/159\), take moment data with support exponent \(R=36/53\) and normalized level exponent \(V_0=17/318\). Then
\[
 R+4V_0=\tau,\quad R+6V_0=3m,\quad R+8V_0=176/159<4m,\qquad
 R+(16/3)V_0=(\tau+6m)/3 .
\]
This saturates the complementary interpolation while satisfying the ordinary eighth moment with slack. The raw level \(s=V_0+m/2=35/159\) obeys the smooth pointwise bound and lies below \(7m/10\). If one applies the squared-polynomial large-values bound even at this level, its time term \(\tau+24m/5-8s\) exceeds \(R\), as does the classical reflected time term \(\tau+8m-12s\). The ordinary sixth moment gives equality at \(3m\). These data can be realized by a constant level on a measurable set of that measure for the abstract moment inequalities. Thus adding that eighth moment or moving the split among these level tests alone cannot exclude the equality exponents. This is a constraint on the inequalities; actual values of the Dirichlet polynomials need not realize these data.

## 7. Counting, effectivity and equality

A constant multiple of the squared sinc majorant of the target block has Fourier kernel \(O(H)\) supported on \(\|\alpha-\beta\|\le1/(2H)\). In the double integral over \(\mathfrak m^2\), use \(2|F_\alpha G_\alpha F_\beta G_\beta|\le |F_\alpha G_\beta|^2+|F_\beta G_\alpha|^2\). The center of each local short integral is outside \(M\). Equation (11) and periodic Parseval for \(S_G\) give
\[
 \sum_{X<n\le X+H}|R_{\mathfrak m}(n)|^2
                 \ll_a H Y^2 X^{-\lambda/2}L^{O(1)} .                   \tag{12}
\]
The convolution on the full circle uses nonnegative weights. A proper prime power in either slot determines the other integer. The weighted cost at one target is \(O(\sqrt X L^3)\) since the number of proper powers up to \(2X\) is \(O(\sqrt X L)\). This is \(o(YD)\) on the small-conductor branch of (4) and \(o(Y)\) otherwise, since \(y>1/2+g\). Lemma 4 fits inside both gaps. For a retained even integer with no prime-pair representation, \(|R_{\mathfrak m}(n)|\gg YD\) or \(\gg Y\), respectively. From (12) the retained count is \(O_a(HX^{-\lambda/2+g}L^{O(1)})\). Add the discard count following (4), taking \(\nu>0\) small enough for completion and for \(\nu<\min(g-d_a,\omega/2-d_a,b-d_a)/10\). By (2) each term is \(O_a(X^{b-d_a})\). Equal primes are allowed throughout. [MRT, Proposition 3.1](https://arxiv.org/pdf/1707.01315v3#page=32) · [AK4, §6](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md)

Tile \((X,X+\lfloor X^\theta\rfloor]\) with complete blocks of length \(\lfloor z^b\rfloor\), starting at the first remaining integer minus one. Only the final block can overshoot. The starts lie in \([X,2X]\), lengths are \(\asymp X^b\), and \(b\le\theta\). Summing \(O(1+X^{\theta-b})\) block bounds proves (1). For the finite formal transfer, use the common scale \(S=\lfloor X^{d_a}\rfloor\). At each start use one fourth of the relevant positive central bound as the gap. The two pointwise costs are eventually at most that gap. The discard count times \(S\) is bounded by a computable constant times the local length; so is the far energy times \(S\) divided by the squared gap. For \(X\) large each local length is positive and at most \(2\lfloor X^\theta\rfloor\). These supply the hypotheses of the finite tiling theorem.

**Effectivity.** The switches, derivative bounds, dyadic counts, progression counts and derivative-test constants are computable. For fixed rational \(\epsilon>0\) the divisor majorants in fixed convolution order have computable constants by separating the finitely many small primes. The numerical Graham detector, Jutila's effective repulsion, and the individual real gap in §2 control all occurrences of the exceptional conductor. The local-energy input uses effective integral inequalities, Jutila's selected-interval fourth moment, the finite Robert–Sargos iteration at prescribed \(\epsilon\), and the elementary level bound described in §6. AK4 gives the effectivity argument for those inputs. Every remaining absorption compares fixed powers of logarithms with a specified positive power of \(X\), or the explicit Khale width with \(\omega L\). Taking computable eventual bounds for these comparisons and then their maximum gives \(X_a\). Taking the associated block constants and the absolute tiling factor gives \(C_a\). No use of Siegel's theorem occurs.

**Endpoints of this method.** In the order-six identity the \(i=5\) summand has five smooth factors, four of weight 1 and one logarithmic. Set its five Möbius variables to 1 and take the smooth lengths \(X^{1/5}\) up to constants. Every bilinear grouping has larger side at least \(X^{3/5}\); at \(y=3/5\) the best shift exponent is zero. The direct coordinate length exponent is \(3/5-4/5=-1/5\), the Poisson triangle fails at high \(k\), and freezing all but two leaves \(r_0=3/5\), hence \(3y-1-2r_0=-2/5\). Thus the three physical tests used here do not give a strict saving on that box at or below \(3/5\). This obstruction concerns the high-offset branch, for example \(q=1,\ k=1/8\) at the limiting parameters; this is an actual peripheral offset. Separately the middle long central strip reaches the Montgomery slope \(2.5(1-y)=1\) at \(y=3/5\) before perturbations.

On the short side \(m_i=1/3,\ \tau=142/159\) gives \(B_2=C_2=0\) at \(h=c\) and nonnegative exponents below it. The low-height cell excludes this point. It occurs in an order-five \(i=3\) box and in the admissible frequency range: \(\alpha=Y^{\tau-1}\) is outside the wide arcs for small positive \(p\) since \(\alpha P=o(1),\ \alpha Q_0\to\infty\). Approximation by \(0/1\) realizes the stationary height. Section 6 gives the additional moment-data witness. Eliminating \(y\) between \(y>3/5\) and \(b>cy\) gives exactly \(b>37/265\). The schedule in (2) realizes every strict output exponent via tiling. At the endpoint this proof supplies no positive saving. These equality calculations do not give a lower bound on the Goldbach exceptional set.

## 8. Certificates

The [rational lab](sub320_powersaving_lab.py) enumerates each bounded closed cell by solving all full-rank active systems. The [certificate](results.json) stores the defining half-spaces, every vertex, all incident tight constraints, and a witness for each maximum. It includes the projection to the two largest factors and the first prefix crossing, the Poisson and derivative choices, the tangent and coordinate lengths, low/high offset strips, the central detector, and the short moment cells. The low middle-strip maximum follows from the factored identity in §5; after this reduction its envelope is affine. Derivative-order dependence is handled by \(ja\ge4\) and the symbolic exponents in §4. Sample savings use an exact rational prefactor times a specified integer power of two.

The [standalone package](../../lean/Sub320PowerSaving1Plus1/Sub320PowerSaving1Plus1.lean) uses Init/Std. It proves the order-six factor cover over ordered fields, the phase and density exponent comparisons, the short moment cells and equality witnesses, and the finite transfer for the exact two-prime exception count. Its rational-floor theorem clears the two exponent denominators. The field transfer also works for real target and saving scales from their floor inequalities. Complex analysis, the hyperbola partition theorem and the analytic block bounds are supplied by the manuscript. They are hypotheses of the finite transfer in Lean.

Verification under a 12 GiB cap per command reproduced the stored certificate for 35 cells, 233 vertex occurrences, 908 active facet incidences and 120 energy corner checks. The Lean 4.36.0 build and fresh kernel check exited successfully. The joint audit of all public named theorems reported only propext, Classical.choice and Quot.sound. The manifest has no packages.

Run the lab from the track directory and the three package commands from the package root.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub320_powersaving_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub320PowerSaving1Plus1
~~~
