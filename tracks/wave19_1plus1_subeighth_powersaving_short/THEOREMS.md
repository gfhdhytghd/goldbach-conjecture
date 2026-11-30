# Two-prime Goldbach exceptions in intervals of exponent greater than 3/25

Let \(E(X,H)\) count even integers \(n\ge4\) in \((X,X+H]\) for which no two primes \(p,q\) satisfy \(p+q=n\). Equal primes are allowed.

**Theorem 1.** Let \(3/25<\theta\le1\). Given any rational \(0<a\le\min(1/100,\theta-3/25)\), there are computable \(C_a,X_a,d_a>0\) such that for every integer \(X\ge X_a\),
\[
             E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta-d_a}.         \tag{1}
\]
In particular the result applies at \(121/1000,1/8,3/23,2/15,37/265\). At \(1/8\) one admissible saving is \(d_a=1/(2576\cdot10^{25}\cdot 2^{804})\). The constants are uniform in \(\theta\) for a specified \(a\).

The short-scale estimate concerns the *square of a moving first moment*. For a Dirichlet polynomial of length \(M\), the off-diagonal Fourier frequencies of its moving second moment are logarithms of reduced rationals with denominator \(O(M)\). Their spacing and their coefficient square sum give a variance bound \(\ll_\epsilon (T+M^2)B Y^\epsilon\) at window width \(B\). This bound applies to two complementary polynomials simultaneously. On the residual three-factor boxes, an occupied window supplies three variance inequalities. Classical large-values estimates supply three more inequalities for the complementary pairs. Their sum gives the threshold \(h>1/5\), where \(H=Y^{h+o(1)}\).

Sections 2–5 include the long-slot argument at \(Y=X^{3/5+a}\). The central real-character contribution retains its conductor-dependent lower bound. The short-slot peripheral density saving at the middle-strip edge now depends on \(a\). Section 9 identifies the precise limiting failure point of the short tests and a curvature obstruction to lowering the long scale by three-coordinate straight progressions. The long-slot construction and real-mode completion are adapted from [AL4](../wave18_1plus1_sub320_powersaving_short/THEOREMS.md) and [AH2](../wave14_1plus1_subfifth_powersaving_short/THEOREMS.md). The moving-window comparison is with [AK4, §§4–5](../wave17_1plus1_subsixth_powersaving_short/THEOREMS.md).

## 1. Scales, weights and arcs

Write \(L=\log X,\ e(z)=\exp(2\pi iz)\). Set
\[
 y=3/5+a,\quad b=3/25+a,\quad Y=X^y,\quad H=\lfloor X^b\rfloor,\quad h=b/y.
\]
If \(d\) is the positive denominator of \(a\) in lowest terms, use
\[
 j=4(d+1),\quad\eta={a\over1000(j+1)},\quad\omega={a\over10^{12}},
 \quad s_*={\omega\over(j+1)2^j},\quad v={s_*\over10^5},
 \quad\lambda={v\over10^5},\quad g={\lambda\over8},\quad d_a={\lambda\over16}. \tag{2}
\]
Here \(ja\ge4,\ b-y/5=4a/5,\ (5b-y)/2=2a\), and \(1/5<h<1/4\). Put \(p=\lambda/y,\ V=Y^p\). In particular \(10^6p<h-1/5\).

Use fixed smooth weights \(W_F(x)=w_F(x/Y),\ W_G(x)=w_G((X-x)/Y)\). Both take values in \([0,1]\); their supports and unit plateaux are respectively \([1/4,3/4],[3/8,5/8]\) and \([1/8,7/8],[1/4,3/4]\). One construction multiplies rising and falling switches \(s(u)=h_0(u)/(h_0(u)+h_0(1-u))\), \(h_0(u)=\exp(-1/u)\) for \(u>0\), zero otherwise, rescaled to the indicated transition intervals. Differentiation gives computable seminorms. Thus \(J(n)=\int W_F(x)W_G(n-x)\,dx\ge Y/4\) throughout the block for \(H\le Y/8\).

Define \(S_i(\alpha)=\sum_m\Lambda(m)W_i(m)e(m\alpha)\), \(P_c=\lfloor X^\omega\rfloor,\ P=\lfloor X^\lambda\rfloor,\ Q_0=\lfloor X^{b-4\lambda}\rfloor\). With \(\xi=\alpha-a_0/q\bmod1\) at each reduced fraction, the central set \(C\) has \(q\le P_c,\ |\xi|\le P_c/(qY)\), and the wide set \(M\) has \(q\le P,\ |\xi|\le1/(qQ_0)\). Put \(A=M\setminus C,\ \mathfrak m=\mathbb T\setminus(C\cup M)\). Fraction spacing applies since \(2P_c^2<Y,\ 2P<Q_0,\ P_c/Q_0+PP_c/Y<1\). The Fourier coefficient \(R_D(n)=\int_D S_FS_Ge(-n\alpha)\,d\alpha\) is real for each of these symmetric sets.

## 2. Regular central zeros at height \(32(X/Y)P_c\)

Count zeros of primitive characters of conductor at most \(Q=P_c\), including zeta, with multiplicity. Put \(u=1-\Re\rho,\ M_0=1/(50\omega)\). Select the exceptional real zero \(1-\delta\) with \(\delta L<M_0\) if it exists. Put \(D=\min(1,\delta L)\) in that case and \(D=1\) otherwise. The joint low-height zero-free region and Khale's region above height 10 give \(uL\ge M_0\) for the regular zeros up to \(32(X/Y)P_c\). The height-dependent part of Khale's denominator is \(o(\omega L)\) effectively. The selected conductor \(r\), when present, exceeds 400000 and \(\delta\ge100/(\sqrt r\,\log^2r)\). [Thorner–Zaman, §2](https://arxiv.org/pdf/2208.11123v4) · [Khale, Theorem 1.1](https://arxiv.org/pdf/2210.06457)

**Lemma 2.** For \(T_F=32P_c,\ T_G=32(X/Y)P_c,\ s_F=y,\ s_G=1\),
\[
 \sum_{\substack{\rho\ {\rm regular}\\|\gamma|\le T_i}}X^{-s_i u}
                  \le 10^{-9}D^{21/20}+o(D).                            \tag{3}
\]
The error and its starting point are effective.

**Proof.** Let \(v_c=10^{-9}\). For \(D<1\) induce the regular and exceptional characters to a common modulus \(d'\le Q^2\). On \(u\le v_c\) use Jutila's repulsion formula with \(B=d'(1+|\gamma|)\). Its lower bound for \(\delta L\) is \((1-6u)L B^{-2.01u/(1-6u)}/(8\log B)\). Here \(\log B/L<.401\), or \(<4\omega\) in the short slot. For bounded \(B\) below the effective starting point the individual real gap excludes \(D<1\) eventually. Hence \(D\ge\tfrac14\exp(-.81uL)\) in the long slot and \(D\ge\tfrac14\exp(-.01uL)\) in the short slot. Both hold also for \(D=1\). [Jutila, Theorems 1–2](https://journals.msp.org/mscand/article/download/1943/1942/1974)

The numerical prefactor in the log-free bound enters the real model. Use
\[
 h_c=10^{-6},\quad W=X^{.001},\quad U=X^{.015},\quad V_c=UW,\quad
 Z=X^{.035},\quad B_0=U/L^2,\quad K(n)=e^{-n/Z}-e^{-n/B_0}.
\]
The detector weights are \(\Psi(n)=\sum_{i\mid n}\psi_i,\ \Theta(n)=\sum_{i\mid n}\tau_i\). The first coefficient is \(\mu(i)\) for \(i\le U\) and \(\mu(i)\log(V_c/i)/\log W\) for \(U<i\le V_c\). The second is \(\mu(i)\log(W/i)/\log W\) for \(i\le W\). Extend both by zero. Graham's estimate gives \(\sum\Psi(n)^2K(n)/n\le100\) eventually, by the partial summation bound \(1+2(\log(Z/U)+3)/\log W\). The principal residue of \(\sum_{(n,d')=1}\Theta(n)^2n^{-s}\) is nonnegative and at most \(2/\log W\) by comparison with the unrestricted square. For the residue, restrict the nonnegative square series to integers coprime to the modulus and let the real argument decrease to 1. [Graham, *An asymptotic estimate related to Selberg's sieve*](https://doi.org/10.1016/0022-314X(78)90010-0) · [Pintz, §3](https://arxiv.org/pdf/1804.05552)

On the line \(1-h_c\) and up to height \(2T_G+L^2\), the Hurwitz bound in Khale (2.4), summed in residue classes, gives \(|L(s,\chi)|\le X^{.002h_c}\) for moduli \(\le Q^2\). The exponent divided by \(h_c\) before logarithms is at most \(2\omega+4.45(.401)\sqrt{h_c}<.002\). The initial Hurwitz terms have total cost \(O_{h_c}(q^{h_c})\). Bounded heights follow by Euler summation. [Khale, §2.2](https://arxiv.org/pdf/2210.06457#page=4)

For a zero with \(u\le v_c,\ |\gamma|>X^{2\omega}\) shift the Mellin transform of \(\sum\Psi\Theta\chi(n)n^{-\rho}e^{-n/Z}\) to Dirichlet real part \(1-h_c\). The zero cancels the Gamma pole, and the possible zeta residue costs an exponentially small error. The lcm polynomial costs \(O_{h_c}((V_cW)^{h_c})\) by summing first over the gcd. At cutoff \(B_0\) the original sum is \(1+o(1)\) because \(\Psi(n)=0\) for \(1<n\le U\). For the Gram entries \(\sum\Theta(n)^2K(n)\chi_i\bar\chi_j(n)n^{1-\rho_i-\bar\rho_j}\), the corresponding finite factor is \(O_{h_c}(W^{2h_c})\). The difference of cutoffs cancels the Gamma pole at zero. Truncate the two contour shifts at imaginary displacement \(L^2\) using Gamma decay. The respective exponents of the errors, in units of \(h_c\) before log factors, satisfy
\[
 .035(v_c/h_c-1)+.017+.002<-.01,\qquad
 .015(2v_c/h_c-1)+.002+.002<-.01 .
\]
The modulus of each detected sum with weight \(K\) therefore exceeds \(1/2\), and the Gram error per pair is at most \(1/800\) eventually.

For zeros with \(u\le z\le v_c\), write \(m=zL,\ J_0\) for the number of selected high ordinates. Only equal primitive characters give a Gram residue, of modulus at most
\((2/\log W)e^{.07m}\min(\log(Z/B_0),2/|\gamma_i-\gamma_j|)\).
This follows by integrating the two cutoff powers on the log scale and using \(|\Gamma(1+w)|\le1\) for \(0\le\Re w\le2v_c\). Each ordinate bin of width \(1/L\) has at most \(10(1+m)\) zeros per character by the disk bound with radius \(z+2/L\). Summing the reciprocal distances over occupied bins on both sides, including the nearest two by the first entry of the minimum, costs at most \(10^7(1+m)(1+\log(2J_0))e^{.07m}\) per row. Align the phases of the detected sums. Cauchy–Schwarz gives \(J_0^2/4\le100\sum_{ij}|B_{ij}|\), where \(B\) is the Gram matrix. Absorption gives \(J_0\le 10^{11}(1+m)(1+\log(2J_0))e^{.07m}\) for \(J_0\ge1\). Since \(1+\log(2J_0)\le10J_0^{1/10}\), we have \(J_0\le e^{.09m}\) for \(m\ge10^5\) by substitution and differentiation. The low ordinates number at most \(10^{88}(10^{421}X^{198\omega})^z\le e^{.01m}\) for \(m\ge M_0\) eventually. Thus the regular cumulative count is at most \(e^{.10m}\). [Thorner–Zaman, Theorem 1.2 and Lemma 2.9](https://arxiv.org/pdf/2208.11123v4)

On this strip divide by \(D^{21/20}\) and integrate the cumulative count starting at \(M_0\), freezing it above the strip. The net decay in \(uL\) is at least \(1-1.05(.81)-.10=.0495\) in the long slot, and exceeds .48 in the short slot. This gives the numerical term in (3). For the remaining strips use \(t_c=\log_X(Q^2(T_i+1))\). In the long slot \(t_c\le2/5-a/2\) eventually, including at conductor 1. In the short slot \(t_c\le4\omega\). For \(v_c<u\le1/5\) the density slope is \(2.01t_c\). For \(1/5<u\le1/2\) it is at most \(2.5t_c\) by Montgomery. For \(u>1/2\) the total-count exponent is \(t_c\), up to powers of \(L\). The long deficits are at least \((1-2.01t_c)v_c,\ (1-2.5t_c)/5\ge a/4,\ 1/2-t_c\), respectively. Even an extra factor \(Q\) in the first strip leaves a saving greater than \(\omega\). Comparison with \(s_F\ge3/5\) saves more than \(\omega\) on all three short strips. Weighted partial summation gives \(o(D)\) since \(D\gg X^{-\omega/2}/L\). This proves (3). [Jutila, (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Pintz, Lemma 4.16](https://arxiv.org/pdf/1804.05561)

### Completion of the real model

For a primitive character with a zero \(\rho=1-u+i\gamma\) define
\[
 M_{\rho,i}(\xi)=\int W_i(x)x^{-u+i\gamma}e(\xi x)\,dx .
\]
The pole uses \(u=\gamma=0\). On each arc expand on the units mod \(q\), replacing induced characters by their primitive antecedents. The coefficient at a center \(a_0/q\) is \(\chi(a_0)\tau_q(\bar\chi)/\varphi(q)\) for the induced character, of magnitude at most 1. The nonunit terms of a von Mangoldt sum are powers of primes dividing \(q\), of total weight \(O(\log^2 X)\). The missing Euler factors cost the same per character. Thus the error in each polynomial after induction is \(O(qL^2)\). Using \(|S_i|\ll YL\), the coefficient errors on \(C\) and \(A\) are respectively \(O(P_c^3 L^C)\) and \(O(YP^2Q_0^{-1}L^C)\), by their measures \(O(P_c^2/Y)\) and \(O(P/Q_0)\).

For a primitive sum Mellin inversion of \(-L'/L\) gives the pole with coefficient \(+1\) for the trivial character, each nontrivial zero with coefficient \(-1\) and the trivial zero terms. Here and below the latter cost \(O(1)\) per character, uniformly in frequency. One justification is to shift to a fixed negative half-integer less than \(-6\). On that line the functional equation bounds the logarithmic derivative by \(O(\log(d(2+|\tau|)))\). Two differentiations in \(\log x\) of the smooth transform cost at most \(O(X^2(1+|\xi|)^2)\) relative to its scale and give \(O((1+|\tau|)^{-2})\) for the line integral. The factor \((Y/4)^{-6}\), or \((X/2)^{-6}\), absorbs this loss, even before integration on our arcs. The finitely many trivial residues are \(O(Y/\inf(\operatorname{supp} W_i))\). Heights in the shift can be taken to infinity between zero ordinates using the unit-interval zero count and the local logarithmic-derivative expansion. Compactly supported smooth transforms give arbitrary polynomial decay there for fixed \(X,\xi\). These contour estimates are effective. [Thorner–Zaman, §2 and Lemmas 2.8–2.9](https://arxiv.org/pdf/2208.11123v4) · [Pintz, Lemma 4.15, (4.16)](https://arxiv.org/pdf/1804.05561#page=14)

At a multiple of the conductor \(d\), put \(B_d=\max(P_c/d,\sqrt{P_c})\). On \(C\) keep the zeros up to \(16B_d\) for \(F\), \(32(X/Y)B_d\) for \(G\). In a coordinate of length one, the phase derivative is \(Y(\gamma/x+2\pi\xi)\), up to sign from the orientation. Above these cutoffs its magnitude is bounded below by a fixed multiple of \(|\gamma|Y/L_i\), where \(L_F=Y,L_G=X\). Higher phase derivatives on the two supports are \(O_j(|\gamma|Y/L_i)\). Repeated integration by parts gives
\[
 |M_{\rho,i}|\ll_j Y L_i^{-u} (|\gamma|Y/L_i)^{-j}.
\]
The lower bound \(|\gamma|Y/L_i\gg P_c^{1/2}\) pays for the length \(L_i/Y\) in summing unit ordinate bins. This gives a total tail of \(O_j(Y(L_i/Y)L^C P_c^{-(j-1)/2})\). For any prescribed power accuracy choose \(j\) in terms of \(\omega\) and the requested power. All cutoffs are below the heights of Lemma 2. The constants 16 and 32 also cover the derivatives on the fixed supports.

For an individual mode the exact Plancherel expression is
\[
   \|M_{\rho,i}\|_2^2=\int |W_i(x)|^2x^{-2u}\,dx\le16Y L_i^{-2u}.       \tag{2.7}
\]
The plateau gives the reverse bound \(\|M_{\rho,i}\|_2^2\ge (Y/4)L_i^{-2u}\). In the translated slot the integral is \(YX^{-2u}(\int w_G^2+O(Y/X))\) uniformly in \(0\le u\le1\). In particular the triangle inequality sums the **individual** norms on \(C\). The total regular norm, divided by \(\sqrt Y\) and summed over primitive characters in each slot, is at most \(4(10^{-9}D^{21/20}+o(D))\). The \(O(1)\) explicit-formula errors can be kept separately with the induction errors above.

The arithmetic sum over equal-modulus centers is needed before applying (2.7). For a pair of primitive characters of conductors \(d_1,d_2\), induced to \(q\), put
\[
 C_q(n)=\frac{\tau_q(\bar\chi)\tau_q(\bar\psi)}{\varphi(q)^2}
             \sum_{a_0\bmod q}^* (\chi\psi)(a_0)e(-na_0/q),\qquad
 \mathfrak S(n)=\prod_p S_p(n),
\]
where \(S_p=p/(p-1)\) for \(p\mid n\) and \(p(p-2)/(p-1)^2\) otherwise. On even \(n\), \(\mathfrak S(n)\ge1\), since \(S_2=2\) and \(\prod_{j\ge2}(1-j^{-2})=1/2\). One has
\[
          \sum_{[d_1,d_2]\mid q}|C_q(n)|\le4\sqrt3\,\mathfrak S(n).      \tag{2.8}
\]
Indeed a primitive character of conductor \(d\) has nonzero induced unit-frequency Gauss sum only if \(q/d\) is squarefree and coprime to \(d\), in which case the modulus is \(\sqrt d\). This follows from orthogonality and Möbius inversion on the added primes. Use the Chinese remainder theorem. At the free primes \(p\nmid[d_1,d_2]\) the absolute sum contributes \(1+|c_p(n)|/(p-1)^2\), with \(c_p\) a Ramanujan sum. Its ratio to \(S_p\) is 1 for \(p\mid n\), and \(1+2/[p(p-2)]\) otherwise. The product of the latter is at most 4 by comparison with \(\prod_{j\ge3}((j-1)^2/[j(j-2)])^2\). At unequal positive-or-zero conductor levels the surviving levels must be 0 and 1. The product character is primitive there and the normalized modulus is zero for \(p\mid n\), \(1/(p-2)\) otherwise. At equal positive levels \(j\), the first two Gauss sums contribute \(p^j\). For \(p\mid n\) the last sum has modulus at most \(\varphi(p^j)\), giving ratio at most 1. For \(p\nmid n\) the last unit-frequency sum has modulus at most \(p^{j/2}\), giving ratio at most \(p^{1-j/2}/(p-2)\), at most 1 for \(p\ge5\) and at most \(\sqrt3\) for \(p=3\). This proves (2.8), including all powers of 2. [Montgomery–Vaughan, §§3–6](https://doi.org/10.4064/aa-27-1-353-370) · [Pintz, Lemmas 4.2–4.4 and §7, Main Lemma 1](https://arxiv.org/pdf/1804.05561#page=18)

For fixed \(q\) the frequency intervals are identical at all its centers, so one can sum over \(a_0\) to obtain \(C_q(n)\) **before** taking absolute values. Apply Cauchy–Schwarz in \(\xi\) to each character pair and (2.8) to its moduli. Each pole or selected real transform has norm at most \(4\sqrt Y\). There are at most two model slots on each side. Thus all terms with a regular slot and the induction and contour errors together are eventually at most \(\mathfrak S(n)YD/1000\). The induction error is uniform even at the smallest \(D\).

For model slots extend each frequency integral to the real line and complete the sum over \(q\). In either physical weight the absolute transform is \(O_j(Y(1+Y|\xi|)^{-j})\), uniformly with or without the factor \(x^{-\delta}\). This follows in the translated coordinate for \(G\), after factoring out \(e(X\xi)\). For the pole the exact identity is \(M_{1,G}(\xi)=Ye(X\xi)\int w_G(z)e(-Y\xi z)dz\). Thus a long-slot pole has width \(1/Y\). At conductor-one or exceptional model pairs the missing integral including \(q>P_c\) is bounded by \(O(Y\min(1,q/P_c))\). The total completion error is
\[
                 O_\nu\big(Y X^\nu (n,r)/P_c\big),                       \tag{2.9}
\]
where use \(r=1\) if no real slot was selected. To see this, majorize the minimum by \((q/P_c)^{1-t}\) with \(0<t<1\). In a square exceptional pair, the modulus-\(r\) factor is at most \(r(n,r)/\varphi(r)^2\), since its last sum is \(c_r(n)\). In a nonzero mixed pair it is \(r/\varphi(r)^2\). At a free prime the weighted increment is \(O(p^{-1-t})\) away from \(n\), and \(O(1)\) for \(p\mid n\). Multiplication, including \(r^{1-t}\), gives (2.9) by taking \(t\) small in terms of \(\nu\) and applying the effective elementary divisor and totient bounds. The same proof covers the pole pair.

Write \(J_{10},J_{01},J_{11}\) for the integral defining \(J\) with factors \(x^{-\delta},(n-x)^{-\delta},[x(n-x)]^{-\delta}\), respectively. Completion gives, in this order of slots,
\[
       \mathfrak S J - \mathfrak S_{01}(J_{10}+J_{01})
                         +\mathfrak S_{11}J_{11}.                         \tag{2.10}
\]
All four transforms have nonnegative physical weights. Both signed series in (2.10) are real because conjugating all three finite Gauss sums contributes the product of three parity factors, equal to one. In particular \(J_{10}\asymp Y^{-\delta}J,\ J_{01}\asymp X^{-\delta}J,\ J_{11}\asymp (XY)^{-\delta}J\), and each is at most \(J\). Algebraically, when both ratios are one the integrand has the factorization
\[
       1-z_1-z_2+z_1z_2=(1-z_1)(1-z_2),\quad
       z_1=x^{-\delta},\quad z_2=(n-x)^{-\delta}.
\]
For the actual coefficients use the following two alternatives. The free signed Euler factors equal \(S_p(n)\).

* A surviving mixed coefficient requires odd squarefree \(r\) coprime to \(n\), by the unequal-level calculation above. On that support each mixed local ratio has modulus \(1/(p-2)\), and so does each square one since the product character is principal. Their products are at most \(\sqrt{3/r}<1/365\) because \((p-2)^2\ge p\) for \(p\ge5\) and \(3\cdot365^2<400000<r\). Thus (2.10) exceeds \(0.99\,\mathfrak S J\).
* When \(\mathfrak S_{01}=0\), the square ratio has modulus at most 1. At \(p\mid r,\ p\nmid n\) it is zero at higher levels and \(1/(p-2)\) at level 1, by the Ramanujan sum. If \(r^*=\prod_{p\mid r,\ p\ge5}p\) fails to divide \(n\), (2.10) is at least \(2\mathfrak S J/3\). On every target, \(x(n-x)\ge XY/8\ge X^{1/2}\) eventually. Consequently \(J-J_{11}\ge(1-e^{-\delta L/2})J\ge DJ/4\). This gives a positive bound even at multiples of \(r^*\).

With no exceptional zero only \(\mathfrak S J\) occurs. Discard \((n,r)>P_c^{1/2}\), and for \(r>X^g\) also discard multiples of \(r^*\). A primitive quadratic conductor is a fundamental discriminant in absolute value, so \(r\le24r^*\). On retained targets (2.9) is \(o(YD)\) for \(r\le X^g\), by \(D\gg X^{-g/2}/L\) and a sufficiently small fixed \(\nu\). For large \(r\) it is \(o(Y)\). In view of \(J\ge Y/4\), (3) and the character calculations above prove
\[
 R_C(n)\gg
 \begin{cases}
       YD,&r\le X^g\text{ with a selected zero},\\
       Y,&r>X^g\text{ or no selected zero}.
 \end{cases}                                                            \tag{4}
\]
At a progression of spacing \(d\) the number of hits is exactly \(\lfloor(X+H)/d\rfloor-\lfloor X/d\rfloor\le H/d+1\). Summing over divisors of \(r\), the gcd discard costs \(O_\nu(X^\nu(H P_c^{-1/2}+1))\). The other discard costs at most \(24H X^{-g}+1\).

## 3. Poisson summation and the one-factor diagonal

For a peripheral interval with \(Y\Xi=X^k\), the retained short ordinates satisfy \(|\gamma|\asymp X^k\). The long physical sum obtained by Fourier inversion is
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

For \(u>v\) in the short slot, the squared norm on \(I\) of any subset of the retained transforms for one primitive character is \(\ll YL^{O(1)}\sum Y^{-2u}\). This follows by Plancherel and two integrations by parts in \(\log(x/Y)\); the normalized Gram kernel decays as \((1+|\gamma-\gamma'|)^{-2}\) and has polylogarithmic row sums. The first two density slopes in \(X\)-units are \(2.01(k+2\lambda)\) and at most \(2.5(k+2\lambda)\). The first slope is at most \(2y-1/25\). The middle-strip deficit is at least \((5b-y)/2-25\lambda=2a-25\lambda>a\). Here \(u\ge1/5\), so the middle strip saves at least \(a/5>v/25\) in the weighted count. Past \(u=1/2\) the total-count exponent is at most \(k+2\lambda\le y-1/25\). Partial summation yields \(O(X^{-v/25}L^{O(1)})\) for the weighted count. Periodic Parseval gives \(O(\sqrt Y L)\) for the norm of the actual long prime polynomial. Thus the bulk pays for all centers and the target saving, since \(v/50>4\lambda+g\). The remaining short modes \(u\le v\) number \(O_a(X^{2v})\) per character by Jutila and \(2.01(k+2\lambda)<2\). Classical Montgomery and Jutila estimates suffice in both uses.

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

## 6. The short prime sum and the signed window variance

**Lemma 5.** Uniformly for a center \(\alpha\notin M\),
\[
     \int_{\|\xi-\alpha\|\le1/(2H)}|S_F(\xi)|^2\,d\xi
                      \ll_a Y V^{-1/2}L^{O(1)}.                          \tag{11}
\]
The center restriction is on the wide set defined in §1. The integral on the left includes the entire local interval.

**Harmonic reduction.** Dirichlet approximation at order \(P\) gives a reduced \(a_0/q\) with \(q\le P\) and
\[
 1/(qQ_0)<w=|\alpha-a_0/q|\le1/(qP),\qquad B=wH,\qquad qB\gg V^4 .
\]
Use \(\Lambda W_F\) on a bounded number of smooth dyadic support pieces. Its nonunit part at \(q\) has supremum \(O(L^2)\). Apply MRT Proposition 5.1(i) to the unit part with additive twist \(e(a_0n/q)\), **before** expanding in characters. The parameter \(V^{-1/3}\) dominates \(w\). The localization error is \(O(Y(V^{-1/3}+B^{-1})^2L^2)\) by Cauchy on the moving interval. The Gauss coefficient on the units has modulus at most \(\sqrt q/\varphi(q)\ll L/\sqrt q\). Thus the remaining task on each dyadic time interval \(I\), \(|t|\asymp T\), is
\[
 {\cal I}(D)=\frac{1}{q B^2Y}\int_I
       \left(\sum_{\chi\bmod q}\int_{t-B}^{t+B}|D(s,\chi)|\,ds\right)^2 dt
                   \ll_a V^{-1/2}L^{O(1)}.                              \tag{12}
\]
Here \(D\) is a box polynomial in the normalization \(n^{-1/2-is}\). In MRT (69) the actual height is between constant multiples of \(wYV^{-1/3}\) and \(wYV^{1/3}\). Moving the endpoints by \(O(B+V)\) preserves these comparisons and gives \(T\gg wYV^{-1/2}\). In particular \(\tau=\log_Y T\) lies in \([1-h,1]\) for large effective \(X\), since \(B\gg V^3\) and \(qw\ll V^{-1}\). We retain the sharper upper comparison \(T\ll wYV^{1/3}\). [Matomäki–Radziwiłł–Tao (MRT), Proposition 5.1 and the proof of Corollary 5.3](https://arxiv.org/pdf/1707.01315#page=42)

The order-five Heath–Brown identity at \(2Y\) has the form of §4 with 6 replaced by 5. The support of the fifth convolution power of \({\bf1}_{n=1}-(\mu{\bf1}_{n\le(2Y)^{1/5}})*{\bf1}\) lies above \(2Y\). Use smooth dyadic cutoffs on the long factors and retain the short Möbius cutoffs. Mellin inversion removes the total weight \(w(n/Y)\) with an integrable kernel on the log scale and a common time shift. Integrating by parts more than \(100/p\) times makes shifts larger than \(V\) negligible even with the trivial box bound. Minkowski's inequality permits a uniform estimate over the remaining shifts. There are \(O(L^{10})\) boxes. If a grouped polynomial has length \(M\), its integer arguments lie between fixed positive multiples of \(M\). Its unnormalized coefficients are bounded by a fixed divisor function times \(O(L)\). In particular their mean square is \(O(ML^{O(1)})\). Its supremum after normalization is \(O(\sqrt M L^{O(1)})\).

If a factor belongs to \([V^2,Y^h/V^2]\), take it as a Type II group. Otherwise multiply the factors smaller than \(V^2\) until this level is reached. A first crossing gives a group in \([V^2,V^4]\) inside the Type II range. Without a crossing the entire small group has length \(N<V^2\); each other length exceeds \(Y^{h-2p}\). Such a factor is smooth because \(h-2p>1/5\). There are at most four since \(5(h-2p)>1\) with fixed positive slack and the product of all dyadic lengths is \(\asymp Y\). There is at least one since \(N<V^2\). A dyadic factor may be the constant at 1. The corresponding exponent is zero. For the exact geometry we keep the product exponent in \([1-p/100,1+p/100]\), which includes every dyadic constant eventually.

For a Type II group of length \(N\), Cauchy inside the joint time-character window separates it from its complement. The hybrid mean square of one normalized polynomial of length \(M\) over an interval of length \(Z\), summed over \(\chi\bmod q\), is \(\ll(qZ+M)L^{O(1)}\). Indeed orthogonality separates the residue classes; within each class adjacent logarithms have spacing \(\gg q/M\) when there is more than one term. Integration and the harmonic row-sum bound give the assertion. Apply it on the window to the first factor, and on the full time range after Fubini to the second. The numerator in (12) is \(\ll B(qB+N)(qT+Y/N)L^{O(1)}\). The four resulting costs are \(qT/Y,1/N,NT/(BY),(qB)^{-1}\), all \(O(V^{-2/3})\).

With one or two smooth factors, again use the window mean for the small group \(N\). For the other factors \(F_i\) use
\[
 \sum_\chi\int_I |F_1F_2|^2
 \le\left(\sum_\chi\int_I|F_1|^4\right)^{1/2}
     \left(\sum_\chi\int_I|F_2|^4\right)^{1/2}\ll qT L^{O(1)} .
\]
The fourth moment with full height is MRT Corollary 2.12. Its two extra terms \(q^2/T^2\) and \(M_i^2/T^4\) are bounded since \(T\gg Y^{1-h},\ M_i\ll Y\). Partial summation transfers the endpoint bounds, including the log weight, to the dyadic factors. A missing factor is 1. Thus (12) costs \(O((qT/Y+NT/(BY))L^{O(1)})\), again \(O(V^{-2/3}L^{O(1)})\). [MRT, Lemma 2.11 and Corollary 2.12](https://arxiv.org/pdf/1707.01315#page=23)

**Lemma 6 (signed variance).** Choose a fixed nonnegative Schwartz function \(\phi\ge1\) on \([-3,3]\) whose Fourier transform is compactly supported. The square modulus of the Fourier transform of a smooth bump of nonzero integral, rescaled and multiplied by a constant, suffices. For \(B\ge1,\ M\ge1\) and
\[
 A(s)=\sum_{n\asymp M}a_n n^{-1/2-is},\qquad
 W_A(t)=\int_{\mathbb R}\phi((s-t)/B)|A(s)|^2ds,\qquad
 d_A=B\widehat\phi(0)\sum |a_n|^2/n ,
\]
put \(E_A=W_A-d_A\). If \(|a_n|\le U\), then on **any** interval \(I\) of length \(O(T)\), \(T\ge1\),
\[
 \int_I |E_A(t)|^2dt\ll U^4 (T+M^2) B\log^{2}(2M),\qquad
 \int_I W_A(t)dt\ll U^2 B(T+M)\log(2M).                                \tag{13}
\]
The constants depend only on the fixed support ratios and on \(\phi\).

**Proof.** Fourier expansion groups all \(n/m\ne1\) by their reduced ratio \(u/v\). Only \(|\log(u/v)|\ll 1/B\) occurs, with \(u\asymp v\). Hence \(v\gg B\) and there are \(O(v/B)\) admissible off-diagonal numerators per denominator. The coefficient of \(\exp(it\log(u/v))\), up to sign convention, has modulus
\[
 \ll B U^2 \sum_{k:\,ku,kv\asymp M}\frac{1}{k\sqrt{uv}}\ll B U^2/v .
\]
The sum of the squares of these coefficients is \(O(U^4 B\log(2M))\). Distinct reduced ratios have determinant of absolute value at least one, so their logarithms have spacing \(\gg M^{-2}\). The absolute row sum of their integration Gram matrix is \(O(T+M^2\log(2M))\) by direct integration in order of distance from each frequency. This proves the variance bound. For the first moment of \(W_A\), integrate the ordinary polynomial mean square on translates of \(I\) against the nonnegative kernel. The ordinary logarithms of integers have spacing \(\gg 1/M\). This proves the second assertion. In particular (13) measures the *signed off-diagonal sum*. Replacing it by a sum of absolute values over shifts before grouping would lose this argument.

**The two complementary groups.** For any splitting \(D=AC\) of actual lengths \(M_1,M_2\), Cauchy first in \(\chi\) cancels the \(1/q\) in (12) up to the remaining sum of fixed-character bounds. For each character,
\[
 \left(\int_{t-B}^{t+B}|AC|\right)^2\le W_A(t)W_C(t),\qquad
 W_AW_C=d_AW_C+d_CW_A-d_Ad_C+E_AE_C .
\]
The two diagonal terms use the first-moment bound in (13). Cauchy on the last term uses both variances. Bounding the coefficients of either group by \(O_a(Y^{p/10000})\) yields
\[
 {\cal I}(D)\ll_a Y^{p/30}\left[
     \frac{q(T+M_1+M_2)}Y+
     \frac{q\,\sqrt{(T+M_1^2)(T+M_2^2)}}{BY}\right].                   \tag{14}
\]
All log powers from (13) fit this allowance effectively. This step keeps the tiny group inside one side. Dropping it pointwise here would consume the small gain in the diagonal.

Use (14) whenever, with exponents in base \(Y\),
\[
                  \ell=\log_Y\max(M_1,M_2)\le h+\tau/2-20p .             \tag{15}
\]
Indeed \(qT/Y\ll V^{-2/3}\) and \(qY^\ell/Y\ll Y^{-1/4}V\). The square root in (14) is at most \(T+(M_1+M_2)\sqrt T+M_1M_2\). After its prefactor the three respective costs are \(\ll qV^{1/3}/H,\ qV^{1/3-20},\ q/B\), using \(M_1M_2\asymp Y\), and \(q/B\ll V^{-2}\). Each pays the \(p/30\) allowance and the required \(p/2\) saving. These estimates use both variances even when either \(M_i^2>T\).

For four smooth factors, split into two pairs, attaching \(N\) to the first. Each side has exponent at most \(1+p/100-2(h-2p)\). Since \(\tau\ge1-h\), its margin below \(h+\tau/2\) is at least \((5h-1)/2-5p>20p\). This treats the entire four-factor box.

Order a triple by \(m_1\le m_2\le m_3\), \(m_i=\log_Y M_i\), and write \(n_0=\log_Y N\). Then
\[
 1-4p\le\sum m_i\le1+p/100,\qquad
 h-2p<m_i,\qquad 0\le n_0\le2p .
\]
The largest single factor meets (15) by the same upper bound as a pair in the preceding paragraph. If \(1+p-m_3\le h+\tau/2-20p\), its complement meets (15) also. On the remaining closed cell the following are simultaneous:
\[
  \tau\le4/3-2h+45p,\qquad 2m_i\le\tau+42p\quad(1\le i\le3).            \tag{16}
\]
In fact \(m_3\ge(1-4p)/3\) and \(m_3\le1+21p-h-\tau/2\). The latter and \(\tau\ge1-h\) give the three squared-length bounds. In particular \(\tau\le .94\), and every complementary pair has length exponent at most .81. Only this cell remains.

## 7. Three smooth factors in occupied windows

Fix one character and suppress the tiny factor at squared cost \(O(V^2L^{O(1)})\). Write \(D_3=F_1F_2F_3\). We prove on (16) that
\[
              B^{-2}\int_I \left(\int_{t-B}^{t+B}|D_3(s)|ds\right)^2dt
                          \ll_a Y^{1-20p} L^{O(1)} .                      \tag{17}
\]
There is ample room for the remaining \(q\le V\) characters. The window width here is the **actual** \(B=wH\).

The ordinary mean-value theorem applied to any product \(P\) of our factors gives \(\int_{I'} |P|^2\ll_a (T+M_P)Y^{p/100}\) on intervals \(I'\) of length \(O(T)\). One may use \(O((T+M_P)L^{O(1)})\) by the divisor square mean. Also, for every smooth single factor on the enlarged height interval,
\[
                     |F_i(s)|\le M_i^{1/2}Y^{-1/2000} .                   \tag{18}
\]
To see this split the raw sum into residue classes modulo \(q\). Their length scale is \(D_0=M_i/q\ge Y^{1/5}\) eventually. The eighth derivative of the log phase has constant sign and magnitude \(\asymp T/D_0^8\). After division by \(D_0\), the derivative test gives \(O(D_0^{-1/128}+(T/D_0^8)^{1/254}+T^{-1/128}+1/D_0)\) on every initial subinterval. Here \(Y^{2/3}\ll T\ll Y\); the first power saves at least \(1/640\) in base \(Y\), the second at least \((8/5-1)/254\). Sum the classes and remove the dyadic, \(n^{-1/2}\) and log weights by partial summation. This proves (18) with room for constants and logs. [Arias de Reyna, inequality (2)](https://arxiv.org/pdf/2407.02094)

On the subset where some \(|F_i|\le Y^{1/1000}\), time-window Cauchy and Fubini bound the left of (17) for the restricted integrand by \(O(Y^{2/1000}(T+M_jM_k)L^{O(1)})\), which is \(O_a(Y^{.95})\). On the rest split all three absolute values dyadically, with common set \(S\) on the enlarged time interval and levels \(U_i=Y^{f_i}\le |F_i|<2U_i\). In particular \(U_i\ge Y^{1/1000}/2\). Set \(F=f_1+f_2+f_3\). The triangle inequality in \(L^2(dt)\) reconnects \(O(L^3)\) choices.

Partition the enlarged interval by a grid of intervals \(J\) of length \(B\), allowing full end intervals. Put \(s_J=|S\cap J|\). Integration over each grid interval and Cauchy over its at most four neighbors give
\[
 B^{-2}\int_I\left(\int_{t-B}^{t+B}|D_3|\,{\bf1}_S\right)^2dt
                   \ll \frac{Y^{2F}}{B}\sum_J s_J^2 .                    \tag{19}
\]
The ordinary mean square of \(D_3\), whose length is \(\ll Y\), gives \(Y^{2F}\sum s_J\ll_a Y^{1+p/100}\). Consequently bins with \(s_J<B Y^{-40p}\) cost \(O_a(Y^{1-39p})\). Call the remaining bins occupied and let \(Y^R\) be their **total measure of \(S\)**. If there are none, this level is complete. By \(s_J\le B\), the occupied contribution is \(O(Y^{R+2F})\). It suffices to rule out
\[
                                R+2F\ge1-25p .                             \tag{20}
\]

For every \(t\) in an occupied bin, \(W_{F_i}(t)\ge B Y^{2f_i-40p}\) for each \(i\), since the nonnegative kernel majorizes 1 across this bin. The diagonal is \(O(BL^{O(1)})\), at most half this quantity eventually by the lower level cutoff. The union of occupied bins has measure at least \(Y^R\). Apply the signed variance (13) on the encompassing interval of length \(O(T)\). In logarithmic units this gives
\[
 R+\log_Y B+4 f_i\le\max(\tau,2m_i)+81p .
\]
The \(80p\) comes from squaring the occupancy threshold. The spare \(p\) pays for all constants and divisor losses here. Since \(\log_Y B\ge h+\tau-1-p\), (16) and (20) imply
\[
                     h-155p\le 2F-4f_i,\qquad i=1,2,3.                  \tag{21}
\]
All three tests concern the same occupied bins.

For completeness, a polynomial of raw length \(D\), with coefficients of modulus at most 1, has at most
\[
                  O\big(\log(2T)(D^2/W^2+TD^4/W^6)\big)                 \tag{22}
\]
one-separated ordinates at level \(W\gg\sqrt D\) in a time interval of length \(O(T)\). For \(1\le |u|\ll D\) (with a sufficiently small constant), the first derivative test bounds \(\sum_{n\asymp D}n^{iu}\) by \(O(D/|u|)\). For \(|u|\gg D\) the second derivative test gives \(O(\sqrt{|u|}+D/\sqrt{|u|})=O(\sqrt{|u|})\). On a subinterval of length \(S_0\) the absolute Gram row sum for \(r\) selected points is therefore \(O(D\log(2T)+r\sqrt{S_0})\). Cauchy or the operator norm bound gives \(rW^2\ll D(D\log(2T)+r\sqrt{S_0})\). Take \(S_0\) a sufficiently small absolute constant times \(W^4/D^2\), capped by the full interval. Absorb the last term and sum the subintervals. All constants in this classical reflection estimate are effective.

Apply (22) to the actual product of the two factors complementary to \(i\). Its raw length has exponent \(\mu=m_j+m_k\le1+p-m_i\). Multiplying the normalized polynomial by \((M_jM_k)^{1/2}\) and dividing by an effective divisor bound \(O_a(Y^{p/10000})\) gives coefficients of modulus at most one. A bounded number of dyadic length pieces suffices. For each time at the common level at least one piece attains the level up to that fixed factor. A maximal one-separated subset of such a level set covers it by intervals of length 2. Thus (22) bounds its Lebesgue measure also. The raw level before coefficient rescaling is \(\gg Y^{\mu/2+F-f_i}\); the lower level cut ensures that (22) applies. The resulting inequality is
\[
 R\le\max\{\mu-2(F-f_i),\,\tau+\mu-6(F-f_i)\}+p .
\]
If the first term dominates, (20) implies \(m_i-2f_i\le27p\), contradicting (18), which gives \(m_i-2f_i\ge1/1500\). Thus the three complementary pairs give
\[
                       4F-6f_i\le\tau-m_i+27p,\qquad i=1,2,3.           \tag{23}
\]

Sum (21) to get \(2F\ge3h-465p\). Sum (23) to get \(6F\le3\tau-1+85p\). Substitution of the upper height from (16) yields \(15h\le3+1615p\). This contradicts \(h>1/5+10^6p\). This proves (17), hence (12) in every box. The harmonic localization error has relative size \(O(V^{-2/3}L^2)\). The Type II and one- or two-smooth terms save at least \(2p/3\), the two-group estimate saves at least \(3p/5\), and the occupied-window estimate saves more than \(p\) after restoring the tiny factor and the characters. Summing the dyadic pieces proves (11).

## 8. Counting exceptions and effective constants

Majorize the indicator of the target block by a constant multiple of \(\operatorname{sinc}^2((n-X-H/2)/(2H))\), with \(\operatorname{sinc}(x)=\sin(\pi x)/(\pi x)\). Poisson summation gives a periodic Fourier kernel of modulus \(O(H)\) supported on \(\|\alpha-\beta\|\le1/(2H)\). In the resulting double integral over \(\mathfrak m^2\) use
\[
 2|S_F(\alpha)S_G(\alpha) S_F(\beta)S_G(\beta)|
 \le |S_F(\alpha)S_G(\beta)|^2+|S_F(\beta)S_G(\alpha)|^2 .
\]
Each center of a short local integral lies outside \(M\). Lemma 5 and periodic Parseval for the translated long prime sum yield
\[
 \sum_{X<n\le X+H}|R_{\mathfrak m}(n)|^2
                \ll_a H Y^2 X^{-\lambda/2}L^{O(1)} .                    \tag{24}
\]
[Matomäki–Radziwiłł–Tao, Proposition 3.1](https://arxiv.org/pdf/1707.01315#page=32)

The full Fourier coefficient is a sum of nonnegative weights. For each \(n\), a proper prime power in either slot determines the other integer. There are \(O(\sqrt X L)\) proper prime powers below \(2X\), each contributing at most \(L^{O(1)}\), in fact \(O(L^2)\). Removing them costs \(O(\sqrt X L^3)\). If \(r\le X^g\) in the exceptional-real-zero branch, \(D\gg X^{-g/2}/L\), so both this cost and the bound on \(R_A\) are \(o(YD)\). Else they are \(o(Y)\). On a retained even exception the prime-prime coefficient is zero. Equation (4) thus forces \(|R_{\mathfrak m}|\gg YD\) or \(\gg Y\), respectively. Dividing (24) by the square of this lower bound charges at most \(O_a(H X^{-\lambda/2+g}L^{O(1)})\) retained exceptions. Add the discarded targets counted in §2. Choose
\[
 0<\nu<\tfrac1{10}\min\{g-d_a,\omega/2-d_a,b-d_a,\omega-g\}.
\]
All powers left after comparison with \(X^{b-d_a}\) are strictly negative. This proves \(E(X,H)\ll_a X^{b-d_a}\) for one block.

Tile the requested interval by successive blocks of length \(\lfloor z^b\rfloor\), starting at \(z=X\). Each start is between \(X\) and \(2X\), each length is \(\asymp X^b\), and the last full block may overshoot. There are \(O(1+X^{\theta-b})\) blocks. Since \(b\le\theta\), summation proves (1). In the finite transfer, hold the integer scale \(\lfloor X^{d_a}\rfloor\) fixed throughout the tiling. At each start use one fourth of the applicable central lower bound as the gap. The discard count times this integer scale is \(O_a(\lfloor z^b\rfloor)\), and the energy times the scale is \(O_a(\lfloor z^b\rfloor\,\mathrm{gap}^2)\). The upper bounds just proved supply both constants uniformly in the start. For large \(X\) each local block has length at most \(2\lfloor X^\theta\rfloor\).

**Computability.** The weights in §1 have computable derivative bounds. In the contour shifts, fix the required number of integrations by parts using (2). The near-line detector uses the untwisted Graham sieve weights, Ford's numerical Hurwitz bound, Jutila's effective repulsion and the explicit individual real-zero gap. The constants of the log-free estimate in the narrow regular strip have been bounded before summing any prime arcs. In the other strips the density constants multiply powers with strict negative exponents. The full-height hybrid fourth moment used in §6 follows from the approximate functional equation and the effective fourth-moment bound (equivalently, cover the dyadic height by alternate intervals of length \(T_0=V^2\sqrt T\) and apply Jutila's selected-interval estimate as below). The signed-window and classical reflection estimates use finite coefficient sums, logarithmic spacing and explicit derivative tests. For each specified \(\epsilon>0\), the constants in \(d_j(n)\ll_{j,\epsilon}n^\epsilon\) are computable by bounding the prime-power factors separately for the finitely many small primes. For the sieve, harmonic localization, progression decomposition and polynomial mean values the estimates use effective inequalities only. Take the largest of the finitely many starting points. Remaining inequalities compare computable log powers with a strict rational power of \(X\), or the explicit zero-free width with \(\omega\log X\). Beyond their computable derivative turning points, doubling the log threshold terminates. The resulting block bound and the absolute tiling factor give computable \(C_a,X_a\). No quantitative lower bound of Siegel type is used.

For the alternative justification of the smooth fourth moment, take \(\epsilon=p/32\) in MRT Proposition 2.13. The requirements \(T^{1/2+\epsilon}\ll T_0\ll T^{2/3}\) hold since \(2p<(1-h)/6\). The bound summed over \(r\ll T/T_0\) alternate intervals and over the characters is \(O_\epsilon(q(qT)^\epsilon(rT_0+(rT)^{2/3}))\ll_a qT V^{1/12}\). Mellin inversion of the individual **smooth** weight expresses its normalized polynomial as a rapidly decreasing weighted average of \(L(1/2+i(t+s),\chi)\), with a rapidly decaying pole contribution for a principal character. The kernel is uniformly integrable, up to log factors for a logarithmic weight; its tail \(|s|>V\) is negligible by repeated differentiation and polynomial growth on the critical line. One can equivalently Mellin-invert the kernel on \(\Re z>1/2\) and shift to \(\Re z=0\), picking up the principal residue. Use the same full-height bound on the enlarged interval for bounded shifts. The extra \(V^{1/12}\) still leaves a saving \(7p/12>p/2\) in the one- and two-factor estimate. This proof uses Jutila's elementary effective short-interval fourth-moment theorem. [Jutila, Theorem 3](https://doi.org/10.4064/aa-57-2-93-114) · [MRT, Proposition 2.13](https://arxiv.org/pdf/1707.01315#page=24)

## 9. Endpoint witnesses and proposed alternatives

**The short equality point.** At zero perturbation the residual cell has sorted lengths of sum 1, \(m_3+h+\tau/2\le1\), occupied mass \(R+2F\ge1\), and the six inequalities
\[
 R+h-1+4f_i\le0,\qquad R\le\tau+1-m_i-6(F-f_i).
\]
For \(h\ge1/5\) the full closed failure polytope is a singleton:
\[
 h=1/5,\quad (m_1,m_2,m_3)=(1/3,1/3,1/3),\quad
 \tau=14/15,\quad(f_1,f_2,f_3)=(1/10,1/10,1/10),\quad R=2/5.            \tag{25}
\]
Indeed (21)–(23) at \(p=0\) give \(3h+1/3\le\tau\le4/3-2h\). Equality follows, forcing \(m_3=1/3\) and equality in every summand. These equations give the remaining coordinates. At (25), \(\log_Y B=2/15\), \(R+\log_Y B+4f_i=\tau\), and the analogous variance for a complementary pair has \(R+\log_Y B+8f_i=4/3\). The reflected pair term is \(\tau+2/3-12/10=2/5\). The model also saturates the ordinary total mean square \(R+2F=1\). This describes feasible *test exponents*. It asserts no lower bound for an actual polynomial or for \(E\).

The balanced box occurs in the order-five identity with the three Möbius variables equal to one. For small positive modulus exponent the center \(\alpha=Y^{\tau-1}\) lies outside the wide arcs: \(\alpha P=o(1)\), \(\alpha Q_0\to\infty\), and distinct positive numerators are at distance at least \(1/(2q)\) for \(q\le P\). The center \(0/1\) gives the indicated stationary height. The additional short peripheral slope \(2y-\tfrac52(y-b)\) vanishes at \(b=y/5\), and the five-factor exclusion \(5(h-2p)>1\) loses its slack there. These are obstructions to the present schedule.

**Why the proposed Hölder substitution needs a different reduction.** The first-moment inequality \(\int|F_1F_2F_3|\le\|F_1\|_4\|F_2\|_4\|F_3\|_2\) is valid. In the one-differenced reduction of (12), however, the high-height integrand is \(U_1(t)|F_2(t)F_3(t)|^2\), up to the tiny factor. The fourth-moment estimate for \(U_i\) controls a sum of shifted log-ratio maxima arising *after a time-window average*. It gives no pointwise majorization of \(|F_i(t)|^2\) by \(U_i(t)\). A direct \(4,4,2\) inequality for the actual factors \(U_1,|F_2|^2,|F_3|^2\) requires the eighth moment of \(F_2\) and the fourth moment of \(F_3\). Likewise the product of three first-moment norms at full height does not bound the square of the moving first moment with its required normalization. Even nonnegative functions of common value \(A\) on a single bin of length \(B\) give a contribution \(\asymp B^3 A^6\) to that squared integral, and a full-height product of the proposed three norms equals \(BA^3\). Indeed the general positive-kernel bound on the squared integral is \(2B(\int |D_3|)^2\). Using full-height normalized fourth, fourth and second moments in that bound costs \(T^2/(BY)\) in (12) at \(q=1\), of order \(T/H\) when \(T=wY\). Equations (13)–(23) supply a reduction at the correct window scale.

Reflecting the ordinary smooth log phase gives length of order \(T/M_i\) (at modulus one). If \(\tau\ge2m_i>0\), then \(3(\tau-m_i)-\tau\ge m_i>0\), so an ordinary sixth moment of the reflected sum still has a length excess. At the AL4 balanced point \((h,\tau)=(37/159,142/159)\), this excess is \(125/159\). In (15) the margin \(h+\tau/2-2/3=2/159\) is strictly positive there. Thus the old equality is removed by a bound on the actual moving moment. The new variance estimate retains the factor \(T+M_i^2\), covers both sides of \(M_i^2=T\), and uses the exact rational ratios. No Taylor truncation requiring \(T\ll K^5\) or \(M_i^2\ll K^4\) enters the short proof.

For comparison with the prerequisites of the old log-ratio calculation, take \(K=H/V^3\). In a triple, \(2m_2\le1-h+2.01p\), whereas \(T\gg Y^{1-h}V^{5/2}\). Thus the second factor does satisfy \(M_2^2\ll T\) on these short scales. Further,
\[
 M_2^2/K^4\ll Y^{1-5h+14.01p},\qquad T/K^5\ll Y^{1-5h+15p}.
\]
Both exponents are negative. The largest length satisfies \(m_3\le1-2h+4.01p<\tau\), though its square can exceed \(T\). These facts verify size conditions; they do not change the powers of the integrand after the original Cauchy step. Raising the short Heath–Brown order to six would also leave at most four factors above the cutoff for the schedule used here. At \(h=1/5\), a balanced five-smooth box can occur in either order. No conclusion for it below the endpoint is needed in the proof.

**The central strip at smaller \(y\).** For fixed modulus the relevant family input is Chen–Gupta–Li Theorem 1.2, which includes
\[
 \sum_{\chi\bmod q}N(1-u,T,\chi)
 \ll_\epsilon(qT)^\epsilon\big((q^{7/3}T^2)^u+(qT)^{30u/13}\big).
\]
The first base divided by the second is \((q/T^{12})^{1/39}\). At the long central height \(T=32(X/Y)P_c\) and \(q\le P_c\) this ratio is at most 1. Summing moduli costs at most \(P_c\). For the middle strip alone the unperturbed normalized deficit is \(1-(30/13)(1-y)=(30y-17)/13\), multiplied by \(u\ge1/5\). A fixed positive deficit pays the conductor and epsilon losses if chosen sufficiently small. The exponent \(9/13\) is the value of \(30u/13\) at \(u=3/10\); the weight \(X^{-u}\) requires comparison of the *slope* with 1 after multiplying by the height exponent. Guth–Maynard's zeta theorem alone does not supply the character estimate. The theorem in §1 uses the classical effective central calculation in §2. [Chen–Gupta–Li, Theorem 1.2](https://arxiv.org/pdf/2507.08296#page=3) · [Guth–Maynard, Theorem 1.2](https://arxiv.org/pdf/2405.20552#page=3)

**Long high-offset obstruction, including three smooth coordinates.** In an order-six or order-seven identity, the \(i=5\) summand with unit Möbius variables still has five smooth lengths comparable to \(X^{1/5}\). Every bilinear grouping has a side of size at least \(X^{3/5}\); the shift \(Y/M_1\) has nonpositive exponent at \(y\le3/5\). A direct smooth coordinate has length \(Y/X^{4/5}\). The triangle (7) fails for \(k=1/8\), a peripheral offset at \(q=1\) for the limiting schedule. Freezing all but two gives \(r_0=3/5\) and \(3y-1-2r_0\le-2/5\).

There is a dimension-independent obstruction to using longer straight lattice progressions here. Let \(P_0=\prod n_i\), \(P_\pm=\prod(n_i\pm l v_i)\) at three equally spaced points of a progression in the positive box, with a nonzero integer direction \(v\). Frozen coordinates have \(v_i=0\). If all three products are in \([X-Y,X]\), then for any moving coordinate \(j\)
\[
 (1-Y/X)^2\le\frac{P_+P_-}{P_0^2}
   =\prod_i(1-l^2v_i^2/n_i^2)\le1-l^2v_j^2/n_j^2.
\]
Hence \(l\ll X^{1/5}\sqrt{Y/X}=X^{(y-3/5)/2}\). At \(y=3/5\) such a progression has bounded length, and below \(3/5\) it eventually has at most two points. This applies to three moving coordinates and to all five. It explains why the middle-strip improvement alone does not propagate through the peripheral schedule. A method using nonlinear paths or cancellation between different short progressions is outside this obstruction.

In the schedule proved here \(y>3/5,\ b>y/5\). Eliminating \(y\) gives exactly \(b>3/25\). The limiting quintuple and (25) concern different Fourier pieces and need not occur in the same dyadic box. The bounds give no positive \(d_a\) at \(\theta=3/25\).

## 10. Exact certificates and formal scope

The [Fraction verifier](subeighth_powersaving_lab.py) constructs each closed cell from rational half-spaces. It solves every full-rank choice of active rows and filters by all inequalities. The cells are bounded, so an affine maximum occurs at a recorded vertex. Convex piecewise-affine upper envelopes used in some long-side tests also attain a maximum at a vertex. The [JSON certificate](results.json) gives every vertex, its tight row indices, and a maximizing vertex for each budget. It includes complete ordered triple and quadruple size domains, the short window and modulus ranges, both the full and projected three-variance/three-reflection elimination with perturbations, and the full zero-perturbation failure polytope. Each full failure polytope has an explicit strictly positive dependence among all its facets and just one enumerated vertex. Thus no unbounded ray can be missed by enumerating the vertices. The strictly positive perturbation is excluded in the full system as well as in the projection. The length and level projections in the proof apply to every corresponding factor and to the same set of times. In particular the projected conditions are only used in the implication from failure to contradiction.

In the [standalone Lean package](../../lean/SubEighthPowerSaving1Plus1/SubEighthPowerSaving1Plus1.lean), the short Heath–Brown cover works with lists of actual factor exponents and allows a perturbed total length. The long factor theorem constructs actual complementary lists or two large smooth factors. The signed covariance identity, conditional level-set elimination, joint triple cover and uniqueness of the short equality point hold over linearly ordered fields. The package also checks the central and peripheral schedules and the finite counting and tiling arguments. It defines primality by the divisor characterization and proves equivalence with the executable finite test. Its rational-power theorem clears denominators after computing the power floors; the ordered-field transfer permits general target and saving scales satisfying the floor inequalities. The analytic integrals, zero-density results and complex Fourier identities are proved or sourced in this manuscript. They enter the final finite theorem through the explicit fields of an arc block. The package has no external package dependencies.

Run the first command in the manuscript directory and the remaining commands in the package root.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 subeighth_powersaving_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubEighthPowerSaving1Plus1
~~~

The exact run verified 26 closed cells, 283 vertex occurrences and 1,719 incidences between vertices and tight facets. The Lean 4.36.0 build and fresh kernel check passed. The transitive audit of all 91 public named theorems returned only `propext`, `Classical.choice` and `Quot.sound`.
