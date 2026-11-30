# Two unequal prime sums in short intervals for binary Goldbach

Let \(E(X,H)\) count the even integers \(n\ge4\) in \((X,X+H]\) for which no primes \(p,p'\ge2\) satisfy \(p+p'=n\). Equal primes are allowed. Write \(e(z)=\exp(2\pi iz)\).

**Theorem 1.** Let \(1/4<\theta\le1\). For every rational \(0<a\le\min(\theta-1/4,1/12)\), put
\[
                     d_2=\frac{a}{160\,000\,000\,000}.
\]
There are computable \(C_a,X_a\) such that for every integer \(X\ge X_a\),
\[
                E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta-d_2}.       \tag{1}
\]
For rational \(\theta\) take \(a=\min(\theta-1/4,1/12)\). For a general real input one can select a positive rational from a certified lower approximation to \(\theta-1/4\), capped at \(1/12\). For example, successively compute rational approximations \(z_j\) to \(\theta\) with error at most \(2^{-j}\) until \(z_j-2^{-j}>1/4\), then take \(a=\min(1/12,z_j-2^{-j}-1/4)\). This specifies a computable rational output given a name for the real input.

| \(\theta\) | Short-slot exponent \(y\) | Admissible \(d_2\) |
|---|---:|---:|
| \(13/50\) | \(153/200\) | \(1/16\,000\,000\,000\,000\) |
| \(7/25\) | \(159/200\) | \(3/16\,000\,000\,000\,000\) |
| \(7/24\) | \(13/16\) | \(1/3\,840\,000\,000\,000\) |
| \(3/10\) | \(33/40\) | \(1/3\,200\,000\,000\,000\) |

The first two windows lie below \(7/24\). Languasco obtained \(E\ll H^{1-d_0/600}\) for \(H\ge X^{7/24+7d_0}\) with an effectively computable \(d_0>0\). His proof outline locates the \(7/8\) restriction on the reflected prime interval in the peripheral estimate. Matomäki's published existence theorem covers \(\theta>1/5\). The comparison here concerns the explicit effective rate in (1) and Languasco's stated range. The boundary \(1/4\) in §7 is an optimality statement for two particular estimates. [Languasco, *Monatsh. Math.* 141 (2004), 147–169](https://doi.org/10.1007/s00605-003-0038-1) · [Languasco, Theorem 1.8 and outline](https://www.rivmat.unipr.it/fulltext/2004-3s/pdf/13.pdf) · [Matomäki, *Monatsh. Math.* 155 (2008), 167–189](https://doi.org/10.1007/s00605-008-0561-1)

## 1. Scales and coefficients

Write \(L=\log X,\ b=\min(\theta,1/2),\ H_0=\lfloor X^b\rfloor\). For the moment restrict the targets to the single block \((X,X+H_0]\). Use
\[
\begin{split}
 y&=3/4+3a/2,\quad Y=X^y,\quad \omega=a/10^6,\quad \lambda=\omega/10^4,\\
 v_F^*&=\omega/100,\quad \eta=4\lambda,\quad g=\lambda/8,\quad d_2=\lambda/16,\\
 P_c&=\lfloor X^\omega\rfloor,\quad P=\lfloor X^\lambda\rfloor,\quad
 Q_0=\lfloor X^{b-\eta}\rfloor .
\end{split}                                                        \tag{2}
\]
Thus \(3/4<y\le7/8\), \(b-y/3\ge a/2\), \(1-y+2\omega<1/4\), and \(H_0=o(Y)\). All subsequent sufficiently-large conditions can be imposed in terms of \(a\) alone, since \(1/4+a\le b\le1/2\).

Use two fixed computable \(C^\infty\) weights \(0\le w_F,w_G\le1\). The support and unit plateau are respectively \([1/4,3/4],[3/8,5/8]\) for \(w_F\), and \([1/8,7/8],[1/4,3/4]\) for \(w_G\). For instance use the rising switch \(s(t)=h(t)/(h(t)+h(1-t))\), \(h(t)=e^{-1/t}\) for \(t>0\) and zero otherwise. Multiply rising and falling switches of width \(1/8\). All finitely many derivative bounds required below are computable (differentiate \(h\) and bound \(t^{-k}e^{-1/t}\) on the positive axis). Define
\[
 W_F(x)=w_F(x/Y),\quad W_G(x)=w_G((X-x)/Y),\quad
 S_i(\alpha)=\sum_m\Lambda(m)W_i(m)e(m\alpha)\quad(i=F,G).
\]
This is the shifted convention of the question with \(v_G(z)=w_G(z-1)\). If \(n=X+j\), then the argument of \(w_G\) at \(n-x\) is \((x-j)/Y\). Once \(H_0\le Y/8\), the full convolution \(J(n)=\int W_F(x)W_G(n-x)\,dx\) satisfies \(Y/4\le J(n)\le Y\).

For a subset \(B\) of the circle write \(R_B(n)=\int_B S_F S_G e(-n\alpha)d\alpha\). Use symmetric sets
\[
 C=\bigcup_{q\le P_c}\bigcup_{a_0\bmod q}^*
 \{|\xi|\le P_c/(qY)\},\qquad
 M=\bigcup_{q\le P}\bigcup_{a_0\bmod q}^*
 \{|\xi|\le1/(qQ_0)\},\qquad \xi=\alpha-a_0/q\bmod1.
\]
Put \(A=M\setminus C\), \(m=\mathbb T\setminus(C\cup M)\). Endpoints have zero measure. Fractions at distinct centers have spacing at least \(1/(qq')\). The inequalities \(2P_c^2<Y,\ 2P<Q_0,\ P_c/Q_0+PP_c/Y<1\) give disjointness within each system and exclude intersections of a wide arc with a central arc at a different center. All targets have real coefficients on the three sets.

## 2. The central zero estimates with numerical normalization

The ordinary density theorem with an unspecified multiplicative constant alone gives no numerical main-term margin if all regular zeros start at a *fixed* normalized distance from 1. We give a log-free estimate with a specified upper bound on that part of the strip. This supplies the central bound both in the presence and in the absence of a very close real zero.

**Lemma 2 (central family).** Suppose \(Q=P_c,\ T\le X^{1/4}\). Count zeros of primitive Dirichlet functions of conductor at most \(Q\), including the zeta function, with multiplicity. Put \(u=1-\Re\rho,\ v_c=10^{-5}\), and \(M_0=1/(50\omega)\). Set aside a real zero \(1-\delta\) with \(\delta L<M_0\) if there is one. For sufficiently large effective \(X\) there is at most one. Every remaining zero in the height range has \(uL\ge M_0\), and
\[
 \#\{0<u\le v,\ |\Im\rho|\le T\}_{\rm reg}
       \le \exp(0.41 vL) \qquad(M_0\le vL,\ v\le v_c).                \tag{3}
\]
Write \(D=\min(1,\delta L)\) in the real-zero case, \(D=1\) otherwise. On the regular strip \(u\le v_c\) one has
\[
 D\ge \tfrac13 e^{-0.52uL},\qquad
 D\ge \tfrac13 e^{-0.01uL}\quad\hbox{if }|\Im\rho|\le32X^\omega .      \tag{4}
\]

*Zero-free regions and repulsion.* At height at most 10 use the joint conductor zero-free region, with constant \(1/9.645908801\), of Thorner–Zaman, Theorem 2.6. The exceptional conductor \(r\), if selected, exceeds \(400000\), is primitive quadratic, and \(\delta\ge100/(\sqrt r\log^2 r)\). At heights \(10\le|\gamma|\le X^{1/4}\) Khale's Theorem 1.1 gives a zero-free width with denominator \(10.5\log q+61.5(\log|\gamma|)^{2/3}(\log\log|\gamma|)^{1/3}\). This is at most \(50\omega L\) effectively for fixed \(\omega\). For zeta one may use the principal character modulo 3. A real zero in the narrow specified strip is therefore the only possible exception. [Thorner–Zaman, Lemmas 2.1–2.5 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4) · [Khale, Theorem 1.1](https://doi.org/10.1093/qmath/haae010)

Only \(D<1\) requires repulsion. Induce the two characters to \(q=[r,d]\le Q^2\), with \(d\) the regular primitive conductor. Jutila's Theorem 2, (1.10), for \(B=q(1+|\gamma|)\) gives
\[
 \delta\ge \frac{1-6u}{8\log B}\,B^{-(2+.01)u/(1-6u)} .
\]
It applies since \(\delta<u<1/6\), including a different zero of the exceptional character and the principal character. The removed Euler factors have their zeros on the imaginary axis. The effective threshold on \(B\) holds uniformly because if \(r\) were below that fixed threshold, its individual gap would contradict \(\delta L<1\) for large effective \(X\). Here \(\log B/L\le .251\), and at short height it is at most \(4\omega\). These give (4), including its prefactor. [Jutila, *On Linnik's constant*, Theorem 2 and §§5–6](https://journals.msp.org/mscand/article/download/1943/1942/1974)

*Proof of the numerical family bound.* For \(|\gamma|\le X^{2\omega}\), Thorner–Zaman's Theorem 1.2 with joint bound \(X^{2\omega}\) gives \(10^{88}(10^{421}X^{198\omega})^v\), at most \(e^{.01vL}\) on the indicated range. To include a boundary in their strict count take its one-sided limit. We now treat \(X^{2\omega}<|\gamma|\le X^{1/4}\). The following details retain the prefactor in the elementary zero detector. They are a specialization of the Graham–Halász detector in Pintz §3. [Thorner–Zaman, Theorem 1.2 and Lemma 2.9](https://arxiv.org/pdf/2208.11123v4) · [Pintz, (3.12)–(3.41)](https://arxiv.org/pdf/1804.05552)

Put \(h=1/400,\ W=X^{.005},\ U=X^{.08},\ V=UW,\ Z=X^{.16},\ B_0=U/L^2\).
Let \(\psi_i\) be \(\mu(i)\) up to \(U\), then \(\mu(i)\log(V/i)/\log W\) up to \(V\), then zero. Let \(\tau_i=\mu(i)\log(W/i)/\log W\) up to \(W\), zero above. Put \(\Psi(n)=\sum_{i\mid n}\psi_i,\ \Theta(n)=\sum_{i\mid n}\tau_i,\ K(n)=e^{-n/Z}-e^{-n/B_0}\). Graham's mean square for these divisor sums gives, eventually effectively,
\[
 \sum_n\Psi(n)^2 K(n)/n\le100,\qquad
 \frac{\varphi(q)}q
 \sum_{\substack{i,j\le W\\(ij,q)=1}}\frac{\tau_i\tau_j}{[i,j]}
 \le\frac2{\log W}.                                                     \tag{5}
\]
For the first bound \(\Psi(n)=0\) on \(1<n\le U\). For \(N\ge U\) Graham bounds its mean square excluding \(1\) by \(N/\log W+O(N/\log^2 W)\), uniformly here, including \(U<N<V\) where the main term has an additional factor \(\log(N/U)/\log W\). Partial summation against \(e^{-n/Z}/n\) from \(U\) gives a bound \(2(\log(Z/U)+3)/\log W+1<100\). For the second bound take the residue at 1 of \(\sum_{(n,q)=1}\Theta(n)^2 n^{-s}\), \(s\downarrow1\). Restricting the unrestricted nonnegative sum can only decrease it, and the unrestricted mean above \(W\) is at most \(2/\log W\). These uses of Graham concern ordinary integer weights and the zeta function. [Graham, *An asymptotic estimate related to Selberg's sieve*](https://doi.org/10.1016/0022-314X(78)90010-0) · [Pintz, (3.31)–(3.38), including the transition range](https://arxiv.org/pdf/1804.05552#page=10)

We give the contour bounds because the height is much larger than \(Q\). On \(\Re s=1-h\), for conductor or modulus at most \(Q^2\) and ordinate at most \(2X^{1/4}+L^2\), one has \(|L(s,\chi)|\le X^{.058h}\) eventually effectively. Indeed, summing Ford's Hurwitz-zeta bound over residue classes gives a factor \(q^h\) times \(O_h((|t|+2)^{4.45 h^{3/2}}\log^2(q(|t|+3)))\). For bounded \(t\) the elementary continuation of the Hurwitz function after removing its initial term gives the same assertion with an \(h\)-dependent constant. This includes imprimitive characters. The exponent in units of \(h\) is bounded by \(2\omega+4.45/(4\cdot20)+o(1)<.058\). The Gamma factors on the shifted lines decay exponentially for integration height exceeding \(L^2\), where the same polynomial growth bound suffices. [Khale, §2.2, Ford’s bound (2.4)](https://arxiv.org/pdf/2210.06457#page=4) · [Pintz, (3.4)–(3.6)](https://arxiv.org/pdf/1804.05552#page=6)

For a selected high zero \(\rho\), Mellin invert \(\sum_n \Psi(n)\Theta(n)\chi(n)n^{-\rho}e^{-n/Z}\). Shift the Mellin variable to \(\Re s=u-h\). The Dirichlet factor consists of \(L(s+\rho,\chi)\) times the finite sum with coefficients \(\psi_i\tau_j\chi([i,j])/[i,j]^{s+\rho}\). At zero Mellin argument the \(L\)-zero cancels the Gamma pole. For zeta the extra residue at \(1-\rho\) is exponentially small in \(|\gamma|>X^{2\omega}\), even after bounding the finite polynomial trivially. Absolute values on the new line cost \(O_h((VW)^h)\) for the finite sum, by extracting the gcd and summing \(\sum d^{-1-h}\). The net power of \(X\), divided by \(h\), is at most
\[
            .16(v_c/h-1)+.09+.058<-0.01.
\]
At \(B_0\) the same original Dirichlet sum is \(1+o(1)\), since \(\Psi\) vanishes on \(1<n\le U\) and \(e^{-U/B_0}=e^{-L^2}\). Consequently every selected zero has \(\left|\sum\Psi\Theta\chi(n)n^{-\rho}K(n)\right|\ge1/2\).

For two selected zeros of characters \(\chi_i,\chi_j\) let
\[
 B_{ij}=\sum_n \Theta(n)^2 K(n)\chi_i\bar\chi_j(n)n^{1-\rho_i-\bar\rho_j}.
\]
Another Mellin shift to real Dirichlet argument \(1-h\) gives an error tending to zero by a fixed power, uniformly in the pair. Indeed the finite factor costs \(O_h(W^{2h})\), and the two smooth cutoffs cost at most \(O(B_0^{\,2v_c-h})\). The exponent in units of \(h\), before the logarithms in \(B_0\), is at most
\[
                   .08(2v_c/h-1)+.01+.058<-0.01.
\]
The difference of cutoffs cancels the Gamma pole at zero. A Dirichlet pole occurs only for identical primitive characters. With \(s_0=2-\rho_i-\bar\rho_j\), its residue has absolute value at most
\[
 \frac{2}{\log W}\, Z^{2v}
       \min\{\log(Z/B_0),2/|\gamma_i-\gamma_j|\}.
\]
Indeed the residue is the second factor of (5) times \(\Gamma(s_0)(Z^{s_0}-B_0^{s_0})\). Use \(|\Gamma(1+s_0)|\le\Gamma(1+\Re s_0)\le1\) and integrate the difference in the logarithm of the scale. The logarithmic bound includes coincident zeros.

Write \(J_0\) for the number selected and \(m_0=vL\). If \(J_0=0\) the claim follows. In a bin of width \(1/L\) in ordinate for a single character there are at most \(10(1+m_0)\) selected zeros. Apply Thorner–Zaman Lemma 2.9 to the disk of radius \(v+2/L\) centered on the line 1 at the bin, with height bound \(2X^{1/4}+2\). Group the occupied bins on each side of \(\gamma_i\) by increasing distance. The harmonic sum over at most \(J_0\) occupied bins on a side is at most \(2+\log(2J_0)\), after isolating the nearest bin. Thus the sum of the absolute residues in a row is at most \(10^5(1+m_0)(1+\log(2J_0))e^{.32m_0}\). This argument counts multiplicities.

Choose unit phases to align the \(J_0\) detected sums. Cauchy–Schwarz with the first bound of (5) gives \(J_0^2/4\le100\sum_{ij}|B_{ij}|\). The uniform contour error is eventually below \(1/800\) per pair and hence can be absorbed on the left irrespective of \(J_0\). It follows that
\[
 J_0\le10^9(1+m_0)(1+\log(2J_0))e^{.32m_0}.
\]
Using \(1+\log(2J_0)\le10J_0^{1/10}\) gives \(J_0\le(10^{10}(1+m_0))^{10/9}e^{(0.32)(10/9)m_0}\le e^{.40m_0}\) for \(m_0\ge10^4\). The last inequality follows at \(10^4\) by substitution and thereafter by differentiation. The low-height contribution above fits (3), since \(M_0>10^4\). This proves Lemma 2.

**Corollary 3 (sum of the regular modes).** Use \(T_F\le32X^\omega,\ T_G\le X^{1/4}\). For \(s=y\) in the short slot and \(s=1\) in the long slot,
\[
 \sum_{\rm reg} X^{-s u}\ \le\ 10^{-9}D^{21/20}+o(D).                  \tag{6}
\]
On \(u\le v_c\) divide by \(D^{21/20}\) using (4). The remaining weight is at most \(3^{21/20}e^{-\ell uL}\), with \(\ell=s-(21/20)k\) and \(k=.01,.52\) respectively. Both \(\ell-.41>.04\). Integrating the count in (3) against \(\ell e^{-\ell z}dz\), starting at \(M_0\) and freezing the count past \(v_cL\), gives at most \(3^{21/20}\ell e^{-(\ell-.41)M_0}/(\ell-.41)<10^{-9}\).

For \(v_c<u\le1/5\), Jutila (1.8) gives cumulative slope at most \(2.01(1/4+2\omega)<.51\) in \(X\)-units. For \(1/5<u\le1/2\) Montgomery's family bound is \((Q^2T)^{3u/(1+u)}\log^9(2QT)\), hence slope at most \(2.5(1/4+2\omega)<.63\). For \(u>1/2\), count all \(O(Q^2(T+1)L)\) zeros. Weighted partial summation, restricted to each strip and frozen at its upper endpoint, gives
\[
 O\left(L^{C}\{X^{-(s-.51)v_c}+X^{-(s-.63)/5}
                     +X^{2\omega+1/4-s/2}\}\right).
\]
Each exponent saves more than \(\omega/2\) even for \(s=3/4\). The individual real gap gives \(D\gg X^{-\omega/2}/L\) whenever it is present. This proves (6). The estimates hold for a subset of the stated family and heights. If \(\Delta=\delta\log P_c\) tends to zero, the first term in (6) is \(o(\Delta)\) for fixed \(\omega\). In the remaining bounded-gap cases (6) supplies a specified small constant relative to the physical main-term margin. [Jutila, Theorem 1, (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Pintz, Lemma 4.16, Montgomery's density theorem](https://arxiv.org/pdf/1804.05561) · [Thorner–Zaman, Lemmas 2.8–2.9](https://arxiv.org/pdf/2208.11123v4)

## 3. Character expansion and the two real terms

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
The lower bound \(|\gamma|Y/L_i\gg P_c^{1/2}\) pays for the length \(L_i/Y\) in summing unit ordinate bins. This gives a total tail of \(O_j(Y(L_i/Y)L^C P_c^{-(j-1)/2})\). For any prescribed power accuracy choose \(j\) in terms of \(\omega\) and the requested power. All cutoffs are below the heights of Corollary 3. The constants 16 and 32 also cover the derivatives on the fixed supports.

For an individual mode the exact Plancherel expression is
\[
   \|M_{\rho,i}\|_2^2=\int |W_i(x)|^2x^{-2u}\,dx\le16Y L_i^{-2u}.       \tag{7}
\]
The plateau gives the reverse bound \(\|M_{\rho,i}\|_2^2\ge (Y/4)L_i^{-2u}\). In the translated slot the integral is \(YX^{-2u}(\int w_G^2+O(Y/X))\) uniformly in \(0\le u\le1\). In particular the triangle inequality sums the **individual** norms on \(C\). The total regular norm, divided by \(\sqrt Y\) and summed over primitive characters in each slot, is at most \(4(10^{-9}D^{21/20}+o(D))\). The \(O(1)\) explicit-formula errors can be kept separately with the induction errors above. Plancherel for an entire coherent sum of long modes has a different bound in §7.

For clarity we record the arithmetic estimate used before applying (7). For a pair of primitive characters of conductors \(d_1,d_2\), induced to \(q\), put
\[
 C_q(n)=\frac{\tau_q(\bar\chi)\tau_q(\bar\psi)}{\varphi(q)^2}
             \sum_{a_0\bmod q}^* (\chi\psi)(a_0)e(-na_0/q),\qquad
 \mathfrak S(n)=\prod_p S_p(n),
\]
where \(S_p=p/(p-1)\) for \(p\mid n\) and \(p(p-2)/(p-1)^2\) otherwise. On even \(n\), \(\mathfrak S(n)\ge1\), since \(S_2=2\) and \(\prod_{j\ge2}(1-j^{-2})=1/2\). One has
\[
          \sum_{[d_1,d_2]\mid q}|C_q(n)|\le4\sqrt3\,\mathfrak S(n).      \tag{8}
\]
Indeed a primitive character of conductor \(d\) has nonzero induced unit-frequency Gauss sum only if \(q/d\) is squarefree and coprime to \(d\), in which case the modulus is \(\sqrt d\). This follows from orthogonality and Möbius inversion on the added primes. Use the Chinese remainder theorem. At the free primes \(p\nmid[d_1,d_2]\) the absolute sum contributes \(1+|c_p(n)|/(p-1)^2\), with \(c_p\) a Ramanujan sum. Its ratio to \(S_p\) is 1 for \(p\mid n\), and \(1+2/[p(p-2)]\) otherwise. The product of the latter is at most 4 by comparison with \(\prod_{j\ge3}((j-1)^2/[j(j-2)])^2\). At unequal positive-or-zero conductor levels the surviving levels must be 0 and 1. The product character is primitive there and the normalized modulus is zero for \(p\mid n\), \(1/(p-2)\) otherwise. At equal positive levels \(j\), the first two Gauss sums contribute \(p^j\). For \(p\mid n\) the last sum has modulus at most \(\varphi(p^j)\), giving ratio at most 1. For \(p\nmid n\) the last unit-frequency sum has modulus at most \(p^{j/2}\), giving ratio at most \(p^{1-j/2}/(p-2)\), at most 1 for \(p\ge5\) and at most \(\sqrt3\) for \(p=3\). This proves (8), including all powers of 2. [Montgomery–Vaughan, §§3–6](https://doi.org/10.4064/aa-27-1-353-370) · [Pintz, Lemmas 4.2–4.4 and §7, Main Lemma 1](https://arxiv.org/pdf/1804.05561#page=18)

For fixed \(q\) the frequency intervals are identical at all its centers, so one can sum over \(a_0\) to obtain \(C_q(n)\) **before** taking absolute values. Apply Cauchy–Schwarz in \(\xi\) to each character pair and (8) to its moduli. Each pole or selected real transform has norm at most \(4\sqrt Y\). There are at most two model slots on each side. Thus all terms with a regular slot and the induction and contour errors together are eventually at most \(\mathfrak S(n)YD/1000\). The induction error is uniform even at the smallest \(D\).

For model slots extend each frequency integral to the real line and complete the sum over \(q\). In either physical weight the absolute transform is \(O_j(Y(1+Y|\xi|)^{-j})\), uniformly with or without the factor \(x^{-\delta}\). This follows in the translated coordinate for \(G\), after factoring out \(e(X\xi)\). For the pole the exact identity is \(M_{1,G}(\xi)=Ye(X\xi)\int w_G(z)e(-Y\xi z)dz\). Thus a long-slot pole has width \(1/Y\). At conductor-one or exceptional model pairs the missing integral including \(q>P_c\) is bounded by \(O(Y\min(1,q/P_c))\). The total completion error is
\[
                 O_\nu\big(Y X^\nu (n,r)/P_c\big),                       \tag{9}
\]
where use \(r=1\) if no real slot was selected. To see this, majorize the minimum by \((q/P_c)^{1-t}\) with \(0<t<1\). In a square exceptional pair, the modulus-\(r\) factor is at most \(r(n,r)/\varphi(r)^2\), since its last sum is \(c_r(n)\). In a nonzero mixed pair it is \(r/\varphi(r)^2\). At a free prime the weighted increment is \(O(p^{-1-t})\) away from \(n\), and \(O(1)\) for \(p\mid n\). Multiplication, including \(r^{1-t}\), gives (9) by taking \(t\) small in terms of \(\nu\) and applying the effective elementary divisor and totient bounds. The same proof covers the pole pair.

Write \(J_{10},J_{01},J_{11}\) for the integral defining \(J\) with factors \(x^{-\delta},(n-x)^{-\delta},[x(n-x)]^{-\delta}\), respectively. Completion gives, in this order of slots,
\[
       \mathfrak S J - \mathfrak S_{01}(J_{10}+J_{01})
                         +\mathfrak S_{11}J_{11}.                         \tag{10}
\]
All four transforms have nonnegative physical weights. Both signed series in (10) are real because conjugating all three finite Gauss sums contributes the product of three parity factors, equal to one. In particular \(J_{10}\asymp Y^{-\delta}J,\ J_{01}\asymp X^{-\delta}J,\ J_{11}\asymp (XY)^{-\delta}J\), and each is at most \(J\). When both ratios are one, the integrand has the pointwise factorization
\[
       1-z_1-z_2+z_1z_2=(1-z_1)(1-z_2),\quad
       z_1=x^{-\delta},\quad z_2=(n-x)^{-\delta}.
\]
For the actual coefficients use the following two alternatives. The free signed Euler factors equal \(S_p(n)\).

* A surviving mixed coefficient requires odd squarefree \(r\) coprime to \(n\), by the unequal-level calculation above. On that support each mixed local ratio has modulus \(1/(p-2)\), and so does each square one since the product character is principal. Their products are at most \(\sqrt{3/r}<1/365\) because \((p-2)^2\ge p\) for \(p\ge5\) and \(3\cdot365^2<400000<r\). Thus (10) exceeds \(0.99\,\mathfrak S J\).
* When \(\mathfrak S_{01}=0\), the square ratio has modulus at most 1. At \(p\mid r,\ p\nmid n\) it is zero at higher levels and \(1/(p-2)\) at level 1, by the Ramanujan sum. If \(r^*=\prod_{p\mid r,\ p\ge5}p\) fails to divide \(n\), (10) is at least \(2\mathfrak S J/3\). On every target, \(x(n-x)\ge XY/8\ge X^{1/2}\) eventually. Consequently \(J-J_{11}\ge(1-e^{-\delta L/2})J\ge DJ/4\). This gives a positive bound even at multiples of \(r^*\).

With no exceptional zero only \(\mathfrak S J\) occurs. Discard \((n,r)>P_c^{1/2}\), and for \(r>X^g\) also discard multiples of \(r^*\). A primitive quadratic conductor is a fundamental discriminant in absolute value, so \(r\le24r^*\). On retained targets (9) is \(o(YD)\) for \(r\le X^g\), by \(D\gg X^{-g/2}/L\) and a sufficiently small fixed \(\nu\). For large \(r\) it is \(o(Y)\). In view of \(J\ge Y/4\), (6)–(10) prove
\[
 R_C(n)\gg
 \begin{cases}
       YD,&r\le X^g\text{ with a selected zero},\\
       Y,&r>X^g\text{ or no selected zero}.
 \end{cases}                                                            \tag{11}
\]
At a progression of spacing \(d\) the number of hits is exactly \(\lfloor(X+H_0)/d\rfloor-\lfloor X/d\rfloor\le H_0/d+1\). Summing over divisors of \(r\), the gcd discard costs \(O_\nu(X^\nu(H_0 P_c^{-1/2}+1))\). The other discard costs at most \(24H_0 X^{-g}+1\).

## 4. Signed peripheral integrals

On either side of one wide center partition the part outside \(C\) into \(O(L)\) disjoint intervals \(I\) with \(\Xi\le|\xi|\le2\Xi\). Allow an incomplete last interval. Write \(X^t=X\Xi,\ X^k=Y\Xi,\ k=t-1+y\). By (2), including rounding of the arc bounds,
\[
 k\ge\omega-2\lambda,\qquad t\le1-b+8\lambda,\qquad
 t+2\lambda\le1-y/3<3/4,\qquad k+2\lambda\le 2y/3.                   \tag{12}
\]
There are \(O(P^4)\) character pairs counted with their centers since \(\sum_{q\le P}\varphi(q)^3\le P^4\). Their individual arithmetic multipliers have modulus at most 1.

**Lemma 4 (curvature in physical units).** Retain modes of opposite sign to \(\xi\), with \(|\gamma_1|\asymp Y\Xi,\ |\gamma_2|\asymp X\Xi\). Then uniformly in integer \(n\),
\[
 \left|\int_I M_{\rho_1,F}(\xi)M_{\rho_2,G}(\xi)e(-n\xi)d\xi\right|
       \ll Y (Y\Xi)^{-1/2}Y^{-u_1}X^{-u_2}
                        [1+\log(1+Y\Xi)].                                \tag{13}
\]
To see which modes may be omitted, one may use the enlarged ordinate bands \([L_i\Xi/10,32L_i\Xi]\). Outside these bands or for the wrong sign the first derivative in the length-one spatial coordinate has magnitude \(\gg Y\Xi+|\gamma|Y/L_i\), and its higher derivatives are bounded by fixed multiples of this quantity. Integration by parts \(j\) times costs
\(O_j(Y L_i^{-u}(Y\Xi+|\gamma|Y/L_i)^{-j})\).
In particular a pole or a real zero contributes \(O_j(Y(Y\Xi)^{-j})\). Summing the omitted nontrivial zeros in unit bins costs at most \(O_j(Y(L_i/Y)(1+L)^C(Y\Xi)^{1-j})\) for each character. By (12) the error is smaller than any prescribed negative power after choosing \(j\). This also pays for the \(O(P^4 L)\) sums and multiplication by polynomial-size retained sums. Pair the \(O(1)\) short explicit-formula error from §3 with the actual long polynomial. Where the long polynomial is expanded, its \(O(1)\) error meets only the short near-one part, of supremum \(O(YX^{2v_F^*})\) by the count below. Summing over the intervals and character pairs costs at most \(O(YX^{2v_F^*+4\lambda}Q_0^{-1}L^C)\), well inside the target bound.

For the retained pair write \(s=x_1+x_2\), and hold \(s\) fixed in the spatial convolution. On the common supporting interval the phase
\[
 \phi(x)=\gamma_1\log x+\gamma_2\log(s-x)
\]
satisfies \(|\phi''|=|\gamma_1|/x^2+|\gamma_2|/(s-x)^2\gg\Xi/Y\). The signs agree even if the inequalities defining the bands are not sharp. With \(B\gg\Xi/Y\) a uniform lower bound, \(\phi'\) is monotone. The set \(|\phi'|\le\sqrt B\) has length at most \(2/\sqrt B\). On each of the at most two remaining pieces integration by parts gives \(O(1/\sqrt B)\) for the unweighted integral, since \(1/\phi'\) is monotone there. These statements hold on every subinterval. Partial summation multiplies this bound by the supremum plus total variation of the amplitude, \(O(Y^{-u_1}X^{-u_2})\), uniformly in \(s,u_i\in[0,1]\). The weights have bounded variation and the two real powers are monotone on the positive supports. Hence the spatial integral has size \(O(\sqrt{Y/\Xi}\,Y^{-u_1}X^{-u_2})\).

Finally \(\left|\int_I e((s-n)\xi)d\xi\right|\le\min(|I|,1/(\pi|s-n|))\). The support in \(s\) has length at most \(2Y\). Split at \(|s-n|=1/\Xi\), or center the interval at \(n\) to bound the integral of this decreasing kernel. The result is \(O(1+\log(1+Y\Xi))\). This proves (13) for a sharp, possibly clipped interval with no change of spatial units.

**Lemma 5 (summation of the modes).** On the retained targets, in fact on every integer target, \(R_A(n)=O_a(YX^{-g}L^C)\) with strict spare power in this bound.

First split the *short* character polynomial, on this interval, at \(u_1=v_F^*\). Pair the sum of short modes \(u_1>v_F^*\) with the full primitive long polynomial, whose norm on \(I\) is \(O(\sqrt Y L)\) by periodic Parseval. For a fixed short character and any subset of its zeros in the retained band, continuous Plancherel in \(\xi\) gives squared norm at most
\[
                 O(Y L^C)\sum_{\rho_1}Y^{-2u_1}.                        \tag{14}
\]
Indeed, on putting \(x=Yz\), two integrations by parts in \(\log z\) bound each entry of the normalized Gram matrix by \(O(Y^{-u-u'}(1+|\gamma-\gamma'|)^{-2})\). Each row of the last kernel has mass \(O(L^C)\) by the unit-interval count for one character. Use \(2ab\le a^2+b^2\). A family bound dominates the sum of the squares for each character. Up to \(u=1/5\) its cumulative slope is \(2.01(k+2\lambda)\). On \([1/5,1/2]\) use \(2.5(k+2\lambda)\), and for the remaining strip use the total \(O(X^{k+2\lambda}L)\). Fixed multiples of height cause only constant factors. By (12) the first two slopes are below \(2y-y/3\) (weak inequality suffices in the second strip). The total count saves at least \(y/3\) against \(Y^{-1}\). Freezing the counts at their strip endpoints gives
\(\sum_{u>v_F^*}Y^{-2u}\ll X^{-v_F^*/4}L^C\), since \(y/3>1/4\). This part of one character-pair integral costs \(O(YX^{-v_F^*/8}L^C)\). [Jutila, (1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Montgomery's family bound as stated in Pintz, Lemma 4.16](https://arxiv.org/pdf/1804.05561)

The remaining short modes number \(O_a(X^{2v_F^*})\), using Jutila once more, since \(2.01(k+2\lambda)<2\). Expand the long polynomial now and apply (13). For fixed \(I\) the required normalized long sum is \(X^{-k/2}\sum X^{-u}\). On a strip with cumulative count bounded by \(X^{c(u)}L^C\), partial summation bounds its exponent by \(\sup(c(u)-u-k/2)\), with at most an extra logarithmic factor. This follows by integration against \(L X^{-u}du\), including the upper endpoint. The following estimates pay for both the count of short zeros and the centers.

* On \(0\le u\le1/5\) use \(c(u)=2.01(t+2\lambda)u\). The exponent is affine in \(u\). The endpoint values are \(-k/2\) and \(0.3-0.5y-0.098t+0.804\lambda<-0.07\).
* On \(1/5\le u\le1/2\) put \(f_t(u)=3tu/(1+u)-u\), \(B(t,y,u)=f_t(u)-(t-1+y)/2\). The exponent is \(B(t+2\lambda,y,u)+\lambda\). Its curvature in \(u\) is negative for \(t>0\), so the maximum can lie in the interior. The exact unconstrained identity is
  \[
      (\sqrt{3t}-1)^2-f_t(u)=\frac{(1+u-\sqrt{3t})^2}{1+u}.
  \]
  The maximizer on the strip is the projection of \(\sqrt{3t}-1\) onto \([1/5,1/2]\), as follows also from \(f'_t=3t/(1+u)^2-1\). The left endpoint applies for \(t\le12/25\), the right for \(t\ge3/4\). In the interior the maximum of \(B\) is \(5t/2-2\sqrt{3t}+(3-y)/2\), convex in \(t\). On the entire strip the following identity gives a rational upper bound.
  \[
   (1+u)\left[B(t,y,u)+\frac{y-3/4}{2}\right]
       =-(u-1/2)^2-(3/4-t)(5u-1)/2.                                    \tag{15}
  \]
  Both terms on the right are nonpositive for \(t\le3/4,\ u\ge1/5\). This covers both height endpoints and every intermediate height, even where the critical point in \(u\) crosses the boundary. Equivalently \(B\) has nonnegative \(t\)-slope \((5u-1)/(2(1+u))\) there. By (12) the perturbed exponent is at most \(-(y-3/4)/2+\lambda\).
* For \(u>1/2\) use the total count \(O(X^{t+2\lambda}L)\). The exponent is at most \(2\lambda+(t-y)/2\le 2\lambda-2(y-3/4)/3\).

Now \(v_F^*/8>4\lambda+g\), \((\omega-2\lambda)/2>2v_F^*+4\lambda+g\), and \((y-3/4)/2>2v_F^*+7\lambda+g\). The constant \(0.07\) also exceeds these costs. After summing \(O(P^4 L)\) character pairs and intervals each term saves strictly more than \(g\). This proves Lemma 5. Using the unweighted count \(X^{3/1000}\) for a fixed short strip down to the inner edge would leave an unpaid power. In (14) the short bulk includes \(v_F^*<u_1\le1/1000\), which makes the estimates uniform as \(\theta\downarrow1/4\).

## 5. Energy on the far arcs

Every \(\alpha\notin M\) has a reduced approximation \(|\alpha-a_0/q|\le1/(qQ_0)\le q^{-2}\) with \(P<q\le Q_0\), by Dirichlet approximation. Write \(h_0=H_0\). For \(N\asymp Y\) and any interval \(J'\subset[N,2N]\), let \(S_{J'}\) be its von Mangoldt polynomial. For the above approximation,
\[
 \int_{\|\beta-\alpha\|\le1/(2h_0)} |S_{J'}(\beta)|^2\,d\beta
 \ll N L^C\{N^{1/3}/h_0+q^{-1/2}+(q/h_0)^{1/2}
                          +N^{-1/1000}+h_0/N\}.                         \tag{16}
\]
Indeed, integrate the square of the length-\(h_0\) moving sum with coefficients \(\Lambda(m)e(\alpha m)\mathbf1_{J'}(m)\) over all real starts. Its Fourier transform in the start variable contains the box multiplier of modulus at least \(2h_0/\pi\) on the frequency window. Divide by \(h_0^2\) in Plancherel. For starts with the entire box in \(J'\), apply Mikawa's Lemma 5 on \([N,2N]\), since \(q<h_0<N/2\). Each partially overlapping endpoint costs \(O(h_0^3L^2)\) before division. This also treats \(|J'|<h_0\). Mikawa's proof permits the fixed \(1/1000\) in the fourth term, by the choice of small parameter on p. 29. Its large-sieve, identity and divisor estimates are effective. Cover \([Y/4,3Y/4]\) by a bounded number of dyadic blocks and express the smooth weight by integration of interval cutoffs using its bounded variation. This proves (16) for \(S_F\) with \(N\) replaced by \(Y\). In (2) all five terms are \(O(X^{-\lambda/2})\). [Mikawa, *On prime twins*, Lemma 5, pp. 23–29](https://tsukuba.repo.nii.ac.jp/record/15921/files/2.pdf#page=5)

For a measurable \(m'\subset\mathbb T\setminus M\), majorize the output interval by a constant times \(\operatorname{sinc}^2((n-X-H_0/2)/(2H_0))\), with \(\operatorname{sinc}(z)=\sin(\pi z)/(\pi z)\). Poisson summation gives a kernel bounded by \(O(H_0)\) and supported where \(\|\alpha-\beta\|\le1/(2H_0)\). In its double integral over \(m'\times m'\) use \(2|F_\alpha G_\alpha F_\beta G_\beta|\le |F_\alpha G_\beta|^2+|F_\beta G_\alpha|^2\), with \(F=S_F,\ G=S_G\). Thus
\[
 \sum_{X<n\le X+H_0}|R_{m'}(n)|^2
 \ll H_0\|S_G\|_2^2
    \sup_{\alpha\in m'}\int_{\substack{\beta\in m'\\\|\beta-\alpha\|\le1/(2H_0)}}
                              |S_F(\beta)|^2d\beta
 \ll H_0Y^2X^{-\lambda/2}L^C .                                         \tag{17}
\]
Periodic Parseval costs at most \(O(YL^2)\) for the translated sum \(S_G\). Equation (17) applies in particular to \(m'=m\). [Matomäki–Radziwiłł–Tao, Proposition 3.1](https://arxiv.org/pdf/1707.01315v3#page=32)

## 6. Removing proper prime powers and counting exceptions

In the full circle integral, one proper prime power fixes the other summand. Summing \((2X)^{1/k}\) over \(2\le k\le\log_2(2X)\) gives \(O(\sqrt X\log X)\) proper powers up to \(2X\). Thus deleting their contributions in either slot costs \(O(\sqrt X L^3)\) on each target. Both coefficients of every surviving summand then correspond to genuine primes at least 2. If the target has no such representation, its full prime-only coefficient is zero.

By (11), Lemma 5 and this proper-power bound, every retained even exception forces \(|R_m(n)|\gg YD\) for \(r\le X^g\) with a selected zero, and \(|R_m(n)|\gg Y\) in the other cases. For the first assertion \(D\gg X^{-g/2}/L\), whereas the annular error saves more than \(g\) and the proper-power error saves at least \(y-1/2\) up to logarithms. Squaring and applying (17) therefore charges
\[
              O_a(H_0 X^{-\lambda/2+g}L^{C+2})
\]
even in the worst case. The other branch costs \(O_a(H_0 X^{-\lambda/2}L^C)\). Add the two progression bounds of §3. Since \(d_2<g,\ d_2<\lambda/2-g,\ d_2<\omega/2,\ d_2<b\), all losses, including the \(+1\) per progression and divisor factors, fit \(O_a(X^{b-d_2})\). For instance choose \(0<\nu<\min(g-d_2,\omega/2-d_2,b-d_2)/10\) also small enough in (9). This proves (1) in a single block.

For \(\theta>1/2\), start a new block at the last integer of its predecessor and use \(b=1/2\). The starts stay in \([X,2X]\) until they cover the specified interval. Each full block has length at least \(\lfloor X^b\rfloor\), so at most \(1+O(X^{\theta-b})\) blocks are needed, allowing the final block to overshoot. Each contributes \(O_a(X^{b-d_2})\). This proves (1) throughout the stated range. The two slots always belong to their own block center. All applications of log factors, tails and finite thresholds above are effective strict comparisons at fixed \(a\). The proof gives a computable starting point without asserting a practical numerical value.

## 7. The boundary of the two estimates

At \(u_2=1/2\) the Montgomery count has \(t\)-exponent \(t\), as does counting every zero. Temporarily set the arbitrarily small dissection losses to zero. Directly in (13) the resulting exponent is
\[
       t-\tfrac12-\tfrac12(t-1+y)=\tfrac12(t-y).                         \tag{18}
\]
For a translated Gram estimate, rescale the long physical interval to length one. The log coordinate has width \(\asymp Y/X\), so two integrations by parts give the kernel
\((1+|\gamma-\gamma'|Y/X)^{-2}\). Its row sum for one character is \(O((X/Y)L^C)\). Ordinates differing by at most a sufficiently small multiple of \(X/Y\) have almost constant relative phase on the support. The individual norm in (7) does not control those off-diagonal entries. The normalized *squared* estimate at the critical line is therefore \((X/Y)X^t X^{-1}=X^{t-y}\), before conductor factors. Its norm exponent is exactly (18).

At the outer \(q=1\) edge one needs \(t\ge1-b\), with strict slack in the proof. Thus either absolute budget needs \(1-b<y\), while (16) needs \(y<3b\). These open inequalities have a simultaneous solution precisely for \(b>1/4\) in the range of interest. At equality \(y=t=3/4,\ u_2=1/2\), (15) and (18) both vanish and the Mikawa length is exactly \(Y^{1/3}\). A density bound of the form \(T^{(12/5)u}\) or \(T^{(30/13)u+o(1)}\) gives an exponent **larger** than \(t\) at \(u=1/2\). Taking its minimum with the total count leaves (18) unchanged. This conclusion is independent of the effectivity of either proposed substitution. Additional cancellation among distinct long modes or a different minor-arc estimate is outside this optimality calculation. [Languasco, survey, density bound (1)](https://www.rivmat.unipr.it/fulltext/2004-3s/pdf/13.pdf) · [Chen–Gupta–Li v2, Theorems 1.1–1.2 and the smooth-modulus condition](https://arxiv.org/pdf/2507.08296v2)

## 8. Reproducibility and proof scope

The [verification program](twoscale_subquarter_lab.py) uses exact fractions for the schedules, both central contour shifts, the perturbed endpoint budgets and (15). It checks 18,513 rational points. A separate maximization compares the clamped maximum in \(u\) to the proposed bound by rational squaring, including 436 cases with an interior optimizer. The universal proof is (15). The [certificate](results.json) records the endpoint and interior counts, the near-boundary stress test, and all four benchmark rates.

The numerical experiment uses \(Y=4096,\ X=16384,\ n=16386\). It locates sign changes of Hardy's real \(Z\) function, bisects them and checks the zeta residual using Euler–Maclaurin summation. These are floating-point mode tests. For each pair it fixes an interval across the simultaneous stationary frequency and evaluates the signed integral in two orders, by frequency quadrature and by the sharp inverse kernel on the two spatial coordinates. It checks spatial refinement independently. The spatial convolution at \(s=n\) gives the following ratio to the same integral with the phase removed.

| Short ordinate | Long ordinate | Modulus / unsigned mass |
|---:|---:|---:|
| 14.13472514 | 98.83119422 | 0.9145165 |
| 32.93506159 | 231.25018870 | 0.6514944 |
| 65.11254405 | 454.97468377 | 0.3683981 |
| 127.51668388 | 892.38643326 | 0.2752715 |

The [Lean package](../../lean/TwoScaleSubQuarter1Plus1/TwoScaleSubQuarter1Plus1.lean) checks the ordered-field inequalities for the signed real model, the exact square deficit, the clamped rational endpoint comparisons, the uniform strip margin over any ordered field, the rational rate schedule, and the critical-line obstruction. Its finite [exception transfer](../../lean/TwoScaleSubQuarter1Plus1/TwoScaleSubQuarter1Plus1/Transfer.lean) derives the actual two-prime exception count from the exact arc identity, central lower bound, signed peripheral bound, proper-power budget, discard count and far energy. The predicate is \(\exists p,p',\ {\rm Prime}(p)\land{\rm Prime}(p')\land p+p'=n\). The integer encoding of \(h=\lfloor X^{s/t}\rfloor\) is \(t>0,\ h^t\le X^s<(h+1)^t\). Dividing each block's weights and coefficients by its own positive gap permits a common unit gap on tiled windows. The analytic verification of the hypotheses, including the zero detectors and contour shifts, is the mathematical argument in §§2–6. The [axiom audit](../../lean/TwoScaleSubQuarter1Plus1/VerifyAxioms.lean) traverses the transitive dependencies of every package declaration, including private and generated ones.

The package uses Lean 4.36.0 and has zero external Lake packages. The audit checked 240 declarations and reported only `propext`, `Classical.choice` and `Quot.sound`. From the package directory run the first three commands. Run the last from the workspace root.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh TwoScaleSubQuarter1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 tracks/wave13_1plus1_twoscale_subquarter_short/twoscale_subquarter_lab.py --verify
~~~
