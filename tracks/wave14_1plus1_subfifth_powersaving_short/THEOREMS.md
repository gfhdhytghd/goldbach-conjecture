# A localized fourth moment for two-prime Goldbach exceptions

Let \(E(X,H)\) count the even integers \(n\ge4\) in \((X,X+H]\) for which there are no primes \(p,p'\ge2\) with \(p+p'=n\). Equal primes are allowed.

**Theorem 1.** Suppose \(8/41<\theta\le1\). Take any rational \(a\) with
\[
 0<a\le\min(\theta,1/4)-8/41,\qquad
 d_2=\frac{a}{16\,000\,000\,000\,000}.
\]
There are computable \(C_a,X_a\) such that, for every integer \(X\ge X_a\),
\[
                  E(X,\lfloor X^\theta\rfloor)\le C_a X^{\theta-d_2}.       \tag{1}
\]
For rational input take the largest permitted \(a\). For a computable real input, read a certified rational lower bound for \(\theta\) greater than \(8/41\) and cap it at \(1/4\) before subtracting \(8/41\).

For instance \(49/250=0.196<1/5\) is covered, with \(a=9/10250\). At \(1/5\) one may take \(d_2=1/3\,280\,000\,000\,000\,000\). Matomäki's 2008 theorem gives a power saving above \(1/5\). Grimmelt's theorem on much shorter intervals gives arbitrary fixed logarithmic savings. The comparison here concerns a fixed power of \(X\) in the exceptional count. [Matomäki](https://link.springer.com/article/10.1007/s00605-008-0561-1) · [Grimmelt, Theorem 1.1](https://arxiv.org/abs/1910.05187)

The new estimate is (16) in §5. It treats the entire short-scale von Mangoldt polynomial. The proof uses two Dirichlet approximations to distinguish the relevant denominator conditions, then uses the approximation of smaller order throughout the mean-value argument. The lower bound on its offset times the window length permits one argument on both sides of \(|\beta|=Y^{-1/6}\). The balanced three-factor term is decisive. Section 7 identifies the obstruction in this fourth-moment bound. The central zero argument, arithmetic completion and signed-curvature method in §§2–4 follow the preceding project manuscript AG3. The two height envelopes and the short-scale argument below use the parameters in (2).

## 1. Scales and coefficients

Write \(e(z)=\exp(2\pi iz)\), \(L=\log X\), and use a block with
\[
\begin{split}
 b&=8/41+a,\quad y=33/41,\quad H_0=\lfloor X^b\rfloor,\quad Y=X^y,\\
 \omega&=a/10^6,\quad \lambda=a/10^{12},\quad v_F^*=\omega/100,\quad
 \eta=4\lambda,\quad g=\lambda/8,\quad d_2=\lambda/16,\\
 P_c&=\lfloor X^\omega\rfloor,\quad P=\lfloor X^\lambda\rfloor,\quad
 Q_0=\lfloor X^{b-\eta}\rfloor .
\end{split}                                                             \tag{2}
\]
Here \(1-b=y-a,\ 3/4<y<7/8,\ 1-y+2\omega<1/4,\ H_0=o(Y)\). The exponents in §§1–4 are in base \(X\). Section 5 switches to base \(Y\) and specifies the conversion. For a longer target window we tile it with these blocks. All scale constants in (1) depend at most on \(a\).

Use two fixed computable \(C^\infty\) weights \(0\le w_F,w_G\le1\). The support and unit plateau are respectively \([1/4,3/4],[3/8,5/8]\) for \(w_F\), and \([1/8,7/8],[1/4,3/4]\) for \(w_G\). For instance use the rising switch \(s(t)=h(t)/(h(t)+h(1-t))\), \(h(t)=e^{-1/t}\) for \(t>0\) and zero otherwise. Multiply rising and falling switches of width \(1/8\). All finitely many derivative bounds required below are computable (differentiate \(h\) and bound \(t^{-k}e^{-1/t}\) on the positive axis). Define
\[
 W_F(x)=w_F(x/Y),\quad W_G(x)=w_G((X-x)/Y),\quad
 S_i(\alpha)=\sum_m\Lambda(m)W_i(m)e(m\alpha)\quad(i=F,G).
\]
If \(n=X+j\), then the argument of \(w_G\) at \(n-x\) is \((x-j)/Y\). Once \(H_0\le Y/8\), the full convolution \(J(n)=\int W_F(x)W_G(n-x)\,dx\) satisfies \(Y/4\le J(n)\le Y\).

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
The plateau gives the reverse bound \(\|M_{\rho,i}\|_2^2\ge (Y/4)L_i^{-2u}\). In the translated slot the integral is \(YX^{-2u}(\int w_G^2+O(Y/X))\) uniformly in \(0\le u\le1\). In particular the triangle inequality sums the **individual** norms on \(C\). The total regular norm, divided by \(\sqrt Y\) and summed over primitive characters in each slot, is at most \(4(10^{-9}D^{21/20}+o(D))\). The \(O(1)\) explicit-formula errors can be kept separately with the induction errors above.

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

On a dyadic piece \(I\) of a wide arc outside the central arc write \(\Xi\le|\xi|\le2\Xi\) with \(\xi=\alpha-a_0/q\). Use separate positive and negative pieces, allowing a clipped final piece. Then \(X^t=X\Xi,\ X^k=Y\Xi\) give
\[
 k=t-1+y\ge\omega-2\lambda,\quad t\le1-b+8\lambda,\quad
 k+2\lambda\le y-b+10\lambda,\quad t+2\lambda\le y-a+10\lambda .          \tag{12}
\]
Indeed \(q\le P<P_c\), and the edges are \(P_c/(qY)\) and \(1/(qQ_0)\). Constants from dyadic choices and floors fit into the displayed spare powers. The height in the long central slot obeys \(32(X/Y)B_d\le32X^{1-y+\omega}<X^{1/4}\), including at \(d=1\).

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
On changing to \(x=Yz\), two integrations by parts in \(\log z\) bound the Gram kernel after normalization by \(O((1+|\gamma-\gamma'|)^{-2})\). The unit-bin count bounds its row sums by \(O(L^C)\). This gives (14) using \(2ab\le a^2+b^2\). The first two density slopes in base \(X\) are \(2.01(k+2\lambda)\) and \(2.5(k+2\lambda)\). Both are less than \(2y-2/25\). The larger one has deficit at least \(5b/2-y/2-25\lambda>2/25\) by (2). For \(u>1/2\) the total-count exponent \(k+2\lambda\) is below \(y-2/25\). Partial summation on each strip, with the cumulative count frozen beyond the upper endpoint, bounds the sum in (14) by \(X^{-2v_F^*/25}L^C\) up to an effective factor. The single-pair integral therefore saves \(v_F^*/25>4\lambda+g\). [Jutila, Theorem 1](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Montgomery's theorem in Pintz, Lemma 4.16](https://arxiv.org/pdf/1804.05561)

The remaining short modes number \(O_a(X^{2v_F^*})\), using Jutila once more, since \(2.01(k+2\lambda)<2\). Expand the long polynomial now and apply (13). For fixed \(I\) the required normalized long sum is \(X^{-k/2}\sum X^{-u}\). On a strip with cumulative count bounded by \(X^{c(u)}L^C\), partial summation bounds its exponent by \(\sup(c(u)-u-k/2)\), with at most an extra logarithmic factor. This follows by integration against \(L X^{-u}du\), including the upper endpoint. The following estimates pay for both the count of short zeros and the centers.

* On \(0\le u\le1/5\) use \(c(u)=2.01(t+2\lambda)u\). The exponent is affine in \(u\). The endpoint values are \(-k/2\) and \(0.3-0.5y-0.098t+0.804\lambda<-0.07\).

For the middle long strip \(1/5\le u\le1/2\), put \(s=t+2\lambda\) and
\[
 f_s(u)=3su/(1+u)-u,\qquad B(s,y,u)=f_s(u)-(s-1+y)/2 .
\]
The exponent to budget is \(B(s,y,u)+\lambda\). Two polynomial identities cover all heights:
\[
\begin{split}
 (1+u)[B(s,y,u)+(y-3/4)/2]&=-(u-1/2)^2-(3/4-s)(5u-1)/2,\\
 (1+u)[s-y-2B(s,y,u)]&=(1-2u)(2s-1-u).
\end{split}                                                               \tag{15}
\]
The first gives \(B\le-(y-3/4)/2\) for \(s\le3/4\). The second gives \(B\le(s-y)/2\) for \(s\ge3/4\), with equality at \(u=1/2\). For \(u>1/2\) the total count gives \((t-y)/2+2\lambda\). Since \(t\le1-b+8\lambda\), the outer two bounds including the perturbation are at most \(-a/2+6\lambda\). The inner bound is \(-(y-3/4)/2+\lambda\). In the first long strip the worst exponent is at most \(\max(-k/2,-7/100)\) by the two endpoints above. Each of these savings exceeds \(2v_F^*+4\lambda+g\) by (2). This pays for the sparse short modes, every center and every character pair. It proves Lemma 5.

**Range of the peripheral calculation.** More generally let \(0<b\le1/4\), \(1-b<y<\min(1,5b)\). At zero perturbation the short slopes have deficits \(2y-2.01(y-b)>0,\ 2y-2.5(y-b)=(5b-y)/2>0\), and the total count has deficit \(b>0\). The condition in the first strip alone is \(y<201b\), which follows here from \(y<5b\). In the long strips the fixed gaps are \(7/100,\ (y-3/4)/2,\ (y-1+b)/2\), together with the inner-edge saving \(k/2\). Choose \(\omega\) sufficiently small compared with the fixed gaps and \(y-3/4\), then \(v_F^*\) sufficiently small compared with \(\omega\), then \(\lambda\) sufficiently small compared with \(v_F^*\) times the least short slope deficit. These choices can all be rational at rational input and can also enforce \(\omega<10^{-7}\). The same inequalities give strict margins. The attainable \(y\)-interval is nonempty precisely when \(b>1/6\). This last calculation concerns the central and peripheral contributions.


## 5. Local energy away from the wide arcs

**Lemma 6.** For the smooth short-slot sum in §1 one has, uniformly at *every* center \(\alpha\notin M\),
\[
     \int_{\|\gamma-\alpha\|\le 1/(2H_0)}|S_F(\gamma)|^2\,d\gamma
                      \ll_a Y X^{-2\lambda/3} L^C.                       \tag{16}
\]
The integral includes points on either side of any dissection boundary.

### 5.1. Approximation and localization

In §5 write \(H=H_0,\ h=b/y,\ e_0=h-8/33,\ p_0=e_0/10^{12}=\lambda/y,\ V=Y^{p_0}\). In particular \(P=\lfloor V\rfloor,\ H\asymp Y^h,\ 8/33<h\le41/132<1/3\). Constants in comparisons between \(P\) and \(V\) are absolute. Dirichlet approximation **of order \(Q_0\)** gives \(P<q'\le Q_0,\ |\alpha-a'/q'|\le1/(q'Q_0)\), since a smaller reduced denominator with that accuracy would belong to \(M\). This is the approximation to which the usual Mikawa bound applies. Its term \(Y^{1/3}/H\) grows in our range. [Mikawa, *On prime twins*, Lemmas 5–8](https://tsukuba.repo.nii.ac.jp/record/15921/files/2.pdf)

Separately apply Dirichlet **of order \(P\)** to the very same center. It gives a reduced \(a_0/q\), including \(q=1\), with residual \(\beta\) modulo 1 satisfying
\[
       1\le q\le P,\qquad \frac1{qQ_0}<w:=|\beta|\le\frac1{qP},
       \qquad qwH\gg V^4,\quad wH\gg V^3 .                               \tag{17}
\]
The strict inequality uses the definition of \(M\) at this second denominator. This covers both the intermediate band near a small denominator and centers having a good approximation with \(q'>P\). No uniqueness of either approximation is required. In particular, the auxiliary order in the question's upper width \(1/(qH_0')\) can be taken to be \(H_0'=P\). The \(1/H\) frequency neighborhood need not itself have the same Dirichlet approximant.

Split \(W_F\) by a fixed smooth partition of unity into a bounded number of pieces on intervals \((Z,2Z]\) with \(Z\asymp Y\). One construction uses smooth bumps on dilates with consecutive ratio \(3/2\), normalized by their positive sum on \([1/4,3/4]\). In one piece, discard the powers of primes dividing \(q\) at cost \(O(L^2)\) in supremum norm, since each prime supplies total Mangoldt weight \(O(L)\). Call the resulting sequence \(f\). Set \(B=wH\). Apply MRT Proposition 5.1(i) with parameters \(Z,H,\beta,\eta'=P^{-1/3}\) to \(f(n)e(a_0 n/q)\). Here \(1\le H\le Z/2,\ w\ll\eta'\ll1\). The stationary variable is confined to \(wY/P^{1/3}\ll |t|\ll wYP^{1/3}\). The error in the local energy is \(O((P^{-1/3}+1/B)^2 YL^2)\). Indeed the box integral there divided by \(H^2\) is at most \(O(\sum|f(n)|^2)\) by Cauchy and Fubini. This is the arbitrary-parameter harmonic estimate (70), before any choice of logarithmic conductors. [MRT, Proposition 5.1 and Corollary 5.3](https://arxiv.org/pdf/1707.01315v3#page=42)

On units, character orthogonality expands the additive twist with coefficients of modulus at most \(\sqrt q/\varphi(q)\). For an induced character the unit-frequency Gauss sum either vanishes or has modulus the square root of its primitive conductor. Also \(q/\varphi(q)\le \zeta(2)\sum_{d\mid\mathrm{rad}(q)}1/d\ll L\). With \(D_f(t,\chi)=\sum f(n)\chi(n)n^{-1/2-it}\), it therefore suffices to bound the following expression, divided by \(qB^2Y\), by \(O_a(V^{-2/3}L^C)\). We first give the estimates with a looser stationary range and then use its actual upper endpoint:
\[
 \int_{|t|\asymp T}
       \left(\sum_{\chi\bmod q}\int_{t-B}^{t+B}|D_f(s,\chi)|\,ds\right)^2dt.
                                                                         \tag{18}
\]
There are \(O(L)\) dyadic heights. We allow an extra factor of \(V^{1/6}\) at either edge in (19). Enlargements by fixed factors, by \(O(B)\), and shifts by \(|u|\le V\) in removing a smooth weight preserve the following bounds up to absolute factors:
\[
  wY V^{-1/2}\ll T\ll wY V^{1/2},\qquad
             Y/H\ll T\ll Y,\qquad T\gg Y^{1-h}V^{5/2}.                   \tag{19}
\]
For example \(B/(wYV^{-1/2})=HV^{1/2}/Y=o(1)\). The last inequality in (19) follows even when \(q=P\). Thus \(T\gg Y^{2/3}\). These are the height conditions used throughout the box estimates. They allow \(w<Y^{-1/6}\).

### 5.2. The complete decomposition

One can use the order-five Heath-Brown identity directly. With Dirichlet convolution, \({\bf1}(n)=1,\ \ell(n)=\log n,\ m=\mu\,{\bf1}_{n\le (2Y)^{1/5}}\), it reads on \(n\le 2Y\)
\[
 \Lambda=\sum_{j=1}^{5}(-1)^{j-1}{5\choose j}\,
          m^{*j}*{\bf1}^{*(j-1)}*\ell .
\]
Indeed \(\Lambda*{\bf1}=\ell\), and the term omitted in the binomial expansion is \(\Lambda*(\mathbf{1}_{n=1}-m*{\bf1})^{*5}\), zero because each of the five nontrivial factors would have to exceed \((2Y)^{1/5}\). Smoothly partition each individual factor into dyadic sizes (a bounded ratio, or a singleton at the origin of the index \(n=1\)). A partition by dilates of fixed bumps and intervals with ratio bounded by 4 suffices. The Möbius factor retains its cutoff. Products of the size parameters in any contributing box are \(\asymp Y\). There are \(O(L^{10})\) boxes. A grouped coefficient is bounded by a fixed divisor function times \(O(L)\), and has squared coefficient sum on a size \(N\) block \(O(NL^C)\). This follows by counting divisor tuples and the elementary inequality \(d_j(n)^2\le d_{j^2}(n)\). All constants here have finite divisor-sum bounds. [Heath-Brown's identity as derived in MRT, Lemma 2.15](https://arxiv.org/pdf/1707.01315v3#page=26)

Only the product weight \(W(n/Y)\) couples the variables after the partition. Fourier inversion of \(u\mapsto W(\exp u)\) separates it by a common imaginary shift on all factors with an integrable, rapidly decreasing kernel. Minkowski's inequality in (18) costs its \(L^1\) norm. Beyond shift \(V\) take a derivative order exceeding \(100/p_0\); the absolute Dirichlet polynomial is \(O(Y^{1/2}L^C)\), so this tail is negligible even after the modulus and height integrations. We take the unit restriction in the character itself. In particular there is no divisor-\(q\) factor on any smooth variable.

A size in \([V^2,H/V^2]\) supplies the first factor of a **Type II** product. If no single factor qualifies, multiply sizes below \(V^2\) until crossing \(V^2\), if possible. The crossing product is at most \(V^4<H/V^2\). In every remaining box the product \(N\) of the small sizes is at most \(V^2\). All large factors are smooth, since \((2Y)^{1/5}<H/V^2\). They have sizes \(H/V^2\ll M_1\le\cdots\le M_j\), with \(NM_1\cdots M_j\asymp Y\). At least one is required, and five are impossible because \(5(h-2p_0)>1\). These are **Types \(d_1,d_2,d_3,d_4\)**. There is no residual term. Constants from dyadic supports only change \(\ll,\asymp\). Each smooth coefficient is a fixed rescaled smooth weight, optionally multiplied by \(\log n\), with normalized derivatives \(\ll_j L\). This description also permits fixed products of the original dyadic bumps with further dyadic restrictions handled by partial summation.

### 5.3. The bilinear boxes and one or two smooth factors

For a grouped Dirichlet polynomial of size \(N\), the sum over characters of its squared norm on an interval of length \(U\) is \(O((qU+N)L^C)\), uniformly in its position. Character orthogonality separates residue classes. Frequencies \(\log n\) in a single class at scale \(N\) have spacing \(\gg q/N\) when that class has more than one member. The usual separated-frequency \(L^2\) estimate, or integration of the off-diagonal kernel with a harmonic sum, gives the claim including the \(N\) term. [MRT, Lemma 2.10](https://arxiv.org/pdf/1707.01315v3#page=23)

For Type II write the two sizes \(N,M\), so \(V^2\ll N\ll H/V^2,\ NM\asymp Y\). Cauchy in the joint short-time and character variables and then Fubini bound (18) by \(O((qB+N)(qT+M)B L^C)\). Upon division by \(qB^2Y\) the four terms are at most a constant times
\[
          qw V^{1/2},\quad 1/N,\quad V^{1/2}N/H,\quad 1/(qwH).
\]
Their respective budgets are \(V^{-1/2},V^{-2},V^{-3/2},V^{-4}\). The bound includes the balanced-endpoint and near-small-denominator cases of (17).

For \(d_1,d_2\) put a dummy length-one polynomial equal to 1 in the second slot if necessary. Each smooth polynomial of length \(M_i\) has integrated fourth moment, summed over all characters mod \(q\), bounded on \(|t|\asymp T\) by
\(O(qT(1+q^2/T^2+M_i^2/T^4)L^C)=O(qT L^C)\).
Here \(q\ll T,\ M_i\ll Y\ll T^2\). Partial summation gives the same result for the smooth cutoffs and log factor. Apply the short-interval mean square to the \(N\)-factor and Cauchy to the two fourth moments. The normalized expression is \(O(L^C(qwV^{1/2}+NV^{1/2}/H))\), with \(N\ll V^2\). This proves the requisite bound on all these boxes. In particular no independent Type-I term \(Y^{1/3}/H\) remains. [MRT, Corollary 2.12 and Lemma 2.11](https://arxiv.org/pdf/1707.01315v3#page=24) · [Ramachandra, hybrid fourth moment](https://www.numdam.org/item/ASNSP_1974_4_1_1-2_81_0/)

There is also a direct effectivity check for this full-height fourth moment. Apply the smooth Mellin argument of §5.6 to Jutila (1.25) with \(\epsilon=p_0/32\), covering the full dyadic height by \(R\ll T/T_0\) intervals with \(T_0=V^2\sqrt T\). Then \((RT)^{2/3}\ll T\) and \((qT)^\epsilon\ll V^{1/12}\). This gives \(O_a(qT V^{1/12}L^C)\) per fourth moment. Use the original stationary upper endpoint \(T\ll wY V^{1/3}\) here, also after the shifts in §5.2. The normalized bound is at most \(O_a(V^{1/12}L^C(qwV^{1/3}+NV^{1/3}/H))\). At \(N\le V^2\) both exponents are strictly below \(-p_0/2\) in base \(Y\). This route to the one- and two-factor estimate uses the same effective inputs as the three-factor case. [Jutila, Theorem 3](https://doi.org/10.4064/aa-57-2-93-114) · [MRT, fourth-moment proofs](https://arxiv.org/pdf/1707.01315v3#page=24)

### 5.4. Removing the shortest smooth factor

For \(j=3,4\) put \(M=M_1\ll Y^{1/j}\), let \(A(t,\chi)\) denote its polynomial, and \(G(t,\chi)\) the product of the other polynomials, of total size \(\asymp Y/M\). Apply Cauchy on the inner character/time integral in (18) and integrate out the overlap of two intervals of radius \(B\). The result is bounded by
\[
 O(B)\int_{|t|\asymp T} \sum_\chi |G(t,\chi)|^2
              \left(\sum_\psi\int_{t-2B}^{t+2B}|A(s,\psi)|^2ds\right)dt . \tag{20}
\]
Set \(K=H/V^3\). In particular \(K\gg1\). The parenthesis is
\[
  \ll L^C\left\{H/P+V^3 U(t)\right\},\qquad
 U(t)=\frac K M\sum_{1\le d\le C M/K}
       \max_{J\subset[cM,CM]}
       \left|\sum_{m\in J} \exp\!\left(it\log\frac{m+d}{m-d}\right)\right| . \tag{21}
\]
The maximum is over intervals. Fixed support constants \(c,C>0\) can change between occurrences.

To verify (21), majorize the time window by a nonnegative Schwartz function of \((s-t)qP/H\), bounded below on \([-2,2]\) and with compactly supported Fourier transform. Such a function is obtained by squaring the inverse transform of a sufficiently narrow smooth bump at zero. This majorization uses \(B\le H/(qP)\). Orthogonality yields a sum of squared residue polynomials times \(\varphi(q)\). Subdivide each class into classes mod \(2q\) by Cauchy and include all classes by positivity. Expansion now gives \(m_1=m+d,m_2=m-d,\ d\equiv0\bmod q\), with a coefficient \(O(H/P)\) from time integration and the character factor. The diagonal costs \(O((H/P)L^C)\). Fourier support forces \(|d|\ll M qP/H\ll M/K\). On its support the residual smooth amplitude has supremum and total variation \(O(L^2/M)\): the derivative of \((H/(qP))\log((m+d)/(m-d))\) is \(O(1/M)\) whenever the transformed bump is nonzero. Partial summation, omission of the divisibility condition after absolute values, and \(H/K=V^3\) give (21). This calculation keeps the diagonal separate from the modulus losses in the off-diagonal estimate.

The diagonal part of (20), normalized as above, is
\[
  \ll L^C\left(\frac{T}{wYP}+\frac1{PqwM}\right)\ll V^{-1/2}L^C.
\]
This uses \(M\gg H/V^2\), (17) and (19). In particular \(Y/M\ll q wY V^{1/2}\), also at the *lowest* allowed offset.

For \(d_4\), \(M\ll Y^{1/4}\). For \(d\ge1\), \(Td/M^2\gg1\) and \(d/M\ll1/K\). The derivative of order \(i\) of the log-ratio phase on \(m\asymp M\) has magnitude \(\asymp_i Td/M^{i+1}\), with the required alternating signs. The classical exponent pair \( (1/14,11/14)\) (the shifted convention in MRT is \( (1/14,2/7)\)) bounds the inner maximal sum by \(O_{p_0}(V(Td/M^2)^{1/14}M^{11/14})\). The factor \(V\) allows an arbitrarily small power loss; the first-derivative remainder is bounded since \(Td/M^2\gg1\). Consequently \(U(t)\ll V(T/K)^{1/14}M^{5/7}\), including the empty shift range. The mean square of \(G\) costs \(O((qT+Y/M)L^C)\). Including (21) gives an exponent in base \(Y\) at most
\[
         5p_0+(1-h+3p_0)/14+5/28-h<-p_0/2 .
\]
At zero perturbation the fourth-factor constraint is \(h>7/30\). [MRT, proof of Lemma 7.2](https://arxiv.org/pdf/1707.01315v3#page=65)

### 5.5. The discrete fourth moment in a three-factor box

Here \(M\ll Y^{1/3}\). We need the following version of the oscillatory estimate with explicit scale dependencies. For any \(\sqrt T\)-separated points \(t_i\in[T,2T]\),
\[
          \sum_i U(t_i)^4
            \ll_{p_0} Y^{p_0}\{M^4+T M^{5/2}K^{-3/2}\}.                 \tag{22}
\]
The same bound holds at negative heights by conjugation. The hypotheses used are
\[
    \sqrt T\gg M,\quad T\gg M^2,\quad T/K^5\ll1,\quad M^2/K^4\ll1 .
\]
All hold by \(T\gg Y^{1-h}\), \(h\le41/132\), \(T\ll Y\), \(h>8/33\) and \(K\asymp Y^{h-3p_0}\). This is the discrete moment underlying MRT (118). We give the derivation because substituting a power into their final logarithmic-modulus proposition would not imply (22). [MRT, §8](https://arxiv.org/pdf/1707.01315v3#page=67)

Use the following two moment facts for maximal interval sums. For a fixed real \(\nu\ne0,1\), bounded complex coefficients and scale \(D\), the integral of the fourth power of the maximal sum with phase \(z(m/D)^\nu\) over \(0\le z\le R\) is
\(\ll_\epsilon (R+D)^\epsilon(D^4+D^2R)\).
For arbitrary real phases \(z\phi_m\), the same positive fourth moment over \(0\le z\le R\) with bounded coefficients and a maximal truncation is bounded by \(O((R/S)\log^4(2R))\) times the fourth moment of the full sum with coefficients 1 over \(0\le z\le S\), for \(2\le S\le R\). Only \(\nu=-1,1/2\) occurs below. These are the coefficient/interval versions of the Robert–Sargos lemmas. Their Lemma 7 uses finitely many iterations, with \(1/(k+1)\le\epsilon\); all constants in this application are effective. [Robert–Sargos, Lemmas 3, 5–7](https://perso.univ-st-etienne.fr/rool6510/robert-2006-crelle.pdf) · [MRT, Lemma 2.3](https://arxiv.org/pdf/1707.01315v3#page=16)

If the shift range is empty there is nothing to estimate. Otherwise it has \(O(M/K)\) elements. Hölder gives \(U(t_i)^4\ll (K/M)\sum_d|\sum_m^* \exp(it_i\log((m+d)/(m-d)))|^4\), where a star denotes maximal interval truncation. Expand the logarithm through its cubic term. The omitted phase and \(M\) times its derivative are \(O(T(d/M)^5)\ll1\); bounded variation removes it. Define
\[
 F(A,B)=\sup_J\left|\sum_{m\in J}
     \exp\big(i[2A M/m+(2/3)B M^3/m^3]\big)\right|.
\]
A perturbation of either argument by \(O(1)\) changes \(F\) by at most a constant factor in either direction, by partial summation. The \(d\) term is bounded by \(F(t_id/M,(d/M)^2t_id/M)\). For fixed \(d\), the first coordinates are \(\gg1\)-separated by \(\sqrt T\gg M\). Average in an interval of constant length at each; bounded overlap permits integration. Localizing \(d\asymp D\) costs an extra logarithm. The resulting bound, for the worst \(1\le D\ll M/K\), is a logarithmic factor times
\[
  \frac K M\sum_{d\asymp D}\int_{z\asymp TD/M}
                          F(z,(d/M)^2z)^4 dz.
\]
Shorten the \(z\)-integral to \([0,CS]\) at cost \(O((TD/(MS))L^4)\) by the second of the two fourth-moment estimates above, with the fixed phase for this value of \(d\). For the resulting unweighted full sum one may reinstate the maximal truncation to bound it. Average the second coordinate over an interval of bounded length using the perturbation bound. With \(M\ll S\ll\min(M^2,TD/M)\), this gives a prefactor \(KTD/(SM^2)\) times a double integral of \(F(z,v)^4\) with multiplicity
\(\#\{d\asymp D:|v-z(d/M)^2|\ll1\}\).
We suppress only absolute logarithmic factors in these operations. Constants at the limits can be absorbed by changing fixed dyadic multiples.

For \(|v|\ll1\) use multiplicity \(O(D)\) and integrate in \(z\) with \(v\) fixed. The first moment fact gives \(O_\epsilon(Y^{2\epsilon}D M^4)\). For larger \(v\) use multiplicity \(O(1+M^2/(Dz))\) from the spacing between consecutive \(d^2\). On \(z\asymp A\le CS\) the \(v\)-length is \(O(D^2 A/M^2)\). Multiplication by \(M^2/(DA)\) and the same fixed-\(v\) bound give \(O_\epsilon(Y^{2\epsilon}D M^4)\) per dyadic piece. This also pays for the unit in the multiplicity when \(A\ll M^2/D\).

It remains to treat \(M^2/D\ll A\ll S\), so \(M\ll A\ll M^2\) and \(0\le v\ll D^2 A/M^2\), up to a harmless constant-length margin already paid for. Apply the van der Corput \(B\)-process in \(m\) at \(z\asymp A\). The dual length is \(\asymp A/M\), the factor is \(O(M/\sqrt A)\), and the additive error is \(O(\sqrt M)\) uniformly for the maximal sums. Here are details of the transformed phase. After constant normalizations it is the Legendre transform of \(\phi(x)=c_1 zM/x+c_2 vM^3/x^3\), with \(c_1,c_2>0\). Both the function and its first four derivatives are of the respective orders required by the \(B\)-process since \(v/z\ll K^{-2}\). Write the dual frequency as \(-k\) with \(k\asymp A/M\), absorbing fixed factors of \(2\pi\) into the constants. For \(v=0\) the stationary point is \(x_0=(c_1zM/k)^{1/2}\). The stationary equation becomes a quadratic in \(x^2\); its positive solution is
\[
 x^2=\frac{c_1 zM}{2k}\left(1+\sqrt{1+\frac{12c_2 v M k}{c_1^2 z^2}}\right).
\]
At first order in \(v/z\), expanding \(\phi(x)+kx\) gives \(2\sqrt{c_1zMk}+c_2 vM^3/x_0^3\). The error and \( (A/M)\) times its \(k\)-derivative are \(O(A(v/z)^2)\ll M^2/K^4\ll1\), by differentiating the displayed square root on a fixed compact neighborhood of 1. Partial summation removes the error. The derivative bounds for the \(B\)-process and its uniform maximal-interval form are given in [MRT, Lemma 2.3(iii)](https://arxiv.org/pdf/1707.01315v3#page=16).

With \(D'=A/M\), the two dual powers are \((k/D')^{1/2}\) and \((k/D')^{3/2}\). Their coefficients, up to nonzero constants, are \(z'=\sqrt{Az}\) and \(v'=v(A/z)^{3/2}\). The change of variables has Jacobian bounded above and away from zero. The new region is inside \(z'\asymp A,\ 0\le v'\ll D^2 A/M^2\). At fixed \(v'\) use the first moment fact at length \(D'\) with \(\nu=1/2\), absorbing the \(3/2\)-power into the coefficients. Since \(D'^2\ll A\), the integrated fourth moment is \(O_\epsilon(Y^{2\epsilon} D'^2 A)\). Multiplying by \(M^4/A^2\) and the new \(v'\)-length gives \(O_\epsilon(Y^{2\epsilon}D^2 A^2)\). The fourth power of the \(O(\sqrt M)\) error times the area gives the same budget. Dyadic summation thus bounds the original double integral by \(O_\epsilon(Y^{2\epsilon} L^C(DM^4+D^2 S^2))\).

Choose \(S=\min(M^2/\sqrt D,TD/M)\). The range for \(S\) follows from \(1\le D\ll M/K\) and \(T\gg M^2\). The two resulting terms, including the prefactor, sum to
\[
        \ll_\epsilon Y^{2\epsilon}L^C
                  (K D M^3+K T D^{5/2}) .
\]
Since \(D\ll M/K\), this proves (22), taking \(\epsilon=p_0/10\) and absorbing fixed logarithms by strict spare power. This step explains why an untwisted fourth moment alone does not supply the three-factor estimate.

### 5.6. The complementary product and the height endpoints

Partition \([T,2T]\) into intervals \(J\) of length \(T_0=V^2\sqrt T\), clipping the last one. Let
\(A_J=\sum_{\chi\bmod q}\int_J |G(t,\chi)|^2dt\).
For any \(R\) of the intervals,
\[
             \sum_{J\ \mathrm{selected}} A_J
        \ll_{p_0} V^5 L^C\{ R T_0+(RT)^{2/3}\}.                        \tag{23}
\]
Here \(G\) comprises a grouped coefficient of size \(N\ll V^2\) and two smooth polynomials. The grouped factor has supremum \(O(\sqrt N L^C)\) by its coefficient bound. To bound the two remaining factors, apply Cauchy and use Jutila's Theorem 3 on each fourth moment. In his notation \(D=q\), with \((qT)^\epsilon\) allowed. We have \(T^{1/2+\epsilon}\ll T_0\ll T^{2/3}\) at \(\epsilon=p_0/4\), since \(2p_0<(1-h)/6\). Select alternate grid intervals to enforce strict separation of left endpoints; finitely many dyadic splits and extensions of a clipped interval are harmless. The fourth-moment bound is uniform over all characters mod \(q\), with multiplier \(q(qT)^\epsilon\). [Jutila, Theorem 3, (1.25)](https://doi.org/10.4064/aa-57-2-93-114)

For clarity, to apply Jutila to a smooth factor of size \(M_i\), use its Mellin transform on \(\Re s=0\) against \(L(1/2+i(t+v),\chi)\), obtained by shifting from \(\Re s=1\). The principal residue is \(O_j(L M_i^{1/2}(1+|t|)^{-j})\). The integration kernel is \(O_j(L(1+|v|)^{-j})\) for the rescaled smooth or logarithmic weight. For \(|v|>V\), effective polynomial growth of the \(L\)-function makes the tail \(O_a(Y^{-10})\) with sufficiently many derivatives. For instance split its series at \(q(2+|t+v|)^2\) and use bounded partial sums \(O(q)\) for a nonprincipal character, or Euler summation for the principal character. For \(|v|\le V\) translate the selected intervals and cover by a bounded number of dyadic height ranges comparable with \(T\); the same separation and moment estimates apply. Jensen's inequality with the absolute kernel then gives the fourth moment summed over characters and the selected intervals. The square of the grouped-factor supremum and the factor \(q(qT)^\epsilon\) together cost less than \(V^5 L^C\). This gives (23) with a specified polynomial dependence even when \(q\) grows.

Dyadically group the values \(A_J\). At values \(A_J\ll V^5 L^C T_0\), the sum of cubes is \(O(V^{15}L^C T T_0^2)\). Above a sufficiently large multiple of that bound on \(A_J\), (23) implies \(R A_J^3\ll V^{15}L^C T^2\) for a group of \(R\) comparable values. There are \(O(L)\) groups above the cutoff by the trivial polynomial bound. Hence
\[
                      \sum_J A_J^3\ll V^{20}L^C T^2.                    \tag{24}
\]
Moment estimates (22) and (24) have different responsibilities. The former must save at the highest and lowest heights. With \(\tau=\log_Y T\), and allowing fixed factors in \(T\), its two terms divided by \(H^4\sqrt T\) have exponent bounds
\[
\begin{split}
 p_0+4/3-4h-(1-h)/2
      &=p_0-1/66-7e_0/2,\\
 p_0+1/2+5/6-3(h-3p_0)/2-4h
      &=11p_0/2-11e_0/2 .
\end{split}
\]
Both are less than \(-3e_0\). The first uses \(T\gg Y/H\) at the lower edge of **the full interval (17)**; the second uses \(T\ll Y\). Thus alternate intervals with points maximizing \(U\) form \(\sqrt T\)-separated sets, and
\(\sum_J(\sup_J U)^4\ll_a Y^{-3e_0}H^4\sqrt T\).
There are \(O(\sqrt T)\) intervals. Hölder with exponents \(3,4,12/5\), applied to \(A_J,\sup_J U,1\), now gives
\[
 \int_{|t|\asymp T}\sum_\chi |G(t,\chi)|^2 U(t)\,dt
       \ll_a V^7 L^C H T\,Y^{-3e_0/4}.
\]
The off-diagonal term of (20) divided by \(qB^2Y\) is therefore \(O_a(V^{11}L^C Y^{-3e_0/4})\), below the \(V^{-1/2}\) target. This finishes the last box with spare power.

To obtain the stated exponent in (16), use the actual stationary upper limit \(T\ll wY V^{1/3}\) in the four Type II terms, in the logarithmic full-height fourth moment of §5.3 and in the diagonal of §5.4. The Type II terms are now \(O(V^{-2/3}+V^{-2}+V^{-5/3}+V^{-4})\). The first term again dominates for \(d_1,d_2\), since \(N\ll V^2\) and \(h>5p_0\). The two diagonal terms are \(O(V^{-2/3}+V^{-3})\). The \(d_4\) exponent displayed in §5.4 is less than \(-1/200\) throughout (2), and \(11p_0-3e_0/4<-2p_0/3\) for \(d_3\). Finally the harmonic localization error is \(O(V^{-2/3}YL^2)\). Summing all boxes, heights and pieces proves (16). In the harmonic estimate with \(\eta'=V^{-\rho}\), the two budgets furnished by the localization error and the maximal-offset Type II term are \(V^{-2\rho}\) and \(V^{-1+\rho}\). Their smaller saving is maximized at \(\rho=1/3\). This identifies the best exponent from this pair of uniform estimates for the fixed choice of \(P\). The Jutila-only full-height variant proves the weaker saving \(V^{-1/2}\), which already suffices for (1).

At a balanced triple, keeping a shortest factor of length \(Y^{1/3}\) in the elementary Type II calculation costs \(N/H\asymp Y^{1/3-h}\) at the stationary height \(T\asymp wY\). This loses \(Y^{1/12}\) already at \(h=1/4\). The proof instead combines a fourth moment over selected intervals with the discrete fourth moment for log-ratio phases. Watt's twisted zeta fourth moment alone has a multiplier \(1+M^2/\sqrt T\); at \(M=Y^{1/3},T\asymp Y\) this costs \(Y^{1/6}\) and its stated zeta estimate does not include the needed character family. Guth–Maynard Theorem 1.1 concerns large values of an individual Dirichlet polynomial, and Theorem 1.2 counts zeros of the Riemann zeta function. Neither theorem asserts (22). Matomäki's two-prime exceptional-set theorem concerns the output count rather than the raw supremum (16). No constants from those unused substitutions or from the Siegel–Walfisz major-arc estimate of MRT enter (1). The hybrid mean value above is an elementary spacing bound. Jutila's (1.25) follows from exponential sums and the approximate functional equation, including reduction of imprimitive characters. Robert–Sargos uses a finite recursion and van der Corput estimates. Their epsilon parameters here are fixed positive rational numbers. Together with the explicit central real-zero treatment in §§2–3 this gives effective implied constants throughout. [Watt](https://doi.org/10.1006/jnth.1995.1086) · [Guth–Maynard, Annals of Mathematics 203 (2026)](https://annals.math.princeton.edu/2026/203-2/p06) · [Matomäki](https://link.springer.com/article/10.1007/s00605-008-0561-1) · [MRT, Remark 1.5](https://arxiv.org/pdf/1707.01315v3#page=14)

The classical Deshouillers–Iwaniec twisted zeta moments concern the modulus-one case. In the present proof the elementary hybrid mean handles every Type II group, and the two different fourth moments in (22) and (23) handle every balanced triple. The published statement of Matomäki's 2008 theorem was verified for the comparison in the introduction. The public publisher preview did not expose Lemmas 6–9, and no lemma from that paper enters the proof. [Deshouillers–Iwaniec](https://doi.org/10.1112/S0025579300012298) · [Matomäki](https://link.springer.com/article/10.1007/s00605-008-0561-1)

### 5.7. Transfer to the far-arc coefficient

For a measurable \(m'\subset\mathbb T\setminus M\), majorize the output interval by a constant times \(\operatorname{sinc}^2((n-X-H_0/2)/(2H_0))\), with \(\operatorname{sinc}(z)=\sin(\pi z)/(\pi z)\). Poisson summation gives a kernel bounded by \(O(H_0)\) and supported where \(\|\alpha-\beta\|\le1/(2H_0)\). In its double integral over \(m'\times m'\) use \(2|F_\alpha G_\alpha F_\beta G_\beta|\le |F_\alpha G_\beta|^2+|F_\beta G_\alpha|^2\), with \(F=S_F,\ G=S_G\). Thus
\[
 \sum_{X<n\le X+H_0}|R_{m'}(n)|^2
 \ll H_0\|S_G\|_2^2
    \sup_{\alpha\in m'}\int_{\substack{\beta\in m'\\\|\beta-\alpha\|\le1/(2H_0)}}
                              |S_F(\beta)|^2d\beta
 \ll H_0Y^2X^{-2\lambda/3}L^C .                                         \tag{25}
\]
Periodic Parseval costs at most \(O(YL^2)\) for the translated sum \(S_G\). Equation (25) applies in particular to \(m'=m\). [Matomäki–Radziwiłł–Tao, Proposition 3.1](https://arxiv.org/pdf/1707.01315v3#page=32)

## 6. Removing proper prime powers and counting exceptions

In the full circle integral, one proper prime power fixes the other summand. Summing \((2X)^{1/k}\) over \(2\le k\le\log_2(2X)\) gives \(O(\sqrt X\log X)\) proper powers up to \(2X\). Thus deleting their contributions in either slot costs \(O(\sqrt X L^3)\) on each target. Both coefficients of every surviving summand then correspond to genuine primes at least 2. If the target has no such representation, its full prime-only coefficient is zero.

By (11), Lemma 5 and this proper-power bound, every retained even exception forces \(|R_m(n)|\gg YD\) for \(r\le X^g\) with a selected zero, and \(|R_m(n)|\gg Y\) in the other cases. For the first assertion \(D\gg X^{-g/2}/L\), whereas the annular error saves more than \(g\) and the proper-power error saves at least \(y-1/2\) up to logarithms. Squaring and applying (25) therefore charges
\[
              O_a(H_0 X^{-2\lambda/3+g}L^{C+2})
\]
even in the worst case. The other branch costs \(O_a(H_0 X^{-2\lambda/3}L^C)\). Add the two progression bounds of §3. Since \(d_2<g,\ d_2<\lambda/2-g,\ d_2<\omega/2,\ d_2<b\), all losses, including the \(+1\) per progression and divisor factors, fit \(O_a(X^{b-d_2})\). For instance choose \(0<\nu<\min(g-d_2,\omega/2-d_2,b-d_2)/10\) also small enough in (9). This proves (1) in a single block.

When \(\theta>b\), take successive complete blocks, each starting at the last integer of its predecessor, and stop on reaching \(X+\lfloor X^\theta\rfloor\). A block starting at \(z\in[X,2X]\) has \(\lfloor z^b\rfloor\asymp X^b\) and contributes \(O_a(X^{b-d_2})\). There are \(O(1+X^{\theta-b})\) such blocks. Only the last block can overshoot. This proves (1).

To compute a permissible threshold, fix \(a\), the dyadic bumps and the derivative orders first. The only global zero-density and repulsion inputs in §§2–4 are Jutila's effective Theorems 1–2, the large-sieve density bound of Montgomery, and the explicit zero-free and counting estimates cited in §2. Graham's integer sieve weights use ordinary divisor estimates and the zeta function. In §5 the analytic inputs reduce to harmonic localization, the functional equation, finite-difference and stationary-phase estimates, and the stated effective moments. The cutoffs in the exceptional-real-zero alternatives use the conductor-specific bound in §2. Substituting the rational margins leaves finitely many comparisons of computable constants times powers of \(\log X\) against \(X^\kappa\), with \(\kappa>0\); the Vinogradov–Korobov comparison also has \((\log\log X/\log X)^{1/3}\to0\). Each is eventually monotone after taking the indicated ratios, so doubling the logarithmic threshold beyond the explicit derivative turning points terminates. Taking the maximum of the thresholds and the finitely many multiplicative bounds yields computable \(X_a,C_a\).

## 7. The boundary of these estimates

To see the active three-factor constraint, take three smooth lengths \(\asymp Y^{1/3}\) and the other factors bounded. Such terms occur in the \(j=3\) summand of the identity with its three short Möbius variables at 1 (one smooth variable carries the logarithm). Dyadic scales can be chosen with product in the interior of the support of \(W_F\). The termwise argument bounds this box separately. Consider the rational minor center \(\alpha=1/(2P)\), for \(P\ge2,\ Q_0>2P\). Its reduced denominator is \(2P\). For each reduced \(a/q,\ q\le P\), the circular distance is at least \(1/(2Pq)>1/(qQ_0)\). The order-\(P\) approximation \(a/q=0/1\) is admissible. Take \(T\asymp wY\asymp Y/V\), a height in the stationary band. The second term of (22), divided by \(H^4\sqrt T\) *before* its \(Y^{p_0}\) loss, then has exponent
\[
          (1-p_0)/2+5/6-3(h-3p_0)/2-4h
                     =4/3-11h/2+4p_0 .                                  \tag{26}
\]
For \(h\le8/33\) even this upper-bound budget grows for every \(p_0>0\). At zero perturbation \(h=8/33\) gives equality. Indeed any other order-\(P\) approximation would give an integer \(a\ne0\), after translation by an integer if needed, with \(|2Pa-q|\le2\). For \(1\le q\le P\) the left side is at least \(P\), a contradiction when \(P>2\). The obstruction arises inside a genuine box and allowed frequency range.

Independently the long peripheral strip at \(u=1/2\) has zero-loss exponent \((t-y)/2\), and at \(q=1\) the wide arc reaches \(t=1-b+O(\lambda)\). Hence the method requires both \(1-b<y\) and \(8y/33<b\). Adding the two restrictions, or eliminating \(y\), gives \(b>8/41\). Conversely \(y=33/41\) satisfies both for every \(b>8/41\). This proves sharpness of the joint exponent test using (13) and the termwise bound (22). Equation (26) is an obstruction to that upper bound proving decay. Establishing a lower bound on the actual localized integral or on the number of Goldbach exceptions would require different information.

| Output exponent | Result of the joint test |
|---|---|
| \(1/4,\ 1/5,\ 49/250\) | Positive effective power saving in (1) |
| \(8/41\) | The two strict length conditions meet at equality |
| \(7/36,\ 3/16\) | The three-factor length conflicts with the long critical-line condition |
| \(1/6\) | Also the strict short/peripheral conditions \(1-b<y<5b\) meet at equality |

If one hypothetically replaces \(8/33\) by \(c\) in the short minor-arc estimate, the dissection considered here would still require \(b>\max(1/6,c/(1+c))\) in the subquarter range. In particular \(c=7/36\) or \(17/90\) alone would not lower this particular peripheral boundary to \(7/43\) or \(17/107\).

## 8. Verification scope

The mathematical proof of the localized energy is in §5. The standalone Lean package proves the rational inequalities, both long-strip envelopes (also in cleared form over an ordered field), the short and central budgets, the three-factor obstruction and the finite two-prime transfer. The transfer takes the analytic arc bounds as hypotheses. Its tiling proof uses the individual block hypotheses, permits the last block to overshoot, and counts the exact predicate “even, at least four, and lacking a pair of primes.” For rational \(\theta\) its final theorem raises the bound to the product of the two reduced denominators and proves the equivalent integer-power inequality. Complex integration and the cited mean-value theorems appear in the mathematical proof.

The exact-arithmetic lab reproduced all 188,383 stored witness checks. The finite samples exercise equality faces, the two different Dirichlet approximations, the frequency at (26), balanced three- and four-factor boxes, and positive threshold slacks down to \(10^{-36}\). The symbolic inequalities in the paper and package establish the continuous bounds.

The Lean 4.36.0 package built with an empty dependency manifest. The independent fresh kernel check exited successfully. An environment inventory counted 335 package declarations, including private definitions and compiler-generated terms. The standalone audit references those declarations and checks their joint transitive dependency list with the built-in printer. The resulting list is exactly `[propext, Classical.choice, Quot.sound]`. Both the mathematics and the audit import only package modules, `Std` and `Init`.

Run the following commands from the Lean package and the track directory, respectively.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubFifthPowerSaving1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 subfifth_powersaving_lab.py --verify
~~~

