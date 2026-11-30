# AF4. Conductor correlations in the exceptional set for two primes

Let \(E_{\mathbb P}(Z)\) count the even integers \(4\le n\le Z\) for which there do not exist primes \(p,q\ge2\) with \(p+q=n\). Repetition of a prime is allowed. All constants described as effective below can be computed from the indicated parameters.

**Theorem 1.** For each \(\epsilon>0\),
\[
 E_{\mathbb P}(Z)\ll_{\epsilon,\mathrm{eff}}
 Z^{129713/146881+\epsilon}.
 \tag{1}
\]
In particular \(E_{\mathbb P}(Z)\ll_{\mathrm{eff}}Z^{221/250}\). The limiting exponent is about \(0.88312\) and the fixed exponent is \(0.884\). With just the zero-density and repulsion theorems used in AE1 one obtains \(19/21+\epsilon\), about \(0.90476+\epsilon\). Both deductions give \(10/11+\epsilon\), and both give the fixed exponent \(0.910\). The historical comparison is with Li's \(0.914\). Li's application of the small-conductor zero-free region includes an ineffective constant. The present proof uses the effective Page bound even when a real zero is extremely close to 1. [Li, Lemma 2 and (5.14)](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9217.pdf)

The improvement in the quadratic term comes from counting zeros twice, once across conductors and once at a fixed conductor. The singular coefficient relates the two counts. The mixed term between shallow and deep zeros is included. Sections 1–7 give the analytic argument, including an independent proof of the weighted subfamily estimate used throughout. Section 3 records precisely which stronger *unweighted* subfamily estimates follow from the sources. Section 8 specifies what was checked by the Lean kernel.

## 1. Fourier decomposition and the two real slots

Work on \(Y/2<n\le Y\), with \(P=Y^{1/B}\), \(B>4\). Write \(e(t)=\exp(2\pi it)\). Take an effective \(C^{j+1}\) cutoff \(0\le w\le1\) on \([1/8,1]\), equal to 1 on \([3/16,3/4]\). On each transition rescale the normalized integral of \([t(1-t)]^{j+1}\) on \([0,1]\). Set \(S(\alpha)=\sum\Lambda(m)w(m/Y)e(m\alpha)\) and use the reduced arcs \(\alpha=a/q+\xi,\ q\le P,\ |\xi|\le P/(qY)\). In the close-zero case the real primitive quadratic character has conductor \(r\), zero \(\beta_1=1-\delta\), and \(\Delta=\delta\log P<h\).

For a primitive character \(\psi\) of conductor \(d\) let \(R_\psi\) be its smoothed prime sum after subtracting its pole model and adding back its exceptional-zero model, when present. A model slot at \(z\) is
\[
 M_z(\xi)=Y^z\int_{1/8}^1w(x)x^{z-1}e(Y\xi x)\,dx .
\]
For \(z=1,\beta_1\), all derivatives through \(j+1\) of \(w(x)x^{z-1}\) are bounded uniformly for \(1/2\le z\le1\). Boundary terms vanish. Plancherel and integration by parts give, respectively, \(\|M_z\|_2\ll\sqrt Y\) and
\[
 |M_z(\xi)|\ll_j Y(1+Y|\xi|)^{-j-1}.
 \tag{2}
\]

Here is the arithmetic weight attached to any ordered pair of primitive slots of conductors \(h_1,d\), including \(h_1=1\). Write \(g=(h_1,d),\ a=h_1/g,\ b=d/g,\ m=ab,\ \ell=[h_1,d]\). On inducing to modulus \(q\), the coefficient is the product of the two unit-frequency Gauss sums and the Gauss sum of their product at frequency \(-n\), divided by \(\varphi(q)^2\). Let \(\mathcal A\) sum its absolute value over all \(q\) divisible by \(\ell\). On positive even \(n\), put \(\mathfrak S(n)=\prod_{p\mid n}p/(p-1)\prod_{p\nmid n}p(p-2)/(p-1)^2\). For any fixed \(0<t<1\),
\[
 \mathcal A\le C_t\mathfrak S(n)m^{-t}.                         \tag{3}
\]
For completeness, a unit Gauss sum induced from conductor \(d\) is zero unless the quotient is squarefree and coprime to \(d\), in which case its magnitude is \(\sqrt d\). This follows by Möbius inversion of the coprimality condition and the primitive Gauss identity. Hence the only free primes enter once each outside \(\ell\). Dividing their absolute factors by the signed factors gives 1 at \(p\mid n\), and \(1+2/(p(p-2))\) otherwise. Their product is at most 4 by telescoping the majorant \(((p-1)^2/(p(p-2)))^2\) over all integers \(p\ge3\). At unequal positive/zero levels only levels 1 and 0 can survive. The product character is primitive there, the coefficient vanishes at \(p\mid n\), and the normalized factor otherwise is \(1/(p-2)\). At matching positive level \(j\), the two Gauss magnitudes multiply to \(p^j\). If \(p\mid n\), bound the remaining transform by \(\varphi(p^j)\), giving ratio at most 1. If \(p\nmid n\), a primitive transform has magnitude \(p^{j/2}\), and an imprimitive one vanishes except for the conductor-one Ramanujan case at \(j=1\). The ratio is at most \(p^{1-j/2}/(p-2)\), at most 1 for \(p\ge5\) and at most \(\sqrt3\) for \(p=3\). This covers the even conductor because \(2\mid n\). On the nonvanishing support \(m\) is odd squarefree. For \(p\ge\max(4,2^{1/(1-t)})\), \(p-2\ge p^t\). The remaining finite product of \(\max(1,p^t/(p-2))\), multiplied by \(4\sqrt3\), is an effective \(C_t\). In particular the pole has weight \(O_t(d^{-t})\). On its support its normalized coefficient is exactly \(\prod_{p\mid d}(p-2)^{-1}\prod_{p\nmid dn}(1+2/(p(p-2)))\). [Pintz, singular series, Lemmas 4.5–4.8 and §7](https://arxiv.org/pdf/1804.05561)

For either linear term use (2) outside \(|\xi|\le P^s/Y\). The trivial bound \(|R_\psi|\ll Y\log Y\), (3), the integral of \((1+Y|\xi|)^{-j-1}\), and at most \(P^2\) primitive slots give \(O_j(Y\mathfrak S(n)P^{2-sj}\log Y)\) in total. Inside, apply Cauchy–Schwarz only up to \(Y|\xi|\le\min(P/d,P^s)\). For the quadratic term the interval is still \(Y|\xi|\le P/d\). In either norm the contribution of a single zero \(\rho=1-u+i\gamma\), after division by \(\sqrt Y\), is at most \(8Y^{-u}\) by Plancherel. When \(|\gamma|>16\max(1,Y|\xi|)\), differentiation of the phase in \(\log x\) has magnitude at least \(|\gamma|/2\), and its higher derivatives are \(O(|\gamma|)\). Repeated integration by parts gives \(O_j(Y^{1-u}|\gamma|^{-j})\).

Indeed the Mellin integral of \(-L'/L\) shifts to \(\Re z=-1/2\). The residues give precisely the stated models with a minus sign at zeros, with a possible \(O(1)\) residue at zero. On the shifted line the functional equation and the absolutely convergent logarithmic derivative at \(3/2\) give \(O(\log(2d(|\Im z|+2)))\). Two integrations in the transformed cutoff bound the resulting integral by \(O(Y^{-1/2}(1+P)^2\log(2d))\). For each fixed modulus there are admissible horizontal lines tending to infinity by the usual logarithmic derivative partial fractions and the local zero count \(O(\log(2d(T+2)))\). Summing the high ordinates using this count, bounding the normalized interval length by \(\sqrt{2P}/Y\), then summing over characters costs
\[
 O_j(P^{5/2-s(j-1)}\log Y)+
 O(P^{5/2}Y^{-1}(1+Y^{-1/2}(1+P)^2\log Y)).
 \tag{4}
\]
Take \(s(j-1)>10\). These errors are \(o(P^{-1/2}/\log P)\) for \(B\) used below. Thus both linear terms retain only \(|\gamma|\le16P^s\), including at \(d=1\). The regular vectors retain \(|\gamma|\le T_d=16\max(P/d,P^s)\). Triangle inequalities in the vector norm of §2 handle (4) before squaring. [Thorner–Zaman, §§2.2–2.3](https://arxiv.org/pdf/2208.11123v4)

## 2. The conductor sum and the mixed term

For arbitrary finite lists with coefficients \(a_i,b_j\) and positive conductors \(d_i,d'_j\le P\),
\[
 \sum_{ij}(d_i,d'_j)a_i b_j
 =\sum_{k\le P}\varphi(k)\Big(\sum_{k\mid d_i}a_i\Big)
                         \Big(\sum_{k\mid d'_j}b_j\Big).
 \tag{5}
\]
This follows by grouping the residues modulo \(n\) by their reduced denominator \(k\mid n\), proving \(n=\sum_{k\mid n}\varphi(k)\). For \(S_k=\sum_{k\mid d}V_d/\sqrt d\), \(V_d\ge0\), the right side with identical lists is bounded by
\[
  (\max_k\sqrt{k}S_k)\sum_k\frac{\varphi(k)}{\sqrt k}S_k
  \le(\max_k\sqrt{k}S_k)\sum_d\tau(d)V_d.
\]
Here \(\varphi(k)\le k\) and \(k\mid d\) implies \(\sqrt{k/d}\le1\). Grouping \(k\) in a fixed number of boxes does not remove this divisor sum.

The full weight (3) permits a stronger estimate. Put \(J_z(k)=k^z\prod_{p\mid k}(1-p^{-z})\). Telescoping on prime powers gives \(\sum_{k\mid n}J_z(k)=n^z\). In \(\ell^2\{1,\ldots,\lfloor P\rfloor\}\) set
\[
 e_d(k)=d^{-t}\sqrt{J_{2t}(k)}\,1_{k\mid d}.
 \qquad \langle e_d,e_h\rangle=m(h,d)^{-t},\quad \|e_d\|=1.
\]
The absolute regular double sum divided by \(C_tY\mathfrak S(n)\) is bounded by \(\|\sum_\psi V_\psi e_d\|^2\), where \(V_\psi=\|R_\psi\|_2/\sqrt Y\) on its full interval. Every coordinate is nonnegative. For two disjoint depth zones write the corresponding vectors as \(L,H\). The exact expansion contains \(2\langle L,H\rangle\); Cauchy gives \(\|L+H\|^2\le2(\|L\|^2+\|H\|^2)\).

For a sublevel or a restricted list of zeros let \(n_d\) be its count at exact conductor \(d\), including characters and multiplicities. Write \(F=\sum_dn_d,\ L_*=\max_dn_d\). For fixed \(h\), a conductor is uniquely determined by \(a=h/(h,d)\) and \(b=d/(h,d)\). Thus, for \(0<\eta<1,\ 1-\eta<t<1\), Hölder gives the uniform row estimate
\[
 \sum_d m(h,d)^{-t}n_d
 \le \zeta(t/(1-\eta))^{2(1-\eta)}
       L_*^{1-\eta}F^\eta.
 \tag{6}
\]
The first Hölder norm sums \((ab)^{-t/(1-\eta)}\) over a subset of all positive pairs \(a,b\). The other uses \(\sum n_d^{1/\eta}\le L_*^{1/\eta-1}F\). This proof also gives a fixed common-divisor subfamily estimate \(\sum_{k\mid d}(k/d)^t n_d\le\zeta(t/(1-\eta))^{1-\eta}L_*^{1-\eta}F^\eta\), by writing \(d=kb\). Summing (6) against \(n_h\) bounds the vector norm by \(C_\eta L_*^{(1-\eta)/2}F^{(1+\eta)/2}\). This loses no power of \(P\), even at \(u\asymp1/\log P\).

A convenient second version for use *above* a fixed cutoff \(u_0>0\) is
\[
 \sum_d m(h,d)^{-t}n_d\ll_\nu P^\nu L_*,
 \qquad \Big\|\sum_dn_de_d\Big\|\ll_\nu P^{\nu/2}\sqrt{F L_*}.
 \tag{7}
\]
Choose \(t\ge7/8\) sufficiently close to 1 and sum \((ab)^{-t}\) over \(a,b\le P\). Each one-variable sum is at most \(1+P^{1-t}/(1-t)\); take \(2(1-t)<\nu\). Any \(P^\nu\), including the alternative elementary divisor bound \(\tau(d)\ll_\nu P^\nu\), costs at most \(P^{(\nu/u_0)v}\) for \(v\ge u_0\). On \(v\le u_0\) we can simply use \(\|\sum n_d e_d\|\le F\). No divisor loss or growing number of boxes multiplies the small-\(u\) mass.

## 3. What the common divisor buys in the character large sieve

Let \(1\le k\le Q,\ T\ge1\), \(H=Q^2T/k\); sum over primitive characters of moduli \(q\le Q,\ k\mid q\). For two such moduli \([q,q']k\le qq'\). The product character is induced from modulus \([q,q']\); missing Euler factors have all zeros on \(\Re s=0\). Distinct reduced points \(a/q,a'/q'\) have circular distance at least \(1/[q,q']\ge k/Q^2\), including across 0.

**Hybrid sieve.** For a sequence supported on \(N<n\le2N\),
\[
 \sum_{k\mid q,\ q\le Q}\frac q{\varphi(q)}\sum_{\chi\bmod q}^*
 \int_{-T}^T\left|\sum_n c_n\chi(n)n^{it}\right|^2dt
 \ll (H+N)\sum_n|c_n|^2.                                           \tag{8}
\]
First take a polynomial on any interval of \(L\) consecutive integers, denoting its additive transform by \(f\). For a primitive \(\chi\), the unit Gauss transform has size \(\sqrt q\). Orthogonality of **all** characters after bounding the projection onto the primitive ones gives
\( (q/\varphi(q))\sum_\chi^*|\sum c_n\chi(n)|^2\le\sum_{(a,q)=1}|f(a/q)|^2\).
Demodulate \(f\) by the left endpoint. On each disjoint interval of length \(h=k/Q^2\) around a sample \(x\), the fundamental theorem of calculus gives \(|f(x)|^2\le h^{-1}\int_I|f|^2+2\int_I|ff'|\). Summing, then using Parseval and \(\|f'\|_2\le2\pi L\|f\|_2\), gives \((h^{-1}+4\pi L)\sum|c_n|^2\). For the hybrid step take the moving sum over \(x<\log n\le x+1/T\). Its Fourier transform (with angular frequency \(t\)) is the character polynomial times a box transform of magnitude \(|2\sin(t/(2T))/t|\gg1/T\) on \([-T,T]\). Plancherel thus bounds the left of (8) by \(O(T^2)\) times the integral over \(x\) of the short-sum squares. Each interval has length \(O(N/T+1)\) in integers; each \(n\) is counted on an \(x\)-interval of length \(1/T\). This gives (8), since \(Q^2/k\ge1\).

A density statement also needs a zero detector. The following versions make this distinction explicit, with \(v=1-\sigma,\ \mathcal N_k(v)=\sum_{k\mid q\le Q}\sum_\chi^*N(1-v,T,\chi)\); here and below this subscript condition means \(k\mid q,\ q\le Q\).

* For \(1/5\le v\le1/2\), restricted Montgomery gives \(H^{3v/(1+v)}\log^9(2QT)\). On \(1/5\le v\le1/4\) one can use the stronger upper bound \(H^{(12/5+e)v}\log^{14}(2QT)\); the latter bound holds throughout \(1/5\le v\le1/2\). Ren–Tsang give both restricted detector estimates in Lemma 5.2. Independently, Huxley's original (1.1) explicitly includes the congruence \(q\equiv0\bmod k\) and gives \(H^{12v/5+e}\), sufficient on any fixed strip away from 0. These density results use mean-value and large-value bounds for actual detectors in addition to (8). [Ren–Tsang, Lemma 5.2](https://hub.hku.hk/bitstream/10722/75437/1/content.pdf#page=10) · [Huxley, *Large values of Dirichlet polynomials III*, (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf)
* For \(0<v\le1/16\), there is a genuinely log-free restricted estimate \(\mathcal N_k(v)\ll_e H^{(2+e)v}\) (replace \(T\) by \(\max(3,T)\)). Indeed Pintz's Theorem 1 applies with \(M=Q,\ K=Q^2/k\). The power before the outer factor \((3/4+e')v\) is \(M^{1/(1-2v)}K^{1/((1-2v)(1-4v))}T^{2/(1-4v)}\). Since \(M\le K\), this is at most \(H^{2/(1-4v)}\); \(3/[2(1-4v)]\le2\). If zeros are initially treated as distinct, their multiplicities are \(O(1+v\log(2QT))\) by that paper's Lemma 1. This is \(O_\lambda(H^{\lambda v})\) for each \(\lambda>0\), including \(v\log H\) bounded. This proves the asserted range with arbitrary slack. [Pintz, Theorem 1, (2.9) and Lemma 1](https://arxiv.org/pdf/1804.05552)
* For \(k=1\) and for a single modulus, Jutila prints the log-free powers \((Q^2T)^{(2+e)v}\) and \((qT)^{(2+e)v}\) up to \(v=1/5\). For general \(k\), the same log-free conclusion on the entire closed strip follows by the following detector argument. [Jutila, Theorem 1 and §§2–3](https://journals.msp.org/mscand/article/download/1943/1942/1974)

**Restricted density lemma.** For \(0\le v\le1/5\), uniformly in \(k,Q,T\) as above,
\[
                \mathcal N_k(v)\ll_e (2Q^2T/k)^{(2+e)v}.               \tag{8a}
\]
It remains to prove this on \(1/16\le v\le1/5\), where a loss \(H^\lambda\) with arbitrarily small fixed \(\lambda>0\) can be absorbed. We give the reduction to the published large-value inequalities, including their critical length. It uses more than the mean square (8). We can use \(H\ge 10\) and nonprincipal primitive characters; \(\zeta\), if present, satisfies Jutila's single-modulus estimate. Write \(\sigma=1-v\). All small auxiliary powers in the following argument can be made arbitrarily small.

1. Fix \(0<\lambda<1/1000\), \(X=H^\lambda,\ Y'=H^{1/2}\), and \(M_X(s)=\sum_{m\le X}\mu(m)\chi(m)m^{-s}\). The coefficients \(b_n=\sum_{m\mid n,m\le X}\mu(m)\) equal 1 at \(n=1\), vanish on \(1<n\le X\), and satisfy \(|b_n|\le\tau(n)\). At a zero \(\rho=\beta+i\gamma\), shift the Mellin formula for the exponential sum with coefficients \(b_n\chi(n)n^{-\rho}\) to \(\Re w=1/2-\beta\). The potential pole of \(\Gamma(w)\) at zero cancels against \(L(\rho,\chi)=0\); the transform on the new line is \(L(\rho+w,\chi)M_X(\rho+w)(Y')^w\Gamma(w)\). The errors from \(n>Y'\log^2 H\) and \(|\Im w|>\log^2 H\) are \(O(H^{-10})\) for large \(H\) by divisor bounds, polynomial growth and Stirling. Thus either one dyadic block \(N<n\le2N,\ X/2\le N\le Y'\log^2 H\) of the tail has modulus \(\gg1/\log H\), or some \(t'\) within \(\log^2 H\) of \(\gamma\) has
\[
 |L(1/2+it',\chi)|\gg (Y')^{\beta-1/2}H^{-\lambda}.
\]
Here \(|M_X(1/2+it')|\le2\sqrt X\); the gamma integral is bounded uniformly in \(4/5\le\beta\le1\). For the first alternative, group \(\beta\) into intervals of length \(1/\log H\), left endpoint \(\beta_0\), and fix \(N\). With coefficients \(b_n e^{-n/Y'}(n/N)^{-\beta_0}\) the polynomial sampled at \(\beta-\beta_0+i\gamma\) has modulus \(\gg N^{\beta_0}/\log H\) and squared coefficient norm \(G\ll_\xi N^{1+\xi}\) for every \(\xi>0\). This normalization loses an arbitrarily small amount in its large-value exponent even at \(N\ge X/2\), by taking \(H\) effectively large after fixing \(\lambda,\xi\). A real part between 0 and \(1/\log H\) is allowed in the spaced-set theorem (or subdivide into \(1/(2\log H)\) intervals).

2. In the second alternative the smoothed approximate functional equation at \(1/2+it'\) consists of the original and conjugate character sums with unit-modulus root factor and lengths at most \(H^{1/2+2\lambda}\) up to \(O_\lambda(H^{-10})\). Here \(q(2+|t'|)\ll H\log^2H\). For clarity, take the integral of the completed \(L\)-function times \(e^{w^2}/w\), normalized by its gamma and conductor factors at \(1/2+it'\), shift from 2 to \(-2\), and use the functional equation on the new line. On a dyadic block the resulting weights have derivatives of each fixed order in \(\log(n/N)\) bounded by \(O_{\lambda,j}(H^\lambda)\), and outside the stated length arbitrary power decay follows by shifting the weight contours far to the right. Both claims follow from Stirling for the gamma quotient, using \(\Re w\) arbitrarily small positive in the first estimate. A smooth dyadic partition supported within length-ratio two can be fixed once. Fourier inversion in \(\log(n/N)\) now costs \(O_\lambda(H^\lambda)\) in \(L^1\). Frequencies above \(H^\lambda\) contribute \(O_\lambda(H^{-10})\) by taking sufficiently many derivatives. Absorb \((n/N)^{-1/2}\) into this weight. Consequently a common dyadic polynomial with coefficients 1 on the block is large at a shifted ordinate, with either the character or its conjugate:
\[
 |F(it'',\chi')|\gg_\lambda N^{1/2}(Y')^{\beta-1/2}H^{-O(\lambda)} .
\]
The shift from \(\gamma\) or \(-\gamma\) is \(O(H^\lambda+\log^2H)\). The trivial upper bound \(2N\) forces \(N\ge H^{1/4}\) for all sufficiently small \(\lambda\) since \(\beta\ge4/5\). Using \(N\le H^{1/2+2\lambda}\), the normalized large-value exponent \(A\), defined by \(V=G^{1/2}N^{A-1/2}\), is at least \(\sigma-O(\lambda)\). The same lower bound holds in the first alternative by taking its free divisor exponent small. In both alternatives the lower bound for \(N\) is at least \(H^\lambda/2\).

3. Split by dyadic length, real-part interval, and sign/conjugation. Greedily color zeros of each character by spacing \(10(H^\lambda+\log^2 H)\) before making ordinate shifts. The local zero count including multiplicity costs \(O(H^\lambda\log^3 H)\) colors. The images in each class are pure \((k,Q,T')\)-spaced sets in the sense of Huxley–Jutila §2, with \(T'\ll T+H^\lambda+\log^2H\), \(D=Q^2T'/k\ll H^{1+O(\lambda)}\). Increase \(T'\) by an absolute factor to bound the diameter. Choose the real-part intervals in step 1 sufficiently narrow for \(0\le\Re s\le1/\log D\). The number of additional length and endpoint classes is a power of \(\log H\). Their Theorem 2 and Lemmas 19–20 apply to these sets without alteration of any large-sieve constant.

4. Here is the endpoint calculation in those theorems. Write \(D=N^y\), with \(2-O(\lambda)\le y\ll1/\lambda\). For \(3\le y\le4\) use Lemma 20 with length index \(a=3\); its threshold \(11/14+\delta_0\) is strictly below \(4/5\). For \(a=\lfloor y\rfloor\ge4\), use Lemma 19 with \((3a-1)/(4a-2)+\delta_0\le11/14+\delta_0\). Take, for example, \(\delta_0=1/200\) and \(\lambda\) sufficiently small. There are finitely many such integers once \(\lambda\) is fixed. They give \(R\ll_\lambda D^{2-2\sigma+O(\lambda)}\), using (2.25).

   For \(2-O(\lambda)\le y\le3\), the printed corollary (5.15) has a strict separation from \(4/5\). Apply **Theorem 2 (5.5)–(5.6)** itself with the integers \(a=2,b=2,c=1,d=3\). At \(A=4/5\) the power of \(N\) on the left of (5.5) is \((4A-3)(4ab+2c-2ab/d)=46/15>3\); thus (5.5) has room for a positive \(\delta_0\) as small as required. The four exponents in (5.6), in units of \(\log N\) before the arbitrarily small losses, are
\[
 4(1-A),\quad 8(1-2A)+2y,\quad 14-18A+y/2,\quad 6(13-18A)+3y .
\]
   Each is at most \(2(1-A)y\) for \(2\le y\le3,\ 4/5\le A\le1\). The differences are separately affine in \(y,A\), so the four corner checks suffice. The first term can meet the ceiling at \(y=2\), the second at \(A=4/5,y=3\); the hypothesis (5.5) stays strict there. Perturbing \(y\) or the lower bound \(A\ge\sigma-O(\lambda)\) changes the cleared exponents by \(O(\lambda)\). Equivalently use the four decreasing right-side terms at \(A=\sigma-O(\lambda)\). First choose (5.6)'s power loss sufficiently small, using its stated dependence on the positive gap, then take \(H\) effectively large to absorb its fixed constant. This gives the same bound throughout the missing length range. The approximate functional equation, box integrals and Huxley–Jutila inequalities use effective constants.

Summing over classes gives \(H^{2v+O(\lambda)}\). Choose \(\lambda\) in terms of \(e\) using \(v\ge1/16\), then combine with the log-free argument above. This proves (8a) including the common endpoint. In particular for the subfamily \(d=gb,\ b\le L\) the base is \(gL^2T\). At \(b=1\) it is \(gT\). For the regular estimate either (6) or (7) already suffices, so the exceptional-set proof admits an independent check without the endpoint calculation. [Huxley–Jutila, definitions (2.8)–(2.12), Theorem 2 (5.5)–(5.6) and Lemmas 19–20](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3237.pdf) · [Corrigan–Zhao, two-class detector in §2](https://arxiv.org/pdf/2211.00260)

For another derivation of the restricted Montgomery power sufficient away from 0, let \(H=Q^2T/k\). In the two-class zero detector of Corrigan–Zhao, Theorem 2.2, use (8) for the mean square; the corresponding separated samples cost \(H^{e'}\), by partial summation or their Lemma 2.1. Their Lemma 3.1 bounds the fourth moment by \((Q/k)(QT)^{1+e'}\ll H^{1+e'}\). With \(X'=H,\ Y'=H^{3/(2(1+v))}\), the second class costs \(H^{1+O(e')}(Y')^{2(2v-1)/3}\). The first costs \(H^{O(e')}[H(X')^{2v-1}+(Y')^{2v}]\), since its length \(U'\gg X'\) comes with \(\exp(-2U'/Y')\). The two outer powers equal \(H^{3v/(1+v)}\), and \(H^{2v}\) is no larger for \(v\le1/2\). The principal character may equivalently be handled on its own. This derivation displays the two distinct inputs in the zero detector. [Corrigan–Zhao, §§2–3](https://arxiv.org/pdf/2211.00260)

## 4. Density, repulsion and summing variable-depth estimates

Use a fixed number \(J\) of disjoint power intervals for \(d\), lower endpoint \(P^\alpha\), upper endpoint \(P^{\alpha+1/J}\), containing 1 and \(P\) at the outer boundaries. For the regular counts take \(T=16\max(P^{1-\alpha},P^s)\). Up to a slope error \(O(s+1/J)\), \(D^2T\) has exponent at most \(1+\alpha\), and single-modulus \(dT\) at most 1. For the linear counts the respective exponents are \(2\alpha,\alpha\). Constants from the 16 can be included in the absolute prefactor. The number of boxes is independent of \(Y\); estimates for \(F\) sum over them with a constant, and estimates for \(L_*\) take their maximum. We display limiting costs; all uses have strict slack in \(B\).

Write \(r=P^\theta\). By Thorner–Zaman, Theorem 2.6, for \(h\) sufficiently small there is at most one designated zero, it is real and simple, \(r>400000\), and every other zero under consideration up to \(16P\) has \(u>\delta\). Moreover
\[
 \Delta\ge 100P^{-\theta/2}/\log P.
 \tag{9}
\]
For ordinary Jutila repulsion induce the two characters to the **actual** \(\ell=[r,d]\) and put \(D=\ell(1+|\gamma|)\). Theorem 2 (1.10) gives
\[
 \Delta\ge \frac{(1-6u)\log P}{8\log D}D^{-(2+e)u/(1-6u)}
 \quad(0<u<1/6,\ D\ge D_0(e)).
\]
For \(r\ge P^{f_0},\ f_0>0\), the size hypothesis is immediate eventually. Uniformly on all smaller \(r\) it also follows effectively: if \(r\le R\) then (9) before simplification gives \(\Delta\ge100\log P/(\sqrt R\log^2 R)>h\) eventually. Take \(R\) successively equal to each fixed lower threshold in the proof. Since \(D\le 17P^{2+s}\), \(\log P/\log D\) has a uniform positive lower bound. In the linear terms \(\ell=da=rb\); at \(d=r\) the repulsion numerator is \(2\theta+O(s+e)\). The fixed-modulus density at this same conductor has slope \(2\theta+O(s+e)\), and removing the selected zero leaves all other zeros of that character in the count. This establishes the claimed unpadded improvement even at coincident conductors. [Thorner–Zaman, Theorem 2.6](https://arxiv.org/pdf/2208.11123v4) · [Jutila, Theorem 2 and §§5–6](https://journals.msp.org/mscand/article/download/1943/1942/1974)

For (1) use the following published refinement on \(u<1/7\). If \(c=\operatorname{cond}(\chi_1\psi)\), set \(H'=(r^2dc(|\gamma|+2)^2)^{3/8}\). Pintz, Theorem 4, gives \(\delta\gg_e (1-6u)(H')^{-(1+e)u/(1-6u)}/\log H'\). Here \(H'\ge r^{3/4}\) and \(c\mid[r,d]\le rd\). As \(d(2+|\gamma|)\le18P^{1+s}\) in both applications,
\[
 \Delta\gg P^{-(K(\theta)+O(e+s))u/(1-6u)},\qquad
 K(\theta)=3(2+3\theta)/8.
 \tag{10}
\]
In particular \(K\le21/16\) for \(\theta\le1/2\), and \(K\le15/8\) for \(\theta\le1\). The denominators \(1-6u\) have been retained. The paper allows the second character to equal the first and treats the principal character too. For effectivity, §3 uses the effective hybrid subconvex bound (3.1), elementary sieve weights, a contour shift, and the finite Halász inequality; the single possible real zero omitted at (3.8) can be restored by adding 1. The required near-one exclusion also follows from the explicit Page region in our polynomial-height boxes for excluding separations of order \(1/\log P\); the full Vinogradov–Korobov region used by the source follows from its effective bound (3.4) and the classical at-most-one real exception. In §4, (4.18)–(4.21) lower-bound the factor containing \(L(1,\chi_1)/\delta\) by the positive unit term with a decaying error. The alternative for the same or principal character is (4.15)–(4.16); the small neighborhood (4.27) uses Heath-Brown's effective Lemma 8.4. Bounded exceptional conductors disappear by (9). These arguments do not appeal to Siegel's lower bound. [Pintz, Theorems 1, 4 and their proofs](https://arxiv.org/pdf/1804.05552) · [Heath-Brown, §8](https://doi.org/10.1112/plms/s3-64.2.265)

Pintz's Corollary 1 (2.10), or Theorem 1 with \(M=P^{\alpha+1/J},K=M^2\), bounds \(F(v)\) by \(C P^{(F_0(v)+o_s(1))v}\) on the closed range used below, \(0<v\le47/480<1/5\). Here and below \(o_s(1)\) denotes an **effective adjustable slope error** as \(s,1/J,e\to0\), uniformly in \(v\). Before maximizing over \(\alpha\) the slope is
\[
 \frac34\left(\frac{\alpha}{1-2v}
 +\frac{2\alpha}{(1-2v)(1-4v)}+\frac{2(1-\alpha)}{1-4v}\right).
\]
Its derivative in \(\alpha\) is positive. Thus
\[
 F_0(v)=\frac{3(3-4v)}{4(1-2v)(1-4v)},\qquad C(v)=1+\frac{F_0(v)}2 .
 \tag{11}
\]
The latter slope is available for the cumulative vector via (7) above any fixed positive cutoff, since Jutila (1.7) gives singleton slope 2. On all \(v\le1/5\) Jutila gives full/single slopes \(4,2\). On \(1/5\le v\le1/2\), Huxley (1.1) or Ren–Tsang gives \(24/5,12/5\) after arbitrarily small slope slack; in the singleton use \(k=Q=d\). For all ordinates regardless of depth the respective counts are \(O(P^{2+o_s(1)}\log P)\), \(O(P^{1+o_s(1)}\log P)\), using the effective zero count per character. The corresponding norm exponents are half the sum of the two exponents. [Pintz, (2.9)–(2.10)](https://arxiv.org/pdf/1804.05552) · [Huxley, (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf) · [Jutila, (1.7)–(1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974)

**Counting integral.** In any one depth zone, let \(A(v)=\sum_{u\le v}e_d\) or its scalar weighted analogue, with the count restricted to that zone. Exactly,
\[
 \sum P^{-Bu}e_d=B\log P\int_0^\infty P^{-Bv}A(v)\,dv .
\]
For a relative bound divide by \(\Delta^\mu\). At any nonempty sublevel (10) gives \(\Delta^{-\mu}\ll P^{\mu(K+o_s(1))v/(1-6v)}\) up to the endpoint, and one freezes both the count and the repulsion cost afterwards. For a power saving \(P^{-A}\), place \(P^A\) inside instead. A uniform strict surplus \(\lambda v\) leaves the integrable majorant \(B\log P\,P^{-\lambda v}\), of integral \(B/\lambda\). A surplus on a closed strip bounded away from 0 gives a strict power improvement as well. This argument covers varying slopes, multiplicities and both endpoints. It applies with a finite number of conductor intervals even if a boundary crosses \(r\).

## 5. The schedules at \(f=1/2\)

Small conductors have \(0\le\theta\le f=1/2\). Linear terms require a relative power \(\mu>1\) near 0, followed by an absolute saving strictly larger than \(\theta/2\) by (9). A regular vector requires \(\mu>1/2\), followed by a saving strictly larger than \(\theta/4\). All numeric comparisons below first use the limiting \(\mu\), then increase it by a sufficiently small rational amount.

**A bound using the AE1 inputs alone.** Take \(t\) close to 1. For either real slot use the linear heights in §1. On \(0<u\le1/10\), the repulsion numerator contributed by \(\ell=da\) is \(2\alpha+2\log_P a\), divided by \(1-6u\); the \(\log_P a\) term consumes at most \(5u\) of the exponent of \(a\). The remaining slope, after counting the full family, is at most \(9\alpha\). Since \(\log_P b\ge(\alpha-\theta)_+\) and \(t>9/10\), the resulting cost is at most \(9\theta\) for the exceptional slot. For the pole use \(\ell\le rd\), and absorb the \(d\)-dependent \(4u+2u/(1-6u)\le9/10\) in \(d^{-t}\); the cost is at most \(5\theta\). Between \(1/10\) and \(1/5\), \((B-4\alpha)u\) is increasing for \(B>4\). At its left endpoint the exceptional cost including the Page target is at most \(4\alpha+5\theta-10t(\alpha-\theta)_+\le9\theta\); the pole's cost is at most \(5\theta\). For \(v\ge1/5\), the singleton count for a linear box is bounded by the Montgomery slope \(3\alpha/(1+v)\) plus arbitrarily small slack. Summing the ratio weight by (7) gives a sufficient budget \(5/2+5/4\). The total count for \(u>1/2\) costs \(P^{1+o(1)-B/2}\). These checks cover \(d=r,\theta<\alpha<2\theta\), and \(\theta=0\) as a limiting parameter.

For the regular norm, (6) gives count slope \(3+O(\eta+e+s+1/J)\) on the **whole** \(v\le1/5\) range. Jutila's repulsion numerator here is at most \(2(1+\theta)+o_s(1)\). At \(u=1/18\) the two limiting prices for the vector coincide:
\[
 3+\frac{1+f}{1-6/18}=3+\frac{f/4}{1/18}=21/4 .
\]
Below this depth use repulsion, above it use the absolute saving. In the Montgomery strip the mean slope is at most \(15/4\) and \(15/4+5/8<21/4\). The deep total needs \(B/2>3/2+1/8\). For large conductors one needs small absolute constants only: use a sufficiently small positive relative power near 0 and take the subsequent strictly positive power savings. Thus \(B>21/4\) suffices with these inputs. Alternatively, using the *unweighted* \(F\) up to \(u_0\) requires \(B>4+(1+f)/(1-6u_0)\); given \(B>11/2\), choose \(u_0>0\) sufficiently small. Use (7) from \(u_0\) upward with the same \(1/18\) split as before. This proves the proposed \(10/11+\epsilon\) by exactly the two-zone strategy. Simply using an absolute power saving from an arbitrarily tiny \(u_0\) without repulsion would fail.

The common-divisor proof at the particular weight \(t=1/2\) gives a second check on the proposed regular-pair calculation. At a sublevel above \(u_0\), apply (5) and its maximum bound with \(V_d=n_d(v)\); this bounds the vector norm squared by \((\max_k\sqrt k S_k)W_\tau\). In a conductor box put \(\kappa=\log_P k,\ x=(\alpha-\kappa)_+\). The factor \((k/d)^{1/2}\) in \(\sqrt k S_k\) costs \(P^{-x/2}\), and the base in (8a) is at most \(16P^{1+x+s+2/J}\). At \(v\le1/5\), \(2(1+x)v-x/2\le2v\) including \(k\) inside the box. Thus the slopes of the two factors are \(2,4\), with the divisor power absorbed into the second slope only above \(u_0\). The norm has slope 3. On the Montgomery strip put \(M=3v/(1+v)\ge1/2\). The row exponent is at most \(M+(M-1/2)=2M-1/2\) and the unweighted exponent is \(2M\). The norm exponent is at most \(2M-1/4\). Paying the extra \(1/8\) requires only \(B>35/8\), since \(8(1+v)((35/8)v-6v/(1+v)+1/8)=(5v-1)(7v-1)\ge0\). Beyond \(1/2\) the row total exponent is at most \(3/2\), the full total exponent 2, giving \(B/2>7/4+1/8\). Combined with the \(1/18\) split, the part above \(u_0\) therefore needs \(B>21/4\). Below \(u_0\) use the unweighted vector and take \(u_0\) sufficiently small in terms of \(B-11/2\). Splitting the vector and applying the mixed-term inequality of §2 proves \(B>11/2\) on this original common-divisor route, with no use of (6) and no divisor loss near zero.

For comparison, in the proposed exceptional-linear polygon with \(t=3/4\), putting \(\eta'=\alpha-\theta>0\) gives \(4\alpha+2+6(\theta/2-3\eta'/4)=2+7\theta-\eta'/2\) while \(0\le\eta'\le2\theta/3\). For \(\alpha\le\theta\) the cost is bounded by \(2+7\theta\) using padding to \(P\). At larger \(\eta'\), the \(b\)-weight supplies the absolute Page power; at the equality boundary the regular-zero repulsion near 0 is still needed to avoid a logarithmic loss. The Montgomery phase \(6\alpha v/(1+v)-Bv\) has negative derivative for \(v\ge1/5,\ B>25/6\). Its value at \(1/5\) with the weight and Page target requires \(B>35/8\) across all boxes. A bare bound \(d^{-t}\) on an individual pole slot for \(\alpha>f\) cannot be summed over all zeros without the density factor. For example the claimed pole budget \(B>7/2\) at \(f=1/2\) does hold independently: take \(t=7/8\), split at \(1/12\), and absorb \(4u+2u/(1-6u)\le2/3\) in \(d^{-t}\). In the intermediate range \(4v\le4/5<t\), so the absolute cost is at most \(3\). In the bulk, maximize \(6\alpha v/(1+v)-t\alpha-(7/2)v+1/4\) over \(\alpha=0,1\) and \(1/5\le v\le1/2\). At \(\alpha=1\) the maximum is at most \((\sqrt6-\sqrt{7/2})^2-5/8<0\). The deep bound is \(2-t+1/4<7/4\). The stronger linear proof above avoids the proposed fixed-\(k\) extrapolation.

**Regular term for (1).** Put \(K=21/16,\ u_0=1/100,\ z=4/45,\ b=47/480\). Use (10), (11) and (7). The budgets for the respective intervals are as follows.

| Depth | Count for the norm | Limiting required \(B\) |
|---|---|---|
| \(0<u\le u_0\) | unweighted \(F_0(v)\) | \(F_0(u_0)+K/[2(1-6u_0)]\) |
| \(u_0<u\le z\) | \(C(v)\) | \(C(z)+K/[2(1-6z)]\) |
| \(z<u\le b\) | \(C(v)\) | \(\max_{z\le v\le b}(C(v)+1/(8v))\) |
| \(b<u\le1/5\) | \(3\) | \(3+1/(8b)\) |
| \(1/5<u\le1/2\) | \(18/5\) | \(18/5+5/8=169/40\) |
| \(u>1/2\) | total \(P^{3/2+o_s(1)}\) | \(2(3/2+1/8)\) |

At \(z\), \(F_0(z)=16065/4292\) and \(K/[2(1-6z)]=1/(8z)=45/32\). Write \(B_*=146881/34336=C(z)+45/32\). The first two rows are increasing in their depth endpoints. In the transition interval clear its positive denominator:
\[
 8v(1-2v)(1-4v)\bigl(B_*-C(v)-1/(8v)\bigr)
 =(v-z)\bigl(45/4-(289035/2146)v+(225090/1073)v^2\bigr).
\]
The quadratic is decreasing there and equals \(201389/2746880>0\) at \(b\). Thus the equality at \(z\) is the only active constraint in this table. At \(b\), \(C(b)+1/(8b)=2831513/662183<B_*\). The other three endpoint inequalities are strict. Consequently every \(B>B_*\) admits strict margins throughout all six strips.

**Linear terms for (1).** Write \(\theta_h=\log_P h_1\in\{0,\theta\}\), \(\kappa=\log_P(h_1,d)\). Up to box slack, \(\log_P m=\alpha+\theta_h-2\kappa\ge(\alpha-\theta_h)_+\). Up to \(u_0\), full Jutila gives \(4\alpha v\) before weighting, hence cost at most \(4\theta_h v\) after weighting. The tiny-strip budget is \(2+K/(1-6u_0)<B_*\). On \(u_0<v\le x=1/12\) the count in a box is bounded by either (7) with singleton slope \(2\alpha\), or by the full count \(P^{4\alpha v-t(\alpha-\theta_h)_+}\). Their smaller slope is at most
\[
 \min\{2\alpha,\,4\alpha-12(7/8)(\alpha-\theta_h)_+\}
 \le 42\theta_h/17\le21/17.
\]
For \(\alpha\le21\theta_h/17\) use the first bound, above it use the second. Thus the required relative cost is at most \(21/17+21/8<B_*\). On \(x<v\le1/5\) each net exponent \(2\alpha v-Bv\), \(4\alpha v-t(\alpha-\theta_h)_+-Bv\) decreases with \(v\). At \(x\), paying the Page target requires \(B>21/17+3=72/17\), also below \(B_*\). On \(1/5<v\le1/2\) use the singleton \(12/5\) slope and (7), requiring \(B>12/5+5/4\). Beyond \(1/2\) one only needs \(B/2>1+1/4\). For \(1/2<\theta\le1\), keep a tiny relative power \(\mu_l>0\) with \(4+\mu_l(15/8)/(1-6u_0)<B\) on the shallow strip. Above \(u_0\) the scalar singleton costs 2, then \(12/5\); the vector costs 3, then \(18/5\). Deep exponents are 1 and \(3/2\). All these bounds give positive savings for the large-conductor branch. No assertion about how tight repulsion is for unrelated characters is needed here.

**Uniform choices.** First fix rational \(B>B_*\) (it suffices to use \(B\le107/25\) for the limiting assertion). For the concrete result take \(B=107/25\); the smallest displayed slope clearance is \(B-B_*\). In the low-relative intervals increase the required powers by a sufficiently small rational amount. For large \(r\) choose \(\mu_l>0\) as above. Next choose \(e,s,1/J,\nu/u_0\) sufficiently small; in (6) choose \(\eta\) first if that version is used. All slope bounds are continuous rational functions on the indicated closed intervals with denominators bounded below by positive rational numbers. They admit explicit uniform upper bounds on their perturbations by replacing \(\alpha\) by \(\alpha+1/J\) in the counting bases and \(T\) by \(16P^{1-\alpha+s}\) or \(16P^s\). Searching rational choices by successive halving terminates by the strict inequalities just proved; the constant factors \(16^{O(v)}\) are uniformly bounded. Fix \(t<1\) for (7) and \(j\) as in (4). The constants are now independent of \(h\). Halve a rational \(h<\min(c_7/4,1/B)\) until the near-zero contributions \(C h^{\mu-1}\) (linear), \(C h^{2\mu-1}\) (quadratic), and \(C h^{\mu_l}\) (large conductors) fit a fixed small fraction of the main coefficients in §6. Finally enlarge the effective starting point to pay all strictly decaying powers and logarithms. This order permits \(\Delta\) as large as the chosen fixed \(h\), as well as very small \(\Delta\).

For a fixed rational certificate one can take \(e=s=1/J=10^{-8},\ \nu=10^{-10},\ t=1-\nu/4,\ j=1000000002\). Increase the two small-conductor relative powers by \(10^{-7}\) and take \(\mu_l=1/32\). A uniform surcharge \(10^{-4}\) on the displayed slope budgets fits below \(107/25-B_*\). Indeed in the Pintz-count intervals \(v<1/10\), so \((1-2v)^{-1}\le5/4\) and \((1-4v)^{-1}\le5/3\); inserting the padded powers above in (11) costs less than \(20e\). The Jutila counts cost less than \(12e\); the bulk estimate with an additive \(e\) power costs less than \(20e\) since \(v\ge1/5\). A fixed logarithm there can be bounded by \(P^{ev}\) beyond an effective threshold. Equation (10) adds less than \(4e\) to the numerator. The relative strips have \((1-6v)^{-1}\le15/7\), and the page strips that involve the row-count loss have \(v\ge u_0\). Thus \(100e+10\nu/u_0+10\cdot10^{-7}<10^{-4}\) dominates the perturbations. In the completion estimate take \(\delta'=1/100\) and the exponent on \(Y\) equal to \(1/100000\). These are finite witnesses, including \(J=10^8\) fixed independently of the analytic scale.

## 6. Main term, completion and the minor arcs

The character expansion of \(S(a/q+\xi)\) on units has primitive induction error \(O(\sqrt P\log^2Y)\): only powers of primes dividing \(q\) change, each such prime contributes \(O(\log Y)\), and the average magnitude of unit Gauss sums is at most \(\sqrt q\) by orthogonality. The total measure of the arcs is \(O(P^2/Y)\). With \(|S|\ll Y\log Y\), replacing the square costs \(O(P^{5/2}\log^C Y)\) per Fourier coefficient. This is small even compared with \(YP^{-1/2}/\log P\). The expansion leaves the pair terms bounded in §§1–5 and the signed pole/real-zero main term. Both orders of each linear pair are included.

Put \(A=\mathfrak S(n)J\), where \(J=\int w(y/Y)w((n-y)/Y)\,dy\), and write \(J_{01},J_{11}\) for insertions of \(y^{-\delta}\) into one or both slots. For \(Y/2<n\le Y\) the interval \(|y-n/2|\le Y/32\) lies on the plateau in both slots, so \(J\ge Y/16\). The even singular series is at least \(2\prod_{j\ge2}(1-j^{-2})=1\). With \(G=\delta\log Y=B\Delta<1\), \(J_{01}\le J\) and \(J_{11}\le e^{-G}J\), since \(y(n-y)\ge Y\) on the support for \(Y\ge64\).

The completed main expression is \(A-2\mathfrak S_{01}J_{01}+\mathfrak S_{11}J_{11}\). At free primes its signed local factors agree with the pole. The mixed coefficient vanishes unless \(r\) is odd squarefree and \((r,n)=1\); on that support the mixed and square ratios are both \(\le\prod_{p\mid r}(p-2)^{-1}\le\sqrt{3/r}\) in absolute value, by the local Gauss table in §1 (the square product character is principal). Elsewhere \(|\mathfrak S_{11}|\le\mathfrak S(n)\): the normalized square factor equals 1 at primes dividing \(n\) to full conductor level, is at most 1 at all remaining primes, and is at most \(1/(p-2)\) at any \(p\ge5\) dividing \(r\) but not \(n\). A real primitive conductor is a fundamental-discriminant conductor, so \(r\le24r^*\) for \(r^*=\prod_{p\mid r,\ p\ge5}p\). Using \(r>400000\) on mixed support, the signed main is \(\ge GA/2\) everywhere, and \(\ge2A/3\) when \(r^*\nmid n\). [Montgomery–Vaughan, §§5–6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz, §7](https://arxiv.org/pdf/1804.05561)

Completion of the moduli and model integrals costs \(O_\nu(Y^{1+\nu}(n,r)/P)\). To verify this estimate, use (2) to bound the tail of the product by \(O(Y\min(1,q/P))\), also valid for the full omitted integral when \(q>P\). Replace the minimum by \((q/P)^{1-\lambda}\). At the fixed conductor the square coefficient is at most \(r(n,r)/\varphi(r)^2\), since the remaining Ramanujan sum has absolute value at most \((n,r)\). The mixed coefficient is at most \(r/\varphi(r)^2\) when nonzero. For \(q=rm\) the factor \(r^{1-\lambda}\) is absorbed in these bounds, up to \((r/\varphi(r))^2\). In the remaining squarefree \(m\) sum the Euler increments are \(O(p^{-1-\lambda})\) away from \(n\) and \(O(1)\) at \(p\mid n\). The finite prime product on \(n\), the totient correction on \(r\), and \(P^\lambda\) are \(O_\nu(Y^\nu)\) on choosing \(\lambda\) sufficiently small. The pole-only calculation sets \(r=1\). Splitting the primes at a computable bound proves the elementary divisor estimates used here.

For small conductors discard \((n,r)>D_0=P^{1-f/2-\delta'}\), with \(\delta'>0\) arbitrarily small. The discard costs at most \(\sum_{d\mid r,\ d>D_0}Y/d\ll_\nu Y^{1+\nu}/D_0\). The remaining completion error is \(O_\nu(Y^{1+\nu}P^{-f/2-\delta'})=o(Y\Delta)\) when \(\nu B<\delta'\). At \(f=1/2\) the small-conductor discard is empty for \(\delta'<1/4\). For large conductors use \(D_0=P^{1-\delta'}\), and also discard multiples of \(r^*\), at cost \(O(Y/r)\). This time the completion error is \(o(Y)\). Up to an arbitrarily small power, these are the largest thresholds for which the displayed completion bound by itself guarantees the required uniform main-term margin.

A convolution summand involving \(p^j,\ j\ge2\), fixes its partner. There are \(O(\sqrt Y\log Y)\) possibilities for the power, and the two weights are each \(O(\log Y)\). Hence their combined mass is \(O(\sqrt Y\log^3Y)\) at each \(n\). On every retained, even exception to representation by **two primes**, the real minor-arc coefficient must consequently have magnitude \(\gg Y\Delta\) in the small-conductor branch, and \(\gg Y\) in the large branch. The minor arcs admit reduced approximations with \(P\ll q\ll Y/P,\ |\alpha-a/q|\le1/q^2\), by Dirichlet's lemma (constant factors at the floor can be included by taking the ceiling of \(Y/P\)). The prime exponential-sum bound and partial summation give \(\sup_{\mathfrak m}|S|\ll(Y/\sqrt P+Y^{4/5})\log^4Y\). As \(1/B<1/4\), Parseval \(\int|S|^2\ll Y\log Y\) and Bessel yield
\[
 \sum_n\left|\int_{\mathfrak m}S(\alpha)^2e(-n\alpha)\,d\alpha\right|^2
 \ll Y^3P^{-1}\log^9Y .
\]
Using (9), the small-conductor exceptional count is \(\ll_\nu Y^{1+\nu}(P^{-1+f}+P^{-1+f/2+\delta'})\), and the large-conductor count is \(\ll_\nu Y^{1+\nu}(P^{-f}+P^{-1+\delta'}+P^{-1})\), enlarging \(\nu\) slightly for logarithms. [Montgomery–Vaughan, Lemma 3.1 and (3.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz, binary prime minor arcs, (2.2)–(2.6)](https://arxiv.org/pdf/1804.09084)

**Absence of the very close real zero.** We include the transfer for this branch because the modulus and the power saved enter the final optimization. Put \(X=2Y,\ w_1=1/B,\ \eta=\min(f,1-f)/B\), so \(\eta<w_1<1/4,\ \eta<1/8\) in our schedules. Pintz I, Theorem 1 (2.10),(2.12), at \(P_0=X^{w_1}\) supplies \(P'\in[X^{w_1-e'},X^{w_1}]\), with \(e'<w_1-\eta\). Its prime-only major coefficient for \(X/4<n\le X/2\) is the pole term \(\mathfrak S(n)n\), together with pairs of primitive zero slots, including possible pole partners, and errors
\[
 O_{e'}(\mathfrak S(n)Xe^{-c_{e'}H_0})+
 O(\mathfrak S(n)X\log U/\sqrt U)+O_{e'}(X^{1-e_0}).
\]
Retained slots have \(u\le H_0/\log X,\ |\gamma|\le U\); (1.22),(2.12) require \(d/(d,n)\le U\) for either partner. A pole partner must have \(d\le\sqrt U\). At bounded conductors and heights all such zeros, including zeta zeros, disappear for effectively large \(X\) by Thorner–Zaman and their explicit real-gap bound. Pintz's Main Lemma (7.7) bounds each signed singular coefficient in magnitude by \(\mathfrak S(n)\). Use the effective starting point specified before his (2.9). [Pintz, Theorem 1, §§2 and 7](https://arxiv.org/pdf/1804.05561) · [Thorner–Zaman, Theorem 2.6](https://arxiv.org/pdf/2208.11123v4)

Jutila (1.8) at \(Q=X^{w_1}\) gives at most \(K_0(H_0,U)\) candidate slots overall. For \(L=\operatorname{lcm}(1,\ldots,\lfloor U\rfloor)\), every retained conductor divides \(Ln\). For every subset of the candidate slots whose conductor lcm \(D>X^\eta\), discard \(D\mid Ln\), at cost \(\le LX^{1-\eta}\) per subset. There are at most \(2^{K_0}\) subsets. For the others all slots at a given \(n\) induce together to \(q=D\lfloor X^\eta/D\rfloor\), with \(X^\eta/2\le q\le X^\eta\le P\) eventually. They remain distinct with their multiplicities. For this common modulus, in every prescribed fixed-height rectangle, \(\lambda_\rho=(1-\beta)\log q\ge b_0=\min(1/50,h\eta/(2w_1))>0\) eventually. The possible real zero obeys the branch assumption at conductor \(\le q\le P\); all others satisfy the fixed-modulus explicit zero-free region. The fixed height affects the threshold, not \(b_0\).

Maynard's fixed-rectangle weighted zero sum in (5.43), §§6–7, gives \(\sum e^{-8\lambda_\rho}\le1\) for these nonprincipal slots at sufficiently large \(q\). In the small-first-zero case (7.18) bounds the decaying sum at 7.5 by \(e^{-7.5\lambda_1}+2.38\lambda_1^{1.08}<1\) on \([b_0,0.35]\), by convexity and the endpoint values at 0 and 0.35. In the other case (7.42)–(7.44) and Table 2 give a strict margin already at \(7.999\). The effective thresholds permit any fixed rectangle covering \(H_0,U\). The printed positive sign on the left of the arXiv version of (7.18) is a typographical error; the negative exponential is the sum in §6 and in (7.14). Hence \(\sum X^{-u}\le z_0=\exp[-(1/\eta-8)b_0]<1\). The absolute beta integral is at most \(1+O(H_0/\log X)\), integrating its real parts, and \(n^{-u_1-u_2}/X^{-u_1-u_2}=1+O(H_0/\log X)\) on this block. Consequently the loss from all ordered zero pairs is at most \((z_0^2+o(1))\mathfrak S(n)n\). Choose \(H_0,U\) successively to pay the two tail errors out of the fixed margin, then increase \(X\). A retained exception forces a minor coefficient \(\gg X\) in the prime-only sum. The preceding Bessel argument with \(P'\) costs \(O(X^{1-w_1+e'}\log^C X)\). Together with the discard this proves the effective \(O(X^{1-\eta})\) bound in this branch. [Maynard, *On the Brun–Titchmarsh theorem*, Proposition 5 and §§5–7](https://arxiv.org/pdf/1201.1777)

## 7. Rational optimization and effectivity

The two close-zero branches give the saving \(\min(f,1-f)/B\) with arbitrary positive slack. The completion cutoff adds no independent \(1/2\) cap. The asymmetric choice in the question also works. First test at \(P_l=P_n=Y^{100/501}\) with \(h_l\) small enough for its large branch and \(h_l\le h_s(100/501)/w_s\), where \(w_s=1/B_s\). If that test is negative, apply the absence argument at width \(100/501\); the target \(\eta=\min(f,1-f)w_s\) satisfies \(\eta<100/501\) and \(\eta<1/8\) for our schedules. If it is positive and \(r>Y^{f w_s}\), the large-conductor argument uses \(B_l=501/100>4\) and pays at most \(O(Y^{1-fw_s})\) for multiples of \(r^*\), with smaller minor and completion costs. Otherwise \(r\le P_s^f\) and \(\delta\log P_s<h_s\). The Page theorem at \(P_s\) identifies this same zero uniquely, so §5 applies without any assumption about zeros between the two cutoffs. With either choice of widths the separating conductor costs \(Y^{1-fw_s}\) on the large side and the small side pays \(P_s^{-1+f}\).

There is a sharp optimality statement **for the estimates and splits in this manuscript**. In the regular envelope take \(\alpha=1,\ v=z=4/45\). With \(c=C(z)\) fixed, one must at this point use either relative repulsion with cost \(c+3(2+3f)/(16(1-6z))\), or absolute Page with cost \(c+f/(4z)\). At \(f=1/2\) they coincide. For each resulting positive affine denominator \(a+bf\), with \(a>0,b\ge0\), the saving \(f/(a+bf)\) increases up to \(1/2\), and \((1-f)/(a+bf)\) decreases thereafter. Taking the larger of the two upper bounds (since either estimate is allowed) gives the same maximum. The achieved supremum is
\[
 1/(2B_*)=17168/146881,\qquad 1-1/(2B_*)=129713/146881.
\]
There is no lower-bound claim on the true size of \(E_{\mathbb P}\). Taking rational \(B>B_*\) arbitrarily close, then choosing the divisor and logarithmic slack smaller than the available difference, proves (1) after summing dyadic blocks geometrically. The finite initial segment is bounded by its length. For the fixed result \(B=107/25\) gives the pre-loss exponent \(189/214\), leaving \(11/13375\) up to \(221/250\). For the AE1-input schedule the analogous limiting calculation is \(1-1/(2\cdot21/4)=19/21\). The constants and starting points follow from the choices in §§1–6. No numerical value for the starting point has been evaluated.

## 8. Verification and the analytic boundary of the Lean theorem

The standard-library Lean 4.36.0 package proves (5) with the actual count of residues coprime to each divisor, the maximum estimate, the lcm inequality, and the two-zone identity and inequality with the mixed term. It certifies the endpoint comparisons for the restricted density detector, the real-slot tail exponents, the rational strip and polygon inequalities, the transition polynomial throughout its interval, and the attainment and upper bound for this schedule. Its executable exception predicate is equivalent to the failure of \(\exists p,q,\ \mathrm{Prime}(p)\land\mathrm{Prime}(q)\land p+q=n\) on even \(n\ge4\).

The theorem `effective_sub_li_goldbach_1plus1` takes the real-variable block estimates as input. In the ordered field of reals take the smoothed prime-power weights of §1 on the close-zero branches and the prime-only weights of Pintz on the other branch. Use the real signed minor coefficient (arc symmetry), the main coefficient with completion and induction errors, and the absolute regular allowance from the two linear and one vector bound. The height is a fixed small multiple of \(Y\Delta\) or \(Y\) on the respective branches. For \(Y=2^{k+1}\) the strict inequality \(29/250<25/214\) ensures both the discard and energy budgets after multiplication by \(2^{29\lfloor k/250\rfloor}\). The Lean proof removes proper prime powers, charges every retained exception in squared minor energy, and sums the blocks including the initial finite segment. The analytic proofs and published \(L\)-function inputs are in §§1–6. They are not declarations of the Lean package. [Formal transfer](../../lean/SubLiEffectiveGoldbach1Plus1/SubLiEffectiveGoldbach1Plus1/Transfer.lean) · [Rational certificates](../../lean/SubLiEffectiveGoldbach1Plus1/SubLiEffectiveGoldbach1Plus1/Schedule.lean)

The Python lab constructs actual characters by extending homomorphisms of finite unit groups, tests primitive product conductors and cyclic fraction spacing, and computes the column Gram matrix independently by primitive character orthogonality. The matrix bound is tested by exact rational Sylvester pivots. It enumerates conductor/gcd polygon vertices, certifies the high-depth transition by a factored cubic, and checks the pure-set detector endpoint on its four corners. The rational Gram test also includes the full weight at \(t=7/8\) on eighth-power conductors. Numerical quadrature of three normalized real-slot profiles uses two resolutions at \(P^s=16\); those floating-point samples illustrate (2). All inequality and exponent certificates are exact rationals. The following commands rebuild the package, audit transitive axioms, recheck the compiled declarations in a fresh kernel, and compare the regenerated lab certificate byte for byte. Run the first three from the package directory and the last from the project directory. [Laboratory](effective_sub0914_lab.py) · [Certificate](results.json) · [Axiom audit](../../lean/SubLiEffectiveGoldbach1Plus1/VerifyAxioms.lean)

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubLiEffectiveGoldbach1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 tracks/wave12_1plus1_effective_sub0914/effective_sub0914_lab.py --verify
~~~
