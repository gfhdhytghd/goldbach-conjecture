# AA3 · Kronecker–Jacobi obstruction for two true primes

For the target \(N=2D\), let \(D>1\) be odd and squarefree, \(D\equiv3\bmod4\). There is a prime-supported weight of twice the usual height whose ordered binary convolution at \(N\) is exactly zero. Its prime-power completion comes from two Dirichlet \(L\)-functions. For prime \(D\), Dirichlet GRH gives Track E's individual-modulus estimates at **every** \(q\le\sqrt N\). The signed spectral error of the completed model is
\[
 \boxed{\ \sum_{q\le\sqrt N}(Z_2^F(q)-2Z_1^F(q))
      =-\,\mathfrak S(N)I_w N+O_{w,\omega,\epsilon}(N^{1/2+\epsilon}).\ }
\]
The minus sign follows from Track E's convention. The pure twisted square cancels the **actual unit-supported pair count**. It has the negative singular-series asymptotic on relative-density-one sets in both the prime and composite midpoint families, as proved in §5. A uniform version for each prime midpoint would require a further two-prime estimate. Both signs occur among the individual moduli, even in an exact analytic example. The weight varies with the target.

## 1. Exact binary identities

Write \(\theta(n)=\mathbf1_{n\text{ prime}}\log n\) and \(\Lambda(p^j)=\log p\) for \(j\ge1\), with zero elsewhere. For identical real windows at the two endpoints, put
\[
 R(U,V)=\sum_{m=1}^{N-1}U(m)V(N-m)w(m/N)w((N-m)/N).
\]
The algebra below also holds with \(w=1\). For the spectral results take fixed \(0\le w\in C_c^\infty([1/4,3/4])\), \(w(1/2)=1\), and \(I_w=\int w(u)w(1-u)\,du\). Use Track E's normalized \(\omega\), positive on \((1/2,1)\).

Set \(J(n)=(n/D)=\prod_{p\mid D}(n/p)\), \(J_0=J^2=\mathbf1_{(n,D)=1}\). Each Legendre factor is a nontrivial character of its prime unit group. CRT lets one vary that factor while fixing all other coordinates at 1, so no factor of \(D\) can be omitted from the conductor. The product is odd since \(J(-1)=(-1)^{(D-1)/2}=-1\). This is the primitive Kronecker character of fundamental discriminant \(-D\). Quadratic reciprocity gives \(J(p)=(-D/p)\) for odd primes \(p\nmid D\), and \(J(2)=(-1)^{(D^2-1)/8}\). In particular both a prime \(D\equiv3\bmod4\) and \(D=3r\) with prime \(r>3,\ r\equiv1\bmod4\) work.

For \(L=\theta\) or \(\Lambda\), set \(A=J_0L,\ B=JL,\ F=A+B=2\mathbf1_{J=1}L\). For \(\Lambda\) the Dirichlet series of \(F\) on \(\Re s>1\) is the sum of the two negative logarithmic derivatives at \(J_0\) and \(J\). On all composite arguments the multiplier \(H=J_0+J\) satisfies
\[
 H(xy)=J_0(x)J_0(y)+J(x)J(y).
\]
This kernel has rank exactly two over the reals. On the two positive composite representatives \((D+1)^2\) and \((2D-1)(D+1)\), the submatrix is \(\operatorname{diag}(2,2)\). The displayed expansion gives the matching upper bound. Complete multiplicativity belongs to the character factors. Restriction to \(\theta\) removes every proper prime power.

**AA3.1.** For either choice of \(L\),
\[
 R(F,F)=0,\qquad R(L,B)=R(A,B)=0,\qquad R(B,B)=-R(A,A).
 \tag{1}
\]
Indeed \(J(N-m)=-J(m)\) and \(J_0(N-m)=J_0(m)\). On a unit pair the signs are opposite and their product is \(-1\). On a nonunit pair both signs and both principal-character values vanish. The integrand of \(R(F,F)\) therefore vanishes at every ordered pair. In the mixed convolution the *two orientations* cancel, since the product of the endpoint logs and windows is the same. At the fixed point \(m=D\), \(J(D)=J_0(D)=0\). These arguments apply to \(2^j\) and to every even or odd exponent at every prime, with \(J(p^j)=J(p)^j\). No limiting argument or zero hypothesis enters.

For prime \(D\), \(R(A,A)=R(L,L)-w(1/2)^2(\log D)^2\). For \(D=3r\) the midpoint has \(\Lambda(D)=0\). Nonunit **proper-power** pairs can still occur away from it, for instance \(3+27=30\) before windowing. More generally a nonunit pair with nonzero Mangoldt product consists of powers of the same prime dividing \(D\). For two true primes a nonunit pair forces \(m=n=D\) prime. At \(N=30\) both \(7+23\) and \(11+19\) are genuine representations; the two character signs in each pair are opposite.

## 2. Rigidity and its support hypothesis

**AA3.2.** Let \(D\) be odd. Suppose \(g:\mathbb Z\to\{-1,0,1\}\) is completely multiplicative, \(g(n)\ne0\) **if and only if** \((n,D)=1\), and \(g(2D-n)=-g(n)\) on these units. Then \(g\) descends to a real quadratic Dirichlet character modulo \(D\), with \(g(-1)=-1\). Conversely every such odd character has the reflection law. Periodicity need not be assumed.

Both sides of the reflection law vanish off the units. Since 2 is a unit, applying the law to \(2n\) and cancelling \(g(2)\) gives \(g(D-n)=-g(n)\). Composing the two reflections gives \(g(n+D)=g(n)\) for every integer. Multiplicativity and \(g(1)\ne0\) give \(g(1)=1\). At \(n=1\) periodicity and the first reflection now give \(g(-1)=-1\). The restriction to the unit group is a homomorphism to \(\{\pm1\}\), and the stated zero set supplies its extension to the integers.

If “supported on the units” only means containment, the converse as proposed is false even for a normalized function already defined modulo \(2D\). For \(D=7\) take \(g(n)=\mathbf1_{2\nmid n}(n/7)\). It is multiplicative, satisfies the reflection law also on even units of 7, and has \(g(2)=0,\ g(9)=1\). Thus it cannot descend to modulus 7. This example is kernel-checked.

For squarefree odd \(D\), CRT and cyclicity of each prime unit group classify the solutions with exact support. Choose a subset of primes dividing \(D\), use their Legendre characters and use principal local characters elsewhere. Its conductor is the product of the selected primes. The character is odd exactly when an odd number of selected primes are \(3\bmod4\). Hence “rigidity” classifies the characters; composite moduli can give several solutions. At modulus 15, for example, the induced character from 3 and the primitive Jacobi character are both odd. At a prime \(p\equiv3\bmod4\) the odd real character is unique. If \(-1=u^2\bmod D\) on the units then \(g(-1)=g(u)^2=1\), which rules out oddness. For prime \(p\equiv1\bmod4\) a generator to the power \((p-1)/4\) is such a root. The isomorphism \((\mathbb Z/2p)^\times\simeq(\mathbb Z/p)^\times\) gives the same obstruction at \(2p\).

## 3. Conductors, poles and progression tests

Take \(D=p_0\equiv3\bmod4\) prime and \(1\le q<D\). Write \(\chi^*\) for the primitive character inducing \(\chi\bmod q\), of conductor \(d_\chi\mid q\). The primitive character inducing \(\chi J\) is \(\chi^*J\), of **exact** conductor \(d_\chi D\). The two factors have coprime moduli. In CRT coordinates, a conductor of the product must allow variation in each coordinate with the other fixed at 1. It must contain both local conductors, and their product already induces the character. In particular every twisted factor is nonprincipal. The exact interval is \(D\le d_\chi D\le qD\). The top scale \(qD\) is attained by primitive \(\chi\), while the principal character gives \(D\). The Lean proof establishes the product-conductor statement from the least inducing divisors on units.

At composite \(D\), the no-pole conclusion still holds for \(q<D\). A cancellation to the principal character would make the primitive \(J\) induced from modulus \((q,D)\), as seen prime by prime. For shared primes, however, the product-conductor formula changes. At \(D=15,\ q=3\), twisting the nonprincipal character modulo 3 leaves conductor 5. In the family \(D=3r,\ r\ge13\) above, \(r>\sqrt{2D}\), so every twist on this window retains at least the \(r\)-factor.

**AA3.3, progression part (Dirichlet GRH).** For every residue \(a\bmod q\), simultaneously for \(1\le q<D=p_0\),
\[
 \sum_{n\equiv a\ (q)}(F(n)-L(n))w(n/N)=O_w(\sqrt N\log^2(2N)),\qquad L=\Lambda,\theta .
 \tag{2}
\]
For \(\Lambda\) the difference is \(J\Lambda-(1-J_0)\Lambda\). On this window the last term has just the prime \(D\). On a reduced residue class use the character expansion with normalization \(1/\varphi(q)\). Every primitive product has conductor at most \(qD\le N^2\). The GRH explicit formula gives \(O(\sqrt N\log^2(2N))\) for its prime-power partial sums up to \(N\). Removing Euler factors costs at most \(O(\omega(qD)\log N)\). Partial summation gives (2). For a nonreduced class, choosing one prime dividing \((a,q)\) restricts the Mangoldt support to powers of that prime, of total log weight \(O(\log N)\). Removing all proper prime powers costs at most \(O(\sqrt N\log N)\) in the one-variable estimate. The identical proof with conductor at most \(\operatorname{lcm}(q,D)\) works for the composite family. A uniform **pointwise absolute error** extending to \(q=D-1\) does not supply the sum over moduli of maximum errors required by Elliott–Halberstam. The per-class main term is itself below the GRH allowance at large \(q\). [D. Koukoulopoulos, *The Distribution of Prime Numbers*, Chapter 11](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

There is a direct conductor test. At \(q=D\), \(JF=F\) identically, also on the pure-prime restriction. Its smoothed sum under GRH is \(N\int w+O_w(\sqrt N\log^2 N)\) by (2) at \(q=1\) and the prime number theorem under RH. The true weight twisted by \(J\) has sum \(O_w(\sqrt N\log^2 N)\). An external character test at the model conductor distinguishes the weights even when the lower-modulus tests in (2) accept both.

## 4. Track E's actual spectral pairings

Write \(Q=\sqrt N\), \(c=c_Q^*\). Use the smooth divisor kernel \(h\) of Track E (1), \(e_q(t)=\exp(2\pi it/q)\), \(c_q(k)=\sum^*_{a\bmod q}e_q(ak)\) and \(x=q/Q\). On the two-variable support \(|m+n-N|\le N/2\), all \(q\ge Q\) have zero kernel. In the following analytic estimates \(N>16\); the small targets obey (1) directly. Our bracket is Track E's symmetric bilinear pairing with factor \(c/N\), kernel \(w(u)w(v)h(x,u+v-1)\) and external phase \(e_q(-aN)\). [Track E, equations (1)–(12)](../frontier_attack/THEOREMS.md) · [Heath-Brown, Theorem 1](https://ora.ox.ac.uk/objects/uuid%3Abbd3c62f-f010-44b5-8be5-87e903fb0084/files/m7ec02df6e1b8303a66e7a6015ecb6044)

For prime \(D\), the base primitive expansion is that of \(\Lambda\), even when the coefficient being modeled is \(J_0\Lambda\). Restoring the Euler factor at \(D\) belongs in the arithmetic correction. The twist has no pole. In the additive inversion the coefficient in **all three** pairings is
\[
 C_q(\chi,\psi)=\varphi(q)^{-2}\tau_q(\bar\chi)\tau_q(\bar\psi)
                   \sum_{a\bmod q}^*(\chi\psi)(a)e_q(-aN).
 \tag{3}
\]
The twist replaces the primitive logarithmic derivative in its input column by that of \(\chi^*J\). Its conductor does not replace the external modulus in (3). Indeed CRT gives
\(\tau_{dD}(\bar\xi J)=\bar\xi(D)J(d)\tau_d(\bar\xi)\tau_D(J)\) for primitive \(\xi\bmod d\) coprime to \(D\). Quadratic reciprocity evaluates \(J(d)\); this conductor Gauss sum belongs to the primitive functional equation. The two Gauss sums in (3) come instead from Fourier inversion on the *external* units. For example, for squarefree \(q=d\ell\) and primitive \(\psi^*\bmod d\), its pole row is
\[
 C_q(\chi_0,\psi)=
 \frac{\mu(d)d\,\overline{\psi^*}(N)}{\varphi(d)^2}
 \frac{c_\ell(-N)}{\varphi(\ell)^2}.
\]
For nonsquarefree \(q\) the pole row vanishes. These formulas apply also to the pole paired with twisted zeros. [Track F, (F4)–(F5)](../wave2_spectral_large_sieve/THEOREMS.md)

Let the two projected discrete measures be \(\mathcal D,\mathcal D'\), with respective atoms
\[
 b_q(m)\Lambda(m)e_q(am),\qquad b_q(m)B(m)e_q(am)
 \quad\text{at }u=m/N,\quad B=J\Lambda .
\]
Here \(b_q(p^j)=1\) off \(p\mid q\), and \(b_q(p^j)=\mu(p^\alpha)/\varphi(p^\alpha)\) when \(p^\alpha\Vert q\). Since \(p^j>N/4>Q\) on the open support, the prime-power phase completion in Track E (3) applies. Put \(\lambda_q=\mu(q)/\varphi(q)\), \(t_\pm(v)=1/(2(v\mp1/N))\). Pole and trivial densities on the two columns are
\[
 P_a=N\lambda_q,\quad P'_a=0,\quad
 T_a=e_q(a)t_++e_q(-a)t_- -\lambda_q/v,\quad
 T'_a=e_q(a)t_+-e_q(-a)t_- .
 \tag{4}
\]
The odd quadratic twist reverses every input parity. Every twisted primitive factor is nonprincipal, so the subtraction for the missing trivial zero of \(\zeta\) at 0 occurs only in \(T_a\). Writing \(Z=P-T-\mathcal D,\ Z'=-T'-\mathcal D'\) realizes the full nontrivial-zero sums by inverse explicit formula with no height truncation.

In particular \(Z_1^F=[P,Z]+Y,\ Y=[P,Z']\), and \(Z_2^F=[Z,Z]+2[Z,Z']+[Z',Z']\), at each \(q\). The pole pairing \([P,P]\) is exactly the same as for \(\Lambda\), modulus by modulus. Its sum is \(M_N+O_{w,\omega,\epsilon}(N^{1/2+\epsilon})\), where
\[
 M_N=N I_w\mathfrak S(N),\qquad
 \mathfrak S(N)=2C_2\prod_{p\mid N,\ p>2}\frac{p-1}{p-2},
 \qquad C_2=\prod_{p>2}(1-(p-1)^{-2}).
\]
This is a statement about the pole term, independent of any prime-pair asymptotic.

### Explicit Ramanujan formulas for the two new terms

Let \(g_x(v)=w(v)\int w(u)h(x,u+v-1)\,du\), \(K(u,v)=w(u)w(v)h(x,u+v-1)\), and \(b_m=b_q(m)\). Equations (3)–(4) give
\[
 Y=-c\lambda_q\left\{\sum_m b_m B(m)c_q(m-N)g_x(m/N)
       +\sum_{\sigma=\pm1}\sigma c_q(\sigma-N)\int g_x(v)t_\sigma(v)\,dv\right\}.
 \tag{5}
\]
For the pure twisted square, \(Z'_2=[Z',Z']\), the exact expression is
\[
\begin{aligned}
 \frac{N}{c} Z'_2={}&\sum_{m,n}b_m b_n B(m)B(n)c_q(m+n-N)K(m/N,n/N)\\
 &+2\sum_{m,\sigma} b_m B(m)\sigma c_q(m+\sigma-N)
                      \int K(m/N,v)t_\sigma(v)\,dv\\
 &+\sum_{\sigma,\tau}\sigma\tau c_q(\sigma+\tau-N)
                      \iint K(u,v)t_\sigma(u)t_\tau(v)\,du\,dv .
\end{aligned}\tag{6}
\]
Both signs in the last two sums run over \(\{\pm1\}\). For the base–twist double-zero pairing one uses exactly \([P-T-\mathcal D,-T'-\mathcal D']\). This includes the term \(Y\). In particular the diagonal identity \(R(\Lambda,B)=0\) does not set \(Y(q)\) or \([Z,Z']_q\) to zero separately.

**Shared primes in the composite experiment.** If \(p\mid D,\ p\nmid q\), the twisted atom at \(m=p^j\) vanishes. If \(p^\alpha\Vert q,\ p\mid D\), primitive completion can remove ramification at \(p\) only for the local character \((\cdot/p)\). For \(\alpha>1\) its induced Gauss coefficient vanishes. For \(\alpha=1,\ q=ps,\ s\bar s\equiv1\bmod p\), replace the phase and multiplier at that atom by
\[
 \left(\frac m{D/p}\right)\frac1{p-1}
      \sum_{b=1}^{p-1}\left(\frac bp\right)e_q\big(a(m+s\bar s b)\big).
 \tag{7}
\]
This follows by Fourier-inverting the \(p\)-coordinate at character \((\cdot/p)\) and the other coordinates at the unit \(m\). Here \(p\mid m\), so the untwisted physical phase on the other CRT coordinates is \(e_q(am)\). The phase shifts leave the physical node \(m/N\) fixed. The sum of absolute coefficients is at most one per atom. Formula (4) still applies for \(q<D\); parity is well defined on every primitive lift. For \(p\nmid D\) the ordinary \(b_q(p^j)J(p^j)\) applies. These rules specify the composite version of (5)–(6) by linearity.

### Individual moduli under Dirichlet GRH

For \(1\le q\le Q\),
\[
 |Z_1^F(q)|\ll_{w,\omega}Q\log(2N),\qquad
 |Z_2^F(q)|+|Z_2^F(q)-Z_2^\Lambda(q)|\ll_{w,\omega}Q\log^2(2N).
 \tag{8}
\]
Each of the three double-zero pairings satisfies the bound individually. Here is why raising the conductor preserves it. The matrix \(G_q(\chi\psi;-N)/\varphi(q)\) in (3) is unitary, being the product of two unitary character Fourier matrices and a diagonal phase. The Gauss squares sum to \(\varphi(q)^2\). For the two height blocks \(H,K\) (lowest block of scale 1), the local zero count at unit resolution for either column is \(O(\log(2Dq(H+2)))\). The Gram kernel on a fixed log interval decays as \((1+|\gamma-\gamma'|)^{-2}\); the resulting \(L^2\)-norm of a block is \(O(\sqrt H\log(2Dq(H+2)))\). The absolute row and column integrals of the smooth kernel are bounded. Integrating by parts \(j\) times on the higher nontrivial block additionally costs \(O_j(x^{-j})\) and gains \(\max(H,K)^{-j}\). Track E (7)–(8) consequently gives, for any choice of columns,
\[
 \ll_j\varphi(q)\sqrt{HK}\log(2Dq(H+2))\log(2Dq(K+2))
        \min(1,(x\max(H,K))^{-j}).
\]
For \(K\le H\) the dyadic \(\sqrt K\) sum is \(O(\sqrt H)\). Summing up to \(1/x\) and the rapidly decreasing tail gives \(O(\varphi(q)Q\log^2(2N)/q)\), since \(D\le N\). The other ordering is identical. For the single height the pole row has absolute sum at most one, and tangential integration against the pole gives arbitrary height decay uniformly in \(x\). The remaining scale is \(N^{1+1/2}/N=Q\). This proves (8), including ramified external moduli. Neither argument yields a sign for a given \(q\).

### Summing the mixed term

Write \(U=\log N,\ V=\log U,\ S(t)=t/\varphi(t)\), and let \(\delta_0=1-(1+\log\log2)/\log2>0\). For the base column Track T proves the unconditional Ford bound. For the twisted column the following extension uses **GRH for the small divisors** and the unconditional Ford estimate for the critical divisors:
\[
 \left|\sum_{q\le Q}Y(q)\right|+
 \left|\sum_{q\le Q}Z_1^F(q)\right|
 \ll_{w,\omega} N\,S(N)\,U^{-\delta_0}V^{\delta_0-1}=o(N).
 \tag{9}
\]
Indeed, expand \(c_q(m-N)=\sum_{b\mid(q,m-N)}b\mu(q/b)\) in (5). Remove \(b_q-1\) and the trivial densities as in Track F. Replacing \(\Lambda\) by \(\theta\) costs \(O_\epsilon(N^{1/2+\epsilon})\) after regrouping because each proper power carries at most \(O_\epsilon(N^\epsilon)\) divisor weight from \(N-m\asymp N\). For the twist, the right side of (F5) becomes
\[
 -c\sum_{\ell\le Q}\frac{\mu^2(\ell)}{\varphi(\ell)}
 \sum_{\substack{b\le Q/\ell\\(b,\ell)=1}}\mu(b)S(b)
      \sum_{p\equiv N\ (b)} J(p)\log p\,g_{b\ell/Q}(p/N)
       +O_\epsilon(N^{1/2+\epsilon}).
\]
There is no progression center in the twisted column. Below \(B_0=Q/U^B\), the class estimates from GRH and uniform bounded variation of \(g_x\) cost \(O(QB_0 U^3 V)\). Choose \(B\) large. In the remaining smoothly selected critical range, Track T reallocates the divisors of \(bk\) with \(p=N-bk\) fixed. The multiplier \(J(p)\) is constant throughout each such inner sum and has absolute value at most one. In fact \(J(N-bk)=-J(b)J(k)\). The occupied-cell suprema, two sieve depths and harmonic cofactor inequalities of Track T therefore apply verbatim **after** the divisor signs have been summed. They give the displayed Ford bound for the critical range. The finite Euler and trivial corrections for (7) cost at most the same reduction error. Ordinary Bombieri–Vinogradov for a fixed base prime sequence does not justify the small-divisor step for this varying conductor. Thus (9) asserts no unconditional transfer of Track T's complete estimate to \(J\Lambda\). [Track T, (T1)–(T7)](../wave5_z1_ford_grh_push/THEOREMS.md)

### Signed identity and allocation

The following aggregate identities use the inverse explicit formula and arithmetic kernel even without GRH:
\[
\begin{aligned}
 \sum_{q\le Q}[Z',Z']_q &= -R(A,A)+O_\epsilon(N^{1/2+\epsilon}),\\
 \sum_{q\le Q}([Z,Z']_q-Y(q)) &= O_\epsilon(N^{1/2+\epsilon}),\\
 \sum_{q\le Q}(Z_2^F(q)-2Z_1^F(q)) &= -M_N+O_\epsilon(N^{1/2+\epsilon}).
\end{aligned}\tag{10}
\]
Here \(A=J_0\Lambda\). For details, let \(E_{\rm loc}^F\) be the sum of the actual \(F(m)F(n)\) arithmetic rows minus the two completed discrete columns paired with themselves as \([\mathcal D+\mathcal D',\mathcal D+\mathcal D']\). Let \(E_{\rm triv}^F\) be the sum of \(-2[\mathcal D+\mathcal D',T+T']-[T+T',T+T']\). The exact identity is
\[
 \sum_{q\le Q}(Z_2^F-2Z_1^F)=-\sum_{q\le Q}[P,P]_q-E_{\rm loc}^F-E_{\rm triv}^F .
\]
The same expansion by columns uses \(R(B,B)=-R(A,A)\) and \(R(\Lambda,B)=0\) for the first two lines of (10).

To bound the corrections, prime powers in the window with base dividing \(qD\) have total mass \(O(\sum_{p\mid qD}(\log3+\log p))=O(\log(2qD))\). On the regular other side,
\(\sum_{n\asymp N}|c_q(m+n-N+t)h(x,(m+n-N)/N)|\ll N\tau(q)\) uniformly in the shift \(t\). Use the divisor expansion of \(c_q\), count each residue class in intervals of length \(Nx=qQ\), and apply the rapid decay in Track E (2). Two exceptional sides cost \(O(Q\log^2(2N)/N)\) per modulus using \(|c_q|\le q,\ |h|\ll Q/q\), also for the shifts in (7). This gives \(O(Q\log^3(2N))\) for the total local corrections. The trivial densities are bounded on the window with at most three additive phases each. A discrete–trivial pairing is \(O(\tau(q)\log(2N))\) by the bounded kernel integral and the same divisor count, with the exceptional shifted atoms bounded separately by \(O(q\log(2qD)/N)\). A continuous trivial–trivial pairing is \(O(q/N)\). These terms fit the error in (10).

Thus the **arithmetic** cross term is exactly zero and the arithmetic twisted square cancels exactly the base unit count. Under GRH, (9) and (10) also imply \(\sum[Z,Z']=o(N)\) and \(\sum Z_2^F=-M_N+o(N)\). On the prime-midpoint family \(\mathfrak S(2D)\asymp1\), so the total spectral deficit has linear size. The pure twisted double-zero term alone is \(-R(A,A)+O_\epsilon(N^{1/2+\epsilon})\). Assigning it \(-M_N+o(N)\) at **every** such target is equivalent here to the corresponding uniform two-prime asymptotic after the proper powers and midpoint are stripped. The exact cancellation in (1) does not prove that asymptotic.

For the prime-supported \(F\), use the same two GL(1) columns by explicit prime-power completion. In any bounded window with \(|F|\le2\Lambda\), deletion of pairs with a proper power costs \(O_w(\sqrt N\log^2 N)\). At our target the two model convolutions themselves are both exactly zero. A Dirichlet logarithmic derivative counts prime powers; the prime restriction must retain this explicit arithmetic correction when used with the spectral formula.

## 5. Where the pure twisted square has the predicted main term

**Prime-midpoint density-one corollary.** Unconditionally, on a relative-density-one subset of the primes \(D\equiv3\bmod4\),
\[
  R(\theta,\theta)=M_{2D}+o(D),\qquad
  \sum_{q\le\sqrt{2D}}Z'_2(q)=-M_{2D}+o(D).
  \tag{11}
\]
This supplies an infinite family with a linear pure twisted square. Under Dirichlet GRH these same targets satisfy all the individual bounds (8). The assertion concerns two genuine primes representing \(2D\); the prime midpoint alone contributes only \(O(\log^2 D)\).

Here is the moment calculation for the moving target. Put \(H(d)=R_{2d}(\theta,\theta)/(2d)\), \(C=2C_2I_w\). For \(s=0,1,2\) count the forms
\[
 d=4k+3,\quad m_1,\ 2d-m_1,\ \ldots,\ m_s,\ 2d-m_s,\qquad X<d\le2X .
\]
They have complexity at most one. Isolate \(d\) by grouping all first endpoints together and all reflected endpoints together. To isolate an endpoint, take its partner as one class and all the forms from the other pairs together with \(d\) as the other. Neither class spans the isolated form. Green–Tao's unconditional low-complexity linear forms theorem therefore applies. One may use its nonnegative prime-power weights first. A specified form being a proper power costs \(O(X^{s+1/2}\log^{O(1)}X)\) before moment normalization, by fixing that value and counting the remaining coordinates. Approximation by fixed boxes in the scaled variables permits the smooth weight \(\prod_j w(m_j/(2d))w(1-m_j/(2d))(X/(2d))^s\); the unweighted count on the enclosing box bounds the approximation error. Rescaling by \(X^{-s}\), the real volume with the weights is \(X I_w^s/4\), by integrating each endpoint at fixed \(d\). [B. Green and T. Tao, *Linear Equations in Primes*, Definition 1.5 and Corollary 1.7](https://arxiv.org/pdf/math/0606088)

At an odd prime \(\ell\), \(d\) must be nonzero. Each \(m_j\) must avoid 0 and \(2d\), two distinct classes. Dividing the resulting density by \((1-1/\ell)^{1+2s}\) gives \((1-(\ell-1)^{-2})^s\). At 2, \(d\) is always odd and each \(m_j\) must be odd, giving \(2^{1+s}\). The product times the real volume gives
\[
 \sum_{\substack{X<d\le2X\\ d\equiv3\ (4)}}\theta(d)H(d)^s
       =\tfrac12 X C^s+o(X).
\]
Subtract twice \(C\) times the first moment from the second and add \(C^2\) times the zeroth. The weighted variance is \(o(X)\). For each fixed tolerance the exceptional prime count is \(o(X/\log X)\); a diagonal choice of tolerances tending to zero gives a relative-density-one set. For prime \(D\sim X\), \(\mathfrak S(2D)=2C_2(1+O(1/X))\). Prime-power stripping and deletion of the single midpoint change the count by \(o(X)\). Applying (10) proves (11). The calculation gives no estimate for an individually specified exceptional \(D\).

**Composite midpoints with genuine off-midpoint pairs.** The same two asymptotics in (11) hold at \(N=6r,\ D=3r\) on a relative-density-one subset of primes \(r\equiv1\bmod4\). Use \(r=4k+1,\ X<r\le2X\). Replace the anchor \(d\) by \(r\), its two-prime target by \(6r\), and the normalized count by \(R_{6r}(\theta,\theta)/(6r)\). The same partitions separate the forms. At 3 both forbidden endpoint classes now coincide at zero. Including the anchor, the local factor becomes \((3/2)^s\) instead of \((3/4)^s\). All other local factors and the normalized real volume are unchanged. Thus \(C=4C_2 I_w\) in the variance calculation, agreeing with \(\mathfrak S(6r)=4C_2(r-1)/(r-2)\). The midpoint \(3r\) is composite for every target here, and every true pair is a unit pair. The extension (7) and the correction bounds in (10) identify the pure twisted square also in this family.

**An exact counterexample to a common sign across moduli.** Take \(N=46,\ D=23\) and a fixed admissible smooth window strictly inside \(|u-1/2|<1/(4N)\), with \(w(1/2)=1\). The only lattice node is \(23\), where the twisted atom is zero. For \(q=1,5\) the kernel on the whole two-variable support is the positive constant \(\sum_{j\ge1}\omega(qj/Q)/(qj/Q)\): all subtraction bumps vanish since \(|u+v-1|<q/(2Q)\). The positive witnesses \(j=4,1\) respectively satisfy \(1/2<qj/Q<1\). Set \(a=\int w(v)t_+(v)\,dv,\ b=\int w(v)t_-(v)\,dv\), so \(a>b>0\). Only the last line of (6) remains. Apart from a positive factor it is
\[
 c_q(2-N)a^2-2c_q(N)ab+c_q(-2-N)b^2.
\]
At \(q=1\) it is \((a-b)^2>0\). At \(q=5\) the three Ramanujan sums are all \(-1\), giving \(-(a-b)^2<0\). The target has the genuine representation \(23+23\). The standard broad experimental window in §7 independently exhibits both signs on every sampled target.

## 6. Two separations and the sufficient condition for \(1+1\)

1. **Pointwise domination and pair mass.** The true prime weight has \(0\le\theta\le\Lambda\). The model has \(0\le F_\mathbb P\le2\theta\); at a split prime it equals \(2\theta>\theta\). Such primes exist, for instance every prime \(p\equiv1\bmod D\) splits, and at \(D=7\) the prime 2 already does so. Under GRH its macroscopic prime mass is asymptotically the full mass, so some selected primes also lie in the fixed window at large targets. Rescaling by two restores unit domination and loses half the main mass. More precisely let \(A=J_0\theta,\ f=F_\mathbb P/2\). At the target, \(R(f,f)=0,\ 2R(f,A)=R(A,A)\) exactly. This follows by adding the two orientations on each unit pair. For \(0\le f\le\nu\) one always has \(R(f,f)=2R(f,\nu)-R(\nu,\nu)+R(\nu-f,\nu-f)\). The rescaled selector attains the half threshold with no positive margin. Track G's stronger deletion bounds also require its distribution hypotheses. [Track G, Theorem G1c](../wave2_true_prime_rigidity/THEOREMS.md) · [Track Z2, §7](../wave6_1plus1_transference_obstruction/THEOREMS.md)
2. **Primitive conductors on the true spectrum.** For \(\Lambda\) both conductors in every pair at \(q\) divide \(q\). Thus their integer conductors are \(\le q\le Q\), irrespective of the zero heights. Recovering two true primes then requires only explicit power stripping. For the primitive prime-midpoint model the added column has conductor \(d_\chi D\ge D=N/2>Q\). A pole test below \(D\) misses this character; a restriction to input conductors dividing each external \(q\) excludes the added column. This distinguishes the specified model. It does not estimate the signed double-zero sum for \(\Lambda\).

**Pointwise bridge.** For the true \(\Lambda\), write
\[
 R(\Lambda,\Lambda)=M_N+S_{\rm low}-2S_1+E,\qquad
 S_{\rm low}=\sum_{q\le Q}\ \sum_{\substack{d_\chi,d_\psi\mid q}}[Z_\chi,Z_\psi]_q .
\]
The inner sum denotes the character components with their full signed heights and Gauss coefficients as in (3). \(S_1=\sum_q Z_1^\Lambda(q)\); \(E\) includes the pole approximation, Euler and trivial corrections. Let \(L_{\rm pp}=R(\Lambda,\Lambda)-R(\theta,\theta)\). It counts each ordered pair with a proper-power endpoint once, including the midpoint once when applicable. For any budget \(B_N\),
\[
 2S_1-E+L_{\rm pp}\le B_N,\qquad S_{\rm low}> B_N-M_N
 \quad\Longrightarrow\quad R(\theta,\theta)>0
 \quad\Longrightarrow\quad \exists p_1,p_2\text{ prime},\ p_1+p_2=N .
 \tag{12}
\]
The first implication follows by substitution; the second uses nonnegative weights supported at true primes. At fixed \(p\le\sqrt N\) the total weight over its proper powers up to \(N\) is at most \(\log N\), the other endpoint costs at most \(\log N\), and either endpoint may be the power. Hence \(L_{\rm pp}\le2\|w\|_\infty^2\sqrt N\log^2 N\). Track T makes \(S_1=o(N)\) unconditionally, and Track E gives \(E=O_\epsilon(N^{1/2+\epsilon})\). In particular a fixed margin \(S_{\rm low}\ge-(1-\eta)M_N\), \(\eta>0\), uniformly for sufficiently large even \(N\), suffices there since \(\mathfrak S(N)\ge2C_2>0\). Verifying the remaining even integers beginning at \(4=2+2\) gives strong binary Goldbach. The uniform margin is an analytic hypothesis.

The Lean bridge works over a linearly ordered commutative ring, so weights may be real. Its finite blocks collect **complete** signed zero-height sums by their two conductor labels. It proves that restricting to \(\lfloor\sqrt N\rfloor\) preserves every genuinely low-conductor block. It deducts the actual nonprime-pair weight, proves that every nonzero such pair has a proper-power endpoint for Mangoldt-supported data, and concludes the two usual primality predicates. The universal theorem includes the finite-prefix hypothesis. The primitive \(L\)-function explicit formula, Ford bound, prime distribution and moving-target moment theorem are mathematical inputs in the manuscript, not Lean axioms.

## 7. Reproducible checks

The exact Python check covers all 158 tested conductors, comprising every squarefree \(3\bmod4\) integer through 751 plus 1019, 4999 and 9967. It checks 148,142 ordered positions against coefficients of the common log/window product. It separately counts prime pairs and pairs with a proper-power endpoint. Reciprocity and independent local Euler evaluation agree on every tested residue. A finite rational-turn calculation tests 124 induced conductors, including complex characters, and a finite local count checks all three moment factors at eleven primes for each of the two families. The narrow-window certificate stores the two exact sign polynomials.

For the broad window the lab uses \(w(u)=b(4(u-1/2))\), \(\omega(t)\propto b(4(t-3/4))\), \(b(y)=\exp(1-1/(1-y^2))\) for \(|y|<1\), zero outside. The following are real-valued **numerical** reconstructions by the inverse explicit formula. \(R_{\rm unit}=R(J_0\Lambda,J_0\Lambda)\); the positive and negative counts concern \(Z'_2\), with tolerance \(10^{-7}\).

| \(N\) | \(R(\theta,\theta)\) | \(R_{\rm unit}\) | \(\sum Z_2^\Lambda\) | \(\sum Z'_2\) | \(\sum Y\) | positive / negative / near zero |
|---:|---:|---:|---:|---:|---:|:---|
| 30 | 18.85 | 18.85 | 2.49 | −17.61 | −2.96 | 2 / 3 / 0 |
| 206 | 93.68 | 74.46 | 28.67 | −80.03 | −0.43 | 4 / 10 / 0 |
| 822 | 523.78 | 587.73 | −50.92 | −592.41 | 3.85 | 3 / 25 / 0 |
| 2038 | 805.57 | 757.59 | 26.96 | −760.06 | 40.18 | 11 / 33 / 1 |
| 9998 | 3742.17 | 3782.46 | 136.40 | −3776.60 | 168.80 | 29 / 70 / 0 |
| 19934 | 7094.84 | 7160.76 | 346.93 | −7151.59 | −193.03 | 40 / 100 / 1 |

The largest sampled \(|Z'_2(q)|/Q\) is 3.163 to three decimals. This is a finite maximum; (8) is the proved uniform GRH estimate. At \(N=206\) independent physical-space quadrature gives \(-6.1142141\) at \(q=1\) and \(+9.0733200\) at \(q=4\). The per-modulus rows retain \( [P,P], [P,Z], [P,Z'], [Z,Z], [Z,Z'], [Z',Z'], Z_2^F\). The aggregate arithmetic, local and trivial corrections are retained for each of the four pairings. At \(N=19934\), for example, the finite pole sum is \(6440.78\), the combined spectral error is \(-6321.10\), and the local and trivial corrections are \(-116.69,-2.99\). Their sum recovers zero. The JSON also gives a numerical \(M_N\) comparison with a separate Euler-tail bound.

The discrete side uses ordinary zero-padded FFT convolution in \(m+n\) and exact integer Ramanujan sums, including (7). Continuous pairings use the shared Track F Fourier grid at two bandwidths, 640 and 1280. The largest recorded change on doubling the resolution is below \(5.1\cdot10^{-11}\); this is a refinement check, not interval arithmetic. Independent real-space integration also checks the ramified \(D=15,q=3\) case. The maximum error in reconstructing a full arithmetic diagonal is below \(1.2\cdot10^{-10}\). Signed numerical sums are distinct from the integer certificates and from the exact opposite-sign proof in §5. [Python lab](kronecker_antipodal_lab.py) · [Certificate with every modulus](results.json)

From the project root, reproduce the stored certificate and check the standalone package as follows.

```sh
export PATH="$HOME/.elan/bin:$PATH"
systemd-run --user --scope -p MemoryMax=12G env OPENBLAS_NUM_THREADS=1 \
  python3 -B tracks/wave7_1plus1_kronecker_antipodal/kronecker_antipodal_lab.py --verify
cd lean/KroneckerAntipodal1Plus1
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 lake env leanchecker --fresh KroneckerAntipodal1Plus1
```

The script without `--verify` regenerates the JSON. The Lean library has zero external package dependencies. It supplies integer character laws, concrete Legendre/Jacobi residue tables at 7 and 15, a CRT conductor theorem derived from the least inducing modulus, exact convolution identities in any commutative ring, and (12). General Jacobi primitivity is proved in §1; the formal character algebra works for any supplied odd quadratic character and checks the two displayed tables by kernel reduction. The audit rejects unexpected transitive axioms in every package declaration. [Character laws](../../lean/KroneckerAntipodal1Plus1/KroneckerAntipodal1Plus1/Characters.lean) · [CRT and conductors](../../lean/KroneckerAntipodal1Plus1/KroneckerAntipodal1Plus1/Conductors.lean) · [Convolution proofs](../../lean/KroneckerAntipodal1Plus1/KroneckerAntipodal1Plus1/Convolution.lean) · [Two-prime bridge](../../lean/KroneckerAntipodal1Plus1/KroneckerAntipodal1Plus1/Goldbach.lean) · [Axiom audit](../../lean/KroneckerAntipodal1Plus1/VerifyAxioms.lean)
