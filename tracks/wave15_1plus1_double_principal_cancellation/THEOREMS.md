# AI2 · Poisson resummation of the principal projections in the two-prime problem

The physical restriction is \(3N/8<u k<5N/8\). It applies to the product of the Vaughan multiplier \(u=ap_0\) and a free **positive integer** \(k\). On \(3N/8<u<5N/8\) only \(k=1\) survives and the Möbius–Poisson comb contributes \((u/N)\mu(m)\Phi(u/N)\), before the zero-mode subtraction. Below this \(u\)-interval the comb can have multiple nonzero divisor terms. An admissible example at \(N=572\) has \(k=2\), \(m=2\) and a nonzero double-principal contribution on the high band.

On the analytical inputs of AH4, Dirichlet GRH gives
\[
 |R_{\ge}-D_{\ge}|\ll_\varepsilon N^{13/16+\varepsilon},\qquad
 |R_{\ge}-P_{\ge}|\ll_\varepsilon N^{357/512+\varepsilon},\qquad
 \|R_{\ge}-P_{\ge}\|_{\rm rms}\ll_\varepsilon Y^{89/128+\varepsilon}
 \tag{1}
\]
at the canonical cut. In the **pointwise Goldbach margin**, one can keep just the low true spectra and the portion of \(D_{\ge}\) with reduced left modulus \(m\le N^{25/256+\delta}\), for any fixed \(\delta>0\). In the **second moment**, the nonconstant part \(P_{\ge}-D_{\ge}\) only needs its moduli \(m\le N^{1/16+\delta}\). The corresponding range for the double mean also depends on the length of the Möbius factor. The bound at the worst length still has exponent \(153/128\), even after exact resummation. A standalone \(Y^{5/2+\varepsilon}\) second moment for the uncorrected low true levels remains open in this argument.

## 1. Inputs and normalization

Let \(N\ge4\) be even, \(Q=\sqrt N\), and \(w\ge0\) smooth of compact support in \((3/8,5/8)\), with \(w(1/2)>0\). Write \(e(x)=\exp(2\pi i x)\), \(e_m(x)=e(x/m)\), and \(\widehat f(v)=\int f(y)e(-vy)\,dy\). Include the one-element unit group modulo 1, with representative 0. Target RMS is the square root of the mean on \(\mathcal I=[Y,2Y]\cap2\mathbb Z\). We use \(Q\asymp\sqrt Y\) on such a block. All powers admit arbitrarily small epsilon losses.

The supplied physical ledger, its price bounds and the matched stationary/geometric identities are analytical inputs. In their notation \(q=gr\asymp D\), \(Q/\log^4(2N)\ll D\ll Q\), \(q\le Q\), \(r>1\), \(g\le G=N^\rho\), \(d\mid g\), \(t=g/d\), \(u=gb=ap_0\). The coefficient is \(\alpha_u=\sum\mu(a)\log p_0\) over the actual factor dyads, \(a>U,\ p_0>V\) prime. Keep the active lower bound on \(b\), the upper multiplier cut and the smooth modulus weight. The physical free index occurs in the left endpoint \(u z_f\). In particular, a multiplier dyad \(u\asymp X\) by itself does not specify the physical left endpoint. The canonical cuts are \(U=V=\lfloor N^{15/64}\rfloor\), \(\rho=1/256,\ p_*=7/64\), and \(L_*=N^{3/8}\). [AH1 input, §§1 and 6](../wave14_1plus1_retained_level_reduction/THEOREMS.md) · [AH4 input, (1)–(2), (6)–(18)](../wave14_1plus1_true_gamma0_level_reduction/THEOREMS.md)

All inner projections below have outer tag one. Write \(h=l h_1,\ r=lm,\ l=(|h|,r)\), with \(h\ne0\). Write \(\mathcal L\) for a true-level band or tail, and
\[
 U_{\mathcal L}(v)=\sum_{\ell\mid v,\,\ell\in\mathcal L}\mu(\ell).
\]
Identities for all nonzero speeds hold before any artificial truncation of \(h_1\). At \(L\ge N^{p_*+\eta_0}\) with a fixed gap, a slow nonzero speed has no buffered support by AH4 (2), since \(\ell\le |h|d\). The removed terms and the stationary matching errors then cost \(O_J(N^{-J})\) for each fixed \(J\). A cut on \(m\) below is an operation on the geometric coefficients or the explicit arithmetic projection, after matching the true level. No independent trace matching for a discontinuous modulus test is required.

The exact identities in §§2–4 and the small examples are unconditional. Ordinary RH refers only to the nontrivial zeros of \(\zeta\). It suffices for both signed Möbius interval estimates in the left mean. Dirichlet GRH includes ordinary RH and concerns all primitive Dirichlet characters. We use it for the nonprincipal character bounds and for the imported physical moment. The outer \(k_{\rm ret}\ge2\) tail retains AH4's \(127/128+\varepsilon\) pointwise exponent on ordinary RH and \(39/64+\varepsilon\) RMS exponent unconditionally. The symbol \(k\) below denotes a physical lattice integer.

## 2. Exact signed Poisson summation and its support

Fix \(u,g,r\) and the other exterior indices in the double mean. At the continuous right endpoint let
\[
 \Phi(y)=Nw(y)\int_\mathbb R w(1+s-y)\mathcal H(gr/Q,s)\,ds.
\]
For the unspecialized right endpoint use instead \(f_n(y)=w(y)\mathcal H(gr/Q,y+n/N-1)\). Both have the stated support in \(y\). A factor on \(u\) alone stays exterior. The delta kernel and bounded normalization are those of the supplied ledger. [Heath-Brown, *A new form of the circle method, and its application to quadratic forms*](https://doi.org/10.1515/crll.1996.481.149)

For any unit \(h_1\bmod m\), the equation \(db\,a_1=h_1\bmod m\) has one unit solution if \(db\) is a unit and none otherwise. Also
\[
 (h d,r)=l(h_1d,m)=l(d,m).
\]
The true-level selector, the flat subtraction and the right principal numerator sum at fixed \(t,m,N\) are therefore independent of \(h_1\) in the mean. For an arbitrary smooth physical test \(f\) put \(J_k(f)=(u/N)f(uk/N)\) and \(\lambda_1=N/(um)\). Then
\[
\begin{aligned}
 {\cal H}_m(f)
 &=\sum_{\substack{h_1\ne0\\(h_1,m)=1}}\widehat f(\lambda_1 h_1)\\
 &=\sum_{d_0\mid m}\frac{\mu(d_0)}{\lambda_1 d_0}
     \sum_{z\in\mathbb Z} f\!\left(\frac{z}{\lambda_1d_0}\right)
       -{\bf1}_{m=1}\widehat f(0)\\
 &=\sum_{k\ge1}J_k(f)c_m(k)-{\bf1}_{m=1}\widehat f(0).
 \tag{2}
\end{aligned}
\]
Insert the Möbius unit mask and use ordinary Poisson summation on each sublattice. Setting \(b_0=m/d_0,\ k=b_0z\) gives \(c_m(k)=\sum_{b_0\mid(m,k)}b_0\mu(m/b_0)\). Alternatively the full residue \(h_1=a\bmod m\) has periodized value \(\sum_k J_k(f)e_m(-ak)\). Both calculations give the same sign. The smooth Fourier series is absolutely convergent. At \(m=1\) the actual zero Fourier coefficient is removed exactly once, even if there are no physical samples. The truncation to a signed \(h_1\)-dyad would change the transform in (2).

**Support theorem.** The candidate physical indices are precisely the integers in
\[
                        \frac{3N}{8u}<k<\frac{5N}{8u}.                 \tag{3}
\]
The function can have extra zeros inside this interval. When \(3N/8<u<5N/8\), (3) lies inside \((3/5,5/3)\). Thus \(k=1\), and the positive integers \(z,b_0\) must both be one. This proves \(d_0=m\), with its signed factor \(\mu(m)\). The geometric lattice is empty for \(5N/16\le u\le3N/8\) and for \(u\ge5N/8\). It is nonempty for every \(0<u<5N/16\). Indeed, when \(3N<16u<5N\) take \(k=2\). For \(16u\le3N\), take \(k=1+\lfloor 3N/(8u)\rfloor\). The upper endpoint is then strict. This gives all boundary cases. For example \(u=N/4\) has \(k=2\), exactly at the centre of the weight. Checking the dyadic base \(X\) against \(3N/8\) cannot replace testing the actual \(uk\).

The phenomenon persists at a fixed exponent \(\lambda<1/2\). Take large primes \(p\), a prime \(a\in(p,2p)\), \(p_0=p,\ u=ap\), and a prime \(m\asymp p^{1/5}\). Set \(N=2um\) and take a prime \(l\in(Q/(2m),Q/m]\) with \(g=d=t=1\). Such choices for all sufficiently large \(p\) follow from the prime number theorem. Then \(X\asymp N^{10/11}\), \(l\asymp N^{9/22}>N^{3/8}\), \(r=lm\le Q\), and \(k=m\) samples \(1/2\). For large \(p\) the primes \(p,a,l,m\) are distinct, and both multiplier cuts hold. Choose the allowed bump \(\omega\) positive inside its interval and \(w\) maximized at \(1/2\). Here \(r/Q>1/2\) and \(|y+n/N-1|<1/4\) on the two weights, so the subtractive \(\omega\)-term in \(\mathcal H\) is zero, and \(\Phi\) is a positive constant times \(w\) when \(r<Q\). In (3) there are fewer than \(m\) integers for large \(m\). Only \(k=m\) is a multiple of \(m\). Its Ramanujan weight \(m-1\) exceeds the total possible negative weight from the other positions. This gives a nonvanishing individual double-mean row with \(m>1\) on an asymptotically shorter multiplier dyad. It gives no lower bound on the signed tail.

## 3. Divisor selectors, true levels and the two explicit projections

Write \(e=(\ell,d), f=\ell/e,\ l=f n_0,\ j=j_fj_n\) as in AH4 (10). In particular \(j_f\mid f,\ (j_f,m)=1,\ j_n\mid n_0,\ (j_n,fm)=1\). Let \(n'=n_0^{\perp fm}\) denote the largest divisor of \(n_0\) coprime to \(fm\), with all multiplicities. Set \(I_a={\bf1}_{db=a_1^{-1}h_1\bmod m}\). The complete \(j_n\)-sum, apart from the exterior sign of (10), is
\[
 \sum_{\substack{j_n\mid n_0\\(j_n,fm)=1}}\mu(j_n)
  \left({\bf1}_{j_fj_n\mid db}I_a-\frac1{j_fj_n m}\right)
 =
 {\bf1}_{j_f\mid db}\,I_a\,{\bf1}_{(n',\,db/j_f)=1}
     -\frac{\varphi(n')}{j_fm n'}.                                    \tag{4}
\]
The first indicator guards the quotient. The flat term survives even when \(j_f\nmid db\). The two assertions follow by summing \(\mu(j)\) over divisors of a gcd and \(\mu(j)/j\) over divisors of \(n'\).

There is an exact interval formula for the remaining unrestricted \(n_0\) coordinate. At fixed \(f,j_f,e,m\) put \(a_e=e/(e,m)\), and let \(C_I(s)\) count multiples of \(s\) in the actual \(n_0\)-interval \(I\). For example \(C_{[A_0,B_0]}(s)=\lfloor B_0/s\rfloor-\lfloor(A_0-1)/s\rfloor\). With \(B=db/j_f\) when the first term occurs,
\[
 \sum_{\substack{n_0\in I\\e\mid n_0m}}{\bf1}_{(n',B)=1}
  =\sum_{\substack{j\mid B\\(j,fm)=1}}\mu(j) C_I([a_e,j]),\qquad
 \sum_{\substack{n_0\in I\\e\mid n_0m}}\frac{\phi(n')}{n'}
  =\sum_{\substack{j\le\max I\\(j,fm)=1}}\frac{\mu(j)}j C_I([a_e,j]).
 \tag{5}
\]
Both identities follow by exchanging finite sums. Smooth modulus weights replace the count by the same weighted count of multiples. In particular the \(n_0\)-coordinate has a density contribution. Assigning it an independent square-root saving from the Möbius sign on \(i=f/j_f\) counts the same sign twice.

For a compact alternative, sum over all \(j\mid l,\ (j,m)=1\) before choosing \(f\). Put \(I={\bf1}_{(db,r)=1}\) and \(B_r=\phi(r)/r\). In the unaveraged first term the surviving coefficient is \(I\,{\bf1}_{h_1=a_1db\bmod m}\) on unit \(h_1\). The flat term equals \(B_r/\phi(m)\), since
\[
 \frac1m\prod_{\substack{p\mid l\\p\nmid m}}(1-1/p)=\frac{\phi(r)}{r\phi(m)} .
\]
Thus the full left mean is **exactly** \((I-B_r)/\phi(m)\). Its sign can be either positive or negative.

For \(s\in\mathbb Z\), define the lifted right numerator sum
\[
 A_{t,m}(s)=\sum_{\substack{w_0\mid t\\(w_0,m)=1}}
 \frac{\mu(tm/w_0)}{\phi(tm/w_0)}c_{tm/w_0}(s),\qquad
 T_t(s)=\frac{t}{\phi(t)}{\bf1}_{(s,t)=1}.                              \tag{6}
\]
Sorting all lifts \(x=(a_1+c m)/(tm)\) by their reduced denominator gives (6). If \((t,m)>1\), every allowed denominator has a square factor, so that \(A_{t,m}=0\). If \((t,m)=1\), multiplicativity gives
\[
                   A_{t,m}(s)=T_t(s)\frac{\mu(m)c_m(s)}{\phi(m)}.       \tag{7}
\]
Indeed the remaining divisor sum over \(t\) is \(\prod_{p\mid t}(1-c_p(s)/(p-1))=T_t(s)\). Thus nonsquarefree \(m\) also vanish in the right principal part. Since \(u=t db\), \(T_t(N-uk)=T_t(N)\).

At each \(g,d,r,l,m,u\), omit only the common exterior factor
\[
 c_*(N)\mu(d)W_D(gr)\frac{\alpha_u}{u}\,U_{\mathcal L}(l(d,m)).
\]
The lift cancels the original \(t\). With \(J_k=J_k(\Phi)\), the remaining exact contributions to the right and double principal projections are
\[
\begin{aligned}
 {\cal D}_{l,m}&=\frac{I-B_r}{\phi(m)} A_{t,m}(N)\,{\cal H}_m(\Phi),\\
 {\cal P}_{l,m}-{\cal D}_{l,m}
    &=I\sum_k J_k\left[A_{t,m}(N-uk)
                      - A_{t,m}(N)\frac{c_m(k)}{\phi(m)}\right].
 \tag{8}
\end{aligned}
\]
In the first term of the unaveraged selector, sum \(h_1\) in its individual residue class. Its phase \(e_m(-a_1dbk)\) together with \(e(xN)\) is \(e(x(N-uk))\). The numerator average of the phase is \(c_m(k)/\phi(m)\) whenever \(I=1\). The density subtractions cancel in the difference. At \(m=1\) the two zero-mode subtractions also cancel in that difference. Formula (8) retains the \(m=1\) subtraction in the double mean. The reversed comb supplies an extra \(\mu(m)\) at a central single sample, but (7) already has a \(\mu(m)\). Their product contains \(\mu(m)^2\), so an independent Möbius saving over \(m\) does not follow.

**Sum over all reduced moduli.** At fixed \(\ell\mid r\), the condition \(\ell\mid hd\) is \(f\mid l\). Equivalently \(m\mid r/f\). Define
\[
 F_v(N,k;t)=\prod_{\substack{p\mid v\\p\nmid t}}
  \left(1-\frac{c_p(N)c_p(k)}{(p-1)^2}\right),\qquad
 G_v(s;t)=\prod_{\substack{p\mid v\\p\nmid t}}\left(1-\frac{c_p(s)}{p-1}\right).
\]
Expanding the products using (7), the two sums over \(m\mid r/f\) in (8) equal
\[
\begin{aligned}
 D(\ell;r,u)&=(I-B_r)\,T_t(N)
       \left(\sum_k J_k F_{r/f}(N,k;t)-\widehat\Phi(0)\right),\\
 (P-D)(\ell;r,u)&=I\,T_t(N)
        \sum_k J_k\big[G_{r/f}(N-uk;t)-F_{r/f}(N,k;t)\big].
 \tag{9}
\end{aligned}
\]
The exterior weight for (9) is \(c_*\mu(d)W_D(gr)\alpha_u\mu(\ell)/u\). This expression no longer uses \(h_1,n_0,j_n,m\) as summation variables. In particular \(G_v(s;t)=(v'/\phi(v')){\bf1}_{(s,v')=1}\) for \(v'=v^{\perp t}\). Summing all \(\ell\) in (8) leaves exactly \(l=1,\ m=r,\ (d,r)=1\), subject also to the squarefree and coprimality tests in (7). At a high-only cut these opposite low contributions are absent. On \(I=1\) the two local factors agree at \(p\mid Nk\), because \(p\nmid t,\ p\mid r\) then implies \(p\nmid u\). They agree also at 2. Other primes can distinguish the factors. All levels combined annihilate a row at \(l(d,m)>1\), since \(U_{\ge L}(v)=-U_{<L}(v)\) for \(v>1\). This exchanges the two signed sides. It cannot set either side to zero separately. The factor \(\mu(a)\log p_0\), its actual factor dyads and its divisibility and coprimality masks remain in the \(u\)-sum. For example, at \(u=11\cdot13\), retaining both admissible assignments gives \(-\log 143\).

## 4. Small denominators and exact obstructions

For \(m=1\), all right denominators divide \(t=g/d\le G\). The projection \(P-D\) vanishes identically on these rows since \(t\mid u\). Nevertheless their double mean is
\[
 (I-B_r) T_t(N)
 \left(\frac uN\sum_k\Phi(uk/N)-\widehat\Phi(0)\right).
 \tag{10}
\]
At \(t=1\) the target *phase* is constant. The weight, the cuts and the arithmetic coefficients can still depend on \(N\). At odd \(t\) the mean square of \(T_t\) on even targets in a full period is \(t/\phi(t)\). At even \(t\) it vanishes on every even target. In particular the squared averages at \(t=1,3,5,15\) are respectively \(1,3/2,5/4,15/8\). The spacing of the right frequencies supplies no negative power for (10). Conversely \(m=1\) is rapidly small on multiplier dyads \(X<N^{1-\eta_0}\), for any fixed gap, by integration by parts in its original nonzero Fourier modes.

Here are four exact rows, normalized by removing the common scalar, but **including** the signed level weight for \(\ell\ge N^{3/8}\). In the finite test take \(\Phi=w_0\) with \(w_0(y)=[(8y-3)(5-8y)]^2\) inside the physical interval and zero elsewhere. Thus \(w_0(1/2)=1\) and \(\widehat w_0(0)=2/15\). The polynomial test has an absolutely convergent Fourier series. The numerical witnesses are also realizable with an admissible smooth compact test. Take a smooth flat-topped bump of height 1 centred at \(1/2\) with integral greater than \(2/15\) inside the window, then contract horizontally about its centre to integral \(2/15\). The indicated samples and the zero mode agree exactly. A smooth maximized bump gives nonvanishing at all four rows, since the indicated critical \(r/Q>1/2\) makes \(\Phi\) proportional to the physical \(w\) there. Every row has \(g=d=t=1,\ u=ap_0\) with a genuine prime \(p_0\).

| \(N\) | \(a,p_0\) | \(l,m\) | Physical indices | Signed \(D\) | Signed \(P-D\) |
|---:|---:|---:|---:|---:|---:|
| 572 | 11, 13 | 11, 2 | 2 | \(-5/44\) | 0 |
| 836 | 11, 19 | 13, 2 | 2 | \(7/52\) | 0 |
| 20806 | 101, 103 | 47, 3 | 1 | \(49/1128\) | \(-3/8\) |
| 20806 | 101, 103 | 139, 1 | 1 | \(-11/4170\) | 0 |

In the first row \(r=22,\ I=0,\ c_2(2)=1,\ A_{1,2}(572)=-1\). Both \((d_0,z)=(1,1),(2,2)\) contribute. Here \(g=1\) is an opened candidate divisor as in AH4. The second row has the same physical alias with the actual \((u,q)=1\). In the third row \(r=141,\ I=1,\ c_3(N)=c_3(N-u)=-1\) and the deviation inside the square brackets of (8) is \(3/4\). These examples refute an exact vanishing assertion for \(m>1\). They do not establish the order of any complete asymptotic sum.

## 5. Character bounds after restoring the signed modes

Write \(a\asymp A,\ p_0\asymp B,\ X\asymp AB,\ H_0=\max(1,X/Q)\). Use \(l\asymp T,\ m\asymp M_0\asymp D/(gT),\ f\asymp F=L/e\), and introduce the effective signed-mode length
\[
                       J=M_0 X/N.
\]
The analyzed range is \(T\gg F,\ T\ll N^\eta H_0/g\). When \(J<N^{-\eta}\) the whole punctured transform is rapid after sufficiently many integrations by parts. In the remaining boxes \(J\gg N^{-\eta},\ X\gg QN^{-\eta}\). Comparisons involving \(D/Q\) cost at most logarithms. The counting below is for a signed **interval** of true levels, or a dyadic piece of the moving tail. Arbitrary subsets of levels do not have its signed Möbius estimate.

**The mean signed modes.** For \(K_0=N/u\), expanding each gcd by divisors of \(m\) having a positive multiple up to \(C K_0\) gives \(\sum_{1\le k\le C K_0}(m,k)\le C K_0\tau(m)\). Thus (2), including its puncture, gives \(O(N^\varepsilon)\) for \(f_n\), and \(O(N^{1+\varepsilon})\) for \(\Phi\). The same estimates hold for a fixed number of scaled derivatives in the smooth external coordinates. The derivative of \(f(uk/N)\) introduces \(uk/N\) on a fixed compact set. One can hold \(m\) fixed in the arithmetic factor \(c_m(k)\). This removes the old factor \(O(H/T)\) from the mean, without assuming \(k=1\).

**Nonconstant signed modes.** On a nonprincipal character of \((\mathbb Z/m)^\times\) the dependence on \(h_1\) in (9) of AH4 is a character \(\chi(h_1)\) or its conjugate. It follows directly by Fourier expansion of \({\bf1}_{a_1 db=h_1\pmod m}\) on the units. The flat term is constant. For either sign and a smooth rapidly decreasing Fourier test \(W\),
\[
       \sum_{h\ge1}\chi(h)W(\pm h/J)
                  \ll_{\varepsilon,W} N^\varepsilon J^{1/2},
                      \qquad \chi\ne\chi_0,\quad\text{Dirichlet GRH}.       \tag{11}
\]
Use Mellin inversion on \(\Re s>1\) and move to \(1/2+\eta\). The Mellin integral for a smooth test nonzero at 0 is regular on \(\Re s>0\), with rapid vertical decay on fixed positive lines. There is no pole from a nonprincipal \(L(s,\chi)\). GRH gives the Lindelöf bound there, uniformly at polynomial conductor and polynomial twist height. The Euler factors of an induced character cost \(N^{o(1)}\). These statements also apply to smooth derivatives of the separated tests. A signed conjugate character or a parity sign changes none of the bounds. This is a square-root estimate in \(J\). The unconditional principal resummation in (2) has a different proof. [Chandee, *Explicit Upper Bounds for L-functions on the critical line*](https://arxiv.org/abs/0906.4177) · [Simonič, *Estimates for L-functions in the Critical Strip Under GRH*](https://link.springer.com/article/10.1007/s00009-023-02289-2)

There is an elementary alternative for the aggregate bound actually used in (12). With compact coordinates separated and one signed Schwartz test \(W\), character orthogonality gives
\[
 \frac1{\phi(m)}\sum_{\chi\bmod m}\left|\sum_{h\ne0}\chi(h) W(h/J)\right|^2
 =\sum_{a(m)^*}\left|\sum_{h\equiv a(m),\,h\ne0}W(h/J)\right|^2
 \ll J(1+J/m)\ll J .                                                   \tag{11a}
\]
Indeed the absolute mass in a residue class is \(O(1+J/m)\), the total nonzero mass is \(O(J)\) by rapid decay, and \(J/m\asymp X/N\ll1\). The same argument works on signed subintervals. The nonprincipal multiplier coefficient below is bounded **uniformly** in \(\chi\), so its product with the signed-mode transform can use this normalized second moment. To keep the test common in this alternative, take compact Fourier expansions in \(u/X,gr/D,n/Y,N/Y\) at fixed \(m\) with \(h/J\) as a parameter. Scaled derivatives have rapid decay in \(h/J\), and their coefficient majorants are summable in the expansion frequencies. Thus the square-root gain in the mode coordinate alone requires no zero hypothesis. Dirichlet GRH still enters the two nonprincipal multiplier factors and the right endpoint.

For the coefficient calculation, at one \(l,j,m\), put \(j_*=j/(j,d)\). For the first summand \(g j_*\mid ap_0\). Write \(c=(a,g j_*)\). On nonzero Möbius support the free \(a/c\) is coprime to \(g j_*\) and \(g j_*/c\) is either 1 or the prime \(p_0\). For a nonprincipal character the two free intervals cost \(N^\varepsilon\sqrt{A/c}\) and \(N^\varepsilon\sqrt B\). In the second case the prime is fixed and \(Bc/(g j_*)\asymp1\). Equivalently the combined numerator cost in either case is \(N^\varepsilon\sqrt{X/(g j_*)}\) (in the free-prime case \(c=g j_*\)). Divide by \(X\) and use multiplicative Parseval normalized by \(1/\phi(m)\). This gives an \(\ell^2(a_1)\) bound \(N^\varepsilon/\sqrt{g j_* X}\), before the mode sum. For the mean the principal free prime is counted with its full length. The signed Möbius \(a\)-interval gives \(N^\varepsilon/(m\sqrt{g j_* A})\), also for the flat term with its factor \(1/j\). This last scalar uses only ordinary RH. The nonprincipal prime interval uses the Dirichlet-GRH explicit formula after subtracting the proper prime powers. [Ernvall-Hytönen and Palojärvi, character explicit formula](https://arxiv.org/abs/2003.01925)

The exact \(j_n\)-formula is useful for evaluating the result. For estimating it, retain the independent Möbius variable \(i=f/j_f\). For \(j_f\asymp J_f\) there are \(O_\varepsilon(N^\varepsilon(T/F)J_f)\) choices of \(n_0,j_n,j_f\). The \(i\)-sum, restricted by \((i,dj_fj_n)=1\), costs \(N^\varepsilon\sqrt{F/J_f}\) on ordinary RH. Since \(j_f\mid j_*\), the remaining factor \(\sqrt{J_f/j_*}\) is bounded. Combining the result with (2) or (11) gives, per \(g,d,e,T\),
\[
 \|C^\perp\|_{\ell^2(m,a_1)}
       \ll_\varepsilon N^\varepsilon T\sqrt J
                   \sqrt{\frac{M_0}{g X F}}
       \ll_\varepsilon \frac{N^\varepsilon}{g^{3/2}\sqrt F},\qquad
 \sup_m |C^\parallel_m|
       \ll_\varepsilon \frac{N^\varepsilon T}{M_0\sqrt{g A F}}.          \tag{12}
\]
The first inequality in (12) for \(C^\perp\) uses Dirichlet GRH. The mean inequality uses ordinary RH. The second nonconstant inequality follows from \(M_0T\asymp D/g\) and \(D\ll\sqrt N\). The coefficients here are **before** the right prime endpoint, with left tests of size \(N^\varepsilon\). The continuous right integration supplies the single factor \(N\) in the double mean.

For simultaneous use of the estimates, freeze \(A,B,X,T,M_0,L,J_f\) on a comparable target block. For (11), Mellin-invert the positive argument of the Fourier test \(\widehat f(\pm Nh/(um))\). This produces separate powers of \(h,u,m,N\). Dependence on \(gr/Q=g i j_f n_0m/Q\) separates through the compact modulus test. Thus the character estimates for \(h,a,p_0\) and the coprime \(i\)-sum act on independent variables. For the mean use (2) first. At fixed \(m\) its scaled-derivative bounds justify compact separation in \(u/X,gr/D,N/Y,n/Y\) with integrable majorants uniform in \(m\). To apply the right endpoint and dual target bounds, separate the right test into common smooth functions of \(n/Y\), retaining sufficiently many derivatives in the other variables. The factor on \(N/Y\) has bounded supremum. For the sharp product and true-level cuts, use the supplied half-integer Perron separation at polynomial height. The extra twists in \(i,a,p_0\) have the same interval estimates. The true level at fixed \(h_1\)-class has no moving \(h_1\) cutoff in (2) or (11). These steps also work with \(f_n\) before subtracting its continuous right principal projection. They justify using the same resummed left coefficient against \(E_x=S(-x)-D_x\).

Let \(b_M=\log_N M_0\) (distinct from \(b=u/g\)), \(\lambda=\log_N H_0,\ \alpha=\log_N A,\ z=\log_N L\). Up to arbitrarily small buffers,
\[
 0\le z\le\lambda\le1/2,\quad \alpha+\beta=1/2+\lambda,\quad
 \alpha,\beta\ge v,\quad 1/2-\lambda\le b_M\le1/2-z .
 \tag{13}
\]
The last upper bound uses \(e\le g\), and \(q_x\le t m\le Q/\ell\) also holds. Write \(s=\min(\rho,\lambda-z)\). The following are **upper exponents** after summing in \(g,d,e\), with the reduced modulus dyad retained.

| Pairing or projection | Pointwise exponent | Normalized RMS exponent |
|---|---:|---:|
| \(C^\perp S\) | \(1-z/2\) | split into the next two rows |
| \(P-D=C^\perp D_x\) | \(1-z/2\) | \(1-b_M-z/2\) |
| \(C^\perp E_x\) | \(5/4-2z\) | \(3/4-z\) |
| \(C^\parallel E_x\) | \(1+s/2-(\alpha+z)/2\) | \(1-b_M-(\alpha+z)/2\) |
| \(D\) | \(3/2-2b_M-(\alpha+z)/2\) | \(3/2-2b_M-(\alpha+z)/2\) |

For the first line, the unlifted progression large sieve costs \(N^{1+\varepsilon}\) times the first norm in (12). For \(D_x\) at one target, \(\sum_{c(t)}q_x^{-1}\ll N^\varepsilon/m\) per unit \(a_1\bmod m\), giving the same pairing cost. The lifted target sieve for \(D_x\) costs \(Y^{1+\varepsilon}\sqrt t/M_0\) times that norm. For \(E_x\), the Dirichlet-GRH supremum at denominator \(q_x\) is \(Y^{1/2+\varepsilon}\sqrt{q_x}\). Its squared norm over primitive numerators there is \(O_\varepsilon(Y^{1+\varepsilon}q_x)\). The nonconstant vector therefore has multipliers \(Y^{1/2+\varepsilon}(tM_0)^{3/2}\) pointwise and \(Y^{1/2+\varepsilon}t\sqrt{M_0}\) in RMS. The mean vector against \(E_x\) has multipliers \(Y^{1/2+\varepsilon}t M_0^2\) and \(Y^{1/2+\varepsilon}\sqrt t M_0\) on its supremum. These are the AH4 endpoint estimates on the new coefficient. Distinct fractions have spacing \(\gg Y^{-1}\), since \(tm\le Q\). Repetitions after lifting at fixed \(g,d\) cost at most a divisor factor. No orthogonality on the even interval is needed. [Montgomery and Vaughan, *The large sieve*](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED)

For \(D\) apply (6) and \(|c_q(N)|\le(q,N)\). For each \(w_0\mid t\), the sum of absolute divisor majorants over \(m\asymp M_0\) is \(O_\varepsilon(N^\varepsilon)\), since \(\sum_{m\asymp M_0}(m,N)/m\ll\tau(N)\). Multiply the mean supremum in (12) by \(N^{1+\varepsilon}\). At a dyadic \(g\) the number of \(g\)'s costs \(O(g)\), and \(e,d\) have only divisor multiplicity. Substituting \(T\asymp D/(gM_0),\ F=L/e\) gives \(N^{3/2+\varepsilon}\sqrt{e/g}/(M_0^2\sqrt{A L})\). This proves the last line pointwise and hence in RMS. For \(C^\parallel E_x\) pointwise the corresponding extra factor is \(\sqrt{ge}/d\). It is at most \(\sqrt G\) and at most \(\sqrt{H_0/L}\) up to buffers, by \(g/e\ll H_0/L,\ d\ge e\). The other substitutions are recorded without dropped \(g\)-costs in **AI2.Regions.rows**. This accounting includes \(m=1\), where the nonconstant vector is identically zero.

**Free log-prime sum in the double mean.** There is a further explicit separation in \(u=ap_0\). Open the left mean as in (9) of AH4 and use \(M_*=g j_*\) in its first term, \(M_*=g\) in its flat term. In the sector \(c=(a,M_*)=M_*\) retain the same signed \(a\)-sum, all exterior signs, real weights and cuts, and replace the free prime measure \(\sum_p\log p\,\delta_p\) by \(dy\) on the same prime interval. Finite excluded primes have zero continuous measure. Assign zero main term to \(M_*/c=p_0\). Call the resulting explicit integral \(\Pi\). When a sharp product boundary is separated, use the same half-integer representative on the integral side. For example the mode factor integrated over a sharp free interval in \(u=ay\), after taking out \(1/a\), is exactly
\[
 \int_{u_-}^{u_+}{\cal H}_m(\Phi;u)\frac{du}{u}
   =\sum_{k\ge1}\frac{c_m(k)}{k}
       \int_{ku_-/N}^{ku_+/N}\Phi(v)\,dv
      -{\bf1}_{m=1}\widehat\Phi(0)\log(u_+/u_-).
 \tag{12a}
\]
A smooth factor \(W(u)\) inserts \(W(Nv/k)\) inside the first integral and \(W(u)\) inside the zero-mode integral. This identity is the change of variables \(v=uk/N\).

On ordinary RH the difference of the discrete free prime and its integral on a \(B\)-dyad is \(O_\varepsilon(N^\varepsilon\sqrt B)\) for each separated polynomial-height multiplicative twist. To see the uniformity, use truncated Perron for the twisted \(-\zeta'/\zeta\) series, subtract the shifted pole, and move to \(\Re s=1/2+\eta\). The pole contributes the integral with that same twist. Removing proper powers costs \(O(\sqrt B\log^2 N)\). The finitely many primes dividing the prescribed modulus cost \(N^\varepsilon\). The free Möbius interval is independently \(O_\varepsilon(N^\varepsilon\sqrt{A/c})\). For a forced prime the entire discrete summand has the corresponding bound \(\sqrt{X/M_*}\) before normalization, since \(p_0=M_*/c\asymp B\). The separated integral permits the same sharp tests: an interval of width inverse-polynomial around a half-integer boundary in \(ay\) has inverse-polynomial continuous mass after choosing adequate Perron height. Thus the left-mean **error** in (12) gains the replacement \(A\mapsto X\). The mean itself still has its principal free-prime integral. In particular
\[
 |D-\Pi|\ll_\varepsilon
   \frac{N^{3/2+\varepsilon}}{M_0^2\sqrt{X L}}
       \quad\text{on ordinary RH}.                                      \tag{12b}
\]
The same bound holds in RMS by the pointwise estimate. Its exponent is at most \(1-b_M-z/2\) on (13). At the canonical cut one can also replace \(D_{\ge}\) by \(\Pi_{\ge}\) for the \(13/16+\varepsilon\) pointwise remainder under Dirichlet GRH. In the RMS problem, \(D-\Pi\) outside \(m\le N^{1/16+\delta}\) is already priced below \(3/4\). Formula (12a) leaves the signed free-prime integral, including the logarithmic subtraction at \(m=1\). There is no identity setting that integral to zero. The physical Goldbach convolution and its multiplier-prime selector enter exactly as in §1.


## 6. Power diagrams and the corrected low spectrum

Put \(D_b=3/2-2b_M-(\alpha+z)/2\). Under Dirichlet GRH the preceding row estimates give
\[
 E_b=\max(1-z/2,D_b),\qquad
 B_b=\max(1-b_M-z/2,D_b,3/4-z).                                      \tag{14}
\]
Here \(\alpha\ge v>\rho\). For the pointwise estimate use the full \(C^\perp S\) pairing before lifting. In the RMS estimate \(C^\parallel E_x\) is covered by the other rows. For \(z>0\), the pointwise residual of this envelope is exactly \(4b_M\le 1-\alpha-z\). The moment residual is \(b_M\le1/4-z/2\) **or** \(4b_M\le3/2-\alpha-z\). Equality does not give a strict saving after the epsilon loss.

Eliminating \(b_M\) takes its smallest admissible value \(1/2-\lambda\). The resulting exponents are
\[
\begin{aligned}
 E^{\rm new}&=\max\{1-z/2,\ 1/2+2\lambda-(\alpha+z)/2\},\\
 B^{\rm new}&=\max\{1/2+\lambda-z/2,\ 1/2+2\lambda-(\alpha+z)/2,\ 3/4-z\}.
 \tag{15}
\end{aligned}
\]
The strict pointwise test is \(z>0,\ \alpha+z>4\lambda-1\). The strict RMS test is \(z>0,\ z>2\lambda-1/2,\ \alpha+z>4\lambda-1/2\). Both improve or equal AH4 (19) on (13). For example, at \((\lambda,\alpha,z)=(1/4,1/2,1/16)\), the full nonzero-speed pointwise price falls below one to \(31/32\). At cuts meeting the slow range one must still subtract its separate price from AH4. For \(z\ge3/8\), projecting out \(m\) leaves **exactly the old residual sets**. The improvement there occurs inside these sets when \(m\) is resolved. At \((1/2,15/64,3/8,b_M=1/8)\), both new prices are \(121/128\), giving a pointwise saving. The unresolved \(b_M=0\) face at those same lengths has price \(153/128\) in both norms. A bounded \(m>1\) is also on the exponent face \(b_M=0\).

![Resolved pointwise and target RMS regions at the longest length and canonical level cut](power_regions.png)

The figure fixes \(\lambda=1/2,\ z=3/8\). The solid line gives equality in the double-mean test. The dashed line applies the former \(H/T\) mean estimate while retaining the same modulus coordinate. The vertical dotted line gives equality for the nonconstant RMS term. Strict saving requires a fixed gap when summing dyads.

For \(0\le z_*\le1/2\), the maximum of either projected price over \(z\ge z_*\) in the closed exponent diagram is
\[
                              3/2-(v+z_*)/2.                            \tag{16}
\]
Indeed the three entries are each bounded by this value and \((\lambda,\alpha,z)=(1/2,v,z_*)\) attains it. This equality certifies the maximum of the specified upper envelope. The size of the actual arithmetic contribution remains undetermined there. The closed diagram ignores constant endpoint ratios. A literal cutoff \(L=Q\) may contain fewer integer moduli. At one fixed \(\ell\asymp L\) the independent \(i\)-interval is absent and \(j_f\) has only divisor multiplicity. The local saving compared with (12) is \(F^{-1/2}\). For fixed \(\ell\), summation on \(e\mid \ell,\ e\mid g\) gains \(1/e\) in the dyadic \(g\)-count. Together these give at least \(L^{-1/2}\) on every row before taking a maximum. The corresponding \(E_b-z/2,B_b-z/2\) are valid singleton bounds.

**Consequences at the canonical cut.** Sum fixed dyadic intervals intersected with the actual moving cutoff. The number of dyads is polylogarithmic, and all moving cutoffs may be buffered as in §5. The table gives (1), since the uniform bounds for \(C^\parallel E_x\) are \(357/512\) and \(89/128\), while \(C^\perp E_x\) has prices \(1/2\) and \(3/8\). For \(P-D\) the uniform prices are \(13/16\) pointwise and \(13/16\) RMS. The denominator-resolved RMS price improves to \(1-b_M-z/2\). Above \(m>N^{1/16+\delta}\) it is at most \(3/4-\delta\) up to epsilon. The signed double mean costs \(N^{1-2\delta+\varepsilon}\) on \(m>N^{25/256+\delta}\). These statements give the following two distinct reductions.

* For a pointwise margin, take \(\widetilde D=D_{\ge,\,m\le N^{25/256+\delta}}\). Then
  \[
  |R_{\ge}-\widetilde D|\ll_{\varepsilon,\delta}
      N^{13/16+\varepsilon}+N^{1-2\delta+\varepsilon}.                  \tag{17}
  \]
  Every retained lifted denominator divides \(tm\) and is \(\le N^{26/256+\delta}\), as well as \(\le Q/L_*\). For \(0<\delta<3/128\) the new exponent is strictly below \(1/8\).

* For a second moment, retain \(D^{\rm mom}\) on \(4b_M\le3/2-\alpha-z+4\delta\) and \(\Delta^{\rm mom}=(P-D)\) on \(b_M\le1/4-z/2+\delta\). All these are explicit arithmetic terms of (8). The omitted projected terms have RMS \(O_\varepsilon(Y^{3/4-\delta+\varepsilon}+Y^{3/4-2\delta+\varepsilon})\). The nonconstant part retained here has \(q_x\le N^{17/256+\delta}\). At the shortest Möbius length \(\alpha=15/64,\ z=3/8\), the double-mean cutoff is \(57/256+\delta\) in \(b_M\), exceeding the available \(1/8\). Thus at those lengths this particular RMS estimate keeps the entire double mean. On the supplied all-tag-one moment,
  \[
   \sum_{N\in\mathcal I}
     |R_{\rm low}(N)+D^{\rm mom}(N)+\Delta^{\rm mom}(N)|^2
          \ll_{\varepsilon,\delta}Y^{5/2+\varepsilon}.                  \tag{18}
  \]
  The same argument applies to \(R_{\rm low}+P_{\ge}\). A norm bound for \(P_{\ge}\) at the required threshold is missing. In fact \(R_1=R_{\rm low}+P_{\ge}+(R_{\ge}-P_{\ge})\) shows that the *standalone* \(Y^{5/2+\varepsilon}\) moment for \(R_{\rm low}\) is equivalent, at this precision, to the same upper moment for \(P_{\ge}\). An \(O_\varepsilon(Y^{3/4+\varepsilon})\) RMS bound would suffice. A little-oh estimate would give a stronger conclusion. With \(m=1,\ t=1\), the target Gram column of the phase has every entry 1 and squared norm \(|\mathcal I|\). With \(m=3\) the nonconstant row in §4 is nonzero. Neither the short denominator list nor the complement identity supplies the missing estimate. Equations (10) and (16) identify a limitation of the bounds and do not disprove the standalone moment conjecture.

## 7. Reduction to a margin for two genuine primes

Use the supplied von Mangoldt convolution and its genuine two-prime end condition,
\[
 R_\Lambda(N)=\sum_{s+n=N}\Lambda(s)\Lambda(n)w(s/N)w(n/N),\qquad
 M(N)=2C_2 I_wN\prod_{\substack{p\mid N\\p>2}}\frac{p-1}{p-2}
       \ \ge c_w N>0 .
\]
Here \(I_w=\int w(y)w(1-y)\,dy>0\), \(C_2=\prod_{p>2}(1-(p-1)^{-2})\), and \(c_w=2C_2I_w\). Under Dirichlet GRH the common rows and outer retained tail give \(R_\Lambda=M+R_1+o(M)\). The matched identity is \(R_1=R_{\rm low}+R_{\ge}\), including both cuspidal and Eisenstein contributions. Fix \(0<\kappa<1\) and a positive fixed \(\delta\) as in (17). A sufficient condition at every sufficiently large even \(N\) is
\[
                  R_{\rm low}(N)+\widetilde D(N)\ge -(1-\kappa)M(N).
                  \tag{19}
\]
Indeed (17), with the epsilon loss smaller than the saving, gives \(R_\Lambda\ge(\kappa-o(1))M\). All pairs containing a proper prime power at either endpoint have total weight at most
\[
             C_{\rm end}=2\|w\|_\infty^2\lfloor\sqrt N\rfloor\log^2 N .
\]
For each prime base \(p\le\sqrt N\), its powers with exponent at least two have combined log weight at most \(\log N\). Each partner is fixed and costs at most \(\log N\). Sum both orientations. Strict excess over \(C_{\rm end}\) forces \(N=p_1+p_2\) with \(p_1,p_2\ge2\) prime.

The all-even implication has an effective interface. Supply checked prime pairs for all even \(4\le N\le N_0\). Above \(N_0\), supply the signed margin (19), a lower allowance for the common rows and outer prefix, and an allowance for \(R_{\ge}-\widetilde D\). Require the sum of these allowances and \(C_{\rm end}\) to be strictly less than \(\kappa M\) at each such target. The finite/large split proves the assertion for every even \(N\ge4\). Neither the asymptotic estimates nor the finite experiment establishes the required overlap or the all-target margin.

For the exception count, let \(\eta=(1-\kappa)c_w/2>0\). Failure of (19) at a sufficiently large target implies \(R_1<-\eta Y\), by the pointwise bound on \(R_{\ge}-\widetilde D\). All sufficiently large even targets without a genuine pair fail (19). The supplied all-tag-one moment \(\sum_{\mathcal I}|R_1|^2\ll_\varepsilon Y^{5/2+\varepsilon}\) gives
\[
 \#\{N\in\mathcal I:\ \nexists\ p_1,p_2\ge2\text{ prime with }p_1+p_2=N\}
              \ll_{w,\kappa,\varepsilon} Y^{1/2+\varepsilon}
              \quad\text{under Dirichlet GRH}.                         \tag{20}
\]
Summing dyadic blocks gives the same exponent up to a height. This proof uses a linear failure threshold and the norm of the actual \(R_1\). It does not presuppose a standalone low-level moment or an RMS bound for the pointwise remainder in (17).

## 8. Formal and experimental checks

The standalone Lean package proves the finite Fourier/comb inversion with its zero-mode correction, the complete lattice-support alternative, the single-divisor theorem, the gcd independence, the numerator count, (4) after clearing its positive denominators, the all-\(j\) density and the complement identity. The finite frequency model takes the actual weighted physical samples as data. It proves (8)'s centered contraction for a primitive cyclic additive phase and evaluates its double mean. For \(m=1\) the package derives \(\phi(t)A_{t,1}(N)=t{\bf1}_{(N,t)=1}\) by Fourier inversion of the unit indicator and proves that its centered contraction vanishes. The full local Euler product in (9) is derived in §3 and independently tested in the exact lab. The imported AH4 finite ledger and arithmetic are local source modules. [Poisson and support](../../lean/DoublePrincipalLowLevel1Plus1/DoublePrincipalLowLevel1Plus1/Poisson.lean) · [Divisor selectors](../../lean/DoublePrincipalLowLevel1Plus1/DoublePrincipalLowLevel1Plus1/Selectors.lean) · [Double mean](../../lean/DoublePrincipalLowLevel1Plus1/DoublePrincipalLowLevel1Plus1/Mean.lean) · [Right endpoint](../../lean/DoublePrincipalLowLevel1Plus1/DoublePrincipalLowLevel1Plus1/Endpoint.lean)

The rational certificates prove the seven local-to-global inequalities in §5, (14)–(16), the strict residual tests, the canonical cutoffs and the worst corner. The energy theorem gives a two-way transfer. Given independent Gram bounds for \(R_1\) and \(R_{\ge}-P_{\ge}\), a further Gram bound for \(P_{\ge}\) proves the standalone low-level bound. Conversely a bound for \(R_{\rm low}\) gives one for \(P_{\ge}\). The all-even implication uses the signed spectral ledger, the explicit resummed correction and proper-power stripping. The exception theorem counts targets missing **two primes** via an independent frame for the matched \(R_1\). The continuous Poisson identity, large-sieve estimates, GRH character bounds and infinite trace matching are analytical steps, outside the Lean kernel. No effective all-target reserve is asserted. [Power certificates](../../lean/DoublePrincipalLowLevel1Plus1/DoublePrincipalLowLevel1Plus1/Regions.lean) · [Energy, genuine pairs and missing targets](../../lean/DoublePrincipalLowLevel1Plus1/DoublePrincipalLowLevel1Plus1/Goldbach.lean)

The exact Python lab uses integers, rational arithmetic and reduction modulo cyclotomic polynomials. Among 35,672 support comparisons, 8,750 have the central singleton and 9,623 have nonzero comb mass below the central window. It checks 25,728 closed selectors, 10,008 level complements, 72 pairs of interval counts, 7,454 unit counts and 2,160 lifted endpoint sums. The free-prime change of variables was checked on 108 rational intervals by exact quartic quadrature. The four counterexamples in §4 are recorded with their actual level signs. The lab also verifies ordinary two-prime representations for the 511 even targets from 4 to 1,024. This last finite check is independent of the spectral experiment.

The target test covers all 31 even integers in \([60,120]\), with nine fixed \((a,p_0,g,d,r)\) tuples, \(p_0=5\), \(u=ap_0\). Remove the common \(\log5\) and use the amplitude \(Nw_0\) and the exterior \(\mu(a)\mu(d)/u\). At each \(h\bmod r\) the direct construction enumerates unit \(v\bmod r\), with weight \({\bf1}_{v=db\bmod r}-1/r\) from completion of the speed variable, forms its actual reduced numerator vector, and evaluates both that vector and its unit mean in the cyclotomic field. The zero residue contains a whole period class of \(h\). The construction subtracts the true zero Fourier mode separately. At the cut \(\ell=4\), all 558 low/high tuple projections agree with two independent evaluations using (8) and (9). All four target arrays \(D_<,(P-D)_<,D_\ge,(P-D)_\ge\) have positive energy. The direct energy of their sum agrees exactly with the sum of all entries of their Gram matrix, including nonzero signed cross terms. This finite arithmetic test does not evaluate the infinite stationary spectrum. [Exact lab](double_principal_lab.py) · [Recorded results and Gram matrix](results.json)

The package uses Lean 4.36.0 with an empty Lake dependency list. The transitive audit covered 36 source modules, 1,589 declarations and 1,065 theorems. Each depended only on the allowed kernel principles **propext**, **Classical.choice** and **Quot.sound**, or a subset thereof. The build, transitive audit, fresh independent kernel check and exact lab comparison all exited successfully. [Axiom audit](../../lean/DoublePrincipalLowLevel1Plus1/VerifyAxioms.lean) · [Manifest](../../lean/DoublePrincipalLowLevel1Plus1/lake-manifest.json)

From the workspace root the checks are reproducible with

~~~sh
scope=(systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1)
"${scope[@]}" python3 -B tracks/wave15_1plus1_double_principal_cancellation/double_principal_lab.py --verify
cd lean/DoublePrincipalLowLevel1Plus1
"${scope[@]}" lake build
"${scope[@]}" lake env lean VerifyAxioms.lean
"${scope[@]}" lake env leanchecker --fresh DoublePrincipalLowLevel1Plus1
~~~

The exact verifier uses only the Python standard library. The optional **--figure** mode renders the power diagram with Matplotlib.




