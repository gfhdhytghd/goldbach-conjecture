# AE1. Conductor weights in the binary Goldbach exceptional set

Write \(E_{\mathbb P}(Z)\) for the number of even \(4\le n\le Z\) without a representation \(n=p_1+p_2\) by two primes. Both primes are at least 2 and they may coincide.

**Theorem AE1.1.** For every rational \(\epsilon>0\) there are computable \(C_\epsilon,Z_\epsilon\) such that
\[
 E_{\mathbb P}(Z)\le C_\epsilon Z^{12/13+\epsilon}\quad(Z\ge Z_\epsilon).
\]
In particular \(E_{\mathbb P}(Z)\ll_{\rm eff} Z^{231/250}\), with \(231/250=0.924\). This implies the requested \(25/27+\epsilon\) and the fixed exponent \(463/500=0.926\). For real \(\epsilon>0\) one may use any smaller positive rational slack. The effective conclusion is the analytic deduction below. The Lean package proves the finite arithmetic, rational schedule and transfer from analytic block estimates. A numerical value for \(Z_\epsilon\) has not been calculated.

The improvement over \(16/17+\epsilon\) comes from using both factors of \([r,d]/(r,d)\). One factor pays for counting conductors \(d\) above the exceptional conductor \(r\). The other pays for inducing the two characters to their common modulus. The quadratic regular term needs only the square root of the real-zero margin. [AC3, §§2–5](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

## 1. The absolute singular series, prime by prime

Let \(\chi,\psi\) be primitive of conductors \(r,d\), allowing the conductor-one character. Set \(g=(r,d),\ a=r/g,\ b=d/g,\ m=ab,\ \ell=[r,d]=gm\). Let \(c\) be the primitive conductor of their product on the units modulo \(\ell\). In this section \(n\) is positive and even. For \(\ell\mid q\) use the induced characters and set
\[
 C_q(n)=\frac{\tau_q(\bar\chi)\tau_q(\bar\psi)G_q(\chi\psi;-n)}
                    {\varphi(q)^2},\qquad
 G_q(\xi;k)=\sum_{x\bmod q}^{*}\xi(x)e(kx/q),\quad \tau_q(\xi)=G_q(\xi;1).
\]
Write \(\mathfrak S(n)=\prod_p S_p(n)\) for the usual signed binary singular series. Its local factor is \(p/(p-1)\) for \(p\mid n\) and \(p(p-2)/(p-1)^2\) for \(p\nmid n\).

**Conductor lemma.** \(m\mid c\mid\ell\). At each prime the kernels of reduction on units to levels \(0,1,\ldots,v_p(\ell)\) are nested. The product is trivial on the kernel at the larger conductor level. If the levels differ, the smaller character is trivial already on the preceding kernel and the larger character is nontrivial there. The product then has exactly the larger level. At equal levels cancellation is allowed. Multiplying shows \(v_p(c)\ge |v_p(r)-v_p(d)|\) at every prime. This proof includes the noncyclic unit groups at powers of 2.

At fixed \(\ell\) the numerator bound furnished by the induced Gauss formula gives
\[
 \frac{\sqrt{rdc}}{\varphi(\ell)^2}(\ell/c,n)
 \ \le\ \left(\frac{\ell}{\varphi(\ell)}\right)^2\frac{1}{\sqrt{mc}}
 \ \le\ \left(\frac{\ell}{\varphi(\ell)}\right)^2\frac1m,\qquad
 \frac1m=\frac{(r,d)}{[r,d]}\le\min(1,r/d).
 \tag{1}
\]
Indeed \(rd=g^2m\) and \((\ell/c,n)\le\ell/c\). The putative power \(m^{-3/2}\) fails already for \(r=1,\ d=c=5,\ n=2\). With the displayed totient ratio removed the two squared quantities are \(1/25\) and \(1/125\).

**Exact local factors.** Write \(p^j\Vert\ell\), \(i=v_p(c)\), \(t=v_p(n)\). A unit-frequency transform vanishes unless \(\ell/r,\ell/d\) are each squarefree and coprime to their respective conductor. If this test fails, all coefficients vanish. Otherwise both unit-frequency transforms survive simultaneously exactly at \(q=\ell s,\ \mu^2(s)=1,\ (s,\ell)=1\). Their product has absolute value \(\sqrt{rd}\). At a fixed prime define \(H_p=|G_{p^j}(\chi\psi;-n)|\).

| Condition | \(H_p\) |
|---|---|
| \(i>0,\ t=j-i\) | \(p^{j-i}\sqrt{p^i}\) |
| \(i>0,\ t\ne j-i\) | \(0\) |
| \(i=0,\ t\ge j\) | \(\varphi(p^j)\) |
| \(i=0,\ t=j-1\) | \(p^{j-1}\) |
| \(i=0,\ t<j-1\) | \(0\) |

For \(i>0\), average along fibers of the reduction map, then remove the unit frequency by permutation. The primitive transform has absolute value \(\sqrt{p^i}\) by Parseval. For \(i=0\) the transform is the Ramanujan sum, with sign minus in the fourth row. CRT only twists frequencies by units. The exact global formula, including the conductor-one case, is consequently
\[
 \mathcal A(\chi,\psi;n):=\sum_{\ell\mid q}|C_q(n)|
 =\frac{\sqrt{rd}}{\varphi(\ell)^2}\prod_{p\mid\ell}H_p
       \prod_{p\nmid\ell}\left(1+\frac{|c_p(n)|}{(p-1)^2}\right).
 \tag{2}
\]
The free factors away from \(n\) are \(1+O(p^{-2})\). [AC3, (12)–(13)](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md) · [Pintz I, Lemmas 4.5–4.8](https://arxiv.org/pdf/1804.05561)

**Theorem AE1.2.** Put \(\omega(m)=\prod_{p\mid m}(p-2)^{-1}\) for odd squarefree \(m\), with \(\omega(1)=1\), and put \(\omega(m)=0\) otherwise. Then
\[
 \mathcal A(\chi,\psi;n)
 \le 4\sqrt3\,\mathfrak S(n)\omega(m),\qquad
 \mathcal A(\chi,\psi;n)\le 4\sqrt3\,\mathfrak S(n)m^{-1/2}.
 \tag{3}
\]
For any fixed \(0<t<1\) we also have \(\mathcal A\le C_t\mathfrak S(n)m^{-t}\), effectively. In particular the exceptional-linear coefficient has the bound \(C_t\mathfrak S(n)\min(1,r/d)^t\). For the sharp finite weights one can use (2).

To prove (3), divide every factor by \(S_p(n)\).

* At a free prime the ratio is 1 if \(p\mid n\). Otherwise it is \(K_p=1+2/[p(p-2)]\), with \(p\ge3\). Write \(K=\prod_{p>2}K_p\). Since \(1+2/[j(j-2)]\le ((j-1)^2/[j(j-2)])^2\), the product over all integers \(3\le j\le L\) is bounded by \((2(L-1)/L)^2\). Thus \(K\le4\).
* At unequal conductor levels the unit-frequency test forces \(\{v_p(r),v_p(d)\}=\{0,1\}\). The product is primitive here. The coefficient vanishes for \(p\mid n\), including at \(p=2\). At every surviving prime the fixed raw factor is \(p/(p-1)^2\) and the normalized factor is exactly \(1/(p-2)\).
* At equal positive levels \(j\), the two unit transforms contribute \(p^j\). If \(p\mid n\), then \(H_p\le\varphi(p^j)\) and the normalized ratio is at most 1. This includes \(p=2\), both fundamental-discriminant conductors 4 and 8, and every cancellation in the table. For example, at \(j=1,\ i=0,\ p\mid n\) the raw coefficient is \(p|c_p(n)|/(p-1)^2=p/(p-1)\), so the ratio is exactly 1. If \(p\nmid n\), the table gives \(H_p\le p^{j/2}\). The normalized ratio is at most \(p^{1-j/2}/(p-2)\), at most 1 for \(p\ge5\) and at most \(\sqrt3\) for \(p=3\).

These three cases prove the first bound. For the second use \((p-2)^2\ge p\) at every unmatched \(p\ge5\). The prime 3 can occur only once, either as a matched prime or as an unmatched prime, so one factor \(\sqrt3\) suffices. For the last bound, \(p-2\ge p^t\) beyond \(\max(4,2^{1/(1-t)})\). One explicit choice, with \(M=\max(4,2^{1/(1-t)})\), is \(C_t=4\sqrt3\prod_{3\le p<M}\max(1,p^t/(p-2))\), over primes. This proves the needed weight with no power of the block size in front of it. A bound with \(Y^\epsilon\) multiplying a low-zero sum of fixed size would lose the real-zero margin.

**Pole slot.** For \(r=1\), the result vanishes unless \(d\) is odd squarefree and \((d,n)=1\). On that support the fixed factor in (2) is \(d/\varphi(d)^2\). Dividing by the signed series gives
\[
 \frac{\mathcal A(1,\psi;n)}{\mathfrak S(n)}
 =\prod_{p\mid d}\frac1{p-2}\prod_{p\nmid dn}K_p
 \le\frac{4}{\varphi(d)}
           \prod_{p\mid d}\frac{p-1}{p-2}.
 \tag{4}
\]
The finite correction to \(1/\varphi(d)\) matters. For odd primorial conductors and \(n=2\), it grows without bound by divergence of the reciprocal prime sum. If a regular zero belongs to the exceptional character itself, \(d=r,\ m=1\). Equations (2)–(3) apply to every ordinate, including when the product conductor is 1.

## 2. The three major-arc errors

Work on \(Y/2<n\le Y\). Write \(P=Y^{1/B}\), \(0<f<1\) and use the arcs \(|\xi|\le P/(qY)\), \(q\le P\), in the very-close-zero case. Write \(R_\psi\) for the primitive smooth transform after removing the pole and the selected exceptional zero, and
\[
 V_\psi=Y^{-1/2}\|R_\psi\|_{L^2(|\xi|\le P/(dY))},\quad
 W_p=\sum_\psi d^{-1/2}V_\psi,\quad W_e=\sum_\psi (ab)^{-1/2}V_\psi,\quad
 W=\sum_\psi V_\psi.
\]
On arcs at a multiple of the conductors, the integration interval lies in both individual norm intervals. The pole and the real-zero model each have norm at most \(\sqrt Y\) by Plancherel. Expand the square, apply Cauchy–Schwarz separately to each pair, and sum the absolute moduli coefficients by (3). The regular contribution satisfies
\[
 |R_{\mathfrak M,\mathrm{reg}}(n)|
   \le 16\mathfrak S(n)Y\{2W_p+2W_e+W^2\}.                         \tag{5}
\]
The sharper pole weight in (4) and exceptional weight \(\omega(ab)\) in (3) may be used with the same constant. Both ordered linear cross terms occur. On regular pairs we only use the uniform bound \(16\mathfrak S(n)\), so their double sum is quadratic. This estimate concerns each positive even target, before any averaging over targets.

## 3. Dyadic density and repulsion with a common modulus

Fix a small rational \(s>0\), an integer \(J_0\), and \(e>0\). For \(d\le P\) keep heights up to \(T_d=16\max(P/d,P^s)\). Use \(J_0\) disjoint power intervals with lower exponent \(\alpha=j/J_0\) and upper exponent \(\alpha+1/J_0\), including the endpoints 1 and \(P\) in the first and last interval. Use \(D_j=P^{\alpha+1/J_0},\ T_j=16\max(P^{1-\alpha},P^s)\). Thus
\[
 D_j^2T_j\le16P^{1+\alpha+s+2/J_0},\qquad d(1+T_d)\le17P^{1+s}.
 \tag{6}
\]
This retains the \(s\) cost at the top end. Using a fixed number of intervals also avoids a factor \(\log P\) at \(u=1-\Re\rho\asymp1/\log P\).

For \(0\le v\le1/5\), Jutila's Theorem 1, (1.8), bounds the cumulative number of primitive zeros with \(u\le v\) in a box by \(O_e((D_j^2T_j)^{(2+e)v})\), including multiplicities. An exceptional zero in the count only increases this upper bound. Write \(r=P^\theta\), first with \(0\le\theta\le f\). Take \(e\) so small that \((2+e)/5<1/2\). In each box \(d^{-1/2}\le P^{-\alpha/2}\) and \(b^{-1/2}\le P^{-(\alpha-\theta)_+/2}\). Hence the cumulative weighted counts for the **pole weight \(d^{-1/2}\)**, the **partial exceptional weight \(b^{-1/2}\)** and the **unweighted count** are bounded by \(C P^{c_iv}\), respectively, whenever
\[
 c_p>(2+e)(1+s+2/J_0),\quad
 c_e>(2+e)(1+f+s+2/J_0),\quad
 c_q>(2+e)(2+s+2/J_0).                                             \tag{7}
\]
The finite factor \(J_0\) is in \(C\). This includes the whole region \(\theta<\alpha\le2\theta\) and boxes that straddle \(\theta\). The exceptional-linear count has kept \(a^{-1/2}\) in reserve. On \(f<\theta\le1\) use the unweighted count with \(c_q\). [Jutila, Theorem 1, (1.8), pp. 45–47](https://journals.msp.org/mscand/article/download/1943/1942/1974)

Let \(\delta=1-\beta_1\), where the primitive quadratic character has conductor \(r\le P\), and let \(\Delta=\delta\log P<h\). Choose \(h<\min(1/B,c_7/4,1/100)\). Thorner–Zaman's Theorem 2.6 gives \(r>400000\), uniqueness and simplicity, and
\[
 \delta\ge 100/(\sqrt r\log^2 r),\qquad
 \Delta\ge 100P^{-f/2}/\log P\quad(r\le P^f).
 \tag{8}
\]
Its zero-free region has width \(c_7/\log\max(P,P|\gamma|)\), \(c_7=1/9.645908801\). Up to height \(16P\) this places every other zero strictly left of \(\beta_1\) for effectively large \(P\). The integer part of a real conductor cutoff can be used in this theorem. [Thorner–Zaman, Lemma 2.3 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4#page=4)

For a retained zero other than \(\beta_1\), induce its character and the quadratic character to a common modulus \(q\) divisible by \(\ell\). Missing Euler factors have zeros only at real part zero. Put \(D=q(1+|\gamma|)\). For \(0<u\le u_*<1/6,\ D\ge D_0(e)\), Jutila's Theorem 2, (1.10), gives
\[
 \delta\ge \frac{1-6u}{8\log D}\,D^{-(2+e)u/(1-6u)}.               \tag{9}
\]
The theorem permits the principal and the exceptional character in the second slot, with the exceptional zero itself excluded. Choose \(q=\ell\lceil P/(\ell(1+|\gamma|))\rceil\). Then \(P\le D\le P+\ell(1+|\gamma|)\le18a P^{1+s}\). In particular \(\log P/\log D\) is bounded below by a computable positive constant independently of \(h\). In the pole-linear and quadratic estimates on small \(r\) use \(a\le P^f\). In the exceptional-linear estimate keep the actual \(a\). In the large-\(r\) case use \(a\le P\). On the respective small strips this gives, with effective constants independent of \(h\),
\[
 \begin{array}{ll}
 \Delta\gg P^{-k_i u},&
 k_i>(2+e)(1+s+f)/(1-6u_i),\quad i=p,q,\\
 \Delta\gg P^{-k_e u}a^{-k_e u},&
 k_e>(2+e)(1+s)/(1-6u_e),\\
 \Delta\gg P^{-k_lu},&
 k_l>(2+e)(2+s)/(1-6u_l).
 \end{array}                                                        \tag{10}
\]
In the middle row, the exact exponent of \(a\) coming from (9) is at most \(k_e u\). Bounding it by \(k_e u\) is in the permitted direction since \(a\ge1\).

**Effectivity of (9).** Jutila states effectivity on p. 47, with \(D_0\) depending on \(e\). Section 5, Lemmas 9–12, constructs the smoothed Dirichlet-series estimate. The factor containing \(L(1,\chi_1)/\delta\) is carried for the same character. Lemma 12 treats both the distinct-character and the principal/same-character alternatives, (5.3)–(5.5). Section 6 chooses auxiliary powers with denominators \(1-6u\) and \(2-12u\) and uses (6.1)–(6.4). Our compact intervals \(u\le u_i<1/6\) keep these denominators bounded away from zero. The strength lost in the denominator of (9) is retained throughout (10). Only (8) supplies a lower bound on the exceptional zero's own gap independent of the other zero. [Jutila, Theorem 2 and §§5–6](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Thorner–Zaman, discussion of (1.4) and Theorem 2.15](https://arxiv.org/pdf/2208.11123v4)

## 4. Three cutoffs and all zero ranges

If a positive weighted count up to \(v\) is bounded by \(CP^{cv}\), then on a strip \(\sum w_\rho P^{-Lu}\le CL/(L-c)\) for \(L>c\). To see this, integrate \(P^{-Lu}=\int_{u\log P}^{\infty}L e^{-Lt}\,dt\), freezing the count at the strip's upper endpoint beyond that endpoint. Restricting instead to \(u>u_0\) multiplies the bound by \(P^{-(L-c)u_0}\). This proof permits arbitrary multiplicities.

On \(u\le u_i\) multiply the summand by \(\Delta^{-\mu_i}\) and apply (10). For \(i=p,q,l\) the remaining exponent is \(L=B-\mu_i k_i\). For \(i=e\) the reserved weight in (7) contributes \(a^{-1/2+\mu_e k_eu}\le1\) provided \(\mu_e k_eu_e<1/2\). Thus the small-strip sums with their **full** weights are bounded by \(C_i\Delta^{\mu_i}\) whenever \(B-c_i>\mu_i k_i\). Take \(\mu_p,\mu_e>1,\ \mu_q>1/2\) and \(\mu_l>0\). On the intermediate strip \(u_i<u\le1/5\), use (7) without repulsion, giving \(O(P^{-(B-c_i)u_i})\). In the small-conductor case the latter is \(o(\Delta)\) for \(i=p,e\) when \((B-c_i)u_i>f/2\), and \(o(\sqrt\Delta)\) for \(i=q\) when \((B-c_q)u_q>f/4\). These deductions hold for every \(\Delta\) in (8) up to \(h\). In particular no comparison of \(\Delta\) with \(P^{-(\alpha-\theta)}\) is needed.

With zero padding, let \(c\) denote the counting coefficient, \(K_0\) the repulsion numerator times the limiting value of \(\mu\), and \(A\) the required intermediate saving. The exact strict feasibility condition is
\[
 \frac{A}{B-c}<u_i<\frac{1-K_0/(B-c)}6
 \quad\Longleftrightarrow\quad B>c+K_0+6A.
 \tag{11}
\]

| Sum on \(r\le P^f\) | \(c\) | \(K_0\) | \(A\) | Lower bound on \(B\) |
|---|---:|---:|---:|---:|
| Pole-linear | \(2\) | \(2(1+f)\) | \(f/2\) | \(4+5f\) |
| Exceptional-linear | \(2(1+f)\) | \(2\) | \(f/2\) | \(4+5f\) |
| Regular sum before squaring | \(4\) | \(1+f\) | \(f/4\) | \(5+5f/2\) |

For the exceptional-linear row the lower endpoint \(f/[2(B-2(1+f))]\) is below \(1/10\), since even \(B=4+5f\) gives this inequality for \(f<1\). Choose the interior cutoff also below \(1/10\). Then \(2u_e/(1-6u_e)<1/2\). All inequalities persist after choosing sufficiently small positive \(s,e,1/J_0\), then strictly interior \(c_i,k_i,\mu_i\). The strict inequalities provide an effective rational search. On \(r>P^f\) use any fixed \(0<u_l<1/6\) and sufficiently small \(\mu_l>0\) with \(c_q+\mu_l k_l<B\). This yields arbitrarily small absolute error after shrinking \(h\) and increasing \(P\).

The proposed budget \(B>\max(4+11f/2,5+5f/2)\) therefore suffices for every \(0<f<1\). Merely retaining the \(\theta\)-dependent count but bounding the common modulus by \(P^{1+\theta+s}\) in the exceptional-linear row would leave a gap. For instance at \(B=27/4,\ \alpha=\theta=f=1/2\), the unweighted row has \(c=3,\ K_0=3,\ A=1/4\). It would require \(u_i>1/15\) and \(u_i<1/30\). The \(a\) and \(b\) factors in (7) and (10) resolve precisely this case as well as intermediate \(\Delta\).

**Zeros with \(1/5<u\le1/2\).** Montgomery's large-sieve estimate for the primitive family up to \(D_j,T_j\) is
\[
 \ll (D_j^2T_j)^{3v/(1+v)} \log^9(2D_jT_j),\qquad 1/5\le v\le 1/2 .
\]
By (6), on this strip it is \(\ll P^{c_M v}\log^9 P\), where \(c_M\) can be chosen arbitrarily close above 5. Freeze at \(1/2\) in the integral above. The unweighted sum is \(O(P^{-(B-c_M)/5}\log^9P)=o(\Delta)\) on the small-conductor branch since \(B>5+5f/2\). On the large branch the same bound tends to zero. [Pintz I, Lemma 4.16, citing Montgomery, Theorem 12.2](https://arxiv.org/pdf/1804.05561)

**Zeros with \(u>1/2\).** The usual effective total count up to \(T_j\) is \(O(D_j^2T_j\log(2D_jT_j))\) after summing over characters. Its contribution is \(O(P^{2+s+2/J_0-B/2}\log P)\). Here \(B/2>2+f/2\) has room by (11). This also handles the reflected exceptional zero when it falls in this range. [Thorner–Zaman, Lemma 2.8 and its proof](https://arxiv.org/pdf/2208.11123v4)

**From zeros to arc norms.** Use \(0\le v_0\le1\) supported in \([1/8,1]\) and equal to 1 on \([3/16,3/4]\). An effective \(C^{j+1}\) cutoff is obtained by rescaling the integral of \([t(1-t)]^{j+1}\) on each transition and normalizing by its value at 1. Take \(s(j-1)>3\). For a primitive component the zero transform is \(M_\rho(\xi)=Y^\rho\int v_0(x)x^{\rho-1}e(Y\xi x)\,dx\). Plancherel gives \(\|M_\rho\|_2/\sqrt Y\le8Y^{-u}\). If \(|\gamma|\ge16\max(1,Y|\xi|)\), the full phase derivative in \(\log x\) has magnitude \(\ge|\gamma|/2\). Integrating by parts \(j\) times gives \(O_{v_0,j}(Y^\beta|\gamma|^{-j})\). Shift the Mellin formula for \(-L'/L\) to \(-1/2\). This yields the positive pole term and negative zero terms. The possible residue at zero is \(O(1)\). The functional equation on the shifted line and two integrations by parts give size \(O(Y^{-1/2}(1+P)^2\log(2d))\) per character. The horizontal segments can be sent to infinity using effective zero counts and the decay of the transformed cutoff. Summing high zeros by partial summation of the total count, summing at most \(P^2\) characters, and using norm interval length \(\le2P/Y\) bounds the normalized high tail and the line/residue contributions by
\[
 O_{v_0,j}(P^{5/2-s(j-1)}\log Y)
 +O\!\left(P^{5/2}Y^{-1}\{1+Y^{-1/2}(1+P)^2\log Y\}\right).
\]
Both are \(o(P^{-f/2}/\log P)\). This explicit formula uses finitely many cutoff derivatives. All weights in (5) are at most 1. [AC3, §3](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md) · [AB2, smooth formula and height truncation](../wave8_1plus1_twozone_zerodensity/THEOREMS.md)

Put \(G=B\Delta<1\). On the small-conductor branch, first take \(h\) sufficiently small that the constants in \(C_p h^{\mu_p-1},C_e h^{\mu_e-1},C_q h^{\mu_q-1/2}\) pay for (5) with, for example, \(2W_p+2W_e+W^2\le 2^{-15}G\) after the other errors are absorbed. On the large branch use \(C_l h^{\mu_l}\) and require \(2W_p+2W_e+W^2\le 2^{-15}\). The constants in (7), (10) are computable before choosing \(h\). Successively halve a positive rational \(h\) until all four positive-power margins fit. Next increase \(Y_0\) to absorb the tails, each a computable constant times a log-power times a strictly negative power after division by the required margin. This order works even for \(\Delta\) close to a small fixed \(h\).

## 5. Passage to two genuine primes

**Very close zero.** Let \(S(\alpha)=\sum_m\Lambda(m)v_0(m/Y)e(m\alpha)\). Character expansion on \(q\le P\) and induction to primitive characters have pointwise error \(O(\sqrt P\log^C Y)\). Only powers of primes dividing \(q\) can differ, each prime contributing \(O(\log Y)\) in a character sum. Averaging the absolute unit Gauss sums costs at most \(\sqrt q\). Since the union of arcs has measure \(O(P^2/Y)\), replacing the square costs \(O(P^{5/2}\log^C Y)\) in a Fourier coefficient. This is \(o(Y\Delta)\) on small conductors and \(o(Y)\) on large conductors.

The signed main model after completion is
\[
 A-2\mathfrak S_{01}J_{01}+\mathfrak S_{11}J_{11},\qquad
 A=\mathfrak S(n)J,\quad J=\int v_0(y/Y)v_0((n-y)/Y)\,dy .
\]
The subscripts insert \(y^{-\delta}\) in the corresponding real-zero slot. The interval \(|y-n/2|\le Y/32\) gives \(J\ge Y/16\), and \(\mathfrak S(n)\ge1\) on even \(n\). For the latter, \(S_2=2\), and \(\prod_{p>2}(1-(p-1)^{-2})\ge\prod_{j\ge2}(1-j^{-2})=1/2\). Since \(y(n-y)\ge Y\) on the support for \(Y\ge64\), \(0\le J_{01},J_{11}\le J\) and \(J-J_{11}\ge(1-e^{-G})J\ge GJ/2\).

Write \(r^*=\prod_{p\mid r,\ p\ge5}p\). A fundamental discriminant has \(r\le24r^*\). In the signed coefficients the free factors agree exactly with the pole factors. By the table in §1 the mixed coefficient vanishes unless \(r\) is odd and \((r,n)=1\). On that support the two nontrivial coefficient ratios have absolute value at most \(\prod_{p\mid r}(p-2)^{-1}\le\sqrt{3/r}\). In the other cases the square ratio is at most 1, and at most \(1/3\) when \(r^*\nmid n\) because a missing \(p\ge5\) contributes \(1/(p-2)\). Therefore the completed model is at least \(GA/2\) everywhere, and at least \(2A/3\) off multiples of \(r^*\), using \(r>400000\) on the mixed support. [Montgomery–Vaughan, §§5–6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [AC3, §4](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

For any fixed \(\nu>0\) the completion error is \(O_\nu(Y^{1+\nu}(n,r)/P)\). The missing moduli or tails of the two smooth model transforms have weight \(O(Y\min(1,q/P))\). Bound the minimum by \((q/P)^{1-t}\), \(0<t<1\). The fixed square coefficient is at most \(r(n,r)/\varphi(r)^2\), the fixed mixed one at most \(r/\varphi(r)^2\) when nonzero. The remaining weighted Euler factors have increments \(O(p^{-1-t})\) away from \(n\), with a bounded factor at each prime dividing \(n\). The resulting divisor and totient factors and \(P^t\) cost \(O_\nu(Y^\nu)\) by choosing \(t\) small. For both conductor ranges discard \((n,r)>P^{1/2}\), costing at most \(\sum_{d'\mid r,\ d'>P^{1/2}}Y/d'\ll_\nu Y^{1+\nu}P^{-1/2}\). On the rest choose \(\nu<(1-f)/(2B)\) to get \(o(Y\Delta)\) on small conductors by (8). On large conductors also discard the multiples of \(r^*\), at cost \(O(Y/r)\). These discards work on the entire interval \(0<f<1\).

The mass in the full convolution with a proper prime power in either slot is \(O(\sqrt Y\log^3Y)\) at each \(n\). Indeed each \(p^j,\ j\ge2\), determines the other summand and both weights are bounded by \(\log Y\). Thus after (5) each retained genuine-prime exception forces a minor-arc coefficient of magnitude \(\gg Y\Delta\) on small conductors, or \(\gg Y\) on large conductors. Dirichlet approximation on the minor arcs gives a reduced denominator between \(P\) and \(Y/P\). The prime exponential-sum estimate and partial summation give \(\sup_{\mathfrak m}|S|\ll(Y/\sqrt P+Y^{4/5})\log^4Y\). Here \(1/B<1/4\). Parseval gives \(\int|S|^2\ll Y\log Y\). Applying Bessel to \(S^2\mathbf1_{\mathfrak m}\) then gives \(O(Y^3P^{-1}\log^9Y)\). Divide by the squared forced coefficient and use (8). Including discards, the two costs are
\[
 \ll_\nu Y^{1+\nu}(P^{-1+f}+P^{-1/2}),\qquad
 \ll_\nu Y^{1+\nu}(P^{-f}+P^{-1/2}+P^{-1}).
 \tag{12}
\]
[Montgomery–Vaughan, Lemma 3.1 and (3.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz II, (2.2)–(2.6)](https://arxiv.org/pdf/1804.09084)

**No very close zero.** Here is the dependence of the inherited AC3 argument on the wider arcs. Set \(X=2Y,\ w=1/B,\ \eta=\min(f,1-f)w\). We have \(0<\eta<w<1/4\) and \(\eta<1/8\). Choose \(0<e_P<w-\eta\) also small enough that \(w<4/9-e_P\). Pintz I, Theorem 1, chooses \(X^{w-e_P}\le P'\le X^w\). On \(X/4<n\le X/2\), (2.10), (2.12) give the pole term \(\mathfrak S(n)n\), an error
\[
 O_{e_P}(\mathfrak S(n)X e^{-cH})+
 O(\mathfrak S(n)X\log U/\sqrt U)+O_{e_P}(X^{1-\epsilon_0}),
\]
and pairs of slots with \(1-\beta_i\le H/\log X,\ |\gamma_i|\le U,\ [d_i,d_j]\le P'\) and the arithmetic restriction in (1.22). In particular \(d_i/(d_i,n)\le U\). A partner of a pole has conductor \(\le\sqrt U\) and disappears for effectively large \(X\), as do the zeta zeros at this bounded height. Use Thorner–Zaman's zero-free region and effective bound for the one possible real zero at these bounded conductors. All remaining coefficients in absolute value are \(\le\mathfrak S(n)\) by Pintz's Main Lemma 1, (7.7). The effective \(X_0\) is specified before his (2.9). His separate Theorem 2 of that paper invokes its ineffective Lemma 4.14. [Pintz I, (1.22), (2.8)–(2.12), (7.7), §§10–11](https://arxiv.org/pdf/1804.05561) · [Thorner–Zaman, §2](https://arxiv.org/pdf/2208.11123v4)

There are at most \(K(H,U)\) candidate slots by Jutila (1.8) at \(D=X^w,\ T=\max(2,U)\). Set \(L=\operatorname{lcm}(1,\ldots,\lfloor U\rfloor)\). Each retained conductor divides \(Ln\). For each of at most \(2^K\) subsets discard multiples satisfying \(D\mid Ln\) if its lcm \(D>X^\eta\), costing at most \(LX^{1-\eta}\) per subset. Otherwise set \(q=D\lfloor X^\eta/D\rfloor\). Then \(X^\eta/2\le q\le X^\eta\le Y^w\) eventually. All the remaining primitive slots for a given \(n\) induce to that single \(q\), with multiplicity. For any fixed height the zeros there have \(\lambda=(1-\beta)\log q\ge b_0=\min(1/50,h\eta/(2w))\) for large \(q\). This follows from Thorner–Zaman's Lemma 2.3 and the branch assumption for the possible real zero. This lower bound is independent of \(H,U\) apart from the starting point.

Maynard's Oxford manuscript, (5.43), §§6–7, bounds \(\sum e^{-8\lambda}\) by 1 for the nonprincipal slots in any fixed rectangle \(|\gamma|,\lambda\le R\) once \(q\ge q_0(b_0,R)\). More explicitly (7.18) at exponent 7.5 gives \(e^{-7.5\lambda_1}+2.38\lambda_1^{1.08}<1\) on \(b_0\le\lambda_1\le0.35\), by convexity and the endpoint values at 0 and 0.35. Equations (7.42)–(7.44) and Table 2 at exponent 7.8 give the large-\(\lambda_1\) margin. The proof's fixed-rectangle errors can be made smaller than these margins, and Proposition 3.5 specifies effective thresholds. With \(R\ge\max(H,U)+1\) we obtain
\[
 \sum X^{\beta-1}\le e^{-(1/\eta-8)b_0}=z<1.
\]
The beta-integral factor is at most \(1+O(H/\log X)\), using the real-parts beta integral and \(X/4\le n\le X/2\). The total zero-pair loss is \(\le(1+o(1))z^2\mathfrak S(n)n\). Choose \(H,U\) in that order to pay the two tail errors out of \(1-z^2\), then \(X_0\). A retained exception forces a minor-arc coefficient of order \(X\) in the prime-only sum. Its Bessel cost is \(O(X^{1-w+e_P}\log^C X)\), within the \(O_{\rm eff}(X^{1-\eta})\) discard. This branch works with the stated \(B\) on the whole \(f\) interval. [Maynard, Oxford manuscript, Proposition 3.5 and §§5–7](https://ora.ox.ac.uk/objects/uuid%3Af34a2af4-c36d-4f9b-bad7-016a7a989203/files/m22685a8edf2e5142a452f7a8fd0f6ea3) · [AC3, §2](../wave9_1plus1_character_quotient_exceptional/THEOREMS.md)

Combining this case with (12) gives the saving \(\min(f,1-f)/B\) before arbitrary positive slack. Sum the blocks geometrically down to the effective starting point, bounding the finite initial segment by its length. Real cutoffs are handled by their integer parts. For either affine denominator \(A_0+A_1 f\) in (11), the ratios \(f/(A_0+A_1f)\) and \((1-f)/(A_0+A_1f)\) are respectively increasing and decreasing because cross multiplication leaves \(A_0>0\) and \(A_0+A_1>0\). Taking the smaller of the two resulting saving functions gives the same monotonicity on each side of \(f=1/2\), where both attain their maximum. The limiting \(B\) there is \(13/2\). For any prescribed rational slack take \(B>13/2\) sufficiently close and then absorb the divisor and logarithmic losses. The resulting exponent is \(12/13+\epsilon\). Equality in the strict strip inequalities was never used.

**A concrete choice.** Set \(f=1/2,\ B=131/20,\ e=s=1/J_0=1/10000,\ j=40001,\ c_M=501/100\).

| Sum | \(c_i\) | \(u_i\) | \(k_i\) | \(\mu_i\) | Intermediate target |
|---|---:|---:|---:|---:|---:|
| Pole | \(2.01\) | \(1/18\) | \(4.51\) | \(1.001\) | \(1/4\) |
| Exceptional | \(3.01\) | \(1/14\) | \(3.51\) | \(1.001\) | \(1/4\) |
| Regular before squaring | \(4.01\) | \(1/18\) | \(4.51\) | \(0.501\) | \(1/8\) |
| Large conductor | \(4.01\) | \(1/18\) | \(6.01\) | \(0.25\) | \(0\) |

The pre-slack exponent is \(121/131\). The room to \(231/250\) is \(11/32750\), so the fixed exponent \(0.924\) has an effective constant. At the weaker proposed limiting budget \(B=27/4\) the corresponding exponent is \(25/27=0.925925\ldots\). A strict sub-\(0.925\) bound needs the stronger calculation.

For the formal block transfer, take the ordered field to be the reals. In the very-close case take the unit scale in (5) to be \(16\mathfrak S(n)Y\), use the real parts of the normalized character-pair contributions as the slots, and include the signed induction and completion corrections in the main term. The retained block height can be a fixed small multiple of \(Y\Delta\) or \(Y\), respectively. In the no-very-close case the weight is the truncated prime weight, the main term is the major coefficient and the regular-slot list is empty. The two arc sets are symmetric, so the minor coefficient is real. On \((2^k,2^{k+1}]\), the discard and energy estimates absorb \(2^{19\lfloor k/250\rfloor}\) since \(19/250<10/131\). This supplies the block hypotheses of the concrete \(231/250\) transfer.

## 6. Audit of stronger repulsion and conditional exponents

The specific additional assertion examined here is the following. For each rational \(e>0\) suppose there are computable \(c_e,D_e>0\) such that in the common-modulus setting of (9), with the designated very close real zero and **every** other zero having \(0<u\le1/5\),
\[
 \delta\log D\ge c_e D^{-(2+e)u},\qquad D=q(1+|\gamma|)\ge D_e.
 \tag{H}
\]
The range includes polynomial heights, principal characters and different zeros of the same primitive character. At a lifted modulus, \(\delta\log q\) is sufficiently small for the usual exceptional-zero designation because \(D\le18P^{2+s}\) and \(h\) can be decreased. Theorem AE1.1 uses the published estimate (9) on smaller strips.

| Primary result inspected | Scope and effectivity |
|---|---|
| Bombieri, *Le grand crible*, second edition, §6, Théorèmes 14 and 16, printed pp. 40–41 | Théorème 14 gives a log-free family count and its repelled counterpart, with a factor \(\delta\log T\) times \(T^{c(1-\sigma)}\) in the latter. The author expressly makes both constants in Théorème 14 computable. Théorème 16 deduces repulsion from this estimate. The numerical comment about \(8+e\) concerns the ordinary density estimate. The repelled exponent in that statement has no bound \(2+e\) in the common-modulus normalization of (H). [Bombieri, primary scan](https://www.numdam.org/item/AST_1987__18__1_0.pdf#page=41) |
| Iwaniec–Kowalski, *Analytic Number Theory*, Theorem 5.28, p. 122 | Part (1), (5.72), separates two distinct real primitive characters with real zeros. Part (2), (5.73), gives the individual Siegel gap with an ineffective constant for \(e<1/2\). Neither statement provides a height-uniform bound for a second complex zero. [Iwaniec–Kowalski, AMS edition](https://doi.org/10.1090/coll/053) |
| Heath-Brown, *Proc. LMS* (3) **64** (1992), Theorem 2, (6.1), Lemmas 8.3–8.4 | For sufficiently large \(q\) and \(\lvert t\rvert\le1\), Theorem 2 gives at most two zeros at width \(0.696/\log q\), and zero exclusion outside one character and its conjugate at width \(0.702/\log q\). Lemma 8.3 bounds the next zero of the same character when the first character and zero are real, using \(q\ge q(a,K,e)\) and (8.6). The logarithmic repulsion consequences in §8 use the low-height rectangle (6.1), with \(\mathcal L=\log q,\ u\mathcal L\le(\log\log\mathcal L)/3\) and \(\lvert\gamma\rvert\le L\le\mathcal L\). Increasing \(q\) by a polynomial factor cannot put a fixed \(u=1/5\) or a polynomial ordinate into that rectangle. [Heath-Brown, original paper](https://doi.org/10.1112/plms/s3-64.2.265) · [author's full text](https://www.researchgate.net/publication/248493012_Zero-Free_Regions_for_Dirichlet_L-Functions_and_the_Least_Prime_in_an_Arithmetic_Progression) |
| Benli–Goel–Twiss–Zaman, Corollaries 1.1 and 1.2, arXiv:2410.06082v3 | Corollary 1.1 is fully explicit for \(q>400000,\ T\ge4,\ \beta>1/2,\ \delta<1/(10\log q)\). Its denominator is \(10\log q+\log T+107\), and its numerator uses \(c_4=1/16\). This is a genuine pole-free estimate. It does not give the coefficient in (H) when \(\log q\) dominates. Corollary 1.2 gives \(4/3+e,\ 2/3+e\) as the two coefficients but explicitly labels the threshold \(C(e)\) ineffective. [authors' Corollaries 1.1–1.2](https://arxiv.org/pdf/2410.06082v3#page=1) |

**Conditional schedules.** With (H), take exponent \(t=3/4\) in (3). The small-strip argument up to \(u=1/5\) now uses \(k_p,k_q\) arbitrarily close above \(2(1+f)\), and \(k_e\) arbitrarily close above 2. At \(f=1/2\), conditions \(B>5,\ B>11/2\) pay for the linear and square-root estimates. The exceptional weight has room since \(2/5<3/4\). For a transition point \(v_1\) into Montgomery's range, apply its density bound boxwise. At \(v_1\) the \(d\)-weight or \(b\)-weight pays the conductor slope if \(3v_1/(1+v_1)<3/4\). For \(v\ge v_1\), the derivative of \(3(1+\alpha)v/(1+v)-Bv\) is at most \(6/(1+v_1)^2-B\), strictly negative in the two schedules below. Small padding retains this strict gap. Apply the counting integral from §4 boxwise, freezing at \(1/2\). The three savings before logarithms are at least
\[
 Bv_1-\frac{3v_1}{1+v_1},\quad
 Bv_1-\frac{3(1+f)v_1}{1+v_1},\quad
 Bv_1-\frac{6v_1}{1+v_1}
\]
respectively. They must exceed \(1/4,1/4,1/8\). The deep-zero condition is \(B/2>2+1/4\) as before.

* With (H) alone, \(v_1=1/5,\ B=6\) gives \(E_{\mathbb P}(Z)\ll_{\epsilon,\rm eff} Z^{11/12+\epsilon}\) conditional on (H). The quadratic Montgomery step at this transition requires \(B>45/8\), with limiting exponent \(41/45>0.91\).
* Suppose in addition that Jutila's **log-free density** (1.8), with the same coefficient \(2+e\) and computable constants, extends from \(v=1/5\) through \(v_1=11/50\). Then \(B=277/50\) gives \(E_{\mathbb P}(Z)\ll_{\epsilon,\rm eff} Z^{252/277+\epsilon}\), hence a fixed \(0.9099\) conditional on both inputs. On \(1/5<u\le11/50\) use this additional density with (7), \(t=3/4\), without repulsion, since the savings \((B-c_i)/5\) already clear \(1/4,1/4,1/8\). In the bulk quadratic estimate the smallest surplus at \(v_1\) is \(3609/305000>0\). This step uses (H) only through \(u=1/5\).

These statements specify sufficient additional bounds for this calculation. The audited primary theorems do not establish (H) on the stated range.

## 7. Exact and kernel-checked certificates

The laboratory enumerates all 27 fundamental discriminants with \(|D|\le40\), including \(D=1\) for the pole. The other slot ranges over all 285 primitive characters of conductors \(d\le40\). Every positive even \(2\le n\le120\) is tested, for 7,695 character pairs and 461,700 pair-targets. At each prime power, direct Gauss norms use the identity
\[
 |G_q(\xi;k)|^2=\sum_{h\in U_q}\xi(h)c_q(k(h-1)).
\]
The phases are represented in \(\mathbf Z[x]/\Phi_{\varphi(q)}(x)\). Exact polynomial reduction is checked against the table in §1 for every frequency. A separate direct additive-character calculation checks the 30 free primes through 120 and 1,457 prime-power frequencies, including the normalization when \(p\mid n\). CRT combines the 248 distinct local tables. To check an infinite product without truncation, divide \(\mathcal A/\mathfrak S(n)\) by \(K\). Only primes dividing \(\ell n\) retain nontrivial corrections. The lab squares this *exact finite ratio*, tests the fixed formula, the vanishing cases and both parts of (3), and applies the proved \(K\le4\). It also checks (1), including the counterexample to the stronger power. [Python laboratory](effective_sub092_lab.py) · [machine-readable results](results.json)

The rational part checks the two polygons cut out by \(\alpha\le\theta\) in \(0\le\alpha\le1,\ 0\le\theta\le1/2\) and by its complement, at both endpoints \(v=0,1/5\). Each bound is affine on a polygon for fixed \(v\) and affine in \(v\) for fixed \((\alpha,\theta)\). It therefore covers their interiors, all 10,000 conductor intervals, and the entire intermediate strip. The large-\(r\) certificate also checks the vertices of \([0,1]\times[1/2,1]\). The explicit small, intermediate, bulk, deep, nonstationary and completion margins are in the JSON. The following command recomputes and compares the certificate byte for byte. Omitting the flag writes the certificate.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 effective_sub092_lab.py --verify
~~~

The Lean package specializes the nested-kernel argument to actual unit representatives modulo prime powers, proves (1) after squaring with the actual totient denominator, proves finite Cauchy–Schwarz and both signs of (5) from the pair bounds, and derives the rational feasibility and maximum saving. The transfer counts integers whose two-prime predicate fails, removes proper prime powers, charges the remaining exceptions in the minor-arc energy, and sums all dyadic blocks including the finite initial range. The input fields of the transfer correspond to the analytic estimates in §§2–5. The infinite Euler product, the \(L\)-function theorems and the real-variable circle-method estimates are proved or sourced in this manuscript. [Lean package and verification commands](../../lean/ConductorWeightedEffective1Plus1/README.md)
