# Effective exceptional sets for sums of two primes

**Theorem 1.** Let \(E_{\mathbb P}(Z)\) count even \(4\le n\le Z\) for which no primes \(p,q\ge2\) satisfy \(p+q=n\), allowing \(p=q\). There is an effectively computable absolute \(C\) such that, for \(Z\ge4\),
\[
                 E_{\mathbb P}(Z)\le C Z^{27/31}.                       \tag{1}
\]
The exponent \(27/31=0.87096774\ldots\) is a **fixed** exponent. Lu's \(0.879\) comparison is with *Journal of Number Theory* **130** (2010), 2359–2392. Pintz explicitly distinguishes the effectivity of the Montgomery–Vaughan threshold from the ineffective thresholds in the later numerical bounds in his introduction. [Lu](https://doi.org/10.1016/j.jnt.2010.03.017) · [Pintz, (1.6)–(1.9)](https://arxiv.org/pdf/1804.09084)

**Theorem 2.** Put \(H=\lfloor X^\theta\rfloor\) and count the same exceptions in \(X<n\le X+H\) by \(E(X,H)\). For \(287/387<\theta\le1\), one has effectively
\[
 E(X,H)\ll_{\theta,d} X^{\theta-d},
 \qquad 0<d<\min\left\{\frac4{31},\frac{\theta-287/387}{2}\right\}.     \tag{2}
\]
For instance \(E(X,\lfloor X^{3/4}\rfloor)\ll_{\rm eff} X^{373/500}\). All thresholds below can be computed in terms of the fixed inputs (rational strict interior choices suffice for (2)). Their numerical sizes have not been evaluated.

The two gains in the proof come from different sums. Summing regular Fourier columns in squared norm leaves the zero count for **one character** in one of the two factors. For a linear term the conductor-ratio weight permits a density estimate on multiples of a prescribed divisor. The fixed-modulus argument in §6 has damping \(31/4\) in a rectangle of **fixed physical height**. These three estimates suffice at one common arc width.

## 1. Analytic inputs and their ranges

Write \(u=1-\Re\rho\). All zero counts include multiplicity. With \(Q,T\ge 2\), the two family bases are \(Q^2T\) for primitive conductors up to \(Q\), and \(qT\) for characters at one fixed modulus. Changes such as \(T\mapsto\max(T,3)\) cost absolute factors. The principal primitive character has conductor 1.

* Jutila's *Zero-density estimates for L-functions*, Corollary (1.5)–(1.6), gives \(D^{A_1(\sigma)(1-\sigma)+e}\) at **both** bases. At \(k=2\) the exponent factor is the maximum of \(2,3/(13\sigma-9),6/(5\sigma-1)\). Thus \(A_1=2\) on \(\sigma\ge21/26\). The threshold \(11/14\) at \(k=3\) in the same corollary is for (1.8), the zeta function. In particular the substitution \(3/(2\sigma)\) at \(\sigma=41/45\) would demand a slope below the 2 in the maximum. The paper supplies the two large-value inequalities separately in (1.2)–(1.3), then raises a detecting polynomial to integral powers in §4. Its fourth moment, large sieve, functional equation, divisor bounds and length choices are effective for fixed \(e,k\). [Jutila, pp. 55–61](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3216.pdf)
* Huxley's *Large values of Dirichlet polynomials III*, (1.1), gives \( (Q^2T/k)^{(12/5)u+e}\) for primitive characters on \(q\le Q,\ k\mid q\), \(1\le k\le Q\). Thus it already includes a detector for \(k=Q=q\) and for \(q=kb,\ b\le L\), whose respective bases are \(qT\) and \(kL^2T\). Its Theorems 1–3 use large values and subdivision of polynomial lengths with effective power losses. We do not infer a zero count merely by changing the spacing in a large sieve. The bulk proof below works with \(12/5\) even where a variable Montgomery slope \(3/(1+u)\) is smaller. [Huxley, p. 435 and Theorems 1–3](https://doi.org/10.4064/aa-26-4-435-444)
* For \(0<v<1/5\), Pintz's Theorem 1, (2.9), bounds the count at \(u\le v,|\Im\rho|\le T\) by
\[
 \left(M^{1/(1-2v)}K^{1/((1-2v)(1-4v))}T^{2/(1-4v)}\right)^{(3/4+e)v}.
                                                                    \tag{3}
\]
Here \(M\) bounds the conductors and \(K\) bounds the conductors of pairwise character **quotients**. Take \(K=M^2\) for a whole family and \(K=1\) for one primitive character, as in its Corollary 1. The proof uses the effective hybrid \(3/16\) estimate, finite sieve weights and Halász's inequality. The hybrid bound in *Inventiones* **47**, 149–170 is the 1978 paper. It is an input to (3). In (3.45) the logarithm of the detection length is at least \((3/8)\log(MT)\). Hence the separation required in (3.20)–(3.21) follows from the explicit region below with \(Q=\max(3,M)\), after removing its one possible real zero. Add the one omitted real zero back to a count at unit cost. His Lemma 1 bounds the multiplicity at an individual zero by \(O(1+v\log(2MT))\), which can be paid from \(P^{ev}\), even when \(v\log P\) is small. [Pintz, Theorem 1 and §3](https://arxiv.org/pdf/1804.05552) · [Heath-Brown](https://doi.org/10.1007/BF01578069)
* At conductors \(\le P\), the possible close zero \(1-\delta\) is a simple real zero of a primitive quadratic character \(\chi_1\) of conductor \(r>400000\). Thorner–Zaman, Theorem 2.6, gives the region with numerator \(c_7=1/9.645908801\) and denominator \(\log\max(P,P|\gamma|)\), with this single possible exception. Their Lemma 2.3 gives the fixed-modulus version. In particular, for \(r=P^\vartheta\) and \(\Delta=\delta\log P<h\), one has
\[
 \Delta\ge {100\log P\over\sqrt r(\log r)^2}
          \ge {100P^{-\vartheta/2}\over\log P}.                       \tag{4}
\]
Choose \(h<c_7/4\). At the heights \(\le16P\) of this proof, all regular zeros have \(u>\delta\) for large \(P\). For \(u<1/7\) use Pintz's Theorem 4 (2.26)–(2.27) with \(D=(r^2d\,\mathrm{cond}(\chi_1\psi)(|\gamma|+2)^2)^{3/8}\). It gives \(\delta\gg_e (1-6u)D^{-(1+e)u/(1-6u)}/\log D\). The zero can belong to the real character itself or to zeta, as treated in (4.15)–(4.16) and (4.27)–(4.29) of its proof. The contour and positive unit term in (4.18)–(4.21) and the effective near-zero repulsion of Heath-Brown's Lemma 8.4 supply effective constants. For any fixed required lower threshold \(D_0\), bounded \(r\) is excluded effectively by the first inequality in (4), since \(\Delta<h\). Eventually \(D\ge r^{3/4}\ge D_0\). These applications retain the effective quadratic gap (4) at all conductors. [Thorner–Zaman, §§2.2–2.3](https://arxiv.org/pdf/2208.11123v4) · [Pintz, Theorem 4 and §4](https://arxiv.org/pdf/1804.05552) · [Heath-Brown, §8](https://doi.org/10.1112/plms/s3-64.2.265)

The remaining analytic inputs are the effective major-arc formula of Pintz I, Theorem 1, the fixed-rectangle lemmas of Maynard specified in §6, and the prime minor-arc bound specified in §5. Pintz I completes the proof of Theorem 1 in §10; the weaker effectivity of his later exceptional-set theorem is not inherited by this formula. In particular the argument uses neither an assumed zero-free strip nor a conductor-to-an-arbitrarily-small-power lower bound for the real gap.

## 2. Arc expansion and the arithmetic coefficients

Throughout the close-zero analysis take \(Y/2<n\le Y,\ P=Y^{1/B}\), \(B=387/100,\ w=1/B\). Fix \(0\le W\le1\) on \([1/8,1]\), equal to 1 on \([3/16,3/4]\), with \(j+1\) continuous derivatives and zero outside the support. One explicit transition is a rescaled normalized integral of \([x(1-x)]^{j+1}\) on \([0,1]\). Put \(e(t)=e^{2\pi it}\) and \(S(\alpha)=\sum_m\Lambda(m)W(m/Y)e(m\alpha)\). The disjoint central arcs are \(\alpha=a/q+\xi,\ (a,q)=1,\ q\le P,\ |\xi|\le P/(qY)\). Indeed distinct centers are at least \(1/(qq')\) apart, and \(2P^2<Y\) eventually.

Expand on the units modulo \(q\), with Gauss coefficient \(\tau_q(\bar\chi)\chi(a)/\varphi(q)\), and replace the induced prime sum by its primitive one. The omitted nonunits and each induction correction cost \(O(\omega(q)\log Y)\) for sums with von Mangoldt weights. Orthogonality gives \(\sum_\chi|\tau_q(\chi)|^2=\varphi(q)^2\), so the total pointwise replacement costs \(O(\sqrt P\log^2Y)\). The arc measure is \(O(P^2/Y)\) and \(|S|\ll Y\log Y\); the coefficient of the square changes by \(O(P^{5/2}\log^C Y)\).

Define
\[
 M_\rho(\xi)=Y^\rho\int_{1/8}^1 W(t)t^{\rho-1}e(Y\xi t)\,dt .
\]
The primitive sum of conductor \(d\) consists of \(M_1\) at the pole, minus \(M_{1-\delta}\) at \(\chi_1\), and its regular remainder. Mellin inversion of \(-L'/L\) and shifting to \(\Re s=-1/2\) writes the remainder as minus the sum of the other nontrivial zero models plus \(O(1+Y^{-1/2}(1+P)^2\log^C(2PY))\). To see this, on the shifted line the functional equation and the Dirichlet series at \(3/2\) bound the logarithmic derivative by \(O(\log(2d(2+|t|)))\); integrate twice in the Mellin transform of the cutoff. The residue at zero, if present, is bounded. Horizontal sides can tend to infinity away from zeros, by the local zero count \(O(\log(2d(T+2)))\) per unit interval and the logarithmic derivative partial fractions. Plancherel gives \(\|M_\rho\|_2/\sqrt Y\le 8Y^{-u}\). If \(|\gamma|>16\max(1,Y|\xi|)\), integration by parts in \(\log t\) gives \(|M_\rho(\xi)|\ll_j Y^{1-u}|\gamma|^{-j}\). The phase derivative there has modulus at least \(|\gamma|/2\).

For a regular slot keep \(|\gamma|\le16\max(P/d,P^s)\). In a linear pair one can use \(16P^s\), since a real model satisfies \(|M_z(\xi)|\ll_jY(1+Y|\xi|)^{-j-1}\) for \(z=1,1-\delta\). Outside \(Y|\xi|\le P^s\) the sum of those linear integrals is \(O_j(\mathfrak S(n)Y P^{2-sj}\log Y)\), by the uniform coefficient estimate below and the trivial bound for primitive prime sums. For either height the local zero count, the length \(O(P/Y)\) and at most \(O(P^2)\) characters show that the sum of residual \(L^2\) norms divided by \(\sqrt Y\) is
\[
 \ll_j P^{5/2-s(j-1)}\log^C Y+
 P^{5/2-B}(1+P^{2-B/2})\log^C Y.                                  \tag{5}
\]
This is \(o(P^{-1/2}/\log P)\) at our \(B\) with \(s(j-1)>10\). The same estimates hold after multiplying by an arbitrarily small fixed power of \(P\). The arc norm calculation below allows this residual also to be multiplied by the regular part.

For primitive slots of conductors \(h_1,d\), put \(k=(h_1,d),\ a=h_1/k,\ b'=d/k,\ m=ab'\). Write \(\mathcal A\) for the sum over all inducing \(q\) of the absolute arithmetic coefficient after the reduced-numerator sum in a Fourier coefficient. Each coefficient is the product of two unit Gauss sums and the Gauss sum of the product character at \(-n\), divided by \(\varphi(q)^2\). For even \(n\) put
\[
 \mathfrak S(n)=\prod_{p\mid n}\frac p{p-1}
                 \prod_{p\nmid n}\frac{p(p-2)}{(p-1)^2}.
\]
We need both \(\mathcal A\ll\mathfrak S(n)\) and \(\mathcal A\ll_\nu\mathfrak S(n)P^\nu/m\). Here are the local calculations. A unit Gauss sum from \(d\) is zero unless \(q/d\) is squarefree and coprime to \(d\); otherwise its magnitude is \(\sqrt d\). This follows by Möbius inversion and the primitive Gauss identity. At primes outside \([h_1,d]\) only the unramified choices of levels 0 and 1 occur. Their absolute-sum factor divided by the signed pole factor is 1 for \(p\mid n\), and \(1+2/[p(p-2)]\) otherwise. This product converges effectively. An unmatched positive conductor level must be 1 against 0. Its normalized magnitude is zero if \(p\mid n\) and \(1/(p-2)\) otherwise. Thus \(m\) on the support is odd squarefree. At a shared level \(p^j\) the product of the first two magnitudes is \(p^j\). At \(p\mid n\) bound the last transform by \(\varphi(p^j)\). Otherwise it vanishes unless it is primitive or the level-one Ramanujan case, giving ratio at most \(p^{1-j/2}/(p-2)\) for odd \(p\). This is at most 1 for \(p\ge5\), and at most \(\sqrt3\) for \(p=3\). These estimates prove both claims: in the second one pay \(\prod_{p\mid m}p/(p-2)\ll_\nu P^\nu\) using a finite cut on the primes and \(m\le P^2\). They apply before taking the \(\xi\) integral by majorizing its absolute value on the slot's interval. [Pintz I, §§4,7](https://arxiv.org/pdf/1804.05561)

## 3. A diagonal estimate for the regular square

Keep a subset of the regular zeros and let \(R_\psi(\xi)\) be the sum of their models for each primitive \(\psi\). Let \(V(a/q+\xi)\) be the corresponding part of the induced arc expansion. At **each fixed** \(q,\xi\) character orthogonality gives exactly
\[
 \sum_{(a,q)=1}|V(a/q+\xi)|^2
 =\frac1{\varphi(q)}\sum_{\chi\bmod q}|\tau_q(\bar\chi)|^2
                      |R_{\chi^*}(\xi)|^2 .                           \tag{6}
\]
Indeed the off-diagonal quotient is a nontrivial character and translating by a unit on which it is nontrivial leaves its sum invariant. The map from inducing primitive characters to characters of \(q\) is injective. The coefficient \(e(-n\alpha)\) has modulus one, so this arc \(L^2\) norm bounds a regular-square coefficient. For cross terms use Cauchy–Schwarz on the same arcs.

For each \(d\), summing the surviving diagonal coefficients over \(q=dj\le P\) costs
\[
 \sum_{\substack{j\le P/d\\(j,d)=1}}\frac{d\,\mu^2(j)}{\varphi(dj)}
 \le \frac d{\varphi(d)}\sum_{j\le P}\frac{\mu^2(j)}{\varphi(j)}
 \ll_\nu P^\nu .
\]
For instance use \(n/\varphi(n)\ll_\tau n^\tau\) at both factors and absorb the harmonic sum. These elementary inequalities are effective by splitting primes at a computable threshold. By (6), slotwise Plancherel and the triangle inequality,
\[
 Y^{-1/2}\|V\|_{2,\mathfrak M}
 \ll_\nu P^\nu\left(\sum_\psi
       \left|\sum_{\rho\ \mathrm{in\ subset\ for}\ \psi}Y^{-u}\right|^2
               \right)^{1/2}.                                        \tag{7}
\]
The power \(\nu\) can be arbitrarily small. At a cumulative depth \(v\) write \(F(v)\) for the full zero count and \(I(v)\) for the **maximum count of a single character**. The vector count in (7) is at most \(\sqrt{F(v) I(v)}\), since \(\sum n_\psi^2\le (\max n_\psi)\sum n_\psi\). This diagonal is finer than the conductor diagonal that led to AF4's \(146881/34336\).

We do not charge \(P^\nu\) to a shallow–shallow pair. Put \(u_0=1/100\). If \(L\) is the contribution of \(u\le u_0\), its squared Fourier coefficient is bounded directly by \(O(\mathfrak S(n)Y(\sum_{\rm shallow}Y^{-u})^2)\) using §2. For \(H\), the complementary contribution, use (7). For \(2LH\), use (7) on both parts, bounding the shallow vector by the unweighted shallow count. Every deep estimate in §4 has a **strict extra power of \(P\)** because \(u\ge u_0\). This pays the extra \(P^\nu\) on the shallow factor of the cross product. The shallow contribution is never multiplied by a growing number of depth intervals.

Partition conductors into a fixed number \(J\) of power intervals \(P^\alpha\le d\le P^{\alpha+1/J}\), choosing disjoint endpoints. Let \(T=16\max(P^{1-\alpha},P^s)\). Suppress adjustable slope errors for now. The full and fixed-modulus bases have exponents \(1+\alpha,1\) in \(P\). Applying (3) to the full set and to a **single** character gives respective slopes (per \(v\))
\[
 \begin{split}
 F_\alpha&=\tfrac34\left(\tfrac{\alpha}{1-2v}
 +\tfrac{2\alpha}{(1-2v)(1-4v)}+\tfrac{2(1-\alpha)}{1-4v}\right),\\
 I_\alpha&=\tfrac34\left(\tfrac{\alpha}{1-2v}+\tfrac{2(1-\alpha)}{1-4v}\right).
 \end{split}
\]
Their half-sum is **exactly** \(C_P(v)=3/[2(1-4v)]\), independently of \(\alpha\). Before taking the half-sum, both counts must refer to the same conductor interval. Summing the norms of these finitely many intervals is permitted. The full slope is maximal at \(\alpha=1\), giving \(F_0^*(v)=3(3-4v)/[4(1-2v)(1-4v)]\).

If a family and a fixed modulus satisfy the density estimate with slope \(A\), put \(t=Av\). The local zero count also gives \(I(v)\ll P^{1-\alpha+o(1)}\) for one character. The doubled exponent in the norm is at most
\[
 (1+\alpha)t+\min(t,1-\alpha)\le
 \begin{cases}t(3-t)&t\le1,\\2t&t\ge1.\end{cases}                   \tag{8}
\]
For the first inequality split at \(\alpha=1-t\); for the second use \(1-\alpha\). Here \(o(1)\) includes the adjustable \(s,1/J\) and logarithms. Use \(A=2\) up to \(v=5/26\), then \(A=12/5\). Beyond \(1/2\) the total full count is \(P^{1+\alpha+o(1)}\) and the count for a character is \(P^{1-\alpha+o(1)}\), giving a norm exponent of 1.

## 4. Repulsion, the linear terms and the rational schedule

Test at \(P\) for a real zero with \(\Delta<h\), where \(h>0\) will be chosen independently of the block. If one exists write \(r=P^\vartheta\). Fix \(0<f\le1/2\). The small-conductor case has \(\vartheta\le f\). For the general height of §2, \(d(|\gamma|+2)\le18P^{1+s}\) and \(\operatorname{cond}(\chi_1\psi)\le rd\), so (4) and the following repulsion statement in §1 give, at \(u\le v<1/7\),
\[
 \Delta\gg_e P^{-(K(\vartheta)+O(e+s))v/(1-6v)},\qquad
 K(\vartheta)=3(2+3\vartheta)/8 .                                    \tag{9}
\]
Indeed \(D\le 18^{3/4}P^{K(\vartheta)+3s/4}\) and \(\log P/\log D\) is bounded below. In a linear term the same proof at height \(16P^s\) replaces \(K(\vartheta)\) by \(3(3\vartheta+2\log_P d)/8\). We use (9) only when a regular zero was counted at the sublevel. The maximal general \(K\) is \(21/16\) for small conductors and \(15/8\) for large ones.

For any finite vector-valued collection whose weights are coordinate vectors \(e_\psi\), with a fixed conductor and depth restriction, the exact layer integral is
\[
 \sum_{\rho}P^{-Bu}e_\psi=B\log P\int_0^\infty
                   P^{-Bv}\sum_{u\le v}e_\psi\,dv.                    \tag{10}
\]
It also holds for nonnegative scalar weights. Apply the triangle inequality in the integral. To estimate a relative power \(\Delta^\mu\), use (9) at a nonempty sublevel and freeze the count and the repulsion bound at the right endpoint of the strip in the remaining tail. A slope surplus \(\lambda>0\) leaves an integral at most \(B/\lambda\). On a strip starting at \(v_0>0\), part of the surplus yields an extra power \(P^{-c}\). Alternatively obtain absolute savings \(P^{-\vartheta/4}\) (norm) or \(P^{-\vartheta/2}\) (scalar) and use (4), paying its logarithm from the surplus.

Set \(u_0=1/100,\ z=4/45,\ b=23/200,\ c=5/26,\ x=1/10\), and \(A=12/5\). The following bounds include the price of \(\Delta^{1/2}\) for a regular vector in the small case. Depths start just above the preceding right endpoint.

| Right endpoint | Count or norm slope | Upper bound on the required \(B\) |
|---|---|---:|
| \(u_0\) | unweighted \(F_0^*(u_0)=925/392\), with (9) | \(112675/36848\) |
| \(z\) | \(C_P(v)\), with (9) | \(3465/928\) |
| \(b\) | \(C_P(v)+1/(8v)\) including (4) | \(\max(3465/928,800/207)\) |
| \(c\) | \(3-2v+1/(8v)\) by (8) | \(8871/2300\) |
| \(1/2\) | \(\max(A,A(3-Av)/2)+1/(8v)\) by (8) | \(961/260\) |
| all greater depths | exponent 1 before \(P^{-1/8}\) | \(9/4\) |

Both terms in the relative rows increase with \(v\). For \(F_0^*\) write the numerator \(3-4v=(1-4v)+2\) before dividing. The two prices at \(z\) agree, \(K/[2(1-6z)]=1/(8z)=45/32\) at \(K=21/16\). The middle function \(C_P(v)+1/(8v)\) is convex. An independent cleared certificate uses \(B_0=3867/1000\) and
\[
 1000\big[(B_0v-1/8)(1-4v)-3v/2\big]
       =-15468v^2+2867v-125=:p(v).
\]
Here \(p(b)>0\) and \(p(v)-p(b)=(b-v)[15468(v+b)-2867]\ge0\) for \(z\le v\le b\). In the Jutila row both terms decrease. In the Huxley row the undamped slope is at most \(198/65\). These checks include the change of face at \(Av=1\).

For a linear pair fix the real slot \(h_1\in\{1,r\}\), then a divisor \(a\mid h_1\), and put \(k=h_1/a,\ \kappa=\log_P k,\ y=\log_P a\). The other conductor is \(d=kb'\). Subdivide \(t=\log_P b'\) in intervals of width \(1/J\), including \(b'=1\). There are effectively \(O_\nu(P^\nu)\) choices of \(a\), and the arithmetic coefficient of §2 contains \(P^{-y-t}\). Huxley's common-divisor estimate with \(Q=kP^{t+1/J}\) gives the count exponent \(A(\kappa+2t)v\), up to the adjustable losses. At \(u_0\le v\le x\), after the relative charge the total exponent is bounded by
\[
 v\left[A\kappa+\frac{3(3\vartheta+2\kappa)}{8(1-6v)}\right]-y+
 t\left[2Av-1+\frac{3v}{4(1-6v)}\right].
\]
The positive terms in the last bracket sum to at most \(267/400\). Drop the \(t\)- and \(y\)-terms and use \(\kappa\le\vartheta\le1/2\). Between \(x\) and \(1/5\) use (4) with charge \(1/4\). Here \(2Av\le24/25\) still absorbs \(t\). From \(1/5\) upward sum \(1/(ab')\) over the arithmetic row (at most \((1+\log P)^2\) after allowing all \(a,b'\)); for each \(d\) use Huxley with \(k=Q=d\) at linear height. Beyond \(1/2\) the fixed-modulus count is \(O(P^{1+s}\log(2P))\). In the very shallow range use the *unweighted* full count to avoid a divisor power. This gives the scalar schedule including the price of \(\Delta\).

| Right endpoint | Upper bound on required \(B\) | Value |
|---|---|---:|
| \(u_0\) | \(F_0^*(u_0)+K/(1-6u_0)\) | \(8650/2303\) |
| \(x\) | \(A/2+(15/16)/(1-6x)\) | \(567/160\) |
| \(1/5\) | \(A/2+1/(4x)\) | \(37/10\) |
| \(1/2\) | \(A+5/4\) | \(73/20\) |
| all greater depths | \(2(1+1/4)\) | \(5/2\) |

For \(P^f<r\le P\) we need an error smaller than a fixed multiple of the unattenuated main term. For both shallow sums use the small positive relative power \(1/10\). Their required budget is \(F_0^*(u_0)+(15/8)/[10(1-6u_0)]=23575/9212\). Above \(u_0\) the regular slopes in the first table suffice without a charge. For the linear term use the arithmetic row, the fixed-modulus estimate \(A\) and the deep count throughout this positive-depth range. Each has strict power savings.

The maximum of all displayed budgets is \(800/207<B_0<B=387/100\), with \(B-800/207=109/20700\). For specificity take \(s=e=\nu=10^{-12},\ J=10^{12},\ j=16\cdot10^{12}+1\). Finite factors such as \(16\) or the number of conductor intervals enter the multiplicative constant. Logarithms to any fixed power cost \(P^\nu\) above an effective threshold. Here is a deliberately loose bound for the slope perturbations. In the two Pintz count exponents the powers of \(M,K,T\) before multiplication by \(3/4+e\) have denominators at least \((1-2b)(1-4b)>2/5\); the shifts in their three logarithms in base \(P\) cost \(1/J,2/J,s\) apart from absolute prefactors. In the linear relative strip \(1-6x=2/5\), and in the norm relative strip \(1-6z=7/15\). In the hybrid rows \(A\le12/5\), the base exponents are at most \(2+2/J+s\), and padding a count costs at most \((2/J+s)Av+3e\). The induction, divisor, ordinate-log and row sums above \(u_0\) use fewer than twenty factors \(P^\nu\) in (5)–(10), including the mixed norm. Thus \(2000\cdot 10^{-12}/u_0+10^{-5}<(B-B_0)/2\) covers these perturbations and raising the small-conductor relative powers by \(10^{-6}\). Below \(u_0\) only log-free bounds were used; their errors multiply \(v\).

It follows from (10) that the small-case shallow scalar and shallow unweighted regular sums are \(O(\Delta^{1+\tau})\) and \(O(\Delta^{1/2+\tau})\) respectively, with \(\tau=10^{-6}\). The corresponding larger-depth sums have the same bounds with an extra \(P^{-c_1}\), where \(c_1=10^{-6}\) suffices after the displayed losses. In the absolute strips use (4) to pass to these relative powers. The large-case shallow bounds are \(O(\Delta^{1/10})\), with a power saving for the other terms. By the mixed estimate following (7), the close-zero regular contribution is \(O(\mathfrak S(n)Y\Delta^{1+\tau})\) in the small case, and \(O(\mathfrak S(n)Y(\Delta^{1/10}+P^{-c_1/2}))\) in the large case, with (5) absorbed at the appropriate height using (4). These constants were obtained with the preliminary bound \(h<c_7/4\) and are independent of the final \(h\). Halve \(h\) effectively until both relative errors consume less than half the corresponding main-term constants in §5, also requiring \(Bh<1\).

## 5. Positivity and minor arcs with a close zero

The completed pole integral \(J=\int W(y/Y)W((n-y)/Y)\,dy\) is at least \(Y/16\) by the plateau on \([n/2-Y/32,n/2+Y/32]\). The even singular series is at least \(2\prod_{m\ge2}(1-1/m^2)=1\). Let \(J_{01}\) and \(J_{11}\) insert respectively \(y^{-\delta}\) and \([y(n-y)]^{-\delta}\) in \(J\). With \(G=\delta\log Y=B\Delta<1\), we have \(J_{01}\le J,\ J_{11}\le e^{-G}J\), since \(y(n-y)\ge Y^2/64\) on the support. The completed signed real terms are
\[
       \mathfrak S(n)J-2\mathfrak S_{01}J_{01}+\mathfrak S_{11}J_{11}.
\]
At primes outside \(r\) all signed factors are the pole factors of §2. The mixed term vanishes unless \(r\) is odd squarefree and \((n,r)=1\). On its support both coefficient ratios to \(\mathfrak S(n)\) are at most \(\prod_{p\mid r}(p-2)^{-1}\le\sqrt{3/r}\) in absolute value. At the square the product character is principal; the transform is the Ramanujan sum at \(n\). Its ratio at a conductor prime \(p^j\) has magnitude at most one, with bound \(1/(p-2)\) if \(p\ge5\) and \(p\nmid n\). These facts follow from \(c_{p^j}(n)=\varphi(p^j),-p^{j-1},0\) according as \(p^j\mid n,\ p^{j-1}\Vert n\), or \(p^{j-1}\nmid n\). A primitive quadratic conductor is odd squarefree apart from its possible factor \(4\) or \(8\), hence \(r\le24r^*\) for \(r^*=\prod_{p\mid r,\;p\ge5}p\). Since \(r>400000\), the signed expression is at least \(G\mathfrak S(n)J/2\) everywhere (use \(1-e^{-G}\ge G/2\)), and at least \(2\mathfrak S(n)J/3\) when \(r^*\nmid n\). [Montgomery–Vaughan, §§5–6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz, §7](https://arxiv.org/pdf/1804.05561)

The cost of completing the real-model integrals and moduli is \(O_\epsilon(Y^{1+\epsilon}(n,r)/P)\). Indeed for each \(q\) the omitted integrals cost \(O(Y\min(1,q/P))\) by the real-model decay, including \(q>P\). Bound the minimum by \((q/P)^{1-\lambda}\) with \(0<\lambda<1\). At the fixed conductor the square coefficient is at most \(r(n,r)/\varphi(r)^2\), and the mixed coefficient is at most \(r/\varphi(r)^2\) on its support. In \(q=rm\), \(r^{1-\lambda}\) is thus absorbed except for the gcd and the totient correction. For squarefree \(m\) coprime to \(r\) the Euler increments after weighting are \(O(p^{-1-\lambda})\) for \(p\nmid n\) and \(O(1)\) for \(p\mid n\). Use the effective elementary prime-product bound \(O_\epsilon(Y^\epsilon)\) for the finite factors and \(P^\lambda\), first taking \(\lambda\) sufficiently small. The pole case sets \(r=1\).

If \(r\le P^f\), completion is \(o(Y\Delta)\) by (4) and \(1-3f/2\ge1/4\). If \(r>P^f\), remove the multiples of \(r^*\) and the \(n\) for which \((n,r)>P^{3/4}\). The latter lie on progressions of step \(d\mid r,\ d>P^{3/4}\). Completion is \(o(Y)\) on the remaining integers. The induction error in §2 is also \(o(Y\Delta)\) in the small case since \(5/2<B-f/2\). On all retained even integers the real major-arc contribution is consequently \(\gg Y\Delta\) or \(\gg Y\), respectively.

For an exception to the two-prime sum, the nonnegative convolution can contain only terms with at least one \(p^j,\ j\ge2\). There are \(O(\sqrt Y\log Y)\) such powers, each fixing its partner. Thus the entire convolution is \(O(\sqrt Y\log^3Y)\), smaller than either major-arc height by (4). Each retained exception therefore forces a minor coefficient of absolute value \(\gg Y\Delta\) or \(\gg Y\).

Dirichlet approximation on the minor arcs provides a reduced \(a/q\) with \(P\ll q\ll Y/P,\ |\alpha-a/q|\le q^{-2}\) (take upper denominator \(\lceil Y/P\rceil\)). The prime exponential-sum estimate and partial summation give
\[
 \sup_{\mathfrak m}|S|\ll (Y/\sqrt P+Y^{4/5})\log^4Y,\qquad
 \sum_n\left|\int_{\mathfrak m} S(\alpha)^2 e(-n\alpha)\,d\alpha\right|^2
       \ll Y^3P^{-1}\log^{10}Y .                                      \tag{11}
\]
The second inequality uses \(B\ge5/2\), Parseval \(\int|S|^2\le Y\log^2Y\), and Bessel. The same bounds hold for a sharply cut off prime-only sum on a subinterval, by partial summation or subtraction of initial segments (in the latter use the same \(q\) and the bound in terms of the larger endpoint). Prime-power removal costs \(O(\sqrt Y\log^2Y)\) in the supremum. Equation (4) and (11) give \(O_\epsilon(Y^{1+\epsilon}P^{-1+f})\) small-conductor exceptions, and \(O_\epsilon(Y^{1+\epsilon}P^{-1})\) large-conductor exceptions outside the displayed progressions. [Pintz I, Lemma 4.10 and (5.1)](https://arxiv.org/pdf/1804.05561) · [Montgomery–Vaughan, Lemma 3.1 and (3.2)](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz, (2.2)–(2.6)](https://arxiv.org/pdf/1804.09084)

## 6. A fixed-modulus zero sum with damping \(31/4\)

Fix \(R>0,\ b_0>0\). In \(\Re s\ge1-R/\log q,\ |\Im s|\le R\), sum nonprincipal characters modulo \(q\) and count zeros with multiplicity. Write \(\lambda=(1-\Re\rho)\log q\). For effectively large \(q=q(R,b_0)\), if all these zeros have \(\lambda\ge b_0\), then
\[
        \sum_{\chi\ne\chi_0}\sum_{\rho}e^{-M\lambda}
        \le1-\min(b_0/2,1/500),\qquad M=31/4.                        \tag{12}
\]
An empty rectangle contributes zero. The physical height \(R\) is fixed before \(q\) increases. This is the rectangle in Maynard (5.43). His §6, in particular the paragraph at (6.5), covers this height, and his Proposition 3.5 distinguishes its effective thresholds. We use the published Lemmas 6.1–6.3, (6.73), the integer upper counts in Table 1, and the lower bounds on the other rightmost zeros in Table 2. These come from the logarithmic derivative, finite weighted large sieve and finite comparisons. The rectangle extension of the real-simple \(0.44\) region is also stated as Pintz II, Theorem E, with its derivation from Xylouris and Heath-Brown preceding (4.12). Only these effective zero estimates are used here. [Maynard, published paper, §§5–7](https://www.impan.pl/shop/publication/transaction/download/product/83060) · [Pintz II, Theorem E](https://arxiv.org/pdf/1804.09084) · [Heath-Brown](https://doi.org/10.1112/plms/s3-64.2.265)

For \(K=33/50\) define the following rational-exponential functions (decimal constants in this section are exact):
\[
 \begin{aligned}
 B_1(t)&=(1-e^{-Kt})^2/(t^2+1/4),\\
 C_1(t)&=(1-e^{-2Kt})/(6t)+(2Kt-1+e^{-2Kt})/(2t^2)+10^{-6},\\
 B_2(t)^{-1}&=(e^{3.246t}+e^{2.826t})/.210+
                  (e^{1.240t}+e^{1.128t})/.056 .
 \end{aligned}
\]
For \(C_1\) we bounded Maynard's \(\phi_\chi\) by \(1/3\); for a real character at zero use \(C_{1,\mathrm{real}}(0)=K/4+K^2+10^{-6}\). Equation (6.73) gives \(\sum B_2\le11.9288<11.93\) over microrectangles whose rightmost zero has \(\lambda\ge .35\). When the first zero has smaller gap, Theorem E allows just one extra cell and \(11.93+B_2(0)<11.96\).

If \(b_0\le\lambda_1\le .35\), the first zero is real and simple. By (7.12)–(7.13) the lower bounds for the other characters and for the same character are \(1.42,2.19\), respectively, and each is also bounded below by \((12/11-.01)\log(1/\lambda_1)\). In truncated formulations of repulsion the other endpoint is \(\frac13\log\log\log q\); for fixed \(b_0\) this endpoint eventually exceeds \((12/11-.01)\log(1/b_0)\) effectively. Put \(B=1\) in Maynard's (7.14), which is admissible since \(M-1\ge K+2(1.623)\). In (7.9)–(7.14) the total apart from \(e^{-M\lambda_1}\) is bounded by \(\lambda_1^{12/11-.01}\) times the larger of
\[
 11.96\,\frac{e^{-(M-1)1.42}C_1(1.42)}{B_1(1.42)B_2(1.42)},\qquad
 11.96\,\frac{e^{-(M-1)2.19}C_{1,\mathrm{real}}(0)}{B_1(2.19)B_2(2.19)} .
\]
Both are \(<2\). Since \(e^{-Mt}+2t\le1-t/2\) on \([0,.35]\) by convexity and the endpoint checks, this proves (12) here. [Maynard, (7.9)–(7.18)](https://www.impan.pl/shop/publication/transaction/download/product/83060)

For \(\lambda_1\ge .35\) the published Table 2 evaluates (7.42) at \(7.8\). We reevaluate its inequality with \(M=31/4\). In a row \([l,u]\), write \(o,p,L\) for the other-character lower bound, own-character lower bound and integral cutoff. Set \(s=\min(o,p)\),
\[
 V(v)=e^{-Mv}/B_1(v),\qquad R_L=V(L)C_1(L)/B_2(L),\qquad
 D(v)=V(v)C_1(v)-R_LB_2(v).
\]
Equation (7.29) bounds the total cell budget by \(11.93R_L+\sum_{\lambda^{(j,m)}\le L}D(\lambda^{(j,m)})\). The required monotonicity holds for \(M\ge K+2(1.623)\): \(V(v)C_1(v)/B_2(v)\) and \(B_2(v)\) decrease, so \(D(v)\) decreases on \(v\le L\) and \(D(L)=0\). This uses the monotone quotients in Maynard immediately before (7.28), also valid with our uniform upper weight \(C_1\). Start \(t_0=s\), then use each succeeding hundredth through \(L\). Let \(m=1\) when \(u\le.44\), and \(m=2\) otherwise. By Theorem E in the first case \(n_1=n_2=n_3=1\) in (7.20)–(7.22); in the other case the products \(n_1n_2,n_1n_3\) are at most 2. Abel's identity (7.34), the endpoint substitutions (7.39)–(7.41), and dropping the negative term in \(mB_1(l)(V(l)-V(p))\) give the following upper bound:
\[
 11.93R_L + m e^{-Ml}
 +\max_{j\in\{1,m\}}j\,[V(p)C_1(l)-R_L B_2(u)-D(s)]
 +\sum_{i\ge1}N^*_0(t_i)\{D(t_{i-1})-D(t_i)\}.                    \tag{13}
\]
Here \(B_2(\infty)=0\). For \(N^*_0\) take Table 1's column for the greatest lower bound in \(\{.35,.40,.44,.52,.60,.66,6/7\}\) which is \(\le l\). This also deals with the fractional bin beginning at .745. The following table lists \((l,u,o,p,L)\) in thousandths. The last column is a rational upper bound on (13), in millionths. [Maynard, Tables 1–2 and (7.28)–(7.44)](https://www.impan.pl/shop/publication/transaction/download/product/83060)

| \(1000l\) | \(1000u\) | \(1000o\) | \(1000p\) | \(1000L\) | Upper numerator |
|---:|---:|---:|---:|---:|---:|
| 350 | 400 | 1290 | 2100 | 1290 | 842464 |
| 400 | 440 | 1180 | 2030 | 1270 | 996629 |
| 440 | 460 | 1080 | 1660 | 1280 | 978284 |
| 460 | 480 | 1080 | 1530 | 1280 | 968836 |
| 480 | 500 | 1080 | 1470 | 1280 | 960748 |
| 500 | 520 | 1000 | 1400 | 1280 | 988496 |
| 520 | 540 | 1000 | 1340 | 1310 | 856199 |
| 540 | 560 | 920 | 1280 | 1310 | 895781 |
| 560 | 580 | 920 | 1230 | 1310 | 891491 |
| 580 | 600 | 920 | 1180 | 1310 | 887856 |
| 600 | 620 | 850 | 1130 | 1340 | 827277 |
| 620 | 640 | 850 | 1090 | 1340 | 824689 |
| 640 | 660 | 790 | 1040 | 1340 | 887728 |
| 660 | 680 | 790 | 1000 | 1360 | 812898 |
| 680 | 700 | 790 | 960 | 1360 | 811564 |
| 700 | 720 | 745 | 930 | 1360 | 874346 |
| 720 | 740 | 745 | 910 | 1360 | 873380 |
| 740 | 760 | 745 | 890 | 1360 | 872641 |
| 760 | 780 | 760 | 860 | 1360 | 849316 |
| 780 | 800 | 780 | 840 | 1360 | 820780 |
| 800 | 820 | 800 | 830 | 1360 | 795760 |
| 820 | 860 | 820 | 827 | 1360 | 773091 |
| 860 | ∞ | 860 | 860 | 1440 | 545119 |

Every entry is \(<499/500\); the largest upper bound is \(996629/10^6\). For reproducibility all function evaluations in the lab use outward rational intervals. For \(e^{-a}\), evaluate the alternating Taylor polynomials of degrees 13 and 14 at \(a/32\in[0,1]\), then square five times. Products take the minimum and maximum of all four endpoint products; inversion requires a strictly positive lower endpoint. Rounding outward to the grid \(10^{-15}\) after each operation gives the printed integers. Independent Lean evaluation encloses \(e^{-10^{-6}}\) by the degree 3 and 2 Taylor bounds and forms each exponential by binary powering on a \(10^{-21}\) grid. This proves the finite arithmetic in (12)–(13); the analytic signs and the link with the rectangle count come from the displayed derivation.

## 7. The remaining branch, dyadic summation and localization

Suppose the test in §4 finds no real zero of conductor \(\le P\) with \(\delta\log P<h\). Put \(X'=2Y\). For \(0<\eta\le4/31,\ \eta<w\), begin with Pintz I, Theorem 1, at \(P_0=X'^w\), choosing any sufficiently small fixed \(e'>0\) with \(w<4/9-e'\) and \(w-e'>\eta\). It supplies \(X'^{w-e'}\le P'\le X'^w\). On \(X'/4<n\le X'/2\) the prime-only major coefficient of \(\sum_{X'^{1-\epsilon_0}<p\le X'}(\log p)e(p\alpha)\) has pole \(\mathfrak S(n)n\) and the pairs in (2.10),(2.12) of that paper. For depth cutoff \(H_0/\log X'\) and height cutoff \(U\ge2\) its errors are
\[
 O_{e'}(\mathfrak S(n)X'e^{-c_{e'}H_0})+
 O(\mathfrak S(n)X'\log U/\sqrt U)+O_{e'}(X'^{1-\epsilon_0}).
\]
Each retained conductor satisfies \(d/(d,n)\le U\); if its partner is the pole then \(d\le\sqrt U\) by (1.22). For fixed \(U,H_0\), no character of these bounded conductors, including zeta, has a zero this close for effectively large \(X'\), by the fixed-modulus zero-free region and the explicit quadratic gap of §1. Thus all non-pole terms left are pairs of nonprincipal zero slots. Their signed singular coefficients have absolute value at most \(\mathfrak S(n)\) by (7.7) of the same paper; the error bounds and effective starting point are those stated before (2.9) and in Theorem 1. [Pintz I, Theorem 1 and Main Lemma](https://arxiv.org/pdf/1804.05561) · [Thorner–Zaman, §2](https://arxiv.org/pdf/2208.11123v4)

The total list of candidate slots of height at most \(U\), counting multiplicity, has cardinality \(\le K_0(H_0,U,e')\) effectively, by (3) with \(M=X'^w,\ K=M^2,\ v=H_0/\log X'\). Write \(L=\operatorname{lcm}(1,\dots,\lfloor U\rfloor)\). Each retained conductor divides \(Ln\), since \(d/(d,n)\mid L\). For every subset of this fixed list with conductor lcm \(D>X'^\eta\), remove the progression \(D/(D,L)\mid n\). Its step exceeds \(X'^\eta/L\); there are at most \(2^{K_0}\) such progressions. For a remaining \(n\) the lcm of all its retained conductors is \(D\le X'^\eta\) (empty lcm \(=1\)). They induce together to \(q=D\lfloor X'^\eta/D\rfloor\), where \(X'^\eta/2\le q\le X'^\eta<P\) eventually. Distinct primitive sources induce distinct characters on this modulus. Additional Euler factors have their zeros on \(\Re s=0\), so their near-one zeros and their multiplicities are preserved.

For every fixed \(R\), all nonprincipal zeros in Maynard's rectangle at this \(q\) satisfy \(\lambda\ge b_0=\min(1/50,h\eta/(2w))\) eventually. For the possibly exceptional real zero this follows from the test and \(\log q\ge(\eta/2)\log X'\); for the other zeros apply the fixed-modulus region with denominator \(\log\max(q,qR)\) in Thorner–Zaman. Set \(\gamma=\min(b_0/2,1/500)\). This is independent of \(R,H_0,U\). Take \(R>\max(U,H_0,1)\), large enough to contain the retained slots in the coordinates at \(q\). Since \(M\log q\le M\eta\log X'\le\log X'\), (12) gives \(\sum_{\rm retained}X'^{-u}\le1-\gamma\). In the explicit formula the beta integral for a pair has absolute value at most \(\int_0^1 t^{-u_i}(1-t)^{-u_j}\,dt=1+O(H_0/\log X')\), uniformly for fixed \(H_0\). For example, differentiate under the integral with \(u_i,u_j\le1/4\), whose first derivative majorants are integrable. On this block \(n^{-u_i-u_j}/X'^{-u_i-u_j}=1+O(H_0/\log X')\) also. The total loss of all ordered pairs is thus at most \(((1-\gamma)^2+o(1))\mathfrak S(n)n\). Choose \(H_0\) and \(U\) successively so the two constant-size remainders consume less than half the margin, then increase \(X'\) effectively to handle the remaining errors and (12). Positivity follows uniformly outside the displayed progressions. By (11) with \(P'\), the residual exceptional count is \(O_{e'}(Y^{1-w+e'}\log^{10}Y)\).

For (1) take \(f=1/2,\ \eta=4/31\). The small-conductor energy saving is \((1-f)w=50/387\); the multiples of \(r^*\) have saving \(fw=50/387\). These exceed the target by \(2/11997\), which absorbs the power and logarithmic losses. The large-conductor gcd progressions have total count \(O_\epsilon(Y^{1+\epsilon}P^{-3/4})\) on a full block, and the large-conductor energy saving is \(w\). In the remaining branch the bounded collection of progressions costs \(O(Y^{1-\eta})\) with **no** logarithmic loss; take \(e'<w-\eta\) for the energy. Take the maximum of the computable constants and thresholds for the three alternatives. Computing this maximum requires no classification of a particular block or decision about a zero exactly on the test boundary. Summing the block bounds geometrically and bounding the finite initial segment by its length proves (1).

More generally let \(w_s=1/B_s\) be the small-case width and \(g=f w_s\) the splitting exponent in \(Y\). The charges from the large-case multiples, the small-case energy and (12) impose respectively \(\eta\le g,\ \eta\le w_s-g,\ M\eta\le1\) in this schedule. For fixed \(w_s\), \(\min(g,w_s-g)\) is maximized at \(f=1/2\). With \(B_s=B_l=B_n=387/100\) and \(387/775<f\le1/2\), both close-case charges have strict slack at \(4/31\). Thus the value in (1) attains the cap of the present fixed-rectangle certificate. The common width and the choices \(z,b,x\) above are simultaneous witnesses. Changing a width or \(f\) cannot raise that cap without another no-close estimate. One can also pretest at \(w_l=w_n=100/501\): choose \(h_l\le h_s w_l/w_s\); a positive test with \(r\le Y^g\) identifies the same simple zero at \(Y^{w_s}\), and otherwise §5 applies at the larger \(B_l\). The no-close test still has \(w_n>4/31\).

For (2) first take integral \(X\), put \(Y=X+H\), so \(Y/2\le X\). For any step \(D\ge1\) the exact number of multiples in \((X,X+H]\) is \(\lfloor(X+H)/D\rfloor-\lfloor X/D\rfloor\le H/D+1\). Write \(g=fw\) and choose \(\eta=\min(g,4/31)\). The large-conductor multiples cost \(O(HY^{-g}+1)\); its gcd progressions cost \(O_\epsilon(Y^\epsilon(HP^{-3/4}+1))\). The no-close progressions cost \(O(HY^{-\eta}+1)\), since their number depends only on the chosen constants. For each branch the full-block energy in (11) still bounds the energy on the window. The corresponding counts are bounded by \(O_\epsilon(Y^{1-w+g+\epsilon})\), \(O_\epsilon(Y^{1-w+\epsilon})\) and \(O_{e',\epsilon}(Y^{1-w+e'+\epsilon})\). Set
\[
 g=(\theta-1+w)/2,\qquad f=g/w .
\]
Then \(0<g\le w/2\) and \(w-g-(1-\theta)=g\). Take \(d<\min(g,4/31)\), then choose \(e',\epsilon\) sufficiently small in the strict margins. Since \(X\le Y\le2X\), the terms above are \(O_{\theta,d}(X^{\theta-d})\), including the progression endpoint costs. For real \(X\), rounding the start and length changes at most two endpoints. At \(\theta=3/4\), the permissible \(d\) include \(1/250\). At \(\theta=1\) the endpoint saving \(4/31\) itself also follows directly from (1).

## 8. Kernel and arithmetic certificates

The package uses Lean 4.36.0 and its shipped libraries. The executable count in PrimePairs is proved equivalent to failure of a sum of two primes on even \(n\ge4\). The package proves finite character-column cancellation, the bilinear Gram identity, the column second-moment inequality, the common-divisor arithmetic, the period after dividing out a fixed gcd, the size of the lifted modulus, the height and linear polygons, the quantitative schedule and the interval calculation in §6. The real exponential enclosure used by the finite calculation follows from the alternating Taylor bound described there. The lab also constructs the actual characters for all moduli through 44 and checks the Gram entries and induced Gauss norms by exact reduction modulo cyclotomic polynomials.

The global theorem takes the Fourier decomposition, pointwise gap, discard budget and squared minor energy as analytic inputs. It removes proper prime powers, charges each remaining exception and sums the dyadic blocks including the finite prefix. For a block with \(Y=2^{k+1}\), the required integer factor \(2^{4\lfloor k/31\rfloor}\) is at most \(Y^{4/31}\). The preceding proof constructs the inputs with effective constants in all three cases. Take the signed minor coefficient (real by symmetry) and the absolute regular contribution as allowance; a main-term gap is needed only at retained even inputs. The odd inputs need no pointwise major-arc lower bound. In the no-close branch the bounded number of progressions permits the endpoint \(4/31\) exactly. The local theorem uses the actual floor window, bounds the union of the discarded progressions by their exact counts and applies the same energy inequality. Its integer scale \(2^{a(\lfloor\log_2X\rfloor\mathbin{\rm div}b+1)}\) is between \(X^{a/b}\) and \(2^aX^{a/b}\) for \(X\ge1,\ b>0\). The analytic estimates about \(L\)-functions and the real Fourier integrals are proved or cited in the manuscript; their instantiation is outside the Lean kernel statement. [Global transfer](../../lean/SubLuEffectiveGoldbach1Plus1/SubLuEffectiveGoldbach1Plus1/Transfer.lean) · [Local transfer](../../lean/SubLuEffectiveGoldbach1Plus1/SubLuEffectiveGoldbach1Plus1/Localization.lean) · [Schedule](../../lean/SubLuEffectiveGoldbach1Plus1/SubLuEffectiveGoldbach1Plus1/Schedule.lean) · [Rectangle certificate](../../lean/SubLuEffectiveGoldbach1Plus1/SubLuEffectiveGoldbach1Plus1/ZeroSum.lean)

From the package directory run the first three commands. Run the fourth from this track directory. The axiom audit traverses every declaration owned by an imported package module and accepts only the transitive dependencies \(\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}\). The lab compares its full regenerated JSON with the stored certificate. [Axiom audit](../../lean/SubLuEffectiveGoldbach1Plus1/VerifyAxioms.lean) · [Laboratory](effective_sub0879_lab.py) · [Rational results](results.json)

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubLuEffectiveGoldbach1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 effective_sub0879_lab.py --verify
~~~
