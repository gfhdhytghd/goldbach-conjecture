# Two scales of arcs for the effective binary Goldbach exceptional set

Let \(E_{\mathbb P}(Z)\) count the even integers \(4\le n\le Z\) for which there are no primes \(p,q\ge2\) with \(p+q=n\). Equal primes are allowed. Write \(E(X,H)\) for the same count in \(X<n\le X+H\).

**Theorem 1.** There is an effectively computable absolute \(C\) such that, for every real \(Z\ge4\),
\[
                       E_{\mathbb P}(Z)\le C Z^{21/26}.
\]
Here \(21/26=0.8076923076\ldots<17/21<5/6\). There is no epsilon in this exponent.

**Theorem 2.** For real \(X\ge2\), if \(3/5<\theta\le1\), \(H=\lfloor X^\theta\rfloor\), and
\[
                  0<d<\min\{1/100,(\theta-3/5)/2\},
\]
then \(E(X,H)\ll_{\theta,d}X^{\theta-d}\) effectively. For example
\(E(X,\lfloor X^{13/20}\rfloor)\ll_{\rm eff}X^{321/500}\).
Theorem 1 also gives \(E(X,H)\ll X^{21/26}\) for \(H\le X\).

The real singularities have induced columns on many denominators. This rules out a shortcut in which their entire intermediate-arc second moment has a power saving. We keep the square of these columns in the main term all the way to the second scale. We estimate the remaining intermediate coefficient in mean square. A fixed-modulus estimate bounds one factor and a primitive-family estimate bounds the other. In the inner linear term, matching at the primes of the exceptional conductor gives a family with small **pairwise quotient conductors**.

## 1. Inputs and effective choices

Write \(Y/2<n\le Y\), \(L=\log Y\), \(e(x)=\exp(2\pi i x)\), \(u=1-\Re\rho\), and \(\gamma=\Im\rho\). A conductor always refers to a primitive character, including the character of conductor 1 for zeta. Count zeros with multiplicities. Write \(A=12/5\). We use the following estimates with arbitrarily small, fixed rational \(\epsilon>0\).

* Up to conductor \(Q\) and height \(T\ge3\), Jutila's log-free count at \(u\le v\le1/5\) is \(\ll_\epsilon (Q^2T)^{(2+\epsilon)v}\). For characters at one modulus \(q\) the base is \(qT\). Huxley's count for \(k\mid d,\ d\le Q,\ 0<v\le1/2\) is \(\ll_\epsilon(Q^2T/k)^{Av+\epsilon}\). This includes the fixed conductor case \(k=Q\). A fixed modulus has one lift of each primitive character of conductor dividing it. The number of zeros per character in a unit ordinate interval at \(t\) is \(O(\log(2d(2+|t|)))\). The large-values bounds, large sieve, functional equation and unit-interval count have effective constants. [Jutila, On Linnik's constant, (1.7)–(1.8)](https://journals.msp.org/mscand/article/download/1943/1942/1974) · [Huxley, Large values of Dirichlet polynomials III, (1.1)](https://matwbn.icm.edu.pl/ksiazki/aa/aa26/aa2648.pdf)
* For a family of conductors at most \(Q\) with pairwise quotient conductors at most \(K'\), and \(0<v<1/5\), the count is
\[
 \ll_\epsilon\big(Q^{1/(1-2v)}
        (K')^{1/((1-2v)(1-4v))} T^{2/(1-4v)}\big)^{(3/4+\epsilon)v}. \tag{1}
\]
We use the effective Burgess-based Theorem 1, including its full-family specialization \(K'=Q^2\). Lemma 1 controls repeated zeros at cost \(O(1+v\log(2QT))\), absorbable in a slope loss. In each application use the explicit zero-free region below at the family cap \(\max(Q,3)\). Set aside its one possible real zero. For all remaining zeros the region gives \(1-\Re\rho\gg1/\log(2QT)\), which implies the separation in (3.21) because (3.45) gives \(\log X_{\rm detector}\ge(3/8)\log(QT)\). Restoring that zero in the ordinary count costs at most one, and the bound in (1) is at least one. [Pintz, Theorem 1, Corollary 1 and §3](https://arxiv.org/pdf/1804.05552) · [Published version](https://doi.org/10.4064/bc118-14)
* Perform the close-zero test at \(P_{\max}=Y^{2/5}\). If a real zero \(1-\delta\) with conductor \(r\le P_{\max}\) and \(\Delta=\delta L<h\) exists, it is simple, unique and belongs to a primitive real quadratic character \(\chi_1\), with \(r>400000\). Here \(h>0\) will be small and effective. The convention for \(\Delta\) differs from \(\delta\log P\) by the reciprocal of a fixed arc exponent. The explicit region has numerator \(1/9.645908801\) and denominator \(\log\max(P_{\max},P_{\max}|\gamma|)\). Thus all regular zeros in our height ranges have \(u>\delta\) for sufficiently large \(Y\). If \(r\le Y^c\),
\[
            \Delta\ge {100 L\over\sqrt r(\log r)^2}\gg Y^{-c/2}/L.       \tag{2}
\]
For a regular zero of a primitive \(\psi\) of conductor \(d\), put
\(D=(r^2d\,\operatorname{cond}(\chi_1\overline\psi)(|\gamma|+2)^2)^{3/8}\).
For \(u<1/7\), the effective repulsion estimate gives
\[
       \delta\ge (1-\epsilon)(1-6u)(\log 2)\,
                  D^{-(1+\epsilon)u/(1-6u)}/\log D.                    \tag{3}
\]
The principal and exceptional characters themselves are covered by the last cases in the proof. The lower threshold on \(D\) poses no uniformity problem. Indeed \(D\ge r^{3/4}\), and for each bounded \(r\), (2) excludes \(\Delta<h\) effectively once \(Y\) grows. [Thorner–Zaman, Lemma 2.3 and Theorem 2.6](https://arxiv.org/pdf/2208.11123v4) · [Pintz, Theorem 4 and §4](https://arxiv.org/pdf/1804.05552)
* We use Pintz's effective prime major-arc explicit formula, Theorem 1 of part I, and the singular-series Main Lemma in its §7. The numerical Goldbach exceptional-set theorems in part II and in Zhao have ineffective constants. Here only their fixed-modulus zero estimates enter. Section 7 below gives an independent finite calculation at damping \(26/5\). [Pintz I, §§2, 7, 10](https://arxiv.org/pdf/1804.05561) · [Pintz II, §§4, 9](https://arxiv.org/pdf/1804.09084v2) · [Zhao, §§2–3](https://arxiv.org/pdf/2511.05631v2)

In the close case put \(t_0=1/1000,\ \tau=10^{-6},\ \nu=1+2\tau,\ \mu=\nu/2,\ U=1-\tau\). Our two conductor caps are
\[
               c_0=1/100,\qquad R=5/26.
\]
For the global estimate one can use the medium-conductor proof for every \(r\le Y^R\). For the window estimate the small-conductor proof uses its own core up to \(Y^{2/5}\). Larger conductors are handled by a progression count, with the constant-height proof off that progression.

## 2. Arc columns, their norms, and a support inequality

Use arcs \(\mathfrak M(Q)\) with reduced centers \(a/q,\ q\le Q,\ |\xi|=|\alpha-a/q|\le Q/(qY)\) on \(\mathbb R/\mathbb Z\). These sets are nested and the arcs at the largest scale are disjoint for \(2Y^{4/5}<Y\). Fix \(0\le W\le1\), supported on \([1/8,1]\), identically 1 on \([3/16,3/4]\), with sufficiently many continuous derivatives. Its transitions can be normalized integrals of \([x(1-x)]^{j+2}\) rescaled to the transition intervals, so derivative bounds are computable. Put
\[
 S(\alpha)=\sum_m\Lambda(m)W(m/Y)e(m\alpha),\qquad
 B_\rho(\xi)=Y^\rho\int W(t)t^{\rho-1}e(Y\xi t)\,dt .
\]
Write \(M\) for the two columns of the pole and the real zero, with respective signs \(+,-\). The name refers to their singularities; their values can be complex. On the arcs put \(V=S-M\), including induction and truncation errors.

On the units the multiplier for \(\chi\bmod q\) is
\(\tau_q(\overline\chi)\chi(a)/\varphi(q)\). For conductor \(d\mid q\) its magnitude is zero unless \(q/d\) is squarefree and coprime to \(d\), and otherwise it is \(\sqrt d/\varphi(q)\). These facts follow by Möbius inversion and the primitive Gauss identity. Nonunits and replacing an induced column with its primitive prime sum each cost \(O(\omega(q)L)\) per character before the multipliers. Since \(\sum_{\chi\bmod q}|\tau_q(\chi)|^2=\varphi(q)^2\), the combined error is \(O(\sqrt q L^2)\).

For clarity about the second scale, shift the Mellin integral of \(-L'/L\) to \(\Re s=-9/2\). The functional equation and the Dirichlet series at \(11/2\) bound the logarithmic derivative on that line by \(O(\log(2d(2+|t|)))\). Two integrations by parts give a remaining integral \(O(Y^{-9/2}(1+Y|\xi|)^2 L^C)\). The finitely many trivial zeros crossed contribute \(O(1)\) per character, including a possible zero at 0. Horizontal sides tend to zero along heights separated from the ordinates, using the unit-interval count and Mellin decay. For \(|\gamma|>16\max(1,Y|\xi|)\), integrating in \(\log t\) gives
\(|B_\rho|\ll_j Y^{1-u}|\gamma|^{-j}\). For every \(\gamma\), the same variable has phase second derivative \(2\pi Y\xi t\), of constant sign and magnitude \(\asymp Y|\xi|\) on the support. The second derivative estimate, with the trivial integral for \(Y|\xi|\le1\), gives
\[
        |B_\rho|\ll Y^{1-u}(1+Y|\xi|)^{-1/2},\qquad
        \|B_\rho\|_{L^2(\mathbb R_\xi)}\ll \sqrt Y\,Y^{-u}.          \tag{4}
\]
The second bound is Plancherel. For real \(\rho\) repeated integration gains arbitrary inverse powers of \(1+Y|\xi|\).

Choose a fixed small rational \(s>0\) and \(j>30/s+10\). For pointwise estimates truncate at \(16\max(Y^s,1+Y|\xi|)\). For integrated estimates on \(Q=Y^b\) use the **column-dependent, \(\xi\)-independent** cutoff \(T_d=16\max(Y^s,Q/d)\). The nonstationary bound and the unit-interval count make each omitted tail \(O(Y^{-10})\). Both expansions therefore have total pointwise remainder \(O(\sqrt q L^C)\). Over all \(Q\)-arcs its squared norm is \(O(Q^3 L^C/Y)\) by their measure \(O(Q^2/Y)\). For an entire core coefficient the error incurred by squaring is \(O(Q^{3/2}L^C+Q^3 L^C/Y)\) by Cauchy–Schwarz and \(\|S\|_2\ll\sqrt Y L\). This also handles the endpoint core \(Q=Y^{2/5}\).

For any subset of the retained regular zeros let \(V_0\) denote the sum of their induced models, without the remainder. At each \(q,\xi\), summing over reduced \(a\) diagonalizes the columns. After extending each squared integral to \(\mathbb R_\xi\), the weight of a primitive column is bounded by
\(\sum_{m\le Q/d,(m,d)=1}d\mu_{\rm Mob}^2(m)/\varphi(dm)\ll_\epsilon Y^\epsilon\).
Here \(\sum_{m\le Q}1/\varphi(m)\ll\log(2Q)\), by the squarefree-divisor expansion of \(m/\varphi(m)\). In the same character the absolute Fourier inner product is
\[
 |\langle B_\rho,B_{\rho'}\rangle|\ll
      Y^{1-u-u'}(1+|\gamma-\gamma'|)^{-2}.
\]
Indeed its integrand after Plancherel is \(W(t)^2t^{-u-u'}e^{i(\gamma-\gamma')\log t}\) up to constant phases. Two integrations by parts suffice. Every unweighted kernel row sums to \(O(L)\), by the unit-interval count. Using \(2Y^{-u-u'}\le Y^{-2u}+Y^{-2u'}\) and symmetry proves
\[
     \int_{\mathfrak M(Q)} |V_0|^2\ll_\epsilon
                       Y^{1+\epsilon}\sum_{d\le Q,\,|\gamma|\le T_d}Y^{-2u},       \tag{5}
\]
with just the selected primitive zeros in the sum.

For \(r\le Y^c\) and \(d(|\gamma|+2)\ll Y^{b+s}\), (3) with \(\operatorname{cond}(\chi_1\bar\psi)\le rd\) uses
\(K(c,b)=3(3c+2b)/8\) in the exponent of \(Y\). On nonempty sublevels \(u\le v<1/7\) it gives
\(\Delta\gg_\epsilon Y^{-(K(c,b)+O(s+\epsilon))v/(1-6v)}\)
on any compact range inside \(1/7\). The prefactor \(L/\log D\) is bounded below. At all depths the unconditional gap (2) is available. The two costs per unit \(v\) cross at
\[
       z={c\over2(K(c,b)+3c)},\qquad
       {K(c,b)\over1-6z}={c\over2z}=K(c,b)+3c.                       \tag{6}
\]
Here \(z<1/7\) since \(K(c,b)>c/2\). Use repulsion up to \(z\), then (2). This charges at most \(K(c,b)+3c\) per unit of gap power in a density **slope**, up to adjustable losses and the logarithm in (2). For \(v\ge1/5\) (2) charges at most \(5c/2\). There is no assumption of an extra multiplicative gap in Jutila's theorem.

## 3. The completed real term and the two-tier energy

For even \(n\) put
\(\mathfrak S(n)=\prod_{p\mid n}p/(p-1)\prod_{p\nmid n}p(p-2)/(p-1)^2\ge1\).
The lower bound follows by comparison with \(2\prod_{m\ge2}(1-1/m^2)=1\). For two primitive slots \(h_1,d\), the coefficient at each inducing modulus is the product of two unit Gauss sums and the additive transform at \(-n\) of their product character, divided by \(\varphi(q)^2\). Write \(\mathcal A\) for the sum of the absolute values of these coefficients. With \(k=(h_1,d),\ b'=d/k\), Pintz's (1.21)–(1.22), (7.7) imply
\[
 \mathcal A\ll\mathfrak S(n),\qquad
 \mathcal A\ll_\epsilon\mathfrak S(n)Y^\epsilon/b',\qquad
 \mathcal A\ll_\epsilon\mathfrak S(n)Y^\epsilon
                          ((d,n)/d)^{1/2}.                              \tag{7}
\]
Indeed his arithmetic parameter dominates both \((b')^2\) and \(d/(d,n)\), and (7.7) compares the absolute sum with the completed series. This controls variable widths and truncated inducing-modulus sums: use the corresponding bound on the absolute integrals for each pair. [Pintz I, (1.21)–(1.22) and Main Lemma 1](https://arxiv.org/pdf/1804.05561)

Put \(r^*=\prod_{p\mid r,\,p\ge5}p\). A primitive real quadratic conductor has odd part squarefree and 2-part at most 8, so \(r/r^*\le24\). Call multiples of \(r^*\) attenuated. On these targets, an exceptional slot \(h_1=r\) forces \(r^*\mid k\): at \(p\mid r^*\) any nonzero unit Gauss term has \(v_p(q)=1\), and the additive phase there is constant. Summing over units forces \(\psi_p=(\chi_1)_p\), since the latter character has order two. In particular
\[
                 \operatorname{cond}(\chi_1\bar\psi)
                         \mid [r,d]/r^*,\qquad
                 \operatorname{cond}(\chi_1\bar\psi)\le24 b'.           \tag{8}
\]
This local identity holds before taking absolute values.

Write \(J=\int W(y/Y)W((n-y)/Y)\,dy\). Then \(J\ge Y/16\) by integrating over \(|y-n/2|\le Y/32\). Inserting \(y^{-\delta}\) or \([y(n-y)]^{-\delta}\) gives \(J_{01},J_{11}\); both are positive, \(J_{01}\le J,\ J_{11}\le e^{-\Delta}J\) for large \(Y\). Completing the two real columns gives
\[
               \mathfrak S(n)J-2\mathfrak S_{01}J_{01}
                                      +\mathfrak S_{11}J_{11}.           \tag{9}
\]
The mixed series vanishes unless \(r\) is odd squarefree and \((n,r)=1\). In that case its absolute ratio to \(\mathfrak S(n)\) is at most \(\prod_{p\mid r}(p-2)^{-1}\le\sqrt{3/r}\). For the square this ratio is always at most 1. At \(p\mid r^*,\ p\nmid n\) the ratio has local factor \(1/(p-2)\le1/3\). These evaluations follow from the unit Gauss identity: the last transform in the square is the Ramanujan sum \(c_{p^j}(n)\), equal to \(\varphi(p^j),-p^{j-1},0\) for \(p^j\mid n,\ p^{j-1}\Vert n,\ p^{j-1}\nmid n\), respectively. The Euler factors outside \(r\) are the ordinary pole factors. Thus (9) is \(\gg\mathfrak S(n)Y\Delta\) on attenuated targets and \(\gg\mathfrak S(n)Y\) elsewhere, for \(0<\Delta<h<1\). [Montgomery–Vaughan, §§5–6](https://matwbn.icm.edu.pl/ksiazki/aa/aa27/aa27126.pdf) · [Pintz I, §7](https://arxiv.org/pdf/1804.05561)

At level \(Q\), extending all real integrals and moduli costs \(O_\epsilon(Y^{1+\epsilon}(n,r)/Q)\). In fact the width tail, or the missing whole line for \(q>Q\), costs \(\ll Y\min(1,q/Q)\) for the normalized models. Majorize the minimum by \((q/Q)^{1-\lambda}\). At \(q=r\) the absolute square coefficient is at most \(r(n,r)/\varphi(r)^2\), and the mixed coefficient on its support is \(r/\varphi(r)^2\). At \(q=rm\) additional local absolute factors are \(1/(p-1)^2\) off \(n\) and \(1/(p-1)\) on \(n\), for squarefree \(m\) coprime to \(r\). Their weighted Euler increments are \(O(p^{-1-\lambda})\) off \(n\) and \(O(1)\) on \(n\), with product \(\ll_{\lambda,\epsilon}Y^\epsilon\) effectively. Take \(\lambda\) small; the pole alone uses \(r=1\). At the second scale \(Q=Y^{39/100}\) and \(r\le Y^R\), this is \(o(Y\Delta)\) by \(39/100>3R/2\).

**Why the intermediate pole cannot be discarded in squared norm.** For each prime \(P<q\le2P\) and \(|Y\xi|<1/100\), the pole has magnitude \(\gg Y/\varphi(q)\) at every reduced numerator. These neighborhoods lie in the intermediate arcs for \(P_2/P\to\infty\). If \(r<P\), the exceptional column vanishes at all these moduli. Summing over \(a,q\) gives \(\int_{\rm int}|M|^2\gg Y\sum_{P<q\le2P,\ q\ {\rm prime}}1/\varphi(q)\gg Y/\log P\). In particular the proposed \(Y P^{-(1-f)+\epsilon}\) upper bound for the real columns fails for fixed \(f<1\) and small \(\epsilon\).

**The energy after retaining \(M^2\).** For \(r\le Y^R\), take \(P=Y^{1/4},\ P_2=Y^{39/100}\). On \(\mathfrak M(P_2)\setminus\mathfrak M(P)\) the remaining integrand is \(2MV+V^2\). Split this annulus into the four rows below, with lower and upper levels \(Y^a,Y^b\). Subdivision is used only inside the energy estimate. All arcs retain the same real model on overlaps. If \(\alpha=a'/q+\xi\) belongs to such a row, then
\[
        Y^a<q(1+Y|\xi|)\le2Y^b.
\]
The upper bound is by construction and the lower follows since either \(q>Y^a\) or \(qY|\xi|>Y^a\). Rapid decay and the unit Gauss magnitudes give \(|M|\ll_\epsilon Y^{1-a+R/2+\epsilon}\).

For each row we prove
\[
 \sup_{\rm row}|V|\ll_\epsilon Y^{1-a/2+\epsilon}\Delta^\ell,\qquad
 \int_{\rm row}|V|^2\ll_\epsilon Y^{1+\epsilon}\Delta^{2\ell}.          \tag{10}
\]
For the supremum, \(\sqrt d/\varphi(q)\ll_\epsilon Y^\epsilon/\sqrt q\) and (4) save \([q(1+Y|\xi|)]^{-1/2}\) uniformly before summing the fixed-modulus list. Its height \(T=16\max(Y^s,1+Y|\xi|)\) has \(qT\ll Y^{b+s}\). Up to \(1/5\) use Jutila with slope \(2b\); through \(1/2\) use Huxley with slope \(Ab\) (sum over divisors of \(q\)); at larger depths the count is \(\ll_\epsilon Y^{b+s+\epsilon}\). For the integral use (5). Bin \(\log_Y d\) in intervals \([t,t+\iota]\), \(d\le Y^b\); \(T_d\ll Y^{b-t+s}\). The primitive-family bases \(Q_d^2 T\) are at most \(O(Y^{2b+2\iota+s})\). The slopes are now \(4b,2Ab\), the bulk count is at most \(Y^{2b+O(\iota+s+\epsilon)}\), and the damping in (5) is doubled. The conductor in (3) satisfies the same bound \(K(R,b)+O(s+\iota)\) in both uses. By (6), the following three strict tests suffice for the pointwise zero sum:
\[
     2b+\ell[K(R,b)+3R]<U,\qquad Ab+5\ell R/2<U,\qquad
                         b+\ell R/2<1/2.                                \tag{11}
\]
Double these tests for the squared norm. The induction error fits (10) since \((a+b)/2+\ell R/2<1\) and \(3b+\ell R<2\).

Here and below a slope bound is converted to a weighted zero sum by partial summation. On a depth band \((l,h']\), for its own nonnegative cumulative weight \(N(v)\), the expression is
\[
  Y^{-mh'}N(h')+m L\int_l^{h'}Y^{-mv}N(v)\,dv,\qquad m=1\text{ or }2.
\]
On a nonempty sublevel multiply the ordinary bound by the inverse support bound for \(\Delta\) to the asserted power; empty sublevels need no estimate. Integrating \(L Y^{-\sigma v}\) costs \(O_\sigma(1)\) and gives a fixed power gain for \(l>0\). In (10) \(Y^\epsilon\) losses are permitted even at zero. Positive-depth bands and fixed-height cutoffs beyond \(1/2\) use the indicated strict slack. In the scalar shallow estimates below there is no \(Y^\epsilon\) prefactor.

Parseval over **all** \(n\in\mathbb Z\) for the disjointly supported error gives the integrated squared norms on the rows plus the outer fourth moment. Indeed
\[
 |2MV+V^2|^2\le (8|M|^2+2|V|^2)|V|^2.
\]
After division by \((Y\Delta)^2\), the regular fourth power costs
\(O_\epsilon(Y^{1-a+\epsilon}\Delta^{4\ell-2})\). The mixed square costs
\(O_\epsilon(Y^{1-2a+R+\epsilon}\Delta^{2\ell-2})\). By (2) their savings over exponent 1 are respectively \(a-(1-2\ell)R\) and \(2a-(2-\ell)R\), up to arbitrarily small losses.

| \(a\) | \(b\) | \(\ell\) | Fourth-power saving minus \(R\) | Mixed saving minus \(R\) |
|---:|---:|---:|---:|---:|
| \(1/4\) | \(7/25\) | \(21/50\) | \(7/260\) | \(1/260\) |
| \(7/25\) | \(8/25\) | \(1/3\) | \(23/975\) | \(46/975\) |
| \(8/25\) | \(9/25\) | \(1/4\) | \(41/1300\) | \(289/2600\) |
| \(9/25\) | \(39/100\) | \(1/8\) | \(61/2600\) | \(869/5200\) |

For the outer minor arcs at any \(Q\le Y^{2/5}\), Dirichlet approximation gives a reduced denominator \(Q\ll q\ll Y/Q\), \(|\alpha-a'/q|\le q^{-2}\). Vaughan's bound and partial summation give
\(\sup|S|\ll(Y/\sqrt Q+Y^{4/5})L^4\). Parseval and \(\int|S|^2\le Y L^2\) give outer energy \(O(Y^3Q^{-1}L^{10})\). At \(P_2\) the saving after the height charge is \(39/100-R>R\). The same estimate holds for the truncated prime-only sum in §7 by differencing the two partial sums and removing proper powers, whose total weight is \(O(\sqrt Y L^2)\). Varying the lengths in the initial-sum bound uses the same rational approximant. [Pintz I, Lemma 4.10 and §5](https://arxiv.org/pdf/1804.05561)

## 4. The inner coefficient on multiples of \(r^*\)

We must bound \(2MV+V^2\) on the inner arcs **as a Fourier coefficient**. Set first \(c=R,\ w=1/4,\ Q=Y^w\). Divide errors by \(Y\mathfrak S(n)\). We show they are \(O(\Delta^\nu)\), for an effective constant independent of \(h\).

For positive depths \(u>t_0\), (5), with \(2\mu=\nu\), has the strict slope and total-count tests
\[
    4w+\nu[K(c,w)+3c]<2U,\qquad 2Aw+5\nu c/2<2U,\qquad
                         2w+\nu c/2<1.                                 \tag{12}
\]
Thus the squared norm of the deep part is \(O(Y^{1-\sigma}\Delta^\nu)\) for some effective \(\sigma>0\). The squared norm of the shallow part is \(O_\epsilon(Y^{1+\epsilon}\Delta^\nu)\) by the same argument, permitting the logarithmic costs in (5). Their cross coefficient is power-saving relative to \(Y\Delta^\nu\). When both zeros are shallow use (7) and (4) directly, giving a bound by \(C Y\mathfrak S(n)(\sum_{\rm shallow}Y^{-u})^2\). No divisor or ordinate logarithm is lost in this step.

To estimate this last sum, set \(F(v)=3(3-4v)/(4(1-2v)(1-4v))\). In conductor bins the full-height (1) slope is at most \(wF(v)+O(\epsilon+s+\iota)\). Indeed the variable part is
\((3/4)[t(3-4v)/((1-2v)(1-4v))+2(w-t)/(1-4v)]\), maximal at \(t=w\). For \(0\le v\le t_0\) the stronger inequality
\[
               wF(v)+\nu K(c,w)/(1-6v)<U                               \tag{13}
\]
holds. Using (3) at shallow depth and log-free density gives \(\sum_{\rm shallow}Y^{-u}\ll\Delta^\nu\). Equation (13) also bounds the shallow linear coefficients by (7) without any loss depending on \(Y\).

For a linear term the real model restricts attention to \(|Y\xi|\le Y^s\), hence to \(|\gamma|\le16\max(1,Y^s)\). In the omitted frequencies integrate the rapid real-model decay against the original primitive prime columns bounded by \(O(Y L)\), or against the finite zero columns bounded by \(O(Y^C)\) using the total count. The \(O(Y^C)\) here can for instance be taken \(O(Y^5)\) including all columns, arcs and coefficients. With the indicated \(j\) the tails are \(O(Y^{-5})\). On the inner short frequency interval the regular column can again be truncated by the nonstationary bound. Apply (4) to bound each absolute pair integral by \(C Y Y^{-u}\). For the induction and shifted-contour remainders one can equivalently compare the square of the full model with \(S^2\) as in §2. The same model \(M^2\) cancels in the comparison.

Fix the real slot of conductor \(h_1=1\) or \(r\). On a nonzero pair write \(d=k b'\) with \(k=(h_1,d)\). For \(h_1=r\), (8) gives \(r^*\mid k\mid r\), so there are at most 24 choices of \(k\). The pole has \(k=1\). Bin \(b'\) by \(Y^t\le b'\le Y^{t+\iota}\). In the real-character case each admissible \(\psi\) is the fixed quadratic character on \(r^*\) times a character of conductor at most \(24 b'\). In fact \(v_p(d)=1\) for \(p\mid r^*\) since \(q/r\) is coprime to \(r\) on nonzero Gauss terms. There are \(O(b')\) choices at each \(b'\). The corresponding assertion for the pole just counts characters of conductor \(b'\). Across a bin the pairwise quotient conductors are at most \(24^2 Y^{2(t+\iota)}\); the conductors themselves are at most \(Y^{c+t+\iota}\). In repulsion, (8), or the ordinary bound for the pole, gives
\[
                      K_{\rm lin}\le 9c/8+3t/4+O(s+\iota).
\]
These two different conductor bounds are essential.

At \(v\ge t_0\) charge the weight \(Y^{-t+\epsilon}\) from (7). From (1) the weighted count exponent divided by \(v\) is at most
\[
                   {3c\over4(1-2v)}+t\,[F(v)-1/v]                     \tag{14}
\]
apart from adjustable losses. Let \(x=4/33,\ z_1=19/125\). Up to \(x\) use (3) in the linear sum with power \(\nu\). Through \(z_1\) subsequently use (2). The following conditions imply a final slope \(<U\) for the weighted count including its relative charge:
\[
\begin{array}{ll}
[t_0,x]:&
 {3c\over4(1-2v)}+{9\nu c\over8(1-6v)}<U,\quad
 v F(v)+{3\nu v\over4(1-6v)}<1,\\[2pt]
[x,z_1]:&
 {3c\over4(1-2v)}+{\nu c\over2v}<U,\quad vF(v)<1.
\end{array}                                                            \tag{15}
\]
In particular the coefficient of \(t\) can be dropped. The intercept gap prices meet at \(x\).

For \(z_1\le v\le1/4\), the weighted exponent \(h'\) obeys two bounds. The number of available characters is \(O(Y^{2t+O(\iota)})\), with \(O(Y^{s+\epsilon})\) zeros per character at linear height, giving \(h'\le t\) to adjustable loss. Huxley with divisor \(k\), \(Q=kY^{t+\iota}\), gives \(h'\le A(w+t)v-t\) to the same loss, since \(\log_Y k+t\le w\). Add \(1-Av\) copies of the first inequality to the second. It follows that \(h'/v\le Aw/(2-Av)\). For \(1/4\le v\le1/2\) use Huxley **at each fixed conductor**. Summing the weight \(1/b'\) costs only a logarithm once there is a fixed-conductor estimate for the sum over its characters. The remaining tests are
\[
       {Aw\over2-Av}+{\nu c\over2v}<U\quad(z_1\le v\le1/4),\qquad
       Aw+{\nu c\over2v}<U\quad(1/4\le v\le1/2).                       \tag{16}
\]
Above \(1/2\) the corresponding weighted total count is \(O_\epsilon(Y^{w+s+\epsilon})\), and \(w+\nu c/2<1/2\). This proves the linear estimate after partial summation. In particular the linear estimate at \(c=R\) does not follow from a fixed-conductor density bound at every depth.

All inequalities (13), (15), (16) are certified on the entire closed intervals by clearing positive denominators. Section 8 specifies the exact cubic check, including the coefficient of \(t\) near \(19/125\). With (12) this proves the asserted inner bound. The induction error in §2 is \(o(Y\Delta^\nu)\) because \(3w/2+\nu c/2<1\). Real completion is performed at \(P_2\) as in §3; a completion at the inner level here would lose too much.

## 5. The small-conductor schedules

For the **global** small bin \(r\le Y^{1/100}\), one can use a single core \(Q=Y^{8/25}\) on attenuated targets. Conditions (12) hold with \(c=1/100,\ w=8/25\). For (13) bound \(F(v)\) by \(9/[4(1-2t_0)(1-4t_0)]\) and the repulsion denominator by its endpoint. The resulting slope is \(<U\). The linear estimates (15) decrease with \(c\); for \(v\ge z_1\) use the fixed-conductor bound throughout, since \(Aw+\nu c/(2z_1)<U\). The bulk and induction tests still hold. Completing (9) at this core costs \(o(Y\Delta)\). Ordinary outer energy divided by the height squared costs \(O_\epsilon(Y^{1-w+c+\epsilon})\), with \(w-c>R\).

For the **short window** set an adjustable \(0<g\le c_0\). Retain the attenuated progression for \(r\le Y^g\) and use a single wider core \(Q=Y^{2/5}\). We prove the inner bound relative to \(\Delta^\nu\) excluding some explicitly counted progressions. For (12), use \(c=c_0,\ w=2/5\); all three tests still hold. The shallow norm with an arbitrary \(Y^\epsilon\) loss and the deep power saving again bound the mixed shallow–deep error. The positive-depth linear inequalities (15) hold with \(c_0\), and for \(v\ge z_1\) the fixed-modulus check \(A(2/5)+\nu c_0/(2z_1)<U\) suffices. For the bulk, \(w+\nu c_0/2<1/2\). Completing (9) and removing the replacement error are admissible at this scale.

Here (13) for the *full* shallow list would be too expensive. Split that list at conductor \(Y^{1/8}\). For lower conductors the slope at full height is bounded by
\[
  D_{\rm low}={3\over4}\left({3/8\over(1-2t_0)(1-4t_0)}
                    +{2(w-1/8)\over1-4t_0}\right).
\]
Indeed the sliced expression in §4 is increasing in \(t\) and its terms increase with \(v\) (or bound \(3-4v\le3\) first). At linear height the bound is \(D'_{\rm low}=9/(32(1-2t_0)(1-4t_0))\). The two exact tests are \(D_{\rm low}+\mu K(c_0,w)/(1-6t_0)<U\) and \(D'_{\rm low}+\nu K(c_0,w)/(1-6t_0)<U\). Hence the low-conductor shallow sum is \(O(\Delta^\mu)\) at full height and \(O(\Delta^\nu)\) at linear height. Apply (7) with its constant coefficient bound to each low-low pair and each low linear term.

For a conductor \(d>Y^{1/8}\) on the shallow list, mark the multiples of **all** its divisors \(j>Y^{1/16}\). Jutila at \(v=t_0\) bounds the number of zeros, and inserting the divisor bound still gives at most \(O(Y^{1/500})\) marked progressions since \(4wt_0<1/500\). On unmarked targets \(d/(d,n)>Y^{1/16}\). By (7), every shallow pair with such a conductor, including the shallow linear terms, gains \(Y^{-1/32+\epsilon}\). The entire cost divided by \(Y\mathfrak S(n)\) is \(O_\epsilon(Y^{2/500-1/32+\epsilon})=o(\Delta^\nu)\) by (2). The marking costs on the actual window, including its endpoints,
\[
                       O\big(Y^{1/500}(H Y^{-1/16}+1)\big).            \tag{17}
\]
The outer energy on remaining targets costs \(O_\epsilon(Y^{3/5+g+\epsilon})\), because (2) for the height uses the **actual cap \(g\)**. The analytic slope checks can uniformly use \(c_0\).

## 6. From the smoothed coefficient to prime exceptions

For each small or medium retained conductor the main coefficient is the Fourier coefficient of \(M^2\) on the larger model domain (the single core in §5), plus the coefficient of \(S^2-M^2\) on the inner core. Its real part is \(\gg\mathfrak S(n)Y\Delta\) on the designated targets. Indeed (9) has that lower bound, the completion is \(o(Y\Delta)\), and the inner error is \(O(\mathfrak S(n)Y\Delta^\nu)\) with \(\nu>1\). Choose \(h\) effectively smaller than a fixed power of the reciprocal implied constant, and increase \(Y\) effectively to absorb the remaining errors. The constants in §§2–5 do not depend on \(h\) if \(h\) is sufficiently small. The residual \(F\) equals \(S^2\) on the outer arcs, \(2MV+V^2\) on the intermediate arcs, and zero on the core. This is an exact coefficient splitting before any estimates.

If \(p+q=n\) has no prime solution, the full smoothed convolution is \(O(\sqrt Y L^3)\): every nonzero ordered summand has a proper prime power on one side. There are \(O(\sqrt Y L)\) such powers, each fixing the other summand. By (2) this contribution is \(o(Y\Delta)\), including the endpoint of the medium bin. It follows that \(-\Re\widehat F(n)\gg Y\Delta\), hence also \(|\widehat F(n)|\gg Y\Delta\), on each retained genuine-prime exception. Summing the squares proves the counts from §§3 and 5. There is no hypothesis on representations by almost-primes.

For effective choices of the small losses in these arguments, retain half the strict rational slack in each test. The conductor-bin loss \(\iota\), the height parameter \(s\), and the density/divisor parameters can be chosen successively by rational bisection of the displayed rational inequalities after inserting the bin endpoints. This terminates because the perturbations tend to zero: for example the full-family base \(Q_d^2T_d\) gains at most \(2\iota+s\) in its exponent, the matched quotient in (14) at most \(2\iota\), and the height base in (1) at most \(s\) at linear height. The denominators in (1), (3) are bounded away from zero on the strips where they occur. Fixed factors such as 16 and the finite number of bins only change computable constants. In non-log-free rows \(v\ge t_0\), convert each additive exponent loss to a slope loss by dividing by \(t_0\). In (6) the absolute gap is first used at the positive fixed depth \(z\), so its logarithm is harmless in (10), (12). The powers used in comparisons of deep and shallow norms may be chosen smaller than the deep gain. In scalar rows touching zero, (1), (3), and the constant bound in (7) have no additive power loss. Elementary logarithm and divisor bounds used here have effective thresholds, by elementary prime cutoffs. All height truncations take place after these rational choices.

## 7. Constant-height estimates and the fixed-modulus rectangle

Use the prime-only explicit formula with \(X'=2Y,\ P_0=Y^{2/5}\); on \((Y/2,Y]\) its required range is \([X'/4,X'/2]\). For arbitrarily small fixed \(0<e'<4/9-2/5\), the theorem selects \(P'\in[P_0X'^{-e'},P_0]\). Its prime sum has weights \(\log p\) on \(X'^{1-\epsilon_0}<p\le X'\). The pole-pole term is \(\mathfrak S(n)n\). For fixed \(H_0,T_0\ge2\) keep the signed ordered zero/pole pairs with depths \(\le H_0/\log X'\), ordinates \(\le T_0\) in absolute value and arithmetic parameter (1.22) \(\le T_0\), and lcm of conductors \(\le P'\). Their factors are the completed singular series times
\[
                  {\Gamma(\rho_i)\Gamma(\rho_j)\over\Gamma(\rho_i+\rho_j)}
                              n^{\rho_i+\rho_j-1}.
\]
The errors are \(O_{e'}(\mathfrak S(n)X'e^{-c_{e'}H_0})+
O(\mathfrak S(n)X'\log T_0/\sqrt{T_0})+O_{e'}(X'^{1-\epsilon_0})\). All thresholds in this explicit formula are effective; part I states the effectivity assumption before (2.9) and proves the formula through §10. Theorem 2 of part I has a different threshold. [Pintz I, Theorem 1, (2.10)–(2.12)](https://arxiv.org/pdf/1804.05561)

**A close zero, off its attenuated progression.** Choose \(H_0,T_0\) effectively large for a fixed positive fraction of the pole term. For every regular candidate, (3) gives \(\Delta\gg_{H_0,T_0}1\) since \(D\ll Y^C\) and \(u\le H_0/\log X'\). Reduce \(h\) further to exclude such candidates. Thus only the pole and possibly the exceptional zero can occur in the truncated sum. This holds even if \(r>P'\), in which case that real zero is absent. The real beta factors in units of \(n\) have absolute value \(\le1+o(1)\), by the beta integral at depths tending to zero. The arithmetic bounds below (9) show that the total absolute contribution of the retained non-pole-pole terms is at most \((1/3+2\sqrt{3/r}+o(1))\mathfrak S(n)n\) if \(r^*\nmid n\). Dropping any subset of these terms does not affect this bound. Hence the major coefficient is \(\gg Y\) on this class. Its genuine-prime exceptions cost \(O_{e',\epsilon}(Y^{3/5+e'+\epsilon})\) by the outer minor estimate at \(P'\).

**Fixed-modulus estimate.** Write \(\lambda=(1-\Re\rho)\log q,\ M_0=26/5\). Fix \(T_*\ge2,\ b_0>0\). If all nonprincipal zeros in the rectangle with \(\lambda\le T_*+2,\ |\Im\rho|\le T_*+2\) have \(\lambda\ge b_0\), then, for effectively large \(q=q(T_*,b_0)\),
\[
              \sum_{\lambda\le T_*,\ |\Im\rho|\le T_*}
                 e^{-M_0\lambda}\le1-\min(b_0/2,1/1000).              \tag{18}
\]
The sum counts all nonprincipal characters modulo \(q\), with multiplicity. Heights are physical ordinates. Here are the details of the finite certificate.

Use Zhao's (1.7), Lemmas 2.2–2.4, 3.1 and 3.3, on one set of all characters at that modulus. The principal character has no zero in the fixed rectangle for effectively large \(q\). Use the unrestricted \(\phi=1/3\) appropriate for general moduli. For \(a\le\lambda\) throughout the set, \(x_1,y,z>0,\ k_0=2(2\phi+3x_1+y+z)\), Lemma 3.1 bounds \(\sum e^{-k_0\max(\lambda,L_1)}\) by
\[
 {1+10^{-6}\over x_1 z}\Big({1\over2}+{\phi+x_1\over y}\Big)
 \sqrt{\mathcal B(\phi+x_1+y,L_1,a)\mathcal B(z,L_1,a)},
\quad
 \mathcal B(t,l,a)={1-e^{-2(l+a)t}\over6(l+a)}
 +{1-e^{-lt}\over l(l+a)}+{e^{-2(l+a)t}-e^{-lt}\over(l+a)(l+2a)}.
\]
Multiplication by \(e^{-(M_0-k_0)L_1}\) bounds the clipped tail at \(M_0\). Take \((x_1,y,z)=(1/10,6/25,9/50)\) in the table. [Zhao, §§2–3](https://arxiv.org/pdf/2511.05631v2)

If the first zero \(\lambda_1\le1/10\), Pintz's Theorems E and G put all other zeros above \(s_1=(27/25)\log(1/\lambda_1)>1\). The upper cap \((\log\log\log q)/3\) in Theorem G exceeds the needed bound effectively since \(\lambda_1\ge b_0\). Use \((x_1,y,z)=(1/12,1/4,1/6),\ a=0,L_1=1\) for the clipped sum at \(k_0=8/3\). Its coefficient is less than 25. Hence the other zeros contribute at most \(25\exp(-(M_0-8/3)s_1)\le25\lambda_1^2\). Convexity and the two endpoints on \([0,1/10]\) give \(e^{-M_0 t}+25t^2\le1-t/2\). [Pintz II, Theorems E–G](https://arxiv.org/pdf/1804.09084v2)

In the first two table rows there is at most one zero through \(L_1\) by Zhao, Lemma 2.4; bound the additional head by \(e^{-M_0a}\). For the remaining rows let
\[
 g_0(t)=(2-t)^3(4+6t+t^2)/30\ (0\le t\le2),\quad
 G(v)=\int_0^2g_0(t)e^{-vt}\,dt,\quad
 \psi(v)=G((v-a)/x)/G(-a/x),
\quad \xi={16x\over90G(-a/x)},\quad D_1=\psi(L_1)-\xi .
\]
The rational tests give \(D_1>\sqrt{\xi}+10^{-6},\ D_1^2>\xi+10^{-6},\ a/x\le5/4,\ (L_1-a)/x<13\). Zhao's (3.24) then gives
\(\sum_{\lambda\le L_1}(\psi(\lambda)-\psi(L_1))\le(1-\xi)/(2D_1)\).
Put \(U_1(v)=e^{-M_0v}-e^{-M_0L_1}\) and \(C_1=U_1(s_1)/(\psi(s_1)-\psi(L_1))\) for the threshold in the table. As a function of \(\psi\), \(U_1\) is convex: \(-\psi'\) is a positive mixture of exponentials with rates \(\le2/x<M_0\), so \(M_0 e^{-M_0 v}/(-\psi'(v))\) decreases with \(v\). Thus \(U_1\) is below its chord on \([s_1,L_1]\) and its excess over the chord extension on \([a,s_1]\) is maximized at an endpoint. If there are at most \(m_1\) slots below \(s_1\), the head bound is
\[
 C_1(1-\xi)/(2D_1)+m_1\max(0,U_1(a)-C_1(\psi(a)-\psi(L_1))).
\]

| Range of first zero | \(L_1\) | \(x\) | \(s_1\) | \(m_1\) | Head upper, ppm | Tail upper, ppm | Total upper, ppm |
|---|---:|---:|---:|---:|---:|---:|---:|
| \([.10,.30]\) | 1.58 | — | 1.58 | 1 | 594521 | 368110 | 962631 |
| \([.30,.40]\) | 1.29 | — | 1.29 | 1 | 210137 | 780114 | 990250 |
| \([.40,.44]\) | 1.273 | .69 | 1.18 | 1 | 166150 | 796982 | 963131 |
| \([.44,.50]\) | 1.288 | .70 | 1.08 | 2 | 240926 | 756885 | 997811 |
| \([.50,.60]\) | 1.310 | .72 | .97 | 2 | 202453 | 701644 | 904096 |
| \([.60,\infty)\) | 1.346 | .76 | .702 | 2 | 219567 | 619944 | 839510 |

For \([.40,.44]\) use Theorem G. For \([.44,.50]\) use Pintz II, Case 4 following (9.16): in the complex case there are at most two initial zeros below 1.36, and in the real case at most one below 1.08. For \([.50,.60]\), his Case 3, (9.16), gives at most two below .97. For the last row use Theorem F. At shared endpoints use the preceding case if its source assigns the endpoint there. Every total is rounded up separately and is \(<999000\) ppm. An empty multiset has zero sum. This proves (18). [Pintz II, §§4, 9](https://arxiv.org/pdf/1804.09084v2) · [Zhao, Lemmas 2.4, 3.3](https://arxiv.org/pdf/2511.05631v2)

For effectivity in (18), these fixed-parameter lemmas use effective Burgess bounds, finite test functions, log-free density and effective logarithmic-derivative bounds. Their fixed physical-height ranges are specified in Zhao (1.7) and before Pintz (4.12). If a boundary separation is needed in a log-derivative bound, choose the height in \([T_*+1,T_*+2]\) from a fixed grid: log-free density bounds effectively the number \(N\) of near-one zeros with abscissa defect and height at most \(T_*+3\). One of \(3N+3\) equal subintervals has a midpoint separated by at least half a cell from all those absolute ordinates. This extends the original list; the assumed lower gap covers the enlarged height at the relevant abscissae. Near zeros separated in physical height cost \(O_{T_*}(1/\log q)\) in the finite transform estimates. The nonnegative-transform truncations and finite test parameters in the quoted proofs thus give effective thresholds. The constants in the small-first case can depend effectively on \(b_0\), whereas its final margin is independent of \(T_*\). [Heath-Brown, §§2, 5, 8–13](https://doi.org/10.1112/plms/s3-64.2.265) · [Zhao, proofs of Lemmas 2.2, 3.1, 3.3](https://arxiv.org/pdf/2511.05631v2)

**No close zero.** Fix the saving \(0<\eta\le R,\ \eta<2/5-e'\). For a fixed \(H_0,T_0\) the total list of candidate zeros in the explicit formula has cardinality \(\le K_0(H_0,T_0,e')\) effectively, independent of \(Y\), by (1) at depth \(H_0/\log X'\) and bounded height. Put \(L_0=\operatorname{lcm}(1,\dots,\lfloor T_0\rfloor)\). Each retained conductor divides \(L_0n\), by the factor \(d/(d,n)\) in the arithmetic parameter. If a subset of the list has conductor lcm \(D>X'^\eta\), discard the progression \(D/(D,L_0)\mid n\). There are at most \(2^{K_0}\) such progressions and their steps exceed \(X'^\eta/L_0\). For each remaining \(n\) its retained lcm \(D\le X'^\eta\) divides \(q=D\lfloor X'^\eta/D\rfloor\), with \(X'^\eta/2\le q\le X'^\eta\). Distinct primitive characters induce distinctly modulo \(q\); the extra Euler factors have no relevant zeros. A retained non-pole paired with the pole would have \(d^2\le T_0\). Bounded-conductor zeros are excluded effectively in the shrinking abscissa range, by the fixed-modulus region and (2), for bounded height. Hence apart from the pole-pole term only pairs of two zeros remain.

At \(q\), every zero in an arbitrary fixed enlarged rectangle has \(\lambda\ge b_0=\min(1/50,h\eta/2)>0\) eventually. The fixed-modulus explicit region supplies the bound for regular zeros; the no-close test gives the bound for the one possible real zero since \(q\le P_{\max}\) and \(\log q\ge(\eta/2)L\). Choose \(T_*>\max(T_0,H_0,2)\). Since \(M_0\log q\le\log X'\), (18) bounds the sum of \(X'^{-u}\) over the retained list by \(1-\gamma_0\), where \(\gamma_0=\min(b_0/2,1/1000)\). The absolute beta factor in the explicit formula is at most \(\int_0^1 t^{-u_i}(1-t)^{-u_j}\,dt=1+O(H_0/\log X')\); also \((n/X')^{-u_i-u_j}=1+O(H_0/\log X')\). The absolute bound \(|\mathfrak S_{ij}|\le\mathfrak S(n)\) leaves the non-pole-pole contribution at most \(((1-\gamma_0)^2+o(1))\mathfrak S(n)n\). As \(\gamma_0\) is independent of \(H_0,T_0\), choose them large enough for the errors in the formula and then increase \(Y\) effectively. This choice is separate from the close-case truncation that was made before fixing \(h\). The major coefficient is \(\gg_{\eta,h}Y\) on the remaining targets; their count is \(O_{e',\epsilon}(Y^{3/5+e'+\epsilon})\).

## 8. Fixed exponents, rational certificates, and verification scope

For the global count choose \(\eta=R\) in the no-close branch, so \((26/5)\eta=1\) exactly. Each of its finitely many discarded progressions costs \(O(Y^{1-R}+1)\); their number and the spacing constant are independent of \(Y\). In the close branch use the following schedule on one block.

| Condition | Arcs for attenuated targets | Count on those targets |
|---|---|---|
| \(r\le Y^{1/100}\) | One core of exponent \(8/25\) | \(O_\epsilon(Y^{1-8/25+1/100+\epsilon})\) |
| \(Y^{1/100}<r\le Y^{5/26}\) | Core \(1/4\), second scale \(39/100\) | \(O(Y^{1-R})\) by (10)–(11) |
| \(Y^{5/26}<r\le Y^{2/5}\) | Count the single progression \(r^*\mid n\) | \(O(24Y^{1-R}+1)\) |

The constant-height energy always saves \(2/5-e'-\epsilon>R\). All the energy inequalities in the table have strict reserves; the smallest intermediate mixed reserve is \(1/260\), and the outer saving exceeds \(R\) by \(39/100-2R=7/1300\). Select all losses inside the reserves. The progression endpoint with exponent \(1-R\) incurs no logarithm. Geometric summation of blocks and the trivial bound below the effective starting point prove Theorem 1.

For Theorem 2 take an integer start \(X\), \(Y=X+H\le2X\), so the entire window lies in the block. Choose rational \(g\) such that \(d<g\le c_0,\ 3/5+g<\theta-d\). Such a choice exists by the strict inequalities of Theorem 2. Set \(\eta=g\) in the no-close proof. Each no-close progression costs \(O(HY^{-g}+1)\), since the exact count at spacing \(j\) is
\(\lfloor(X+H)/j\rfloor-\lfloor X/j\rfloor\le H/j+1\).
For \(r>Y^g\) the same estimate, with factor 24, covers the attenuated progression. For \(r\le Y^g\) use §5 at \(w=2/5\). The discard (17) is \(O(X^{\theta-d})\) because \(1/16-1/500>c_0\) and \(1/500<3/5-c_0\). Restricting to the window only reduces the sum of nonnegative squared Fourier coefficients. Its energy cost \(Y^{3/5+g+\epsilon}\) fits by the choice of \(g\), as do the two constant-height costs after choosing \(e',\epsilon\) inside the available slack. The finite prefix can again be covered by length. Moving a real starting point to the nearest integer changes at most two endpoints. This proves Theorem 2.

**Certificate method.** After positive denominators are cleared, the eight functions in (13), (15), (16) and the local fixed-conductor row have degree at most three. For a row \([l,h]\) sample the actual polynomial at \(l+i(h-l)/3\), yielding \(s_0,\ldots,s_3\). Put \(m=27s_1-8s_0-s_3,\ n'=27s_2-s_0-8s_3\). Its Bernstein coefficients are \(s_0,(2m-n')/18,(2n'-m)/18,s_3\). All are strictly positive. For example the final coefficient of the absolute ratio row is \(9/15625\); the initial coefficient of the blended-count row is \(120928191/1015625000000\). The polynomial identity and positivity of the Bernstein basis hold over the whole real interval.

For (18), enclose \(e^{-v}\) by the alternating degree 13 and 14 partial sums at \(v/16\) followed by the sixteenth power. Integrating the polynomial \(g_0(t)=(32-40t^2+20t^3-t^5)/30\) gives its moments \(2^{j+6}/((j+1)(j+3)(j+4)(j+6))\). For \(|z|\le2\), integrating the degree 24 expansion of \(e^{-zt}\) for \(G(z)\) gives error at most \((8/9)81(2|z|)^{25}/25!\), since \(e^4<81\). Use signed interval products and invert only positive intervals. The laboratory rounds endpoints outwards and uses integer squaring for square-root ceilings. The kernel tests squared tail bounds. The six non-small table rows and the small-first-zero case cover all first zeros. [Exact generator and verifier](effective_sub56_lab.py) · [All rational results](results.json)

**Formal scope.** The standalone Lean 4.36.0 library imports only shipped libraries. The interval and rectangle modules prove enclosure of the exponential and integrated Taylor tails at rational arguments, the moment identity, and the finite rectangle margins. The schedule module checks the polynomial identities, all positive Bernstein coefficients, each band, the conductor cases, and the rate arithmetic. The Fourier module proves the finite orthogonal projection identity *with its remainder*, hence Bessel's inequality, over an ordered field; it proves the complex-plane residual identity, its integrated sector bound, and exact additivity over a finite disjoint partition of the torus. The torus instance uses the real Hilbert space underlying complex \(L^2\), with real coefficient mode \(e(n\alpha)\); the bounds apply to real parts even without using symmetry of the arcs. Taking the complete Fourier system gives the analytic Parseval identity in §3. The Gram module gives the finite row-sum estimate and the local character cancellation. [Fourier projection and sector estimate](../../lean/SubFiveSixthsEffective1Plus1/SubFiveSixthsEffective1Plus1/Fourier.lean) · [Exact strip and conductor checks](../../lean/SubFiveSixthsEffective1Plus1/SubFiveSixthsEffective1Plus1/Schedule.lean) · [Taylor bounds](../../lean/SubFiveSixthsEffective1Plus1/SubFiveSixthsEffective1Plus1/Intervals.lean) · [Rectangle margins](../../lean/SubFiveSixthsEffective1Plus1/SubFiveSixthsEffective1Plus1/Rectangle.lean)

The executable count is equivalent to absence of a sum of two primes on the specified even range. The global transfer chooses the analytic data once per block according to the optional exceptional conductor. It permits distinct prime weights and different heights on the constant and attenuated target classes. For the intermediate bands it takes the actual model functions, suprema, regular masses, orthonormal modes, a measurable arc label, and the identification of each cell integral. It deduces the coefficient-energy charge and then \((E(Z))^{26}\le C'^{26}Z^{21}\), including the finite initial segment. The localized transfer uses the exact floor window, the count of hits of each progression and the same Fourier charge. In these transfer theorems the \(L\)-function estimates, the measure-theoretic instantiation on the torus, the parameter-dependent constants, and the resulting analytic data are supplied by the manuscript. They are explicit hypotheses in Lean. The package does not claim a kernel derivation of the external analytic inputs. The constants in the two theorems are effective; their numerical values have not been evaluated. [Global transfer](../../lean/SubFiveSixthsEffective1Plus1/SubFiveSixthsEffective1Plus1/Transfer.lean) · [Localized transfer](../../lean/SubFiveSixthsEffective1Plus1/SubFiveSixthsEffective1Plus1/Localization.lean) · [Prime semantics](../../lean/SubFiveSixthsEffective1Plus1/SubFiveSixthsEffective1Plus1/PrimePairs.lean)

Run the first three commands in the package directory and the fourth in the research directory. The audit traverses all constants from the package modules and computes their transitive axiom dependencies. The audit checked 1004 declarations in nine nonempty modules. The fresh kernel check and exact laboratory verifier both passed. [Axiom audit](../../lean/SubFiveSixthsEffective1Plus1/VerifyAxioms.lean) · [Dependency manifest](../../lean/SubFiveSixthsEffective1Plus1/lake-manifest.json)

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh SubFiveSixthsEffective1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 effective_sub56_lab.py --verify
~~~
