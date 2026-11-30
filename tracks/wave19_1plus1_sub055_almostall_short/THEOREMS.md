# Dyadically localized binary Goldbach multiplicity in short windows

Wave 19, track AM6 · 30 November 2026

For \(0<\theta\le1\) let \(H=\lfloor X^\theta\rfloor\), \(Y=\lfloor X^y\rfloor\), \(I=(Y,2Y]\), \(L=\log Y\), and
\[
 r_Y(n)=\#\{p\in I:p\ \text{prime},\ n-p\ \text{prime}\},\qquad P=Y/(\log X)^2 .
\]
All assertions concern **every** sufficiently large \(X\). The exponents \(y,\theta\) are fixed. Replacing \(X\) by its integer part as the left endpoint gives the same integer window of length \(H\). Since \(y<1\), the other prime exceeds \(2Y\) eventually. Each counted small prime therefore gives a distinct unordered representation. The results below use unconditional theorems, with the publication status of each input specified.

| Inputs | All except \(O_A(H/\log^A X)\) even targets | \(\gg H\) even targets |
|---|---:|---:|
| Published inputs alone | \(\theta>7/120\) | \(\theta>21/800\) |
| Including preprints | \(\theta>13/225\) | **\(\theta>13/600\)** |

Each retained target in both columns has \(r_Y(n)\gg P\). Each table entry is a strict infimum of the input ranges used below. The new positive-proportion entry improves \(26/1075\) and crosses \(0.024\). The almost-all thresholds are the AF1 thresholds. Sections 5–7 give an obstruction for a specified weight, a correction at low frequencies, and sharp barriers for a specified class of large-value tests. The optimal almost-all exponent for genuine prime pairs remains undetermined. [AF1](../wave12_1plus1_vector_sieve_short/THEOREMS.md) · [AI4](../wave15_1plus1_sub7120_short_multiplicity/THEOREMS.md)

## 1. Published inputs alone

**Theorem 1.** Fix \(21/40<y<1\). For \(y/9<\theta\le1\) there is \(c>0\) such that for each \(A>0\), at most \(O_A(H(\log X)^{-A})\) even targets have \(r_Y(n)<cP\). For \(y/20<\theta\le1\) there are \(c,\eta>0\) such that at least \(\eta H\) even targets have \(r_Y(n)\ge cP\). All constants can depend on the fixed exponents.

For the first assertion the short-prime minorant and its local Fourier estimate come from Grimmelt's Lemmas 3.3 and 5.1. His long minorant satisfies a prefix estimate, (29), for every character of each polylogarithmic modulus. The product giving his exponent is \((21/40)(1/9)=7/120\). His use of Harman's short-interval sieve in Lemma 5.1 supplies \(1/9\). Matomäki–Radziwiłł–Tao supply short-output Fourier estimates for correlations. Their published direct localized binary-prime result uses \(8/33\). Sections 3 and 4 give proofs for our fixed dyadic range. [Grimmelt, *Annali della Scuola Normale Superiore di Pisa* 23 (2022), 1395–1416](https://journals.sns.it/index.php/annaliscienze/article/view/5433) · [Grimmelt, formulas and lemma numbers](https://arxiv.org/pdf/1910.05187v2) · [Matomäki–Radziwiłł–Tao, *Proc. London Math. Soc.* (2019)](https://doi.org/10.1112/plms.12181) · [Harman, *Prime-Detecting Sieves*, Ch. 10](https://doi.org/10.1515/9781400845934.201)

For the second assertion we use two quantitative prime lower bounds. Baker–Harman–Pintz's final forward-interval calculation gives a constant \(9/100\) at exponent \(21/40\). Jia gives a constant \(0.005\) for forward intervals of exponent \(1/20+\epsilon\) for all but \(O_B(YL^{-B})\) integer starts on a dyadic interval, for each sufficiently large fixed \(B\) and small fixed \(\epsilon>0\). This is Jia's paper in volume **76**. Both estimates count primes. [Baker–Harman–Pintz, *Proc. London Math. Soc.* 83 (2001), p. 562](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=31) · [Jia, *Acta Arith.* 76 (1996), p. 21](https://doi.org/10.4064/aa-76-1-21-84)

Guth–Maynard's paper was submitted in 2024 and published in the *Annals of Mathematics* on 1 March 2026. It gives scalar large-value bounds, the zeta zero-density exponent \(30/13\), and prime asymptotics for all intervals at exponent \(17/30+\epsilon\) and for almost all intervals at \(2/15+\epsilon\). Section 7 uses its large-value bound on actual ranges and gives the obstruction to using that density exponent directly at the required scales. The published Matomäki–Radziwiłł–Shao–Tao–Teräväinen theorem on higher uniformity in almost all intervals gives the von Mangoldt result for \(1/3+\epsilon\). The shorter ranges for other functions have different coefficients. [Guth–Maynard, *Annals* 203 (2026), 623–675](https://annals.math.princeton.edu/2026/203-2/p06) · [Guth–Maynard, Theorem 1.1 and corollaries](https://arxiv.org/html/2405.20552v2) · [Matomäki et al., *Inventiones Mathematicae* (2026)](https://link.springer.com/article/10.1007/s00222-026-01408-6)

## 2. Including preprints

**Theorem 2.** Fix \(13/25<y<1\). The almost-all conclusion of Theorem 1 holds for \(y/9<\theta\le1\). The positive-proportion conclusion holds for \(y/24<\theta\le1\). With only Baker–Harman–Pintz on the long side and Li III on the short side, the latter holds for \(21/40<y<1\), \(\theta>y/24\).

For the long side use Runbo Li v8, Theorem 3, uniformly on every reduced class of each modulus \(q\le(\log v)^K\). It supplies a lower bound \(v^{13/25}/(250\varphi(q)\log v)\) on the backward interval ending at \(v\). His Theorem 6 gives the unrestricted almost-all Goldbach exponent \(13/225\). His remark about \(0.52-10^{-100}\) concerns the ordinary theorem and its numerical margin. The progression input used here is the theorem at \(13/25\). [Li v8, §7, Theorems 3 and 6](https://arxiv.org/html/2308.04458v8#S7) · [Author's publication list, item 14](https://runbolicarey.com/)

For the short side, Li III, Theorem 1.1, explicitly gives \(\gg n^{1/24+\epsilon}/\log n\) primes in the **backward** interval \([n-n^{1/24+\epsilon},n]\), except at \(O_B(YL^{-B})\) integer ends in \([Y,2Y]\). Li III, Theorem 8.1, concerns the existence of a Goldbach number. Our conclusion counting many targets and many dyadically localized representations follows from §3. The author lists all three short-interval papers as preprints. We use their scalar estimates as external inputs. The two exact quadrature ledgers in §5 evaluate our own sieve losses. Cambridge identifies III as a working paper posted on 9 November 2026. [Li III, Theorems 1.1 and 8.1](https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_III.pdf) · [Cambridge Open Engage, version 1 and review status](https://www.cambridge.org/engage/coe/article-details/6ab6dc334770e67d9232ce45) · [Li I, Theorem 1.1](https://arxiv.org/pdf/2407.05651v6) · [Li II, Theorem 1.1](https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_II.pdf) · [Li II, posting record](https://www.cambridge.org/engage/coe/article-details/68f12b20bc2ac3a0e0635f11)

| Short scalar input | Short exponent \(s\) | BHP long | Li long |
|---|---:|---:|---:|
| Jia | \(1/20\) | \(21/800\) | \(13/500\) |
| Li I v6 | \(2/43\) | \(21/860\) | \(26/1075\) |
| Li II | \(1/22\) | \(21/880\) | \(13/550\) |
| Li III | \(1/24\) | \(7/320\) | \(13/600\) |

Here and below taking an infimum over strict scales means the following. If a long input costs \(b\) and a short input costs \(s\), then every \(\theta>bs\) admits \(b<y<1,\ s<\beta<1,\ y\beta<\theta\), with both margins arbitrarily small. Conversely \(y\ge b,\ \beta\ge s\) imply \(y\beta\ge bs\). This calculation concerns this proof's input ranges. Endpoint statements would require further estimates.

## 3. Two moments in each output window

Let \((b,s)\) be a pair in the table. Fix \(b<y<1\) and \(ys<\theta\). Choose a sufficiently small \(\beta-s>0\) with \(\beta<\min(1/2,\theta/y)\). Put \(h=\lceil(2Y)^\beta\rceil+2=o(H)\). Split the output into full disjoint integer blocks \((U,U+h]\) and a final remainder of fewer than \(h\) integers. The solid core common to every reflection in a block is
\[
 J=(U+h-2Y,U-Y].
\]
Indeed \(n-q\in I\) for every target in the block and \(q\in J\).

**First moment.** In the forward case take \(u=U-q\), in the backward case \(u=U+h-q\). Select long primes \(q\) for which \(5Y/4<u<3Y/2\). They lie in \(J\) eventually. The resulting interval of possible \(q\)'s has length \(Y/4+O(1)\) near \(X\). Pack consecutive full long-input intervals from the end dictated by their orientation. Their lengths are \(\asymp X^b\), so at most \(O(X^b)=o(Y)\) length is lost. Summing their prime lower bounds gives \(\gg Y/\log X\) distinct \(q\). The reflected endpoints are distinct integers. Removing **every** bad endpoint from the scalar theorem costs \(O_B(YL^{-B})=o(Y/\log X)\), uniformly even on this arithmetically selected set. On a remaining forward interval take \(u<p\le u+u^\beta\) (at most one endpoint discarded). On a backward interval take \(u-u^\beta\le p\le u\). Each supplies \(\gg h/L\) distinct primes in \(I\). Strictly \(U<p+q\le U+h\) in both cases since \(h>u^\beta+1\). All these sums are even. With \(r_J(n)\) counting the pairs with \(q\in J\), this gives
\[
 \sum_{U<n\le U+h,\ 2\mid n}r_J(n)\ge c_0 h P . \tag{1}
\]

**Second moment.** Write \(S(n)=\prod_{\ell\mid n,\,\ell>2}(\ell-1)/(\ell-2)\), over primes. For even \(n\), sieve \(p\in I\) against the residues \(0,n\bmod\ell\) for \(\ell\le z=Y^{1/4}\). Each counted prime and its partner exceed \(z\). The number \(\omega_\ell\) of forbidden residues is 1 if \(\ell\mid n\) and 2 otherwise. The arithmetic large sieve gives
\[
 r_Y(n)\ll (Y+z^2)/G,\qquad G=\sum_{d\le z}\mu^2(d)\prod_{\ell\mid d}\frac{\omega_\ell}{\ell-\omega_\ell}.
\]
Indeed the function \(1-\ell 1_{\rm allowed}/(\ell-\omega_\ell)\) is centered, has squared mean \(\omega_\ell/(\ell-\omega_\ell)\), and is constant on all counted primes. Multiplying these functions over \(\ell\mid d\) uses only reduced additive frequencies of denominator \(d\). Cauchy–Schwarz gives a lower bound \(r_Y(n)^2\prod_{\ell\mid d}\omega_\ell/(\ell-\omega_\ell)\) for the sum of the corresponding squared Fourier samples. Their separation by \(z^{-2}\) proves the inequality. [Montgomery–Vaughan, *The large sieve*](https://doi.org/10.1112/S0025579300004708)

To bound \(G\) below, expand the Euler product on primes up to \(z^\gamma\) and divide by its total mass. The mean of \(\log d\) is \(\sum_{\ell\le z^\gamma}\omega_\ell\log\ell/\ell\ll\gamma\log z+O(1)\). For small fixed \(\gamma>0\) at least half the mass has \(d\le z\). Mertens' product estimate and \(1-2/\ell\le(1-1/\ell)^2\) now give \(r_Y(n)\ll P S(n)\), since changing a two-residue factor to a one-residue factor multiplies the upper bound by \((\ell-1)/(\ell-2)\) for \(\ell>2\). Expanding \(S(n)^2=\sum_{d\mid n}g(d)\) on odd squarefree \(d\) gives \(g(\ell)=2/(\ell-2)+1/(\ell-2)^2\). Thus
\[
 \sum_{U<n\le U+h}S(n)^2
 \le h\sum_{d\ge1}g(d)/d+\prod_{2<\ell\le3X}(1+g(\ell))
 \ll h+(\log X)^{O(1)}\ll h .
\]
The series converges absolutely. Consequently \(\sum_{2\mid n}r_Y(n)^2\ll hP^2\) over the block. Targets with \(r_J(n)<c_0P/2\) contribute at most \(c_0hP/2\) to (1). Cauchy–Schwarz on the others gives \(\gg h\) targets. The disjoint full blocks cover \(H-o(H)\) sites. This proves both positive-proportion assertions uniformly. Section 5 gives the corresponding statement for an explicit signed four-weight coefficient.

## 4. The almost-all transfer and its required uniformity

Let \(b=21/40\) or \(13/25\) in the two regimes. Fix \(b<y<1,\ \theta>y/9\). Choose a small \(\epsilon>0\) with \(1/9+2\epsilon<\min(\theta/y,1/5)\). Use blocks of length \(h=\lceil Y^{1/9+2\epsilon}\rceil\), ending with an overlapping full block at the right endpoint if needed. Their lengths sum to at most \(2H\). Use the same \(I\) and short weight in all blocks and the core \(J\) from §3 in each block. Put \(\Lambda'(p)=\log p\) on primes and zero elsewhere. Write \(a=\Lambda'1_J,\ b_I=\Lambda'1_I\) and \(e(v)=\exp(2\pi i v)\).

**Short input.** With arbitrary fixed precision \(B\), put \(Q=L^B\), \(c_q(k)=\sum_{r\bmod q}^{*}e(rk/q)\), and \(\Lambda_Q=\sum_{q\le Q}\mu(q)c_q/\varphi(q)\). Grimmelt constructs \(\nu\le b_I\) with \(c_\nu>1/20\). For \(F=\nu-c_\nu 1_I\Lambda_Q\) one has
\[
 J_F=\sup_\alpha\int_{\|\xi-\alpha\|\le1/(2h)}|\widehat F(\xi)|^2\,d\xi
 \ll YL^{-B+O(1)} .
\]
One may adjust the fixed precision in the original lemmas. The global norm losses are fixed powers of \(L\) (the model has squared norm \(\ll Y\log^{O(1)}(2Q)\) up to a polylogarithmic boundary error). For this last assertion, expand the model into separated reduced fractions up to \(Q\). The diagonal terms cost \(Y\sum_{q\le Q}\mu^2(q)/\varphi(q)\), and off-diagonal sums are bounded using geometric sums and separation \(Q^{-2}\). The minorant of Lemma 5.1 at arbitrary \(Y\) is obtained using an auxiliary long variable \(Y^{1/(21/40+\epsilon)}\). The paper's roughness and mean-square hypotheses refer to that same weight. [Grimmelt, (20)–(24), Lemmas 3.3 and 5.1](https://arxiv.org/pdf/1910.05187v2)

On an output block \(D\), with \(B_g=\sum|g|^2\),
\[
 \sum_{n\in D}|(a*F)(n)|^2\ll h B_a\sqrt{B_FJ_F}.
\]
To see this majorize the block by a translate of a nonnegative Schwartz weight at scale \(h\) whose Fourier transform is supported in \([-1/2,1/2]\). Construct the weight by rescaling the squared modulus of the inverse transform of a smooth bump. Poisson summation bounds the resulting kernel by \(O(h)\) on \(\|\xi-\xi'\|\le1/(2h)\), and it vanishes outside. Cauchy–Schwarz bounds the inner integral of \(|\widehat a\widehat F|\) by \(\sqrt{B_aJ_F}\) and the outer integral by \(\sqrt{B_aB_F}\). Since \(B_a\ll Y(\log X)^2\), increasing \(B\) gives \(|a*F|\le Y/L\) except at \(O_A(hL^{-A})\) targets. The core ensures \(a*(1_I\Lambda_Q)(n)=Y B_Q(n)\), where \(B_Q=\int\Lambda_Q(n-v)\,dM(v)\) and \(M=Y^{-1}\sum_{p\in J}(\log p)\delta_p\).

**One-sided progression input.** Write \(M_d(r)=M\{v:v\equiv r\bmod d\}\). There are fixed \(0<\delta<C\) such that, for every fixed \(E\) and every reduced \(r\bmod d,\ d\le L^E\),
\[
 \delta/\varphi(d)\le M_d(r)\le C/\varphi(d). \tag{2}
\]
The starting \(X\) can depend on \(E\). The upper bound follows from Brun–Titchmarsh on a translate of length \(Y-h\gg d\), multiplied by \(\log(3X)/Y\). For the published lower bound choose \(21/40<b_0<\min(y,.53)\). Partition \(J\) into tiles of length between \(\ell=\lfloor X^{b_0}/4\rfloor\) and \(2\ell\). For a tile ending at \(v\) take Grimmelt's long minorant at \(Z=v+\lfloor3v^{b_0}/2\rfloor\). The tile lies inside \((Z-3Z^{b_0},Z-Z^{b_0}]\), since \(v\ge X-o(X)\) and \(Z^{b_0}\sim v^{b_0}\). Subtract two prefix estimates in (29). Per character the error is \(O_D(X^{b_0}L^{-D})\). Orthogonality on a reduced class, using the principal term \(c_\omega>9/100\), gives a prime log-mass lower bound there. The normalized sum of character errors per tile is of the same order. Choose \(D>E+2\) with a margin and sum the tiles. With preprints tile \(J\) from the right by \((v-v^{13/25},v]\). The discarded part is \(O(X^{13/25})=o(Y)\). In every full tile use Li's Theorem 3 and \(\log p\sim\log v\). These arguments permit, for instance, \(\delta=1/1000\). [Grimmelt, (29)](https://arxiv.org/pdf/1910.05187v2) · [Li v8, Theorem 3](https://arxiv.org/html/2308.04458v8#S7) · [Montgomery–Vaughan, large sieve and Brun–Titchmarsh](https://doi.org/10.1112/S0025579300004708)

**Progression concentration.** We prove \(B_Q(n)\ge\delta/4\) for all but \(O_A(hL^{-A})\) even \(n\in D\). Let \(w=D_0\log\log X,\ W=\prod_{p\le w}p\ll L^{O(D_0)}\). For squarefree \(q\), set \(k_q=\mu(q)c_q/\varphi(q)\), \(U_q(n)=\int k_q(n-v)dM(v)\). Take \(k_1=1\). Thus \(k_p\) equals \(-1\) on multiples of \(p\), \(1/(p-1)\) elsewhere, and the kernels multiply over coprime indices. Complete the small-prime denominators by summing \(U_{ds}\) for \(d\mid W,\ s\le Q,\ (s,W)=1,\ s\) squarefree. Write the resulting sum as \(B^*\). The extra terms have \(Q<q\le WQ\). Each \(U_q\) uses only reduced frequencies of denominator \(q\). Finite Parseval and (2) give squared mean at most \(q\sum_r M_q(r)^2/\varphi(q)^2\le C^2q/\varphi(q)^3\). Distinct denominators are orthogonal over a full common period. The \(O((WQ)^2)\) pairs have periods at most \((WQ)^2\) and sup norm at most \(C^2\). Therefore
\[
 h^{-1}\sum_{n\in D}|B^*(n)-B_Q(n)|^2
 \ll_C Q^{-1/2}+(WQ)^4/h ,
\]
using \(\varphi(q)\gg q^{5/6}\). Increasing \(B\) allows a loss at most \(\delta/4\) off the required exceptional set.

On each even class \(t\bmod W\), let \(G_t=\{r\bmod W:(r,W)=(t-r,W)=1\}\) and \(D_t=W|G_t|/\varphi(W)^2\). The local factors are \(p/(p-1)\) if \(p\mid t\), and \(1-(p-1)^{-2}\) otherwise. At 2 the factor is 2. Since \(\prod_{j\ge2}(1-j^{-2})=1/2\), one has \(D_t\ge1\). Expanding the product \(\sum_{d\mid W}k_d=(W/\varphi(W))1_{(\cdot,W)=1}\) yields
\[
 B^*/D_t=V_1+\sum_{1<s\le Q,\,(s,W)=1}V_s(n),\qquad
 V_s(n)=\sum_{u(s)^*}b_t(u;s)k_s(n-u),\qquad
 b_t(u;s)=\frac{\varphi(W)}{|G_t|}\sum_{r\in G_t}M_{Ws}((r,u)).
\]
Here \((r,u)\) is the Chinese remainder class and \(s\) runs over squarefree indices. The support of \(M\) is coprime to every modulus in use since its primes are \(\asymp X\). Equation (2) gives \(V_1\ge\delta,\ 0\le b_t(u;s)\le C/\varphi(s)\). Each row \(V_s\) is centered in each prime coordinate of \(s\) when all others are fixed. Summing \(|k_p|\) over the nonzero input residues costs at most 2, so \(\|V_s\|_\infty\le C\prod_{p\mid s}2/(p-1)\).

Take an even integer \(m\le\eta w\) and write \(V=\sum_{s>1}V_s\). In a product of \(m\) rows, a prime appearing in only one row kills the full-period mean. Every surviving tuple has at least \(m\) prime incidences because all rows are nonempty. Insert \(z^j\) for a prime in \(j\) rows and pay \(z^{-m}\), for fixed \(z>1\). The incomplete-period boundary costs \(O(C^mWQ^{2m}/h)\) because there are at most \(Q^m\) row tuples of period at most \(Q^m\) along the progression, which has length \(\asymp h/W\). Dropping the upper bounds on row products in the nonnegative envelope gives
\[
 \mathbb E_{n\in D,\ n\equiv t(W)}|V(n)|^m
 \le (C/z)^m\prod_{w<p\le Q}
 \left(1+\sum_{j=2}^m{m\choose j}(2z/(p-1))^j\right)
 +O(C^mWQ^{2m}/h).
\]
For \(m\le\eta w\), choose \(\eta\) sufficiently small in terms of \(z\). The logarithm of the product is \(O(z^2m^2/w)\le m\), by \(\sum_{p>w}(p-1)^{-2}\ll1/w\) and the binomial bound by the exponential series. First choose \(z>8eC/\delta\), then use the largest even \(m\le\eta w\), and choose \(D_0\) so \(4^{-m}\ll L^{-A-1}\). Markov gives \(|V|\le\delta/2\) off a fraction \(O_A(L^{-A})\), since \(WQ^{2m}(2C/\delta)^m=X^{o(1)}\) and \(h\) is a fixed power. Sum over classes with their actual populations. Combining the two exceptions proves the claim.

Since \(a\ge0,\ b_I\ge\nu\), we have \(a*b_I\ge a*\nu\ge c_\nu Y\delta/4-Y/L\) on the good set. A pair contributes at most \(\log^2(3X)\). Summing exception bounds over the cover proves both almost-all assertions. An explicit four-weight realization uses \(l=a-e_J,\ u=a+e_J,\ e_J(m)=\log(m)1_{\{m\in J,\ m=p^2,\ p\ {\rm prime}\}}\), \(s=\log(2Y)1_I\) and \(t=s-\nu\). Both short weights are nonnegative and
\[
 l*s-u*t=a*\nu-e_J*(s+t)\le a*b_I . \tag{3}
\]
The divisor-power coefficient bound in Grimmelt's Lemma 5.1 and the \(\ll\sqrt{3X}\) square indices give \(e_J*(s+t)\ll X^{1/2+o(1)}=o(Y/L)\) pointwise. Thus the vector itself is large. Section 5 uses the deeper weight in (3) for the positive-proportion regime.

## 5. A four-step prime minorant and its certified mean

Fix \(9/50\le\alpha<1/5\), \(z=\lceil Y^\alpha\rceil\). For \(n\in I\) with no prime divisor below \(z\), let \(D(n)\) be its set of **proper** prime divisors, \(k=|D(n)|\). Define
\[
 b(n)=1-k+\binom{k}{2}-\binom{k}{3}
             +1_{\{k=4,\ \prod_{p\in D(n)}p=n\}} . \tag{4}
\]
Set \(b=0\) on the remaining integers. To derive (4), apply the ordered Buchstab identity to exclusion of this finite set of divisors. Expanding to degree three gives the alternating elementary subset counts. If \(k\ge1\) the remaining positive order-four term has \(\binom{k-1}{3}\) leaves, indexed by the three divisors chosen in addition to the least one. Equivalently \(1-k+\binom{k}{2}-\binom{k}{3}=-\binom{k-1}{3}\). Keep only leaves where the four primes multiply to the argument. Such a leaf exists exactly in the terminal case in (4). Dropping the other positive leaves proves \(b\le1_{\mathbb P}1_I\) pointwise. On a prime \(b=1\). As \(z^6>2Y\) eventually there are at most five prime factors with multiplicity. On squarefree products of two to four factors the weight is zero. On squarefree products of five it is \(-4\). Repeated large factors occur on \(O(\sum_{z\le p\le\sqrt{2Y}}2Y/p^2)=O(Y^{1-\alpha})\) integers, and \(|b|\le4\). Composite terms are signed losses internal to the sieve. Every positive representation lower bound is transferred to two actual primes.

For \(\lambda\in[1/6,1/5]\) put \(t_5=1-\sum_{i=1}^4t_i\), and define
\[
 \Omega_\lambda=\{\lambda\le t_1\le t_2\le t_3\le t_4\le t_5\},\quad
 I_5(\lambda)=\int_{\Omega_\lambda}\frac{dt_1\,dt_2\,dt_3\,dt_4}{t_1t_2t_3t_4t_5},
 \qquad d(\lambda)=1-4I_5(\lambda).
\]
Then \(\sum_{n\in I}b(n)=(d(\alpha)+o(1))Y/L\). A uniform and more precise version, with proof, is given in §6. The four-dimensional ordered domain counts each squarefree quintuple once.

**Exact quadrature at \(\alpha=9/50\).** Write \(\rho=1-5\alpha\), \(t_0=\alpha\), \(g_j=(6-j)(t_j-t_{j-1})\) for \(1\le j\le5\). Then \(g_j\ge0,\ \sum g_j=\rho\). Put \(v_i=10\sum_{j\le i}g_j/\rho\) for \(i\le4\). The chamber is \(0\le v_1\le v_2\le v_3\le v_4\le10\). The two triangular coordinate changes have constant Jacobian \(dt_1\cdots dt_4=(\rho/10)^4\,dv_1\cdots dv_4/5!\). Bin each \(v_i\) in a unit interval. Weakly increasing quadruples of integers from 0 to 9 give \(\binom{13}4=715\) cells, disjoint up to faces. If an index occurs \(m_j\) times its ordered coordinates occupy \(1/m_j!\) of their unit cube by permutation symmetry. Hence each cell has exact \(t\)-volume
\[
 A_c=\frac{w_c}{4!\,5!}(\rho/10)^4,\qquad
 w_c=4!/\prod_j m_j!,\qquad \sum_c w_c=10^4 .
\]
The total volume is \(1/28800000\) at the specified cutoff.

In units of \(1/6000\), the five affine numerators are
\[
 1080+12v_1,\quad 1080+15v_2-3v_1,\quad
 1080+20v_3-5v_2-3v_1,\quad
 1080+30v_4-10v_3-5v_2-3v_1,\quad
 1680-30v_4-10v_3-5v_2-3v_1 .
\]
Use minima and maxima on the surrounding closed unit box, raising each minimum to at least 1080. Denote the resulting positive factor bounds in actual units by \(l_{ci},u_{ci}\). Round \(10^{15}A_c/\prod_i u_{ci}\) down and \(10^{15}A_c/\prod_i l_{ci}\) up **on each cell**. Since the integrand decreases in each positive coordinate, these are rigorous lower and upper charges even at the boundary. Summing gives
\[
 \frac{103616460381}{10^{15}}\le I_5(9/50)\le\frac{117406484452}{10^{15}},
 \qquad
 \frac{62470648378887}{62500000000000}\le d(9/50)
 \le\frac{249896383539619}{250000000000000}.
\]
In particular \(d(9/50)>1999/2000\). Nesting gives the same strict lower bound on the full chosen \(\alpha\)-range. Also \(I_5(\alpha)\le\rho^4/(4!5!\alpha^5)\to0\) as \(\alpha\uparrow1/5\). In AI4's original two-step construction the old triangle has area \(1/1200\) and integrand at least \(27\) by AM–GM. The old raw density is therefore at most \(1-2(27/1200)=191/200\), even at infinite mesh resolution. The changed weight in (4) is essential to the improved density. [Exact per-cell certificate](results.json) · [AI4, §3](../wave15_1plus1_sub7120_short_multiplicity/THEOREMS.md)

**A positive-proportion vector estimate.** Let \(c=1999/2000\), \(\lambda_Y=cY/(L\sum_I b)\). Eventually \(0<\lambda_Y<1\) and \(\lambda_Y\to c/d(\alpha)\). In unweighted prime units take \(a=1_{\mathbb P\cap J}\), \(e_J=1_{\{m\in J:\,m=p^2,\ p\ {\rm prime}\}}\), \(l=a-e_J,\ u=a+e_J,\ s=1_I,\ t=s-\lambda_Y b\). Then \(s,t\ge0,\ s-t\le1_{\mathbb P\cap I}\) and \(V=l*s-u*t=\lambda_Y a*b-e_J*(s+t)\le r_J\). The log-weighted version \(L\lambda_Y b\) has exact global mean \(c\).

For \(D(p)=1_{\mathbb P\cap I}(p)-b(p)\ge0\) we have \(\sum D=(4I_5(\alpha)+o(1))Y/L\). For fixed \(p\), the number of long primes \(q\in J\) with \(U<q+p\le U+h\) is \(O(h/\log h)\), uniformly in \(p,U\). This is the one-residue upper sieve of §3 on an interval of length \(h\), with \(z=h^{1/4}\) and \(\omega_\ell=1\). Transpose the finite nonnegative sum over \(p\) and targets. We obtain
\[
 \sum_{U<n\le U+h,\ 2\mid n}(a*D)(n)
 \ll (4I_5(\alpha)+o(1))\,hY/(L\log h).
\]
For the two headline regimes one may take a **fixed rational cutoff** \(\alpha_*=1999/10000\). In (1) the long prime bound on the interval of length \(Y/4+O(1)\) is at least \(Y/(10000\log X)\) eventually because the full tiles cover at least \(Y/5\), their logs are at most \(2\log X\), and both long constants exceed \(1/300\). Even after deleting every bad endpoint at least \(Y/(20000\log X)\) choices remain. With Jia or Li III each then supplies at least \(h/(2000\log X)\) primes. For Jia use \(u^\beta\ge(2Y)^\beta/2\) and the constant \(0.005\). In Li III the sieve set in (1) is backward, \(\eta=(2Y)^{\beta-1}\), and the calculation at the end of §7 gives a lower constant \(0.02\) for that set of length \(\eta u\ge(2Y)^\beta/2\). Floors or an endpoint atom cost \(O(1)\). Hence \(c_0=10^{-8}\) is admissible in (1) for either headline row. [Jia, p. 21](https://doi.org/10.4064/aa-76-1-21-84) · [Li III, (1) and end of §7](https://runbolicarey.com/assets/downloads/Primes_in_almost_all_short_intervals_III.pdf)

For \(\alpha_*\) use the same 715 cells. Contract each factor exponent about \(1/5\) by \(1/200\), multiply the cell volume by \(200^{-4}\), and use ticks of size \(10^{-25}\). Each new lower or upper numerator is \(238800\) plus its old numerator, now divided by \(1200000\). Outward rounding gives
\[
 677951184969\le 10^{25} I_5(\alpha_*)\le678385736404,\qquad
 400\cdot4 I_5(\alpha_*)\le
 \frac{169596434101}{1562500000000000000000}<10^{-9}.
\]
The translated Brun–Titchmarsh bound gives each column at most \(4h/\log h\) eventually. Since \(L\ge(\log X)/2\) and \(\log h\ge(\log X)/50\), the normalized loss in a block is at most \(400(4I_5(\alpha_*)+o(1))hP\). This leaves more than half of \(10^{-8}hP\) for all sufficiently large \(X\). Also \(\|s+t\|_\infty\le6\), so the square correction is at most \(6\sqrt{3X}=o(P)\) per target. Thus \(\sum_{2\mid n}V(n)\gg hP\) in every block for this fixed weight. Since \(V_+\le r_Y\), §3's second moment and the same truncation/Cauchy argument give \(V(n)\gg P\) at \(\gg h\) even targets. For any input row with an unspecified positive scalar constant the same argument works by taking \(\alpha\) sufficiently close to \(1/5\). The improved window exponent uses Li III's scalar supply. Both quadrature ledgers certify the sieve losses. [Montgomery–Vaughan, Theorem 2](https://doi.org/10.1112/S0025579300004708) · [Exact loss budgets](results.json)

## 6. Macroscopic density drift and local correction

**Proposition 3.** The constant-multiple weight \(\nu_0=L\lambda_Y b\) of §5 fails Grimmelt's required arbitrary-log-precision mean square even for \(q=1\). For fixed \(\alpha\) as above there exists a locally corrected minorant with the same asymptotic density \(c\), arbitrary log precision in the macroscopic prefix approximation, and cancellation at all polylogarithmic ordinates for all polylogarithmic moduli.

For real \(Y\le u\le v\le2Y\), uniformly in both endpoints, and any fixed \(J_0>0\),
\[
 L\sum_{u<n\le v}b(n)=\int_u^v F(\log t/L)\,dt+O_{J_0}(Y L^{-J_0}),\qquad
 F(s)=d(\alpha/s)/s. \tag{5}
\]
To prove this, count the prime term by the prime number theorem with arbitrary log saving. Count five-prime products with ordered factors, all \(\ge Y^\alpha\). Use weak ordering throughout the measure replacements. Repeated factors in the initial discrete sum change the count by \(O(Y^{1-\alpha})\). Replace each prime measure in turn by \(dx/\log x\). With the other four coordinates fixed the ordering, product cutoff and interval conditions leave a single interval, whose upper endpoint is at most \(2Y/\prod_{j\ne i}x_j\). Every nonempty interval has endpoints at least \(Y^\alpha\). The uniform PNT error is \(O_A(YL^{-A}/\prod_{j\ne i}x_j)\), including a possible endpoint atom. Summing or integrating reciprocals of each of the other coordinates costs \(O_\alpha(1)\) by the prime harmonic estimate on \([Y^\alpha,2Y]\) or the corresponding integral. In the resulting integral replace \(x_5\) by the product \(t\), and write \(\log x_i=t_i\log t,\ i\le4\). The Jacobian gives exactly \(I_5(\alpha L/\log t)\,dt/\log t\). Together with the coefficient \(-4\) this proves (5). For each nonprincipal \(\chi\bmod q,\ q\le L^K\), the same singly iterated argument gives \(\sum_{u<n\le v}b(n)\chi(n)\ll_{A,K}YL^{-A}\) by applying Siegel–Walfisz and character orthogonality to the first prime coordinate before summing the other four. The loss of any fixed power of \(q\) is absorbed by taking a higher log precision. The proper repeated factors obey the same absolute error. [Walfisz, *Zur additiven Zahlentheorie II*](https://link.springer.com/article/10.1007/BF01218882)

When \(1\le s\le101/100\), \(\alpha/s\ge1/6\). The coarse bound for \(I_5\) in §5 gives \(d(\alpha/s)\ge119/120\). The domain increases as \(s\) increases, hence \(d(\alpha/s)\) decreases weakly. For \(1\le s_1\le s_2\le101/100\) it follows that
\[
 F(s_1)-F(s_2)\ge \frac{119}{120}\frac{s_2-s_1}{s_1s_2}
 \ge \frac9{10}(s_2-s_1).
\]
For large \(Y\) divisible by four compare the intervals \((Y,5Y/4]\) and \((7Y/4,2Y]\). Paired arguments differ by \(3Y/4\), their ratio is at least \(8/5\), and \(\log(8/5)\ge3/8\) by integrating \(1/t\). Applying (5) gives a difference \(\gg Y/L\) between their \(L b\)-masses, and the same for \(f=\nu_0-c1_I\) since \(\lambda_Y\asymp1\). For any moving integer length \(\ell\asymp Y^a,\ 0<a<1\), sum \(\sum_{t-\ell<n\le t}f(n)\) over the ends \(t\) in each quarter. The result is \(\ell\) times the respective quarter mass up to \(O(\ell^2 L)\) by \(\|f\|_\infty\ll L\). That error is \(o(\ell Y/L)\). One quarter therefore has absolute sum \(\gg\ell Y/L\), so Cauchy–Schwarz yields energy \(\gg Y\ell^2/L^2\). At modulus 1 the allowed exceptional-character set must be empty eventually. This contradicts (6) below for \(B>1\). A sequence of \(Y\) divisible by four suffices, and shifting quarter endpoints by \(O(1)\) gives the same obstruction for all sufficiently large integer \(Y\).

On \(I\) now take
\[
 \widetilde\nu(n)=c\,\frac{\log n}{d(\alpha L/\log n)} b(n),
\]
and set it to zero elsewhere. The integral defining \(d\) is continuous by dominated convergence, since the moving faces have zero four-volume and the factors are bounded away from zero. For fixed \(\alpha\), \(d(\alpha L/\log n)\ge c+\eta\) uniformly for some \(\eta>0\) and all large \(Y\). On primes the weight is at most \(\log n\), and on composites it is nonpositive. It has the same rough support and squared norm \(O(YL^2)\). The multiplier of \(b\) is positive, monotone increasing, and has magnitude and total variation \(O(L)\). Stieltjes partial summation in (5) therefore gives
\[
 \sum_{Y<n\le v}\widetilde\nu(n)=c(v-Y)+O_A(YL^{-A}).
\]
Indeed, the local factor times \(F(\log t/L)/L\) is exactly \(c\). The same summation against the nonprincipal prefixes gives \(O_{A,K}(YL^{-A})\). If exact global mean is wanted, multiply by \(cY/\sum_I\widetilde\nu=1+O_A(L^{-A})\), which preserves the strict pointwise margin on primes. For \(q\le L^K\), the principal character equals 1 on the rough support. One further partial summation gives, uniformly for \(|t|\le L^C\),
\[
 \left|\sum_n\big(\widetilde\nu(n)\chi(n)-\delta_\chi c1_I(n)\big)n^{-1/2-it}\right|
 \ll_{A,K}Y^{1/2}(1+|t|)L^{-A}.
\]
Here replacing a real prefix length by its number of integer sites costs \(O(1)\). The estimate allows any fixed log saving after summing these characters and integrating this range of \(t\). The polynomial-height and polynomial-modulus part for this locally corrected weight is open.

**Principal characters at shorter powers with a second weight.** There is also an unconditional construction that covers all ordinates for the principal contributions in the additive formulation (6). With published inputs it works for \(a>1/20\), and with Li III it works for **\(a>1/24\)**, where \(h=Y^{2a}\) and \(a<1/2\). Here the density is a fixed small positive constant depending on the scalar lower bound.

Choose \(s<\beta<a\) as in §3, and \(m=\lceil(2Y)^\beta\rceil+2\). Among integer blocks of \(m\) sites contained in \(I\), all but \(O_A(YL^{-A})\) have log-prime mass at least \(c_1m\) for some fixed \(c_1>0\). Use the left endpoint for a forward input and the right endpoint for a backward input. The possible endpoint atom in the forward case costs \(O(L)=o(m)\). Split all block starts by their residue modulo \(m\) and choose an alignment with at most \(O_A(YL^{-A}/m)\) bad full blocks. Equivalently minimize the number of bad blocks, so one choice works for every precision for which the input holds with that \(c_1\). On good selected blocks scale their log-prime weights down proportionally to have exact total \(c_1m\). On other sites put zero. The set \(E\subset I\) outside good blocks has \(|E|\ll_A YL^{-A}+2m\). Every principal character modulo \(q\le Y^a\) is 1 on this prime support.

Inside a length-\(\ell\) moving interval let \(D_t\) count sites of \(E\). Complete good blocks give no error against \(c_1 1_I\). Each of the at most two partial good blocks has absolute error at most \(c_1m\) by positivity and its exact mass. Missing sites cost \(c_1D_t\). Squaring, summing over overlapping starts, and using \(D_t\le\ell,\ \sum_t D_t=\ell|E|\) gives
\[
 8c_1^2(Y+\ell)m^2+2c_1^2\ell^2|E|.
\]
For \(\ell=\lfloor qY^a/3\rfloor+1\), this is \(O_B(Y\ell^2L^{-B-1})\) for every desired precision, since \(m/\ell\ll Y^{\beta-a}\) and we can take \(A>B+1\). This proves the principal contribution for the new short-side limiting exponent \(2a>1/12\) with Li III (including the entire family at moduli 1 and 2). The construction fixes block masses for principal characters. A block's nonprincipal twisted mass depends on the residue classes of the selected primes. It is a separate minorant from the locally corrected one in Proposition 3.

## 7. Large values, successful boxes, and a sharp restricted barrier

Put \(\sqrt h=Y^a,\ q=Y^r,\ 0\le r\le a\), with bounded rounding errors understood. In the sub-\(1/9\) tests the half-exponent \(a\) is between \(1/24\) and \(1/18\). For the same rough minorant \(\nu\), for every fixed \(B\), every \(q\le\sqrt h\) must admit \(E_q\) of size \(\ll\sqrt q L^{-2B}\) with
\[
 \sum_{\chi(q)\notin E_q}\sum_t\left|
    \sum_{t-\ell<n\le t}(\nu(n)\chi(n)-\delta_\chi c1_I(n))\right|^2
 \ll q^2 hY L^{-B-1},\qquad \ell=\lfloor q\sqrt h/3\rfloor+1. \tag{6}
\]
The reference term is present only for the principal character. Length exponents here measure powers of \(Y\). The output exponent at the original scale is \(2ay\). The estimate holds for Grimmelt's own minorant at \(2a>1/9\) sufficiently close to \(1/9\). [Grimmelt, (21), (22), proof of Lemma 5.1](https://arxiv.org/pdf/1910.05187v2)

To record the normalization, let \(D_\chi(s)\) be the Dirichlet polynomial of the centered coefficients of (6). It suffices, up to an arbitrarily large fixed logarithmic multiplier in \(T=(Y/\ell)L^C\), to have
\(\sum_{\chi\notin E_q}\int_{|t|\le T}|D_\chi(1/2+it)|^2dt\ll YL^{-B-1}\).
Indeed if \(F(x)\) is the partial sum of those coefficients, split \(F(x+\ell)-F(x)\) at \(x+v,\ 2\ell\le v\le3\ell\) and average over \(dv/\ell\). For either difference the multiplicative increment \(u\) has size \(\asymp\ell/Y\), with \(dv\asymp Y\,du\) on its support. Applying Mellin Plancherel in \(dx/x^2\) gives multiplier \(((1+u)^{1/2+it}-1)/(1/2+it)\ll\min(\ell/Y,1/(1+|t|))\). Restoring the additive measure costs \(O(Y^2)\) after the \(u\)-average. Hence the integrated additive energy is at most a constant times \(\int\min(\ell^2,Y^2/(1+|t|)^2)|D_\chi(1/2+it)|^2dt\). For integer \(\ell\) this additive start integral is exactly the integer start sum. On a dyadic tail \(V\ge T\), character orthogonality and the Dirichlet-polynomial mean value bound give \(O((qV+Y)\log^{O(1)}(2qVY))\) for the unweighted sum of integrals, since the original coefficient squared norm is \(O(YL^{O(1)})\). Treat the principal reference separately. The weighted tail relative to \(Y\ell^2\) costs \(O(L^{O(1)}((q/\ell)L^{-C}+L^{-2C}))\). [Matomäki–Radziwiłł–Tao, Lemma 2.10](https://arxiv.org/pdf/1707.01315v3) · [AI4, §2](../wave15_1plus1_sub7120_short_multiplicity/THEOREMS.md)

**Where the density improvement applies.** At the top frequency \(qT=Y^{1-a+o(1)}\) and \(q\le T\) here. Chen–Gupta–Li v2, Theorem 1.2, therefore gives its \(T\)-smooth-modulus \(30/13\) zero-density bound even for this character family. In the unweighted absolute diagonal zero sum the factor at real part \(\sigma\) is \(Y^{-2(1-\sigma)}\). Inserting the displayed density yields exponent \(((30/13)(1-a)-2)(1-\sigma)+o(1)\). A strict power gain at any fixed \(1-\sigma>0\) requires \(a>2/15\), outside our range. This calculation bounds the direct density substitution. An argument using zero correlations would require additional estimates. A factor \(Y^{o(1)}\) alone also cannot absorb a required arbitrary logarithmic saving at equality. Starichkova's published general theorems express their conclusions in terms of zero-free and zero-density parameters. Their conditional parameter choices supply no unconditional sub-\(1/9\) twisted minorant here. [Chen–Gupta–Li v2, Theorems 1.1–1.2](https://arxiv.org/html/2507.08296v2) · [Starichkova, *Journal of Number Theory* 278 (2026)](https://doi.org/10.1016/j.jnt.2025.04.007) · [Starichkova, Theorem 2.3](https://arxiv.org/pdf/2411.01845)

The Matomäki–Pandey–Pliego–Teräväinen–Wang preprint gives Type I/II estimates at long-interval exponent \(19/35+\epsilon\), trilinear estimates at \(3/5+\epsilon\), and prime uniformity at \(3/5+\epsilon\). Li's November 2026 trilinear v2 applies at \(1/2<\vartheta<1\) under factor-length and prime-factored hypotheses. At \(\vartheta=.52\) it allows the remaining factor exponent up to \(19/225-\epsilon\) in the specified parallelogram, versus \(2/25\) previously. These concern long-side trilinear sums. Theorems 1–2 of that paper do not state the uniform lower bound (2) at a new \(b\), or a bound of form (6) at a new \(a\). Similarly an estimate for multilinearly weighted distribution of primes up to \(x\) with error \(x/\log^A x\) cannot by prefix subtraction produce error \(Y/\log^A X\) for \(Y=X^y,\ y<1\). [Matomäki et al., 7 October 2026](https://arxiv.org/abs/2610.09567) · [Li, Theorems 1–2 and Table 1](https://arxiv.org/html/2610.18923v2) · [Li, November progression preprint, Theorem 1.1](https://arxiv.org/abs/2611.29075)

**Type I with one free integer factor.** For \(m\asymp M\) and coefficients with \(\sum_m|a_m|\ll ML^{O(1)}\), suppose the other factor \(d\) runs over an ordinary integer interval for each fixed \(m\) and moving start. In a nonprincipal twist the complete \(q\)-blocks in \(d\) vanish. For the remaining fewer than \(q\) sites, character orthogonality bounds the squared norm over characters by \(\varphi(q)q\). Minkowski over \(m\), then summation over \(O(Y)\) starts, bounds the nonprincipal energy by \(Yq^2M^2L^{O(1)}\). Thus \(M\le Y^{a-\eta}\) gives a power margin for every fixed \(\eta>0\). Matching the principal main terms remains necessary for the chosen weight.

**Factor-box tests.** On separated dyadic factors let their lengths be \(Y^{t_i+o(1)}\), \(\sum_i t_i=1\). On a dyadic amplitude box write \(v_i\) for the base-\(Y\) logarithm of the raw amplitude, i.e. the line-1 amplitude multiplied by the factor length. For a grouped product let \(m=\sum t_i,\ v=\sum v_i\) over the group, \(z_*=\sum v_i\) over the full product. Coefficients are divisor bounded, with any log factors absorbed into a fixed small power. For an upper bound \(Y^{R+o(1)}\) on the number of well-spaced large samples it suffices that \(R+2z_*<2\). Indeed, the line-1 squared amplitude is \(Y^{2z_*-2+o(1)}\). To pass from separated samples to the integral, select a point from each occupied unit bin in each character with the same amplitude constraints, and split odd and even bins. Each admissible subset of a bin has length at most one. For half-line estimates with arbitrary divisor-bounded coefficients one may reweight each dyadic coefficient by the square root of its index divided by its dyadic length before using the line-1 bound. For whole products alternatively use the rapidly decaying Mellin transform of a smooth cutoff equal to \((n/Y)^{1/2}\) on their finite dyadic support. This last change shifts the ordinate simultaneously in all factors.

Writing \(g=m-v\), the maximum of the count exponents in a row gives \(R\).

| Test for a single grouped product | Count exponents | Hypotheses used |
|---|---|---|
| Guth–Maynard | \(r+2m-2v,\ r+18m/5-4v,\ 1-a+12m/5-4v\) | Scalar theorem on each twist, summed over the modulus |
| Chen–Gupta–Li v2 | \(2m-2v,\ (1-a)/2+3m-4v,\ 1-a+r/3+2m-4v,\ 1-a+12m/5-4v\) | Robust length \(3m>2(1-a)\), choose the full primitive conductor as their divisor |
| Jutila, \(k=2\) | \(2g,\ 2(1-a+4g-2m),\ 1-a+16g-4m\) | Published hybrid theorem for a fixed modulus on line 1 |

For the first row absorb \(\chi\) into the coefficients. In the second, collect the characters modulo \(q\) by primitive conductor \(d\mid q\). Each primitive character induces at most one character modulo \(q\). Mask the coefficients by \(1_{(n,q)=1}\). Apply the primitive theorem at \(q_1=d\), dominate by \(q\) in its monotone terms, and sum over \(\tau(q)=Y^{o(1)}\) divisors. A product of a fixed number of dyadic factors can be split into a bounded number of dyadic polynomials. At a large sample at least one piece is large up to that bounded factor. For the third row use Jutila's inequality on line 1 with normalized height \(Y^{-g}\). These statements allow fixed strict exponent margins, which absorb divisor and log losses. [Guth–Maynard, Theorem 1.1](https://arxiv.org/html/2405.20552v2) · [Chen–Gupta–Li, Theorem 1.1](https://arxiv.org/html/2507.08296v2) · [Evans, Lemmas 7.11–7.12, published formulations of the hybrid estimates](https://doi.org/10.1017/S0305004122000251)

On every one of the 715 five-factor geometry cells, group all factors except the smallest. Then \(4/5\le m=1-t_1\le41/50\). At heights \(|v_i-3t_i/4|\le1/10000\), the Guth–Maynard row works for \(r\le1/400\) and the family row works for every \(r\le a\). At heights \(|v_i-4t_i/5|\le1/10000\), Jutila works for every \(r\le a\). In a four-factor product the same Jutila test works whenever the three chosen factors have total length exponent in \([.74,.76]\). To verify, let \(e\) be the sum of the grouped amplitude errors, \(f\) the remaining error. Then \(v=\lambda m+e,\ z_*=\lambda+e+f\), where \(\lambda=3/4\) or \(4/5\). Each term plus \(2z_*\) is affine in \(a,r,m,e,f\). Test the vertices \(a=1/24,1/18\), \(r=0,r_{\max}(a)\), the two length endpoints and both endpoints of the error ranges. For example, in the five-factor Guth–Maynard test the first two maxima are \(19127/10000\) and \(3991/2000\), and the last is at most \(2969/1500\), all below 2. The exact cell-specific upper bounds and every four-factor maximum are in the certificate. The proofs certify these amplitude strata. Each length cell also contains other possible amplitudes. [Per-cell inputs and bounds](results.json)

There is a distinct four- or five-factor application of the published Watt-type estimate when two factors are the **same unrestricted** partial sum \(N(s,\chi)\) (or the log-weighted version). Group two or three other factors into \(M(s,\chi)\) with coefficient maximum \(Y^{o(1)}\). Suppose \(m=\log_Y M\in[.19,.21],\ n=\log_Y N,\ m+2n=1\). For \(q\le Q_0=L^K,\ Y^{1/100}\le |t|\le T\), Evans's Lemma 7.12 bounds \(\sum_{q\le Q_0}\varphi(q)^{-1}\sum_\chi\int|M|^2|N|^4\) on line 1. Its three exponents are bounded respectively by \(-a,\ (1-a)/2+m-2n,\ -1/100\), up to an arbitrarily small positive power. Their maxima over the indicated ranges are \(-1/24,-121/1200,-1/100\). The length restrictions \(M,N\le T^{1+o(1)}\) hold. Choose the lemma's \(\epsilon\) sufficiently small. Passing to a single \(q\) costs at most \(\varphi(q)\le L^K\). The same calculation works with fixed rescalings of the ordinate endpoints. This row requires the specified unrestricted coefficients and gives no bound for the corresponding product of four or five prime-supported factors at those amplitudes. [Harman–Watt–Wong, hybrid fourth moment](https://doi.org/10.1093/qmath/hah004) · [Evans, (7.4)](https://doi.org/10.1017/S0305004122000251)

**Proposition 4 (sharp balanced-box barrier).** Consider only tests that select one integer monomial in the \(d\) factor polynomials (arbitrary fixed nonnegative integer powers, at least one factor), at the equal-length profile \(t_i=1/d,\ v_i=3/(4d)\). Require a strict power saving for every \(r\in[0,a]\) at this amplitude. Allow the hybrid mean-value and Huxley tests, Jutila with any fixed integer \(k\ge1\), and the per-character Guth–Maynard test. For the additional preprint column also allow the Chen–Gupta–Li family test with a strict length margin. All factors in this proposition have prime-supported coefficients, so the unrestricted fourth-moment row is unavailable. For \(0\le a<1/2\) the specified tests succeed precisely when \(a\) is **strictly greater** than the entry.

| Equal factor lengths | Published tests | With family theorem |
|---|---:|---:|
| \(1/2,1/2\) | \(1/4\) | \(1/4\) |
| four factors \(1/4\) | \(1/8\) | \(1/20\) |
| five factors \(1/5\) | \(1/10\) | \(1/50\) |

*Proof.* Every available monomial has length exponent \(m=j/d,\ j\ge1\) an integer, and raw amplitude exponent \(3m/4\). The required count exponent is \(<1/2\), because \(2z_*=3/2\). The hybrid mean-value and Huxley rows both give the maximum of \(m/2\) and \(1-a-m/2\) here. In Jutila the last term has exponent \(1-a+8k(m/4)-2km=1-a\). At \(r=a\), two terms of the Guth–Maynard row are \(a+3m/5\) and \(1-a-3m/5\), whose sum is 1. Hence success uniformly in \(r\) with these published tests is equivalent to the existence of \(j\) with \(1-2a<j/d<1\). Its largest possible \(j\) is \(d-1\), giving exactly \(a>1/(2d)\). The same monomial and the hybrid mean-value estimate suffice for all \(r\).

For the family theorem the necessary inequalities at \(r=a\) include \(m<1,\ m>2(1-a)/3,\ 1-a-3m/5<1/2\). The first and last terms in its cardinality bound and the length hypothesis are independent of the choice of auxiliary divisor \(q_1\). Thus allowing any such divisor does not remove these obstructions. Take the largest allowed \(m=(d-1)/d\). The other two count exponents for \(q_1=q\) are \((1-a)/2\) and \(1-a+r/3-m\), both below \(1/2\) for every \(r\le a\) at the listed strict thresholds. Substitution gives the second column. The affine proof works with real exponents, and the Lean equivalences quantify over every rational \(r,a\) and every integer \(j\), including all integer powers.

The balanced two-factor branch actually occurs in (4). For example take distinct \(p\in(.90,.99)\sqrt Y,\ q\in(1.20,1.30)\sqrt Y\). Then \(Y<pq<2Y\), both factors are rough, and the degree-two recovery contains their product with coefficient \(+1\). Both length exponents tend to \(1/2\). The polynomial test must address the simultaneous \(3/4\)-amplitude stratum unless a separate estimate rules it out. Proposition 4 proves failure of the stated absolute term-by-term certificate there even when the other cells have strict margins. It proves no lower bound on the actual number of large ordinates. The full signed weight cancels on these products, so estimates exploiting cancellation between branches or different identities are outside the proposition. Proposition 3 gives a separate lower bound on the energy of the actual globally normalized weight. Neither result proves a universal optimal short-window exponent.

## 8. Formal statements, certificate and reproduction

The standalone package uses Lean 4.36.0 and imports only the bundled libraries and its own modules. Its package manifest has an empty dependency list. The following statements identify the boundary between the kernel proofs and the analytic arguments.

| Component | What the kernel proves |
|---|---|
| Ordinary primes and sieving | The finite-divisor definition of `Nat.Prime` is equivalent to \(n\ge2\) with every divisor 1 or \(n\). A composite \(n\ge2\) has a proper prime divisor. The actual signed function (4) is a pointwise prime minorant, including repeated-factor inputs. |
| Geometry and quadrature | An explicit inverse maps the whole rational factor simplex to the ordered chamber. Every chamber point belongs to an enumerated cell. Product enclosures hold throughout each cell. The kernel computes 715 cells, their permutation total 10000, both rounded charge sums at each of the two cutoffs, and both endpoints for every rational tagged sum. Passing to the real integral uses continuity and the volume computation in §5. |
| Local estimates and barriers | Exact rational statements for the density loss, calibrated block error, discrepancy energy, strict scale choices, exponent products, the four/five-factor tests, and all six if-and-only-if entries of Proposition 4. |
| Progression transfer | The wheel modules prove finite conditioning, coprime-coordinate cancellation, complete/incomplete-period bounds, exceptional moment budgets and the even local density. `wheel_to_pairs` composes the progression bound and the Fourier comparison with an actual list of distinct prime summands. The finite wheel argument is adapted from the standalone implementation in AI4. |
| Moments and whole windows | `reflected_first_moment` transposes actual dyadic prime incidences. `signed_rich` and `block_defect` give the signed moment and column bounds. `signed_buchstab_block` uses the divisor-defined short weight, the actual prime-square correction, and the signed first moment to extract prime pairs on the same rich rows. `rich_window` takes individual short-prime supplies at selected long primes and a sieve second moment in each full block. It returns distinct even targets with \(H\le6B\#\mathrm{targets}\), each with a distinct-prime list of length at least \(Y/((C+1)(1+\lfloor\log_2(2(U+H)+1)\rfloor)^2)\). `almost_all_window` turns per-block exceptional budgets into \(K\#\mathrm{bad}\le2H\), with the same witness lists outside the exception. \(K\) may be any integer log power. |

In both outputs the pair witness is literally `∃ q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n`, with \(Y<p\le2Y\). The input prime-distribution theorems, the analytic large sieve, complex Fourier estimates, real integration, and asymptotic limit transitions are invoked or proved in the manuscript. They are explicit hypotheses at the relevant finite Lean interfaces. The package contains no axiomatic imports of analytic results and does not claim an independently kernel-derived asymptotic Goldbach theorem. As small checks, the kernel finds exactly the small primes 23 and 29 for \(n=202,\ Y=16\), and an independent integer enumeration at \(X=2000,\ H=128,\ Y=64\) finds 56 of 64 even targets with at least two representations (first moment 212, second moment 896). These checks play no role in the asymptotic proofs. [Lean root and imports](../../lean/Sub055AlmostAllShort1Plus1/Sub055AlmostAllShort1Plus1.lean) · [Full-window proofs](../../lean/Sub055AlmostAllShort1Plus1/Sub055AlmostAllShort1Plus1/Window.lean) · [Quadrature](../../lean/Sub055AlmostAllShort1Plus1/Sub055AlmostAllShort1Plus1/Quadrature.lean) · [Axiom audit](../../lean/Sub055AlmostAllShort1Plus1/VerifyAxioms.lean) · [Fraction verifier](sub055_almostall_short_lab.py) · [JSON certificate](results.json)

Run the following in a shell. Each tool is confined to a 10 GiB systemd scope with a single Lean thread. The executable verifier checks the entire serialized certificate and its separate compiler inventory pass checks all transitive axioms in the package, including private declarations. The guarded Lean audit enumerates the public theorems and fixes their permitted axiom lists.

```sh
am6_run() {
  systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 "$@"
}
cd /home/wilf/.t3/projects/math/lean/Sub055AlmostAllShort1Plus1
am6_run lake build
am6_run lake env lean VerifyAxioms.lean
am6_run lake env leanchecker --fresh Sub055AlmostAllShort1Plus1
cd /home/wilf/.t3/projects/math/tracks/wave19_1plus1_sub055_almostall_short
am6_run python3 sub055_almostall_short_lab.py --verify
am6_run python3 sub055_almostall_short_lab.py --verify-lean-inventory
```

The clean build, guarded axiom audit, fresh kernel check and both verifier commands passed on 30 November 2026. The compiler inventory covered 800 declarations in 17 leaf modules and matched all 207 public theorems to their audit entries. The verified JSON has SHA-256 `e783d0a3568d2df3232d49d09724348ea3aea1e382016d00012e9ce2bb0e1f21`.
