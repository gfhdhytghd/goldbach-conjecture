# Centered representations of almost all even integers by two primes

Let \(s_*=2773/5000\), \(\lambda=131/1200\) and \(c=474674129/10^{12}\). Write \(\mathcal P\) for the positive primes and \(\Lambda'(p)=\log p\) on \(\mathcal P\), zero elsewhere.

**Theorem.** Fix \(s_*\le\theta<1\) and \(A>0\). Put \(H=\lfloor X^\theta\rfloor,\ L=\log X\). For sufficiently large real \(X\), all but \(O_{A,\theta}(HL^{-A})\) even integers \(X<N\le X+H\) have \(\gg_\theta H/L^2\) ordered representations
\[
    N=p+q,\qquad p,q\in\mathcal P,\qquad |p-N/2|\le H,\quad |q-N/2|\le H .
\]
The same certificate applies to \(5/9,67/120,19/34,14/25\), in that increasing order. Five and six prime factors occur inside the construction of a signed weight on individual integers. The final convolution uses \(\Lambda'\) and a pointwise minorant of \(\Lambda'\).

Coppola and Laporta proved a centered asymptotic formula with summand radius \((N/2)^{5/8+\varepsilon}\) for almost all even targets in a dyadic interval. Their corollary bounds the exceptions over that entire interval. The theorem above bounds the exceptions separately in every interval \((X,X+H]\). [Coppola–Laporta, *On the representation of even integers as sum of two almost equal primes*, Theorem 1 and Corollary](https://www.giovannicoppola.name/files/articoli/8_giovanni_coppola_number_theory_seminar_politecnico_torino_245.pdf#page=2)

The analytic proof below invokes published estimates for exponential sums, Dirichlet polynomials and primes in progressions. The finite certificate uses integer arithmetic. The accompanying Lean theorem takes the analytic progression and Fourier estimates as explicit hypotheses. Section 8 gives its statement and verification boundary.

## 1. A translated multilinear test

Write \(x\) for the height of the summands, \(\mathcal L=\log x,\ e(u)=\exp(2\pi i u)\). Consider three or four Dirichlet polynomials on the line of real part \(1/2\), grouped so that their dyadic lengths \(M_i\) have product \(\asymp x\). A bounded factor in this comparison is harmless. The coefficients are bounded by a fixed power of the divisor function, possibly times a fixed power of \(\mathcal L\). At least one group contains a separated prime polynomial with a saving of any prescribed power of \(\mathcal L\) at the ordinates being tested. The other factors in that group have their trivial bounds. We seek an \(O_J(x^{1/2}\mathcal L^{-J})\) bound for the integral of the absolute product on an interval of length \(O(T)\), where \(T=x^\tau\), or for the corresponding sum at 1-separated points. The prime supremum is required only on the actual set in that integral or sum.

**Single factor.** Multiply \(F_i(1/2+it)\) by \(M_i^{1/2}\) to obtain a polynomial with raw length \(M_i\) and adjusted coefficients \(a_n(M_i/n)^{1/2}\). Translating ordinates by \(t_0\) and applying a character replaces these by multiples of \(n^{\pm it_0}\chi(n)\). Their absolute sizes can only decrease. Thus all cardinality estimates are uniform in the starting ordinate. The prime supremum is evaluated before this translation. On a simultaneous dyadic level set let \(R\) be its cardinality and \(V_i\) the raw level of factor \(i\). Put \(R=x^\rho,\ M_i=x^{m_i},\ V_i/M_i=x^{-d_i}\). Upper and lower dyadic endpoints differ by at most a factor two. The trivial sum of absolute coefficients is \(\ll M_i\mathcal L^C\). Dividing the level by a large fixed log power permits \(d_i\ge0\) when using the ideal exponent inequalities, and restoring it costs only a fixed log power. Levels below \(x^{-10}\) in this normalization can be discarded using the trivial divisor-sum bounds and \(R\ll T+1\).

For every fixed positive integer \(k\), forming the \(k\)-th power gives length \(\asymp M_i^k\) and raw level \(\gg_k V_i^k\). Split its support \([M_i^k,2^kM_i^k]\) into \(O_k(1)\) dyadic blocks. At each retained ordinate some block exceeds a fixed multiple of \(V_i^k\). Summing the cardinality bounds over the blocks bounds the original \(R\). If \(|a_n|\le \mathcal L^C\tau(n)^C\), the coefficient at \(v\) after power raising is \(\ll\mathcal L^{kC}\tau_k(v)\tau(v)^{kC}\). Its square sum on a length \(P\) block is \(\ll P\mathcal L^{O_{C,k}(1)}\), by the elementary fixed divisor moment estimate. Its supremum is \(x^{o(1)}\). Use the square sum for the classical discrete mean value and Huxley estimates. Use the supremum to normalize coefficients to modulus at most one for Guth–Maynard. With \(p=km_i,\ v=kd_i\), the resulting exponent conditions are
\[
\begin{aligned}
 \rho&\le\max(2v,\tau-p+2v),\\
 \rho&\le\max(2v,\tau-2p+6v),\\
 \rho&\le\max(2v,4v-2p/5,\tau+4v-8p/5).
\end{aligned} \tag{1}
\]
The first two inequalities incur powers of \(\mathcal L\) before taking logarithms. The last incurs \(x^{o(1)}\). Indeed the raw three-term estimate is \(T^{o(1)}(P^2 U^{-2}+P^{18/5}U^{-4}+TP^{12/5}U^{-4})\), where \(U\asymp V_i^k\), up to the normalization. If a powered length exceeds the time interval the mean value bound still applies. Classical logarithmic bounds for lengths \(x^{O(1)}\) follow from the same estimates with a larger ambient polynomial height. A fixed polylogarithmic number of characters is also permissible. [Guth–Maynard, Theorem 1.1, *Annals of Mathematics* 203 (2026), 623–675](https://annals.math.princeton.edu/2026/203-2/p06) · [Baker–Harman–Pintz, Lemma 1, (3.3)–(3.4)](https://doi.org/10.1017/CBO9780511526091.004)

**Eliminating the levels.** For \(\rho>0\), each line of (1) supplies one lower bound for \(d_i/\rho\), up to \(o(1)\) on bands bounded away from zero. In order these bounds are
\[
\begin{split}
 b_M&={1-\max(\tau-p,0)/\rho\over 2k},\\
 b_H&=\min\left({1\over2k},{1+(2p-\tau)/\rho\over6k}\right),\\
 b_G&=\min\left({1\over2k},{5+2p/\rho\over20k},
                         {5+(8p-5\tau)/\rho\over20k}\right).
\end{split} \tag{2}
\]
For example, the last inequality of (1) means that one of \(2v\ge\rho,\ 20v\ge5\rho+2p,\ 20v\ge5\rho+8p-5\tau\) holds. Taking the smallest of the three lower bounds therefore works whatever the active term. The other two lines give (2) by the same inversion. The trivial divisor estimate supplies the bound zero, with logarithmic loss. On a closed band \([l,h]\), take the smaller endpoint of each expression \(a+b/\rho\), the minimum within each method, then the maximum over methods and powers. Round the result down to a multiple of \(1/K,\ K=120000\), and denote its numerator by \(q_i\). At a fixed power the first term \(1/(2k)\) is the long alternative and each remaining term is a short alternative. For two specified factors the combinations are long–long, long–short, short–long and short–short. Each gives \(d_1+d_2\ge(q_1+q_2)\rho/K-o(1)\) because each individual lower bound holds in every alternative. The same addition works for either alternative of a third or fourth factor, including both short alternatives in the last line of (1). This proves the joint test without synchronizing choices of term, source or power between factors.

The band touching zero needs a different argument. With \(D_i=V_i/M_i\), the classical large-value bound gives
\[
 R\ll\mathcal L^C\big(D_i^{-2k}+x^{\tau-2km_i}D_i^{-6k}\big).
\]
If \(2km_i>\tau+2h\) and \(R\le x^h\), each possible dominant term implies \(D_i\ll\mathcal L^{C'}R^{-1/(2k)}\). For the second term use \(x^{\tau-2km_i}R^2\le1\). When this test fails its contribution is zero. It uses only logarithmic losses, even for \(R=x^{o(1)}\).

**Product lemma.** In every band require \(\sum_iq_i>K\). In positive bands \(R\prod_i D_i\ll x^{-\rho/K+o(1)}\). The first positive lower endpoint is fixed. Choose the errors in the large-value estimate after fixing this surplus. In the band at zero we have \(\prod_iD_i\ll\mathcal L^C R^{-1-1/K}\), as well as \(\prod_iD_i\ll_B\mathcal L^{-B}\) from the distinguished prime. Raise the former inequality to \(K/(K+1)\) and the latter to \(1/(K+1)\). Their product saves any specified log power after multiplication by \(R\). This also covers a singleton. There are \(O(\mathcal L^4)\) joint dyadic levels. Dividing a continuous interval into unit intervals, choosing a point of maximal absolute product in each, and coloring the intervals by their indices modulo three reduces the integral to separated sums. Restrictions such as low/high principal ordinates can be imposed before taking maxima. Multiplying the normalized result by \(\prod_iM_i^{1/2}\asymp x^{1/2}\) proves the asserted integral estimate.

**Numerical form.** Use length scale \(D=60000\) and give time the slightly larger numerator \(26726\), whereas \(D(1-s_*)=26724\). Bands have width \(120/D\) except for the clipped final band. Try every \(1\le k\le8\). Round group lengths down in steps of \(60/D\) for triples and \(1000/D\) for quadruples. All tests improve when a lower length increases. For example, the triple of lower length numerators \((6540,22560,26760)\) in band \([14280,14400]/D\) gives numerators \((14405,45547,60000)\) from the classical estimates alone, totaling \(119952\). Guth–Maynard raises the middle entry to \(48800\), giving \(123205>K\). The certificate checks all 223 bands, including the band at zero. Conservative inversion and integer rounding give sufficient conditions. They do not assert optimality of (2) or of the exponent.

## 2. Classical alternatives and a uniform third-factor strip

Write \(s=s_*\), initially, and \(t=1-s\). For three exponents \(m+n+l=1\), let the third group contain a distinguished prime. One classical admissible region is
\[
 |m-n|<2s-1,\qquad l<\min(4s-2,(20s-9)/11,(72s-37)/11).
\]
A second region is the region where all the conditions in (3) hold.
\[
\begin{split}
&m>t\ \text{or}\ n>t\ \text{or}\ (20t<9\ \text{and}\ 7l<7-12t),\\
&U(m,n,l),\quad U(n,m,l),\\
&U(m,n,l):\quad n>t\ \text{or}\
 [3n>2t\ \text{and}\ (4m+n<4s\ \text{or}\ 5m<6s-1\
                       \text{or}\ 12m+n+4l<12s)] .
\end{split} \tag{3}
\]
The first region follows from Theorem 4 of Baker–Harman–Pintz, applied at a fixed exponent between \(1/2\) and \(7/12\). For the second use the unspecialized estimates in their proof of Lemma 4. If both classes are short, their two bounds are \(T^{3/4}x^{1/16+7l/16}\) and \(Tx^{1/20}\), up to log factors, giving the two strict comparisons in the first line. If the \(n\)-class is short and the \(m\)-class long, the first bound \(T^{1/4}x^{m/2+n/8+l/2}\) requires \(3n>2t\). The other bound is \(T^{1/2}x^{m/2}\min(x^{n/8},x^{n/24+l/6})\). Bounding its first or second choice gives the first or third linear alternative in \(U\). For the middle alternative take the arithmetic mean of the two exponents inside the minimum. Substitution of \(l=1-m-n\) gives \(\min(n/8,(1-m)/6-n/8)\le(1-m)/12\). It gives \(5m<6s-1\). A length \(n>t\) rules out its short class. Interchanging the two lengths gives the other mixed case. The both-long case uses the third-factor supremum. The fixed-character estimates apply after any ordinate translation as in §1. [Baker–Harman–Pintz, Theorem 4 and proof of Lemma 4](https://doi.org/10.1017/CBO9780511526091.004)

There is a larger **certified balanced strip**
\[
           |m-n|<2s-1,\qquad 0\le l<51/200 .                          \tag{4}
\]
Here is the full covering argument. Up to \(11400/D\) the first classical region suffices. For integers \(R=11400,11460,\ldots,15240\), cover \(Dl\in[R,R+60]\). By symmetry choose \(m\le n\). It follows that \(Dm\) lies between \((2Dt-R-60)/2\) and \((D-R)/2\). Start \(u=\lfloor(2Dt-R-60)/2\rfloor\), advance by 60 while \(u\le(D-R)/2\), and test the closed boxes
\[
 Dm\in[u,u+60],\qquad Dn\in[D-u-R-120,D-u-R],\qquad Dl\in[R,R+60].
\]
Each box passes one of the two classical tests or §1 at the three lower group lengths, the last computed as \(1-m_{\rm hi}-n_{\rm hi}\) if that is smaller than the given lower length. The integer subtraction floors at zero. This is exactly the finite universal statement in the strip audit. The computation tests the strip without using (4) recursively. The level exponents may have \(o(1)\) perturbations from dyadic grouping. Equation (1) changes by \(o(1)\) there and the product surplus absorbs it. For the zero band the power test is strict. All classical, far and fourth-moment comparisons used by the tree are strict on a finite set of closed boxes. The strip proof continues to hold for \(s'<s\) sufficiently close to \(s\) because its balanced domain shrinks, all finitely many classical comparisons persist, and \(1-s'<26726/D\). Fix such an \(s'\) and allow sufficiently small fixed slack in exponent comparisons. This permits \(Z\asymp x^\theta\) at the endpoint despite integer rounding and constant multiples. [Uniform strip and rational comparisons](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/LevelSemantics.lean)

## 3. Construction on integers

On the physical summand interval \(I_R\) take \(x=\max I_R\), \(z_0=\lceil x^\lambda\rceil,\ y=\lfloor\sqrt x\rfloor+1\). Write \(\psi(v,b)=1\) if every prime divisor of \(v\) is \(\ge b\), with \(\psi(1,b)=1\). In sieve identities all named factors are primes. For \(y\le k\le x\),
\[
 1_{\mathcal P}(k)=\psi(k,z_0)-
  \sum_{\substack{z_0\le p<y\\p\mid k}}\psi(k/p,z_0)
  +\sum_{\substack{z_0\le q<p<y\\pq\mid k}}\psi(k/(pq),q).         \tag{5}
\]
Indeed \(\psi(v,b)-\psi(v,d)=\sum_{b\le r<d,\ r\mid v}\psi(v/r,r)\) for \(b\le d\). If the left side is one there is a unique least prime factor giving the summand one. Apply this twice and use \(\psi(k,y)=1_{\mathcal P}(k)\) in this range. No coprimality condition on the remaining cofactor is imposed.

Keep the first two terms in (5). In its positive sum put \(a=\log_x p,\ b=\log_x q,\ h'=k/(pq)\). Use the unique half-open square of the tree at \((a,b)\). The root is \([6550,6550+32768)^2/D\). Its children have half its width and are ordered lower/lower, lower/upper, upper/lower, upper/upper. All arithmetic predicates use the same \(x\), with integer powers to decide the boundaries.

| Leaf | Contribution replacing \(\psi(h',q)\) |
|---|---|
| Outside, plain | Zero. |
| Direct | \(\psi(h',q)\). |
| Expanded | Apply (5)'s two sift identities to \(\psi(h',q)\) about \(z_0\). Keep the term at \(z_0\), all negative terms at \(z_0\), and the positive terms for \(z_0\le v<r<q,\ rv\mid h'\) in the marked \(r\)-slabs. Each positive term weighs \(\psi(h'/(rv),v)\). |
| Recovered | Require \(h'\) composite and \(q\)-rough. Let \(r\) be its least prime factor. In a fully recovered slab keep one. In a five-factor slab also require \(h'/r\) composite. Other slabs contribute zero. |
| Supplemented | Use the same recovered rule or a plain leaf, together with specified disjoint boxes for the successive least prime factors of \(h'\). Remove two or three such factors, requiring each current residual to be composite. Require the final residual to be prime and \(h'\) to be \(q\)-rough. Keep one when either rule succeeds. |

Call the result \(w_x(k)\), zero outside \([y,x]\). Discarding any selected nonnegative terms of the twice-expanded identity decreases its value. Every other replacement takes values between zero and the original positive term. Therefore
\[
                    w_x(k)\le1_{\mathcal P}(k) \quad\text{for every integer }k. \tag{6}
\]
At a prime in the support its value is one. Every nonzero term is \(z_0\)-rough. An integer of size at most \(x\) has at most \(1/\lambda\) prime factors \(\ge z_0\), counted with multiplicity. Hence \(|w_x|\ll_\lambda1\). The physical definition and the proof of (6) run on arbitrary natural arguments, independently of any asymptotic sieve estimate. [Physical sieve and pointwise inequality](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/Minorant.lean)

## 4. Exponential sum of the physical weight

Let \(I\) be a trailing integer interval at \(x\), of length \(Z\asymp x^\theta\). We prove the estimates on the full circle for this same weight. In this section use \(s'<s_*\) from §2, \(t'=1-s'\), \(T=x^{t'}\). For \(a/q+\beta\) in a Dirichlet approximation take
\[
  q\le Q_0=\lfloor Z^2x^{-1}\mathcal L^{-5A_0}\rfloor,\qquad
  |\beta|\le(qQ_0)^{-1}.
\]
All log exponents may be fixed in terms of the eventual error. For \(q>\mathcal L^{5A_0}\), a free integer with coefficient one gives a Type I bound if the exponent of the remaining product is \(<s'\). Two divisor-bounded weighted groups give a Type II bound if the exponent of either is strictly between \(t'\) and \(s'\). The latter squared bound, up to fixed log factors, is \(MZ+xq+xZ/M+Z^2/q\), where \(M\) is the grouped length. Each term is \(O_D(Z^2\mathcal L^{-D})\) by the strict length margins and the choice of \(A_0\). For Type I, the inner geometric progression is bounded by \(\min(Z/M+1,\|m\alpha\|^{-1})\). Splitting the \(m\)'s into subintervals of length at most \(q/2\) gives an unweighted sum \(\ll (Z/q+M+q)\mathcal L\) when \(M<Z\). For \(2M<q/2\) use separation from zero as well. Cauchy's inequality and the divisor second moment bound the weighted sum by \(\mathcal L^{O(1)}[Z(Z/q+M+q)]^{1/2}\). Here \(q\le Q_0\ll Z\mathcal L^{-5A_0}\). Intersection with the original product interval is allowed in the geometric sum. [Matomäki–Maynard–Shao, Lemmas 5.4–5.5](https://arxiv.org/pdf/1610.02017#page=17)

For \(q\le\mathcal L^{5A_0}\), the range is \(|\beta|\ll x Z^{-2}\mathcal L^{O(1)}\). Smooth the ends of the physical interval over \(Z\mathcal L^{-K_1}\). Boundedness gives an error \(O(Z\mathcal L^{-K_1})\). The Mellin transform of the smooth cutoff times \(e(\beta u)\), on the half-line, is \(O(Z/\sqrt x)\). Repeated integration by parts truncates the ordinate to length \(O(T)\) about \(\pm2\pi\beta x\) with negligible error. Indeed the bandwidth from the cutoff is \(O((x/Z)\mathcal L^{O(1)})\), and that from the variation in phase derivative is \(O(|\beta|Z)\). Both have power slack below \(T\), and the center has absolute value \(O(T^2)\). Character orthogonality reduces the small denominator sum to \(q^{O(1)}\) twisted Mellin integrals. On products with a distinguished prime of dyadic scale \(P\ge \tfrac12\exp(\mathcal L^{9/10})\), its polynomial has size \(O_B(P^{1/2}\mathcal L^{-B})\) for nonprincipal characters, and for the principal character on \(|t|\ge T_0=\exp(\sqrt{\mathcal L})\). A restricted subinterval of a dyadic prime range is allowed by differencing the zero-free-region estimate at its endpoints. Multiplication by the other polynomial factors in its group costs their trivial sizes and a fixed log power. §§1–2 give the required saving for these portions of the integral. [Matomäki–Maynard–Shao, (5.6) and Lemmas 5.10–5.11](https://arxiv.org/pdf/1610.02017#page=23)

For a free final integer use a smooth cutoff on its dyadic scale, equal to one throughout the range permitted by the other dyadic groups and the product window. This requires only boundedly many adjacent length factors. Its polynomial can be represented by shifting a Mellin integral for \(L(s,\chi)\) to the half-line, collecting the pole for the trivial character. The convolution kernel in the new ordinate decays faster than any fixed inverse power. After truncation at a polynomially small power of \(T\), a translated \(O(T)\) interval still has height \(O(T^2)\). The approximate functional equation gives mean square \(\ll T^{1+o(1)}\) here for polylogarithmic conductor. Both sums have length \(\ll T x^{o(1)}\). Splitting the variable cutoffs into dyadic partial sums and using the discrete or integral mean value bound costs logs. Lower heights satisfy the same bound by dyadic subdivision. With one weighted polynomial this gives \((M+T)^{1/2}T^{1/2}x^{o(1)}\), less than \(x^{1/2}\) by a power when \(m<s'\). With two weighted groups apply Hölder with indices \(2,4,4\) to the first group, the second group, and the shifted \(L\)-function. The polynomial second moments are those of \(F\) and \(G^2\). Jutila's translated fourth moment, as stated and applied by Harman, is \(\ll_\epsilon(qT+q(1+|t_0|)^{2/3})(q(2+|t_0|+T))^\epsilon\). Consequently the integral is
\[
   \ll (M+T)^{1/2}(N^2+T)^{1/4}T^{1/3+o(1)}x^{o(1)} .
\]
The resulting strict length criterion is
\[
              6\max(m,t')+3\max(2n,t')+4t'<6.                         \tag{7}
\]
Small shifts in the Mellin kernel are harmless, and the tail can be bounded by the individual polynomial growth of \(L\). The extracted principal pole contributes a scalar times the integral of the physical test because the free factor's smooth cutoff can be chosen constant one at \(u/\text{prefix}\) for the physical and reference intervals simultaneously. [Harman, *Primes in Beatty sequences in short intervals*, proof of Lemma 7](https://pure.royalholloway.ac.uk/ws/files/26615648/BeattyprimesinshortsMathematikav2.pdf#page=14) · [Matomäki–Maynard–Shao, Lemmas 5.7–5.9](https://arxiv.org/pdf/1610.02017#page=19)

**Using a stored witness.** A mask selects a nonempty subgroup of the listed factors, with one additional coordinate for the residual. If it contains the residual, compute its lower and upper exponent from the complementary group using that the total exponent is \(1+o(1)\). The last error is uniform on the physical and reference intervals.

1. An ordinary witness gives a balanced far mask and two disjoint proper narrow masks. The remaining nonempty complement gives the third group. All its factors are primes or a rough residual with a bounded number of macroscopic prime factors. In the latter case separate one prime of the residual if it is the only constituent. The four-group alternative keeps each of three displayed primes and the residual as a group and also checks the far mask. An original residual equal to one with \(pq\) near \(x\) has both \(p,q\) within \(O(1+Z/\sqrt x)\) of \(\sqrt x\), contributing \(O((1+Z/\sqrt x)^2)\). This saves arbitrary log powers for fixed \(\theta<1\). For reference length \(Y_0\) below the same estimate saves any log. The expanded support guard \(2(a_1+b_1)<1\) or \(a_1+3b_1<1\), together with \(q<p\), excludes a unit at the end of its positive four-divisor term. The recovered ordinary term explicitly requires a composite and the extra five-factor case requires another composite.
2. A microsift witness keeps the same balanced far mask for the full sift. On the narrow side use \(\psi(v,b)=\psi(v,w_0)-\sum_{w_0\le u<b,\ u\mid v}\psi(v/u,u)\), where \(w_0=\exp(\mathcal L^{9/10})\). The first term has a free factor after truncating the small sieve as described below. The witness tests either the one-weight bound or (7). In each correction use \(u\) as the distinguished prime. For the chosen explicit mask \(f\), the lengths are \(f,1-f-\log_xu,\log_xu\). The four consecutive closed slabs of width \((\log_x b_{\max})/4\), rounded outwards in grid units, must all pass §§1–2.
3. For a steered sift, if there is no initial balanced far mask the explicit prefix starts below \(s'\). Expand downwards until its length exponent first reaches \(t'+\eta\), for a small fixed \(\eta>0\). Each increment is at most the sift cutoff exponent \(<2s'-1\), with strict room for \(\eta\), so a crossing produces a balanced group. Before crossing the free term satisfies the one-weight test. If the prefix already crosses at the start it is balanced by the initial bound. For the narrow estimate fix the designated original prime of exponent \(r\). The rest of the explicit prefix starts at exponent \(g\), with \(g+r/2<s'\). Stop at the first \(g'+r/2\ge t'+\eta\), allowing an immediate stop. At crossing \(g'+r/2<s'\) by the same increment bound. Thus \(|2g'+r-1|<2s'-1\) and \(r<51/200\), so (4) applies. Before crossing, (7) at \((t',r)\) allows the free term by strictness and monotonicity. The far and narrow estimates can choose different stopping rules for the same arithmetic function.
4. For the two base terms of (5), and terms with an unmarked initial or negative exponent test \(<1/2\), the starting weighted prefix has exponent \(g\le1/2+o(1)\). In the descending expansion with prime exponent \(u\le\lambda+o(1)\) stop at the first \(g+u/2\ge(1-\lambda)/2\). Before this, the new prefix has exponent \(\le1/2+o(1)\), allowing a free term. At a stop one has \(g+u/2\le(1+\lambda)/2+o(1)\). Hence the two exponents \(g,1-g-u\) differ by at most \(\lambda+o(1)\). The larger lies between \((1-\lambda)/2-o(1)\) and \((1+\lambda)/2+o(1)\). The strict checks \(\lambda<2s'-1\) and \(\lambda<51/200\) give respectively a balanced far mask and a narrow partition with distinguished crossing prime.
5. On an expanded leaf the negative terms at \(z_0\) are certified on their own slabs. A positive slab either certifies the entire range \(v\in[z_0,r)\) by a five-factor witness, or also certifies the negative sift at the variable limit \(r\). In the latter case the sum over all its positive \(v\)-terms equals \(\psi(h'/r,z_0)-\psi(h'/r,r)\) for each \(r\). This accounts for the code called an exact negative slab and uses the checks on both terms. Slab endpoints for the negative and positive tests may be refined at their union. In a recovered five-factor slab the least additional prime \(v\) lies between \(r\) and \(\sqrt{h'/r}\). The witness holds on that whole exponent rectangle. Each extra box with an exact terminal prime has its own ordinary far and narrow masks.

**Justification of separation.** In a terminal small sift expand \(\psi(v,w_0)\) by squarefree inclusion-exclusion, retaining divisors \(j<x^\epsilon\), where \(\epsilon\) is fixed after the margins. If an omitted divisor exists, multiplying its prime factors successively gives a squarefree \(w_0\)-smooth divisor in \([x^\epsilon,x^\epsilon w_0]\). Counting these multiples in an interval of length \(Z'\), and applying Rankin's trick with exponent \(1/\log w_0\), gives at most
\[
 Z'e^{-\epsilon\mathcal L/\log w_0}
       \prod_{p<w_0}(1+p^{-1+1/\log w_0})+O(x^\epsilon w_0).
\]
The product is a fixed log power. Every flag of decreasing selected distinct primes is specified by a divisor. The finitely many distinguished groups add at most a fixed divisor power to the multiplicity. Cauchy and Shiu's divisor-moment bound on short intervals absorb these multiplicities. The error saves every log power for \(Z'=Z,Y_0\). The truncated divisor can join the appropriate weighted group at exponent cost \(\epsilon\). Integers with a repeated prime \(\ge w_0\) cost \(O(Z'/w_0+\sqrt x)\) by summing \(Z'/p^2+1\). The same moment argument applies since \(Z'\gg x^{s'}\) and \(s'>1/2\). These exceptional integer estimates allow one to enforce squarefreeness among the large factors while separating them, then drop cross-group coprimality afterward at the same cost. [Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

For details of the ordering, first subdivide dyadic prime bins at all fixed endpoints of the selected term. Use the lower length representative of each bin in the stopping rules. An exact iterated identity permits this choice of stopping time. There are at most \(O(\mathcal L^{1/10})\) selected primes above \(w_0\), so the accumulated error after this replacement is \(o(1)\) in exponent. Record the crossing bin, the cutoff bin, and bins of the bounded number of explicit or distinguished factors. Among prime factors of the selected prefix outside those marked bins all order conditions relative to a marked factor are decided by its bin. Within a marked bin, fix how many factors occur in each group. With distinct primes, the number of assignments to the groups is a multinomial coefficient. The proportion satisfying a specified set of order constraints is the number of admissible orderings divided by the total number of orderings. It depends on the counts and the specified partial order alone. Perform this averaging before splitting the true grouped products into dyadic ranges, since the physical cutoff depends on the total product, which is invariant under these permutations. This removes ordering between groups while retaining an unweighted prime polynomial at the distinguished position. For example with \(j\) prefix primes in the crossing bin, specifying the crossing prime to be smaller than those \(j\) has proportion \(1/(j+1)\) among the \(j+1\) choices. If there is a residual sift at the crossing prime, the remaining primes in that bin must be on the upper side of it. Include their count in the same ordering calculation. Restrictions on other factors of the residual then concern that residual alone.

For the previous-step stopping condition one may also mark the bin of the last prime of the preceding prefix. On a descending sequence, \(g+u/2\) increases at successive steps by \((u+u_{\rm next})/2\). The other stopping quantities are prefix sums plus constants and are increasing as well. Thus only the last predecessor and the crossing comparison need recording. The sum of representative log lengths of the other prefix primes is a function of that grouped integer on squarefree products. In the base procedure the two comparisons are consequently restrictions on one grouped coefficient once the crossing and predecessor bins are fixed. In the steered procedure the fixed prime's bin supplies its representative. Any internal prime restrictions and the length of the grouped product can now be absorbed into its coefficient. Only a bounded number of marked bins, their counts and dyadic grouped lengths are summed explicitly, at a cost \(\mathcal L^{O(1)}\). Unmarked primes in an initial segment, or in the residual, remain within a divisor-bounded coefficient. For ordinary terms with macroscopic factors one can instead mark every constituent prime bin since their number is bounded. The same construction applies on the reference interval. [Matomäki–Maynard–Shao, separation in the proof of Lemma 5.3](https://arxiv.org/pdf/1610.02017#page=14)

**Comparison with one reference interval.** Put \(Y_0=x\exp(-3\sqrt{\mathcal L})\). Let \(g_1\) be a nonnegative smooth bump scaled into \([x-Y_0,x]\), of integral \(\asymp Y_0\), with the usual scaled derivative bounds. Apply the same decomposition there with phase zero. For the principal character work directly with the untwisted physical weight because its \(z_0\)-rough support consists of units modulo \(q\). On the low principal strip replace \(u^{-1/2+it}\) in the physical Mellin transform by \(x^{-1/2+it}\), leaving the physical phase \(e(\beta u)\) in the integral. The relative error after integration is \(O((Z'/x)T_0^2\mathcal L^{O(1)})\), by the mean value theorem and the trivial divisor bounds for the polynomial integrands. It saves any log power both for \(Z'=Z\) with fixed \(\theta<1\) and for \(Z'=Y_0\). One can use the full low strip in this comparison. Outside the truncated frequency interval the original integral is negligible, and the same direct low-strip replacement has the error just given. What remains, including free poles, is a single scalar times the integral of the physical test. Evaluation against \(g_1\) identifies this scalar to any log precision with
\[
                       C_x={\sum_k w_x(k)g_1(k)\over\int g_1}.
\]
The principal character's additive coefficient is \(\mu(q)/\varphi(q)\). Integral and discrete exponential sums for an interval differ by \(O(1+Z|\beta|)\), which is \(o(Z\mathcal L^{-D_1})\) throughout this band for every fixed \(D_1\). After removing smoothing the raw sum is therefore
\[
 \sum_{k\in I}w_x(k)e((a/q+\beta)k)
 ={\mu(q)\over\varphi(q)} C_x V_I(\beta)+O_K(Z\mathcal L^{-K}),
 \qquad V_I(\beta)=\sum_{k\in I}e(\beta k).                             \tag{8}
\]
In the small-denominator band outside \(|\beta|\le\mathcal L^{B'}/Z\), the geometric bound \(|V_I(\beta)|\ll1/\|\beta\|\) saves \(\mathcal L^{B'}\). For a chosen accuracy also discard denominators larger than a sufficiently large log power by \(1/\varphi(q)\ll q^{-1/2}\). The far-denominator estimate covers the rest of the circle. All constants may depend on the fixed tree. [Matomäki–Maynard–Shao, comparison in Lemma 5.11](https://arxiv.org/pdf/1610.02017#page=23)

## 5. The delay equation and rational bounds

For a fixed ordered list of macroscopic prime factors of \(k\), in the reference average normalized by \(\mathcal L/\int g_1\) each nonfinal factor of exponent \(a_i\) contributes \(da_i/a_i\), and a **terminal prime** contributes \(1/(1-\sum_i a_i)\). To see this, first hold the preceding product \(d\) fixed and apply the prime number theorem with partial summation on the interval of scale \(x/d\) and relative length \(Y_0/x\). All final scales in these integrals exceed a fixed positive power of \(x\). The relative PNT error \(\exp[-c_0(\log(x/d))^{3/5}(\log\log(x/d))^{-1/5}]\) is smaller than \((Y_0/x)\mathcal L^{-B}\) for all fixed \(B\). Summing the resulting reciprocals of preceding primes gives the asserted measures. For faces of the ordered domains first integrate on interior and exterior rectangles of fixed small width. The faces have limiting measure zero and the factors and terminal exponent stay away from zero. There are finitely many factors and cells. The difference between the two rectangle limits vanishes as their width tends to zero. This argument needs only a limiting reference coefficient. [Johnston–Yang, *Some explicit estimates for the error term in the prime number theorem*, Theorem 1.4](https://doi.org/10.1016/j.jmaa.2023.127460)

Let a residual have size \(x^c\), sifted at \(x^b\), with \(c\ge b>0\). Its normalized density is \(\omega(c/b)/b\). Indeed, if \(1\le c/b\le2\) only a terminal prime contributes off faces, giving \(1/c\). For \(c/b>2\) separate the prime term and the least factor \(x^r,\ b\le r\le c/2\). Induction in the maximum possible number of factors gives
\[
 \frac1c+\int_b^{c/2}\omega((c-r)/r)\frac{dr}{r^2}
 =\frac1c\left(1+\int_1^{c/b-1}\omega(v)\,dv\right).
\]
Thus \(u\omega(u)=1\) on \([1,2]\), and \((u\omega(u))'=\omega(u-1)\) for \(u>2\). This determines a continuous function uniquely, a unit interval at a time. In particular \(\omega(u)\ge1/u\) for \(u\ge1\).

Use \(N_0=64,\ Q_\omega=10^6\). For each \(j\ge64\) enclose \(Q_\omega\omega((j+t)/64)\) at **all** \(0\le t\le1\). On the first 64 cells divide \(64Q_\omega\) by \(j+t\) with outward rounding. On \(128\le j\le192\), set \(v=(j-64)/64,\ h=(v-1)/(v+1)\). An interval for the unrounded left mass \(64Q_\omega u\omega(u)\) at \(u=j/64\) is
\[
 64Q_\omega(1+S)\quad\hbox{through}\quad
 64Q_\omega\left(1+S+\frac{2h^{21}}{21(1-h^2)}\right),\qquad
 S=2\sum_{i=0}^{9}\frac{h^{2i+1}}{2i+1}.
\]
Integrating \(2/(1-h^2)\) from zero gives \(\log v\). Each omitted denominator in the resulting series is at least 21, giving the displayed tail, also at \(h=0\). Round the two masses out to integers \(L_j,H_j\).

Write \([l_j,h_j]\) for the final integer cell bounds. On \(128\le j<288\) put \(l=l_{j-64},\ h'=h_{j-64}\). Integrating the delay equation over the fraction \(t\) of the cell bounds the mass by \(L_j+tl,\ H_j+th'\). Dividing by \(j+t\), the extrema of these two linear fractions are at their endpoints. Thus use
\[
 l_j=\left\lfloor\min(L_j/j,(L_j+l)/(j+1))\right\rfloor,\qquad
 h_j=\left\lceil\max(H_j/j,(H_j+h')/(j+1))\right\rceil .              \tag{9}
\]
When the next cell has no exact logarithmic anchor, propagate \(L_{j+1}=L_j+l,\ H_{j+1}=H_j+h'\). This gives 160 positive-width cells on \([2,4.5]\). Every value past \(4.5\) lies between \(560688/Q_\omega\) and \(561664/Q_\omega\). These are the minimum and maximum enclosures on the entire preceding unit interval. Given bounds \(l,h\) there, \(u\omega(u)=u_0\omega(u_0)+\int_{u_0}^u\omega(v-1)dv\) stays in \([ul,uh]\) over the next unit interval. Induction proves the tail statement.

| Argument interval | Lower millionths | Upper millionths |
|---|---:|---:|
| \([2,2+1/64]\) | 500000 | 503876 |
| \([5/2,5/2+1/64]\) | 562186 | 562835 |
| \([3,3+1/64]\) | 564048 | 564383 |
| \([7/2,7/2+1/64]\) | 560688 | 560981 |
| \([4,4+1/64]\) | 561319 | 561611 |
| \([9/2,\infty)\) | 560688 | 561664 |

Two supplemental bounds used below are \(\omega(u)\le4/7\) and \(\omega(u)\le1-1/u\) for \(u\ge2\). The former follows by taking the maximum of the rows from 128 onwards. For the latter use \(\log(u-1)\le u-2\) up to 3 and \(4/7<2/3\) thereafter. For \(u\ge1\), \(\omega(u)\le1\). The Lean construction represents values by strict lower cuts on the rationals. Integration takes the supremum of lower step sums over arbitrary rational partitions. For a continuous integrand on a compact cell this agrees with its Riemann integral, since uniform continuity and rational step heights give lower sums arbitrarily close to the integral. The delay recursion with the exact logarithmic anchor therefore has this classical value at every rational offset. Its verified intervals are closed and persist at limits of offsets in the cell. [Definition of the integral and anchors](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/Buchstab.lean) · [Proof for all finite cells and the tail](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/Envelope.lean)

## 6. Upper charge of the discarded part

Use ordinary exponent units in the integral formulas. On an outer square \([a_0,a_1]\times[b_0,b_1]\) of side \(w\) let \(c'=1-a-b,\ c_0=1-a_1-b_1,\ c_1=1-a_0-b_0\). The allowed region has \(\lambda\le b\le a\le1/2,\ a+2b\le1\). Apart from the negligible unit residual described in §4, its positive contribution in (5) is \(\omega(c'/b)\, da\,db/(ab^2)\). All prices below are uniform per unit of outer area before clipping. The symbols \(U(I),D_-(I)\) denote largest upper and smallest lower row bounds from §5 on an interval \(I\), in ordinary units.

* **Plain.** Divide by \(a_0b_0\) the maximum of the available prime and rough densities. The first is \(1/c_0\) when \(c_0\le2b_1\). The second, when \(2b_0\le c_1\), is
\[
 \frac1{b_0}\min\{U([c_0/b_1,c_1/b_0]\cap[2,\infty)),1-b_0/c_1\}.
\]
On an omitted regime take zero. For a plain arithmetic square split the numerical integration into squares of width at most \(64/D\), retaining the same arithmetic rule. Direct and outside leaves have zero charge.
* **Expanded.** All outstanding losses are omitted positive terms. On \(r\in[l,t]\subset[\lambda,b_1]\), the ordered exponent \(v\) satisfies \(\lambda\le v<r\) and \(c'-r-v\ge v\). The integrand after \(da\,db/(ab)\) is \(\omega((c'-r-v)/v)/(rv^2)\). Take \(t\le c_1-2\lambda\) and \(V=\min(t,(c_1-l)/2)\), rounding the latter upwards if necessary. If \(V\le\lambda\) the loss vanishes. Otherwise let \(U\) be the upper row bound over \([(c_0-t-V)/V,(c_1-l-\lambda)/\lambda]\cap[1,\infty)\). Use the minimum of the three bounds in (10).
\[
 \begin{split}
 &(\Phi(t)-\Phi(l))\begin{cases}4/7&c_0\ge4t,\\1&\text{otherwise},\end{cases}
 \qquad \Phi(r)=\frac{(r-\lambda)^2}{2r\lambda^2},\\
 &U\frac{(t-l)(t+l-2\lambda)}{2l^2\lambda},\qquad
 U\frac{(t-l)(V-\lambda)}{lV\lambda}.
 \end{split}                                                           \tag{10}
\]
Indeed integrating \(1/(rv^2)\) over \([\lambda,r]\) gives \((r-\lambda)/(r^2\lambda)\le\Phi'(r)\). The second bound uses \(r^{-2}\le l^{-2}\) after that integration, and the third uses \(r^{-1}\le l^{-1}\) and a rectangle in \(v\). Divide by \(a_0b_0\), sum omitted slabs and use zero on marked slabs.
* **Recovered.** The unrecovered prime term costs \(1/c_0\), before the outer factor \(1/(a_0b_0)\). Integrating over a rejected least-factor slab \([l,t]\subset[b_0,c_1/2]\), with its endpoints rounded outward, gives \(1/l-1/t\) times the larger of the available densities. The prime terminal regime contributes \(t/(c_0-t)\) if \(c_0\le3t\), and the rough regime contributes \(U([(c_0-t)/t,(c_1-l)/l]\cap[2,\infty))\) if \(3l\le c_1\). This follows by the least-prime integral in §5. In a five-factor slab retain its whole composite part and bound the remaining prime term by the first quantity without its regime guard. A fully recovered slab has zero loss. As a second estimate use the plain unrefined density minus credits on fully recovered slabs only. Intersect each with \([b_1,c_0/2]\) and round **inwards**. A surviving interval \([l,t]\) gives uniform lower credit
\[
 \frac{1/l-1/t}{a_1b_1}
 \max\{D_-([(c_0-t)/t,(c_1-l)/l]),\,l/(c_1-l)\}.
\]
Here \(u=(c'-r)/r\ge1\) and \(\omega(u)\ge1/u\). Thus subtracting these credits before clipping is valid on every admissible outer point. Take the smaller of the two upper costs.
* **Subdivision of recovered cells.** First compute the recovered cost on the whole square by the preceding rule, including outer clipping. If this cost is at least \(15000000/10^{12}\), split each outer axis in half and split every third-factor slab at its integer midpoint, omitting an empty half. Each child uses the **original** lower \(b\)-coordinate to index its slab policy. Intersect each new slab separately with its child's feasible range. The four new squares partition the original square. Their total outward cost and the original cost both bound the same missing mass, so take the smaller one. For a supplemented leaf apply its disjoint credit after this minimum. This branch refines 7,990 cells and reduces the final root charge by \(2325621288/10^{12}\). As an additional rational check the Python replay subdivides all 18,850 recovered and supplemented cells, giving the tighter upper charge \(998316807667/10^{12}\). The fixed coefficient in (12) uses the kernel-checked selective subdivision.
* **Supplemental five- and six-prime boxes.** Use interior outer cells, with the least factor in a slab discarded by the base policy. Subsequent least factors have ordered disjoint exponent ranges and the final prime exceeds them throughout the box. For the list of all nonterminal ranges \([l_i,h_i]\), including the two outer primes, a lower credit is
\[
              \frac{\prod_i(h_i-l_i)}
                   {(1-\sum_i l_i)\prod_i h_i}.                         \tag{11}
\]
This is the lower rectangle for the terminal-prime density in §5. Boxes of the same depth have disjoint interiors, and actual face ties use half-open intervals. Boxes of different depths require a different exact number of prime factors of the same residual. Each lies entirely in uncredited mass. Subtract the sum of inward-rounded credits after computing the base cost. Clipping the result below by zero preserves the upper bound on the remaining positive loss.
* **Outer area.** In integer coordinates \((a,b)\) of side \(v\), put \(d=D-a-2b,\ u=\max(0,\min(v,D/2-a))\). Integrating the positive linear cross section under \(a'+2b'\le D\) gives four times its area as \(d_+^2-(d-u)_+^2-(d-2v)_+^2+(d-u-2v)_+^2\). On a diagonal square intersect with the additional area upper bound \(2v^2\) in these quadrupled units. Multiply the uniform upper price by this fraction of the square. Round losses upwards, credits downwards and the clipped result upwards. All arithmetic on bounds, intersections and prices is integral or rational.

The tree uses minimum outer side \(16/D\), recursive third-factor slab cutoff \(54/D\) and search penalty \(85000\) per retained leaf in units \(10^{-12}\). The search uses the penalty only to choose among trees. The root has 11,593 forks and 34,780 leaves. In the order outside, plain, direct, expanded, recovered and supplemented, the counts are respectively \(197,6011,4549,5173,18780,70\). There are 26,525 five-factor slab uses, 8,812 exact-negative slabs, 422 steered uses and 5,870 microsift uses. A further 497 exact five-prime boxes and 368 exact six-prime boxes contribute \(84449532/10^{12}\) in lower credits. Across the strip and tree, the separated-level test is used 161,907 times with three factors and 14 times with four. Removing the Guth–Maynard method from **this test at these witness lengths** loses 140,225 passes. All three methods are available to the actual proof.

Summing the outward charges, then applying the reference PNT to the genuine prime in (5), gives
\[
  \operatorname{charge}={999050651742\over10^{12}},\qquad
  \liminf_{x\to\infty}\mathcal L C_x\ge1-\operatorname{charge}
       ={949348258\over10^{12}}=2c .                                  \tag{12}
\]
Set \(\nu=(c/C_x)w_x1_I\) when \(C_x>0\) and \(c/C_x\le\log(\min I)\), and zero otherwise. Equation (12) makes the first choice valid for all sufficiently large \(x\). Its positive multiplier is \(O(\mathcal L)\). Equation (6) gives \(\nu\le\Lambda'1_I\), and (8) holds with \(\nu,c\) in place of \(w_x,C_x\), adjusting the error exponent for this one log. [Saved tree and integer bounds](results.json) · [Kernel-checked root cost](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/Certificate.lean)

## 7. Transfer to two centered primes

**Fixed supports.** Let \(x_0=\lfloor X\rfloor,\ h=\lfloor H/3\rfloor\). Use tiles \(U<N\le U+h\) with \(U=x_0+jh,\ j=0,1,2\), and also \(j=3\) if \(H>3h\). Clip the last tile to \(x_0+H\) only after applying the estimates on the whole tile. Put \(b_0=\lfloor U/2\rfloor,\ b_1=\lceil U/2\rceil\), and take the integer intervals
\[
 I_L=[b_1-h,b_1+h],\quad I_R=[b_0-h,b_1+2h],\quad
 Y=2h+1,\quad Z=3h+1+(U\bmod2).
\]
For every \(p\in I_L\) and every target in the tile, \(N-p\in I_R\). Moreover \(2p-N=2(p-b_1)+(U\bmod2)-(N-U)\), so \(|2p-N|\le3h\), and \(|2(N-p)-N|\) is equal to it. All these factors exceed 1 for large \(X\). Define the nonnegative left weight \(a=1_{I_L}\Lambda'\) and the true right weight \(b=1_{I_R}\Lambda'\). For any signed model \(T_R\) on \(I_R\),
\[
                a*b\ \ge\ a*\nu=a*T_R+a*(\nu-T_R).                    \tag{13}
\]

**Measured prime mass in progressions.** Set \(M=Y^{-1}\sum_{p\in I_L\cap\mathcal P}\log p\,\delta_p\), with class masses \(M_d(u)\). There are fixed \(\delta>0,C<\infty\) such that, for every fixed \(E\), eventually uniformly in \(d\le L^E\),
\[
  \frac{\delta}{\varphi(d)}\le M_d(u)\le\frac{C}{\varphi(d)}\quad((u,d)=1);
  \qquad M_d(u)=0\quad((u,d)>1).                                       \tag{14}
\]
For the lower bound apply Alweiss–Luo Theorem 2.3 with maximum short length \(Y\), at height one beyond the upper endpoint of \(I_L\). Here \(Y\gg X^{s_*}\) and \(s_*>21/40\), so the entire range \(d\le L^E\) lies in \(d\le Yx^{-21/40+\epsilon_0}\). Part (iii) bounds the discrepancy of each individual reduced class by \(O_K(YL^{-K})\) because its left side bounds a sum of nonnegative maxima. Part (ii) gives a main term bounded below by a fixed multiple of \(Y/(\varphi(d)\log x)\). Part (i) makes the signed sum a lower bound for the genuine prime count. Multiply that count by \(\log(\min I_L)/Y\) and take \(K>E+3\). The fixed constant in (ii) is independent of \(E\). Unit support follows since every prime in \(I_L\) exceeds \(L^E\). [Alweiss–Luo, Theorem 2.3, *Research in Number Theory* 4 (2018), Article 15](https://arxiv.org/pdf/1707.05437#page=8)

For the upper bound take \(R=\lfloor X^{1/8}\rfloor,\ G=\sum_{k\le R,(k,d)=1}\mu^2(k)/\varphi(k)\), \(y_k=\mu(k)1_{k\le R,(k,d)=1}/(\varphi(k)G)\), and \(\lambda_j=j\sum_{j\mid k}\mu(k/j)y_k\). Then \(\lambda_1=1,\ |\lambda_j|\le j/\varphi(j)\) on squarefree \(j\) coprime to \(d\), and the other coefficients vanish. The primes in the progression contribute one each to \(\sum_n(\sum_{j\mid n}\lambda_j)^2\). In the indicated progression this square sum is \(Y/(dG)+O(R^4)\). Indeed, divisor inversion gives \(\sum_{k\mid j}\lambda_j/j=y_k\), so the main quadratic form is \(\sum_k\varphi(k)y_k^2=1/G\). Each residue class count has error at most one and \((\sum_{j\le R}j)^2\ll R^4\). Grouping reciprocal integers coprime to \(d\) by their squarefree radicals shows their harmonic sum up to \(R\) is at most \(G\). Reinstating the prime powers supported on \(d\) increases this upper bound by at most \(d/\varphi(d)\). Thus \(G\ge(\varphi(d)/d)\sum_{j\le R}1/j\). Since \(R^4 L^{E+1}=o(Y)\), multiplication by \(\log(2X)/Y\) proves (14).

**A model on the whole circle.** For squarefree \(v\), put \(k_v(n)=\mu(v)c_v(n)/\varphi(v)\), where \(c_v(n)=\sum_{a(v)^*}e(an/v)\), and \(k_1=1\). Thus \(k_p(n)=-1\) on multiples of \(p\), \(1/(p-1)\) elsewhere, and \(k_v=\prod_{p\mid v}k_p\). Write \(W=\prod_{p\le w}p,\ w=D_0\log\log X,\ Q=\lfloor L^B\rfloor\). The elementary Chebyshev bound gives \(W\le L^{O(D_0)}\). Use the rectangular cutoff
\[
 T_R(n)=c\,1_{I_R}(n)
       \sum_{\substack{d\mid W,\ s\le Q,\ (s,W)=1\\s\ {\rm squarefree}}}k_{ds}(n).
\]
First use only squarefree denominators up to \(Q\). At a reduced center of denominator \(v\le Q\), (8) matches the coefficient \(c\mu(v)/\varphi(v)\), zero at nonsquarefree \(v\). In a neighborhood \(|\beta|\le L^{B'}/Z\), every other center is at distance \(\ge(2Q^2)^{-1}\) eventually. All their shifted interval sums together cost \(O(Q^4)\). Outside those neighborhoods their total is \(O(Q^2 ZL^{-B'})\). For sufficient \(B,B'\), (8) and the far bound therefore give sup norm \(O_J(ZL^{-J})\) for the discrepancy. Adding the remaining rectangular denominators \(Q<v\le WQ\) changes that norm by \(O(ZQ^{-1/2}+(WQ)^4)\). At most one additional center is closer than \(1/(2(WQ)^2)\) and its individual coefficient is \(O(Q^{-1/2})\). Apply the geometric bound to all other centers. Choose \(B>2J+4\), then \(B'\) sufficiently large. The powers of \(WQ\) here are fixed powers of \(L\). By Parseval, with \(\widehat f(\alpha)=\sum_nf(n)e(n\alpha)\), we have
\[
 \sum_n |a*(\nu-T_R)(n)|^2
 \le\|\widehat{\nu-T_R}\|_\infty^2\sum_{p\in I_L}a(p)^2
 \ll_J h^3L^{2-2J}.                                                     \tag{15}
\]

**Conditioning at small primes.** Fix an even residue \(t\bmod W\). Let \(G_t=\{r\bmod W:(r,W)=(t-r,W)=1\}\) and \(D_t=W|G_t|/\varphi(W)^2\). The local factors are \(p/(p-1)\) if \(p\mid t\), \(1-(p-1)^{-2}\) otherwise. The factor at 2 equals 2 and \(\prod_{n=2}^{\infty}(1-n^{-2})=1/2\) by telescoping, so \(D_t\ge1\). The exact identity \(\sum_{d\mid W}k_d(v)=(W/\varphi(W))1_{(v,W)=1}\) follows by multiplying \(1+k_p\). For \(n=t\bmod W\) we get
\[
 \frac{(a*T_R)(n)}{cYD_t}=V_1+
       \sum_{\substack{1<s\le Q,\ (s,W)=1\\ s\ {\rm squarefree}}}V_s(n),\qquad
 V_s(n)=\sum_{u(s)^*} b_t(u;s) k_s(n-u),\quad
 b_t(u;s)=\frac{\varphi(W)}{|G_t|}\sum_{r\in G_t}M_{Ws}((r,u)).
\]
Here \((r,u)\) denotes a joint CRT residue. The interval reflection at the start of this section ensures the right indicator is one at every term. Equation (14), at moduli at most \(WQ\), gives \(V_1\ge\delta\) and \(0\le b_t(u;s)\le C/\varphi(s)\). Since \(\sum_{v(p)}|k_p(v)|=2\), CRT gives \(|V_s(n)|\le C\prod_{p\mid s}2/(p-1)\). This estimate allows arbitrary correlations among the joint progression masses.

Let \(S\) denote the sum over \(s>1\). For even \(k\) expand \(S^k\) over \(k\) labeled rows. A tuple has period \(\ell=\operatorname{lcm}(s_1,\ldots,s_k)\) along \(n=t+Wj\). If a prime \(p\) occurs in just one row, hold \(j\bmod\ell/p\) fixed and expand that row's \(u\)-sum. Its \(p\)-factor has mean zero over the remaining \(p\) lifts and every other factor is fixed. Hence the tuple has zero complete-period mean. Replacing one complete-period mean by the segment mean on this class costs \(O(C^k WQ^k/h)\) per tuple, by \(\ell\le Q^k\) and the row bound. There are at most \(Q^k\) tuples. In every surviving tuple each occurring prime occupies at least two rows and every row is occupied. There are at least \(k\) incidences. Multiply each incidence weight by \(z\ge1\) and divide by \(z^k\). Dropping row product bounds can then only enlarge the positive sum. Assigning a labeled subset of rows to each prime gives
\[
 {\mathbb E}_{t,h}|S|^k\le
 (C/z)^k\prod_{w<p\le Q}\left(1+\sum_{j=2}^{k}{k\choose j}
             (2z/(p-1))^j\right)+O(C^k WQ^{2k}/h).                    \tag{16}
\]
The finite bound used in Lean is \(2^k\) for this product when \(16kz^2\le b=\lfloor w\rfloor-1\). To see it put \(v=2z/(p-1)\). For \(2kv\le1\), \((1+v)^k(1-kv)\le1\) by induction, giving \((1+v)^k-kv\le1+2(kv)^2\le(1+2kv^2)^k\). Telescoping \(n^{-2}\le(n-1)^{-1}-n^{-1}\) gives \(\sum_{p>w}(p-1)^{-2}\le1/b\). Hence \(\sum_p2kv_p^2\le1/2\). The inequality \((1-\sum u_i)\prod(1+u_i)\le1\) follows by induction for nonnegative \(u_i\) of sum at most one, giving the asserted product bound.

Fix \(z\) with \(z\delta\ge16C\) and take the largest even \(k\le b/(16z^2)\). Markov gives \(\Pr(|S|>\delta/2)\ll4^{-k}+(2C/\delta)^kWQ^{2k}/h\). Increasing \(D_0\) in terms of \(A\) makes the first term \(O_A(L^{-A})\). The numerator in the second term is \(\exp(O_{A,B}((\log\log X)^2))=X^{o(1)}\). Weight the bounds for the even residues by their actual segment sizes. Outside \(O_{A,\theta}(hL^{-A})\) even targets, \(a*T_R\ge cY\delta/2\). Independently, (15) exceeds threshold \(cY\delta/4\) in absolute convolution value on \(O(h L^{2-2J})\) targets. Pick \(2J>A+2\). From (13), \(a*b(N)\ge cY\delta/4\) off the union. Each contributing ordered prime pair weighs at most \(\log^2(2X)\), \(Y\asymp H\), and both primes meet the required centering bounds. Summing over at most four clipped tiles proves the theorem.

For completeness the existence assertion extends to every fixed \(\theta\ge1\). Starting at \(y=X\) partition the requested range successively into intervals of integer length \(\lfloor y^{s_*}\rfloor\), increasing \(y\) by this length each time. Apply the short-interval theorem to each entire interval and clip the last one. Each local centering radius is at most \(H\) eventually, and the sum of the full lengths is at most \(H+O((X+H)^{s_*})=O(H)\). Since \(\log y\ge\log X\), the total number of even exceptions is \(O_A(H(\log X)^{-A})\). The \(\gg H/L^2\) representation count above was asserted in the short-interval range \(s_*\le\theta<1\).

## 8. Certificate, search and scope of the formal statement

The evidence file contains the complete arithmetic tree, all supplemental boxes, cell and mass enclosures, and the parameters needed to reconstruct the calculation. The replay expands every fork, validates the witness for each retained term including negative terms, recomputes upper losses and lower credits, and checks every band of each level profile by clearing integer denominators at both endpoints. It also checks every interval of the finite Buchstab table against a direct range minimum and maximum. The Lean and Python checkers have separate implementations. In particular the Lean checker recomputes the packed product comparisons from the group lengths presented by each leaf. The Python search's least-sufficient-length frontier is absent from that kernel check. [Verification driver](unconditional_sub56_lab.py) · [Level profiles](large_values.py) · [Tree and charge replay](sieve.py) · [Deep disjoint boxes](deep.py)

| Window numerator over 60000 | Cutoff numerator over 60000 | Minimum side, inner cutoff, penalty | Charge before recovered-cell subdivision in units of \(10^{-12}\) |
|---:|---:|---:|---:|
| **33276** | **6550** | **16, 54, 85000** | **1001376273030** |
| 33278 | 6480 | 16, 60, 95000 | 1003898658761 |
| 33280 | 6558 | 16, 54, 70000 | 998768277038 |
| 33290 | 6578 | 16, 54, 95000 | 993470514075 |

The first two unrefined charges exceed one. Applying the recovered-cell subdivision of §6 to the **same tree** in the first row gives \(999050651742/10^{12}<1\). The smallest successful exponent in these tests is therefore \(2773/5000\), an improvement of \(1/150\) over \(8419/15000\). The unrefined third row also verifies \(208/375\). Each of the four requested exponents uses the tree in the first row and the strict power slack in §2. These trials leave the optimal exponent open.

In Lean, a proper prime has only the two positive divisors \(1,n\) and satisfies \(n\ge2\). The formal result uses the actual integer minorant built from (5), the exact positive coefficient in (12), and a prime-filtered list of reflected pairs. For a tile and one even CRT class, the final theorem produces two exception lists and proves simultaneously a bound on the cardinality of each list, a lower bound on the number of ordered pairs at each remaining target, and both prime witnesses with \(n=p+q\) and their exact integer center inequalities. The input progression bounds are a record on actual CRT buckets of the raw prime mass. The Fourier input is a bound on the spectrum of the scaled physical minorant minus the rectangular model, on a finite orthogonal trigonometric grid. The finite theory proves the convolution energy bound from this spectrum, the CRT cancellation, the growing-moment product bound, and passage from weighted convolution to a pair count. One can take a Fourier period larger than every possible \(p+q\) to avoid aliasing. In the normalized formal application use the weights \(\log p/Y\) on the left, giving pair cap \(\log^2(2X)/Y\). Equations (8), (12), (14), and the asymptotic choice of parameters supply those inputs in the paper. The package does not contain a Lean formalization of the published analytic estimates or a closed unconditional asymptotic Goldbach declaration. [Finite centered transfer for this certificate](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/PhysicalTransfer.lean) · [Moment and exception bounds](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/Concentration.lean)

The large-value modules derive strict surplus for a simultaneous tuple from the ideal exponent inequalities (1), with integer powers, outward length rounding and closed-band interpolation. Their analytic \(o(1)\) and log losses are handled in §1. The interval modules prove the lower-cut enclosure of §5, including the infinite tail, the optimized range lookup, the \(4/7\) cap, the upper bound \(1-1/u\), and the terminal-prime credit \(1/u\). The certificate composes all node costs through kernel-checked child equalities and proves its strict root inequality. [Three- and four-factor tests](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/Product.lean) · [Range bounds](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/RangeBounds.lean) · [Supplemental density bounds](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/ResidualBounds.lean) · [Finite grid semantics](../../lean/GuthMaynardCentered1Plus1/GuthMaynardCentered1Plus1/Grid.lean) · [Transitive axiom audit](../../lean/GuthMaynardCentered1Plus1/VerifyAxioms.lean)

The following commands run from the track directory. Python uses its standard library. Regeneration reconstructs the tree from the search parameters and emits the evidence and corresponding Lean literals. Verification is read-only. The optional sweep rebuilds the four search rows.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B unconditional_sub56_lab.py --regenerate
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B unconditional_sub56_lab.py --verify
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 -B unconditional_sub56_lab.py --sweep
~~~

Run these commands from the Lean package directory with toolchain \(\mathrm{leanprover/lean4:v4.36.0}\). The manifest lists zero external packages.

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh GuthMaynardCentered1Plus1
~~~

The evidence file has SHA-256 digest `4377e46bf71b3b35df462db63b537cbe35158c11a13063d0e416db2faadc610f`. Regeneration from the search took 5 min 20.312 s, and read-only verification took 7.220 s. The parameter sweep reproduced all four rows. Five in-memory perturbations also triggered rejection. They used an empty grouping mask, a zero-width negative slab, a duplicated supplemental box, a one-unit increase in the active Guth–Maynard digit of the §1 example, and a one-unit decrease in the reported root charge.

The full build completed 398 jobs. The axiom audit checked 5,868 declarations across 197 modules and found exactly `propext`, `Classical.choice` and `Quot.sound` as transitive foundations. Independent fresh kernel verification exited with status zero in 14 min 48.363 s of wall time. The systemd scope reported 4.8 GiB peak memory under the 12 GiB cap.
