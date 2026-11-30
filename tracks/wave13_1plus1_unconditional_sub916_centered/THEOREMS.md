# Centered binary Goldbach in almost all targets of a short interval

Set
\[
 s_1=\frac{8419}{15000}=\frac{337}{600}-\frac1{2500},
 \qquad c_1=\frac{4443815023}{2000000000000}.
\]
For a real \(X\), let \(L=\log X\), \(H=\lfloor X^\theta\rfloor\). All implicit constants below are uniform in the position of a window at the indicated height. Write \(\mathbb P=\{2,3,5,\ldots\}\), \(e(v)=\exp(2\pi i v)\) and \(\Lambda'(k)=1_{\mathbb P}(k)\log k\) for \(k\ge2\), with value zero elsewhere.

**Theorem 1.** Fix \(s_1\le\theta<1\). There is a number \(c_\theta>0\) such that, for every \(A>0\) and all sufficiently large \(X\), at most \(O_{A,\theta}(HL^{-A})\) even integers \(X<N\le X+H\) fail to have at least \(c_\theta H/L^2\) ordered representations
\[
 N=p+q,\qquad p,q\in\mathbb P,\qquad
 |p-N/2|\le H,\quad |q-N/2|\le H.
\]
The interval of exponents includes \(337/600\) and \(9/16\), with their endpoints. The exceptional set is part of the conclusion. The published inputs concern prime distribution and mean values of Dirichlet polynomials. The rational sieve certificate and the one-sided transfer below give the stated combination.

## 1. Fixing the supports before choosing the target

Put \(x_0=\lfloor X\rfloor\), \(h=\lfloor H/3\rfloor\), \(r=H-3h\). For \(H\ge12\), use starts \(U=x_0+jh\) for \(j=0,1,2\), and include \(j=3\) exactly when \(r>0\). Analyze the entire tile \(U<N\le U+h\). Intersect its outputs with \(N\le x_0+H\) when taking the union. The last intersection contains precisely \(r\) integers. This gives a disjoint cover after clipping, with a uniform length \(h\) available to every mean-value estimate.

Put \(b_0=\lfloor U/2\rfloor,\ b_1=\lceil U/2\rceil\). On this tile fix
\[
 I_L=[b_1-h,b_1+h]\cap\mathbb Z,\qquad
 I_R=[b_0-h,b_1+2h]\cap\mathbb Z,\qquad
 Y=|I_L|=2h+1,\quad Z=|I_R|=3h+1+(U\bmod2).
\]
For \(p\in I_L\), the smallest possible \(N-p\) is \(b_0+1-h\), and the largest is \(b_0+2h\). Both lie in \(I_R\). Writing \(N=U+j,\ 1\le j\le h\), gives \(2p-N=2(p-b_1)+(U\bmod2)-j\), hence \(|2p-N|\le3h\). The other offset has exactly the opposite sign. The lower endpoints exceed 1 for sufficiently large \(X\), since \(h=o(X)\).

Let \(a=\Lambda'1_{I_L}\), \(b=\Lambda'1_{I_R}\). For any real \(\nu\le b\) supported on \(I_R\) and any real model \(T\) there,
\[
 a*b(N)\ \ge\ a*\nu(N)=a*T(N)+a*(\nu-T)(N).                 \tag{1}
\]
This follows term by term from \(a(p)\ge0\), including at proper powers of primes. With \(c>0,\ Q=\lfloor L^B\rfloor\) set
\[
 k_d(v)=\frac{\mu(d)}{\varphi(d)}c_d(v),\quad
 c_d(v)=\sum_{\substack{a\bmod d\\(a,d)=1}} e(av/d),\quad
 \Lambda_Q(v)=\sum_{d\le Q}k_d(v),\qquad T=c1_{I_R}\Lambda_Q.
\]
Then, exactly on every output of the tile,
\[
 a*T(N)=cY B_Q(N),\qquad
 B_Q(N)=\int \Lambda_Q(N-u)\,dM(u),\qquad
 M=\frac1Y\sum_{p\in I_L\cap\mathbb P}\log p\,\delta_p.                 \tag{2}
\]
Here \(\delta_p\) denotes a point mass. Equation (2) uses the support calculation for *every* left-hand prime.

## 2. From a common arc model to a full-circle error

For a finitely supported weight \(f\) write \(\widehat f(\alpha)=\sum_n f(n)e(n\alpha)\), \(V_I=\widehat{1_I}\). Sections 5–7 construct \(\nu\le b\) with \(c=c_1\). At \(\theta\ge337/600\) the predecessor certificate also works with \(c=474729883/10^{11}\). The arc assertions needed here are
\[
 \widehat\nu(a/d+\beta)= c\frac{\mu(d)}{\varphi(d)}V_{I_R}(\beta)
       +O_K(ZL^{-K})\quad(d\le L^B,\ |\beta|\le L^{B'}/Z),             \tag{3}
\]
for arbitrary fixed \(B,B',K\), and \(|\widehat\nu|\ll_J ZL^{-J}\) off these arcs for sufficiently large fixed \(B,B'\). Increasing either arc parameter preserves the latter assertion. Reduced fractions are counted once in \(\mathbb R/\mathbb Z\), including \(0/1\).

Expand \(\widehat T\) as a sum of shifted copies of \(V_{I_R}\). At a point of (3) the term centered at \(a/d\) has the displayed coefficient. Every other center has distance at least \(Q^{-2}-L^{B'}/Z\ge(2Q^2)^{-1}\) for large \(X\). The geometric-sum bound \(|V_I(v)|\le\min(|I|,(2\|v\|)^{-1})\) bounds their total by \(O(Q^4)\), including the case \(\mu(d)=0\). Off the arcs every distance exceeds \(L^{B'}/Z\), giving \(O(Q^2 ZL^{-B'})\) for the whole model. For prescribed \(J\) take \(B\) large enough also for §4 and \(B'\ge2B+J+2\) large enough for the minor arcs. With \(K\ge J+1\) this proves
\[
 \|\widehat{\nu-T}\|_\infty\ll_J hL^{-J},\qquad
 \sum_{n\in\mathbb Z}|a*(\nu-T)(n)|^2
 \le \|\widehat{\nu-T}\|_\infty^2\sum_{p\in I_L}a(p)^2
 \ll_J h^3 L^{2-2J}.                                                   \tag{4}
\]
The second inequality is Parseval on the entire circle. The left energy uses the trivial bound \(YL^2\). Both physical supports have length comparable to \(h\).

## 3. The raw prime factor in arithmetic progressions

Write \(M_d(u)=M\{p:p\equiv u\bmod d\}\). There are fixed constants \(\delta_0>0,\ C<\infty\), independent of \(E\), such that for each fixed \(E\), all sufficiently large \(X\), and \(d\le L^E\),
\[
 \frac{\delta_0}{\varphi(d)}\le M_d(u)\le\frac C{\varphi(d)}
       \quad((u,d)=1),\qquad M_d(u)=0\quad((u,d)>1).                   \tag{5}
\]
One may take \(\delta_0=1/1000,\ C=10\). All atoms exceed \(L^E\).

For the lower bound write \(I_L=(y-Y,y]\cap\mathbb Z\), choose the height \(x=y+1\), and set the maximum short length in Alweiss–Luo Theorem 2.3 to \(Y\). For large \(X\), \(x^{21/40}\le Y\le x\) and \(L^E\le Yx^{-21/40+\epsilon_0}\). Part (iii) bounds each reduced-class discrepancy by \(O_K(YL^{-K})\), since it bounds a sum of nonnegative maxima over moduli. Part (ii) gives a positive multiple of \(Y/(\varphi(d)\log x)\) for its reference term. Apply part (i) to compare the signed sum to the *count* of primes. Multiply that count by \(\log(\min I_L)/Y\). Taking \(K>E+3\) makes the result uniform. Their Remark 2.4 gives ample room for the stated \(\delta_0\). This uses the prime minorant in Theorem 2.3, which supplies information beyond the bounded-gap conclusion of Theorem 1.1. [Alweiss–Luo, *Bounded gaps between primes in short intervals*, Res. Number Theory 4 (2018), Article 15, Theorem 2.3 and Remark 2.4](https://arxiv.org/pdf/1707.05437#page=8)

Grimmelt's Lemma 5.1 gives an independent route to the lower inequality. Its long-side minorant \(\omega\le\Lambda'\) on \((v-3v^\beta,v-v^\beta]\), \(\beta=21/40+\epsilon<s_1\), has character sum \(2v^\beta c_\omega\,1_{\chi=\chi_0}+O_K(v^\beta(\log v)^{-K})\) with \(c_\omega>0.09\). Orthogonality yields the corresponding lower bound on each reduced class. Tile \(I_L\) from its right endpoint by solving \(v-v^\beta\) equal to the current right endpoint and continuing from the left endpoint. The uncovered piece has length \(O(X^\beta)=o(Y)\). Half-open real endpoints count each integer once. This gives the same \(\delta_0\), without requiring that the tile length equal a prescribed power of its integer endpoint. [Grimmelt, *Goldbach numbers in short intervals: a nonnegative model approach*, Lemma 5.1, (29)](https://arxiv.org/pdf/1910.05187v2#page=12) · [Published version, Ann. Sc. Norm. Super. Pisa 23 (2022), 1395–1416](https://journals.sns.it/index.php/annaliscienze/article/view/5433)

For the upper bound let \(R=\lfloor X^{1/8}\rfloor\) and put
\[
 G_d=\sum_{\substack{k\le R\\(k,d)=1}}\mu^2(k)/\varphi(k),\quad
 y_k=\frac{\mu(k)1_{k\le R,(k,d)=1}}{\varphi(k)G_d},\quad
 \lambda_j=j\sum_{j\mid k}\mu(k/j)y_k .
\]
Inversion yields \(y_k=\sum_{k\mid j}\lambda_j/j,\ \lambda_1=1\).
Factoring \(k=jv\) gives \(|\lambda_j|\le j/\varphi(j)\le j\) on squarefree \(j\) coprime to \(d\), with zero elsewhere. Sum \((\sum_{j\mid n}\lambda_j)^2\) over the indicated progression in \(I_L\). The square is one at its primes. The main term is
\(Y d^{-1}\sum_{i,j}\lambda_i\lambda_j/[i,j]=Y d^{-1}\sum_k\varphi(k)y_k^2=Y/(dG_d)\).
The residue-count error is \(O((\sum|\lambda_j|)^2)=O(R^4)\).
Grouping integers by their squarefree radical bounds the coprime harmonic sum up to \(R\) by \(G_d\). Restoring the prime powers supported at primes dividing \(d\) increases that harmonic sum by a factor at most \(d/\varphi(d)\). Thus \(G_d\ge(\varphi(d)/d)\sum_{n\le R}1/n\). Multiply by \(\log(2X)/Y\) and use \(R^4 L^{E+1}=o(Y)\). This proves (5).

## 4. A one-sided progression transfer

The following argument applies to any nonnegative measure with (5) and the stated unit support. No prime distribution estimate at a modulus larger than \(WQ\) will occur. For squarefree \(s\), \(k_s=\prod_{p\mid s}k_p\), with \(k_p(v)=-1\) on \(v=0\bmod p\) and \(1/(p-1)\) elsewhere, with \(k_1=1\). Write \(U_s(n)=\int k_s(n-u)dM(u)\). Take \(w=D_0\log\log X,\ W=\prod_{p\le w}p\). The elementary primorial bound gives \(W\le L^{O(D_0)}\). Define
\[
 B^*(n)=\sum_{\substack{d\mid W,\ s\le Q\\(s,W)=1\\s\ \mathrm{squarefree}}}U_{ds}(n).
\]
Each squarefree \(q\le Q\) occurs once. All added indices lie in \((Q,WQ]\).

**Cutoff error.** Distinct \(U_q\) have disjoint reduced frequencies over a common period. For a squarefree \(q\) its squared mean is at most
\(\varphi(q)^{-2}q\sum_{r(q)}M_q(r)^2\le C^2 q/\varphi(q)^3\).
This is finite character orthogonality followed by (5). Also \(|U_q|\le C\). Each pairwise product has period at most \((WQ)^2\). Replacing its full-period mean by the actual consecutive \(h\)-point mean costs \(O(C^2(WQ)^2/h)\) per pair. Since \(q/\varphi(q)\le\tau(q)\ll_\epsilon q^\epsilon\), summation gives
\[
 \frac1h\sum_{U<n\le U+h}|B^*(n)-B_Q(n)|^2
   \ll_C Q^{-1/2}+(WQ)^4/h.                                            \tag{6}
\]
Take \(B>2A+4\) and increase it for (4). By Chebyshev the difference exceeds \(\delta_0/4\) on \(O_A(h L^{-A})\) targets.

**Exact conditioning.** Fix an even residue \(t\bmod W\). Put
\[
 G_t=\{r\bmod W:(r,W)=(t-r,W)=1\},\qquad D_t=W|G_t|/\varphi(W)^2.
\]
If \(p\mid t\) its local factor in \(D_t\) is \(p/(p-1)\). For the other primes the factor is \(1-1/(p-1)^2\). The factor at 2 is 2. The telescoping product \(\prod_{j=2}^\infty(1-j^{-2})=1/2\) gives \(D_t\ge1\).
Expanding the small-prime divisor sum gives
\(\sum_{d\mid W}k_d(v)=\prod_{p\mid W}(1+k_p(v))=(W/\varphi(W))1_{(v,W)=1}\).
In a joint class modulo \(Ws\), write \((r,u)\) for its CRT coordinates. For \(n=t\bmod W\) the last two identities give
\[
 \frac{B^*(n)}{D_t}=V_1+\sum_{\substack{1<s\le Q,\ (s,W)=1\\s\ \mathrm{squarefree}}}V_s(n),
 \quad V_s(n)=\sum_{u(s)^*} b_t(u;s) k_s(n-u),\quad
 b_t(u;s)=\frac{\varphi(W)}{|G_t|}\sum_{r\in G_t}M_{Ws}((r,u)).         \tag{7}
\]
For \(s=1\) use its unique class. Equation (5) gives \(V_1\ge\delta_0\) and \(0\le b_t(u;s)\le C/\varphi(s)\). Since the sum of \(|k_p|\) over a full period is exactly 2, CRT gives
\[
 |V_s(n)|\le C\prod_{p\mid s}\frac{2}{p-1}.                             \tag{8}
\]
The factor \(\varphi(W)/|G_t|\) in (7) cancels the class count in (5). Thus \(C\) in (8) is independent of \(t,W\).

**Vanishing and the growing moment.** Denote the nonconstant sum in (7) by \(S\) and take an even integer \(k\ge2\). Expand \(S^k\) in ordered tuples of indices \(s_i>1\). On the class \(n=t+Wj\) a full period is \(\ell=[s_1,\ldots,s_k]\). If \(p\) occurs in just one \(s_i\), expand that row in \(u\). Holding the residue of \(j\bmod\ell/p\) fixed, the \(p\) remaining choices run through every residue modulo \(p\) because \((W\ell/p,p)=1\). Every other factor remains fixed and
\(\sum_{n(p)}k_p(n-u)=-1+(p-1)/(p-1)=0\).
This also proves exact vanishing over an ordinary \(W\ell\)-period with the class indicator. It permits arbitrarily correlated AP masses \(b_t\).

On an actual class segment of length \(h/W+O(1)\), the incomplete part has relative cost \(O(C^k WQ^k/h)\) per tuple from \(\ell\le Q^k\) and (8), for \(w\ge3\). There are at most \(Q^k\) tuples. In a surviving tuple every occurring prime appears at least twice and every row is nonempty. There are at least \(k\) incidences. For \(z\ge1\) charge \(z\) per incidence, then divide by \(z^k\). Dropping upper bounds on row products increases the resulting nonnegative sum. Each tuple is determined by the subset of the \(k\) labeled rows assigned to each prime. Therefore
\[
 {\mathbb E}_{t,h}|S|^k\le(C/z)^k
  \prod_{w<p\le Q}\left(1+\sum_{j=2}^k {k\choose j}(2z/(p-1))^j\right)
   +O(C^kWQ^{2k}/h).                                                     \tag{9}
\]
Choose \(z\) so \(2eC/(z\delta_0)<1/4\), and fix \(\eta>0\) with \(1000z^2\eta\le1\). For the largest even \(k\le\eta w\), \(v=2z/(p-1)\) has \(kv\le1\) for large \(X\). The inner sum is at most \((kv)^2 e^{kv}\). Using \(\sum_{p>w}(p-1)^{-2}\le4/w\), the product is at most \(\exp(64z^2 k^2/w)\le e^k\).
Markov gives an exceptional fraction at \(|S|>\delta_0/2\) of at most
\[
 4^{-k}+O\big((2C/\delta_0)^k WQ^{2k}/h\big).
\]
Choose \(D_0\) sufficiently large for the first term to be \(O(L^{-A})\).
The numerator of the second term is \(\exp(O_{A,B}((\log\log X)^2))=X^{o(1)}\). Average these fractions with weights equal to the actual class sizes. On the remaining even targets \(B^*\ge D_t\delta_0/2\). With (6), this proves \(B_Q\ge\delta_0/4\) outside \(O_{A,\theta}(hL^{-A})\) even targets.

**Finite product bound without exponentials.** The formal theorem obtains a slightly smaller constant in (9). Set \(b=\lfloor w\rfloor-1>0\), choose \(16kz^2\le b\), and write \(v_p=2z/(p-1)\). For a single prime its column polynomial is \(F_k(v)=(1+v)^k-kv\). The inequality \((1+v)^k(1-kv)\le1\) follows by multiplication and induction for \(v\ge0\). When \(2kv\le1\), it gives \(F_k(v)\le1+2(kv)^2\le(1+2kv^2)^k\) by Bernoulli. For the increasing prime list above \(w\), the inequality \(n^{-2}+n^{-1}\le a^{-1}\) for \(n\ge a+1,\ a>0\) telescopes across gaps to give \(\sum(p-1)^{-2}\le1/b\). Consequently \(\sum_p u_p\le1/2\) for \(u_p=2kv_p^2\). The finite inequality \(\prod_p(1+u_p)(1-\sum_p u_p)\le1\) follows by induction, since adding \(v\ge0\) to a previous sum \(s\ge0\) gives \((1+v)(1-v-s)\le1-s\). Hence the product in (9) is at most \(2^k\). For the rectangular model on a class of size \(K_t\), the resulting *unnormalized* exception bound is
\[
   (zd)^k\#\{|S|>d\}
     \ \le\ z^k(\#\mathrm{rows})^k Q^k C^k+K_t(2C)^k,
     \qquad d=\delta_0/2 .
\]
Taking \(zd\ge8C\) gives the same geometric saving \(4^{-k}\) and incomplete-period remainder used above. [Formal column bound, inverse-square telescope and centered count](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Concentration.lean)

**Conclusion.** By (4), the number of outputs with \(|a*(\nu-T)|>c\delta_0Y/8\) is \(O(hL^{2-2J})\). Take \(2J\ge A+3\). Equations (1) and (2) now give \(a*b(N)\ge c\delta_0Y/8\) outside the union of the two exceptional sets. Each contributing ordered prime pair weighs at most \((\log(2X))^2\), and every such pair meets both center bounds in §1. Summing over at most four tiles proves Theorem 1. Since \(Y\ge H/2\) and \(\log^2(2X)\le2L^2\) eventually, the construction permits \(c_\theta=c_1/32000\) throughout the displayed range.

**Equivalent model for the finite formalization.** Replace \(\Lambda_Q\) on \(I_R\) with the rectangular divisor sum defining \(B^*\). The new frequencies have reduced denominators \(Q<d\le WQ\) and individual coefficient \(\le1/\varphi(d)\ll Q^{-1/2}\). Among all new centers at most one can have distance \(<(2(WQ)^2)^{-1}\) from a given point. That term costs \(O(ZQ^{-1/2})\), and the others cost \(O((WQ)^4)\) together. Choosing \(B>2J+4\) preserves the full-circle error (4). The finite theorem can consequently use (7) directly, with its Fourier hypothesis supplied by the same certified minorant.

## 5. The signed arithmetic weight

Work at \(x=\max I_R\asymp X,\ \mathcal L=\log x,\ D=60000,\ \lambda=7351/D\).
The same construction applies to any trailing interval at \(x\) of length \(Z\asymp x^\theta\). Let \(z_0=\lceil x^\lambda\rceil,\ y=\lfloor\sqrt x\rfloor+1\). For a positive integer \(v\), let \(\psi(v,b)\) indicate that all its prime divisors are at least \(b\), including \(\psi(1,b)=1\). For \(y\le k\le x\), two applications of the least-prime identity give
\[
 1_{\mathbb P}(k)=\psi(k,z_0)-
 \sum_{\substack{z_0\le p<y\\p\mid k}}\psi(k/p,z_0)
 +\sum_{\substack{z_0\le q<p<y\\pq\mid k}}\psi(k/(pq),q).             \tag{10}
\]
Here and below \(p,q,r,v\) used as sieve divisors denote primes. For example, the first application detects the least prime \(p\) at which a sift is lost, with the residual sifted at \(p\). Expanding that residual around \(z_0\) gives the second, positive sum and its indicated ordering. The identity counts repeated prime divisors correctly.

The tree in the certificate indexes \((a,b)=(\log_x p,\log_x q)\). Its root is the half-open square \([7351,7351+32768)^2/D\), covering the relevant range through \(1/2\). A fork splits into four equal squares, lower/lower, lower/upper, upper/lower, upper/upper. Preserve the first two terms of (10). In its last term write \(h'=k/(pq)\) and apply the following replacement to \(\psi(h',q)\).

| Leaf | Retained weight |
|---|---|
| Outside or plain | Zero |
| Direct | The full \(\psi(h',q)\) |
| Expanded | \(\psi(h',z_0)-\sum_{z_0\le r<q,\ r\mid h'}\psi(h'/r,z_0)\), plus the positive terms \(\psi(h'/(rv),v)\) for \(z_0\le v<r<q,\ rv\mid h'\) in the marked \(r\)-slabs |
| Recovered | Zero unless \(h'\) is composite and \(\psi(h',q)=1\). For \(r=P^-(h')\), keep one in an ordinary or sift-certified slab. In a five-factor slab also require \(h'/r\) composite. |

All tree and inner-slab cutoffs refer to the same endpoint \(x\). Distinct primes may share a cell. The rules act on actual integers, with half-open faces assigned to their unique cell. On expanded leaves a further exact pair of Buchstab identities recovers the original sift if every positive term is retained. This proves pointwise \(w_x(k)\le1_{\mathbb P}(k)\), where \(w_x\) denotes (10) with the replacements. At a prime \(w_x=1\). Every nonzero term is \(z_0\)-rough and \(|w_x|\ll_\lambda1\), by the bounded number of macroscopic prime divisors. Use zero outside \(y\le k\le x\). The arithmetic implementation evaluates exponent bins by integer powers, including their endpoints. [Explicit weight and pointwise theorem](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Minorant.lean)

## 6. Why the two arc estimates apply to each retained piece

Choose \(s<s_1\) sufficiently close to \(s_1\), \(\tau=1-s,\ T=x^\tau\). The acceptance tests described below are strict on finitely many closed boxes at \(s_1\), including the base tests. Thus a *single* \(s<s_1\) and small positive margins work for all of them. The identity \(2s_1-1-\lambda=1/60000\) is relevant here. In particular \(\log_x Z=\theta+O(1/\mathcal L)>s\) eventually even at \(\theta=s_1\). This accounts for the unequal constant multiples in §1, integer endpoints, dyadic refinements, and logarithmic factors.

**Length estimates.** In the Dirichlet approximation with maximum denominator \(Q_0=Z^2 x^{-1}\mathcal L^{-5A_0}\), call \(q>\mathcal L^{5A_0}\) the far range. A free final integer permits a Type I estimate when the total weighted prefix has exponent \(<s\). Divisor-bounded coefficients permit a Type II estimate when a group has length exponent strictly between \(\tau\) and \(s\). Both bounds are \(O(Z\mathcal L^{-J})\) after choosing \(A_0\). The Type II squared estimate has terms of sizes \(MZ,xq,xZ/M,Z^2/q\) times a fixed log power. This also explains why replacing the interval length by a constant multiple does not change the tests. The estimates follow on sharp intervals by partial summation or by the geometric-sum proof for intersections of intervals. [Matomäki–Maynard–Shao, *Vinogradov's theorem with almost equal summands*, Proc. Lond. Math. Soc. 115 (2017), Lemmas 5.4–5.5](https://arxiv.org/pdf/1610.02017#page=17)

For the small-denominator range, divide into three groups of exponents \(m,n,l\), with \(m+n+l=1\). The third contains a prime polynomial with the log-saving supremum used below. Put \(\gamma=\min(4s-2,(20s-9)/11,(72s-37)/11)\). The first sufficient test is
\[
              |m-n|<2s-1,\qquad l<\gamma .
\]
The second sufficient test requires each of
\[
\begin{split}
&m>\tau\ \text{or}\ n>\tau\ \text{or}\ (20\tau<9,\ 7l<7-12\tau),\\
&U(m,n,l),\quad U(n,m,l),\\
&U(m,n,l):\quad n>\tau\ \text{or}\
  [3n>2\tau\ \text{and}\ (4m+n<4s\ \text{or}\ 5m<6s-1\
                                             \text{or}\ 12m+n+4l<12s)].
\end{split}                                                             \tag{11}
\]
For the first test use Baker–Harman–Pintz Theorem 4 with its small third polynomial. For the second use the case bounds in their proof of Lemma 4 *before* specializing the lengths. In the both-short case the two terms are \((qT)^{3/4}x^{1/16}R^{7/16}\) and \(qTx^{1/20}\), \(R=x^l\). Their exponents are \(<1/2\) by the first line of (11), unless at least one length already forces a long class. In the mixed case the first term is \((qT)^{1/4}M^{1/2}N^{1/8}R^{1/2}\), with exponent \(<1/2\) for \(3n>2\tau\). The second is \((qT)^{1/2}M^{1/2}\min(N^{1/8},N^{1/24}R^{1/6})\). The first and third alternatives in the parenthesis of \(U\) bound the respective choices. Taking the geometric mean that cancels \(n\) after \(l=1-m-n\) gives the middle alternative. A short class for \(N\) cannot occur if \(n>\tau\). Interchange the first two groups for the other mixed case. In the both-long case the supremum of the distinguished polynomial gives the log saving. The large-value bounds on a translated ordinate interval of length \(O(T)\) for the first two groups follow by twisting their coefficients by the starting height. For the third polynomial the supremum is taken at its actual ordinates. [Baker–Harman–Pintz, *The exceptional set for Goldbach's problem in short intervals*, Cambridge University Press (1997), Theorem 4 and proof of Lemma 4](https://api.pageplace.de/preview/DT0400.9780511893384_A23680420/preview-9780511893384_A23680420.pdf#page=26) · [Published chapter](https://doi.org/10.1017/CBO9780511526091.004)

For \(A*B*1\) the last factor is a free integer. Besides the one-weight Type I range, the test for the two weighted exponents \(m,n\) is
\[
              6\max(m,\tau)+3\max(2n,\tau)+4\tau<6.                    \tag{12}
\]
Use a smooth dyadic cutoff on the free integer, equal to one on the required product range. Mellin inversion subtracts its principal pole. The remaining free factor is a convolution of a rapidly decaying Mellin transform and a Dirichlet \(L\)-function on the vertical line \(\Re(s)=1/2\). Hölder with powers \(2,4,4\), the polynomial mean square for \(A,B^2\), and the shifted fourth moment used in Harman's Lemma 7 give
\((M+T)^{1/2}(N^2+T)^{1/4}T^{1/3+o(1)}x^{o(1)}\)
on a length \(O(T)\) interval at height \(O(T^2)\), for polylogarithmic conductor. Truncate the Mellin kernel shifts at \(T\) using its arbitrarily rapid decay and the polynomial individual bound on the \(L\)-function. The strict inequality in (12) gives a power saving against \(x^{1/2}\). The pole contributes a common multiplier under the reference comparison below. [Matomäki–Maynard–Shao, Lemmas 5.7–5.9](https://arxiv.org/pdf/1610.02017#page=19) · [Harman, *Primes in Beatty sequences in short intervals*, proof of Lemma 7](https://pure.royalholloway.ac.uk/ws/files/26615648/BeattyprimesinshortsMathematikav2.pdf#page=14)

For clarity, a direct one-weight bound in the range used here is Cauchy–Schwarz after the same Mellin subtraction. The polynomial has norm \((M+T)^{1/2}x^{o(1)}\). The Dirichlet \(L\)-function on length \(O(T)\) at height \(O(T^2)\) has norm \(T^{1/2+o(1)}\). For the latter, the approximate functional equation at conductor \(q\) gives two polynomials of length \(O((qT^2)^{1/2}x^{o(1)})=T x^{o(1)}\). The mean-value theorem for them (with maximal partial sums for variable cutoffs) gives the claim. Smaller heights and polylogarithmic kernel shifts obey the same bound. Thus \((\max(m,\tau)+\tau)/2<1/2\) suffices, exactly as needed when \(m<s\).

**Separation of the sieve terms.** The following details specify how each finite witness invokes the estimates. A far mask selects a balanced product. Two disjoint narrow masks and their complement specify the three groups in (11). For complements use the exact relation that all normalized lengths sum to one up to \(o(1)\). A macroscopic rough residual can be resolved into its bounded number of ordered prime factors, giving a distinguished prime even when the entire residual is assigned to the third group.

Write \(w_0=\exp(\mathcal L^{9/10})\). The sieve \(\psi(v,w_0)\) may be replaced by the inclusion-exclusion sum over squarefree \(j\mid v\) with \(j<x^\epsilon\) and primes below \(w_0\), for sufficiently small fixed \(\epsilon>0\). An omitted divisor implies a smooth divisor in \([x^\epsilon,x^\epsilon w_0]\) by multiplying its prime divisors successively. On a length \(Z'\gg x^{s_1}\) interval at height \(x\), counting their multiples and using Rankin's trick bounds the number of affected integers by
\[
 Z'\exp(-\epsilon\mathcal L/\log w_0)
     \prod_{p<w_0}(1+p^{-1+1/\log w_0})+O(x^\epsilon w_0).
\]
The product costs at most a fixed log power. Cauchy–Schwarz and the short-interval divisor moment bound of Shiu absorb the divisor-power multiplicities and give \(O_D(Z'\mathcal L^{-D})\) for every fixed \(D\). The truncated squarefree coefficient can now join a weighted group at exponent cost \(\epsilon\). This argument applies to a long prefix as it counts divisibility in the full product. [Shiu, *A Brun–Titchmarsh theorem for multiplicative functions*, Theorem 1](https://doi.org/10.1515/crll.1980.313.161)

* Ordinary witnesses store both a balanced far group and a valid narrow partition. For the sift witness start with the exact identity \(\psi(v,t)=\psi(v,w_0)-\sum_{w_0\le u<t,\,u\mid v}\psi(v/u,u)\). On the far side keep the stored balanced group of the original factors. In the first narrow term use the free integer estimate, attaching the truncated small divisor. In *every* signed correction use \(u\) as the distinguished prime and the other two groups of exponents \(f,1-f-\log_xu\). Four closed slabs cover the full range of \(\log_xu\) and each must pass (11) or its first sufficient test.
* A steered sift either has a balanced far group or starts with a prefix of exponent \(<s\), with cutoff exponent \(t_0<2s-1\). In the second case expand down to \(w_0\), stopping at the first prefix of exponent \(\ge\tau+\eta\). The increment is at most \(t_0+o(1)\), so a crossed prefix is balanced. An unstopped free term is Type I. For the narrow side fix the designated original prime of exponent \(r<\gamma\). Start the other explicit group of exponent \(g\) with \(g+r/2<s\). Grow it by successively selected smaller primes until \(g'+r/2\ge\tau+\eta\), permitting an immediate stop. At a stop \(g'+r/2<s\), so the two complementary groups differ by \(<2s-1\). Before a stop the remaining free term satisfies (12) at \((\tau,r)\) with room for \(\eta,\epsilon\). The two stopping rules estimate the identical arithmetic sift.
* The base terms have total initial weighted exponent at most \(1/2+o(1)\) and cutoff \(x^\lambda\). In the ordered expansion stop when the length of the previous prefix times \(\sqrt P\) for the selected prime first crosses \(x^{(1-\lambda)/2}\). Before crossing the prefix after selection has exponent \(\le1/2+o(1)\), so the unstopped free term is Type I. On crossing, the tested quantity is \(\le x^{(1+\lambda)/2+o(1)}\). The two groups on either side of the crossing prime then differ by \(\le\lambda+o(1)\). The larger group is balanced because its exponent is at least \((1-\lambda)/2>\tau\) and at most \((1+\lambda)/2<s\). For the narrow estimate \(\lambda<\gamma\).

After any stop the sum of the continuations is the residual sift at the crossing prime. To separate products, make stopping comparisons on dyadic length representatives. At most \(O(\mathcal L^{1/10})\) selected primes give a total \(o(1)\) exponent perturbation. Order them decreasingly in the expansion so the earlier selected product fixes their order. Record just the crossing bin, the initial bins and the cutoff bin, subdividing at the finite tree faces. Across distinct bins orders are fixed. In a shared marked bin record the factor count for each group and average over label permutations. On squarefree products the fraction realizing the required order depends only on those counts. One may distinguish any of those prime factors in this average. This leaves a prime polynomial with untwisted prime coefficients and a fixed number of divisor-bounded aggregate polynomials. The fixed number of marked bins and choices of their counts costs \(\mathcal L^{O(1)}\). Repeated primes \(\ge w_0\) occur at \(O(Z'/w_0+\sqrt x)\) integers by summing \(Z'/p^2+1\). Shiu and Cauchy–Schwarz again handle divisor powers. Since \(Z'\gg x^{s_1}\), this also saves arbitrary log powers. [Matomäki–Maynard–Shao, proof of Lemma 5.3](https://arxiv.org/pdf/1610.02017#page=14)

**Common reference coefficient.** Let \(Y_0=x\exp(-3\sqrt{\mathcal L})\). Choose a fixed nonnegative smooth bump, rescaled to the interior of \([x-Y_0,x]\), with integral comparable to \(Y_0\), and call it \(g_1\).
For \(q\le\mathcal L^{O(1)},\ |\beta|\le x Z^{-2}\mathcal L^{O(1)}\), smooth the short indicator at distance \(Z\mathcal L^{-K_1}\) from its ends. The cost is \(O(Z\mathcal L^{-K_1})\) by boundedness of \(w_x\). For a resulting cutoff \(g\), the Mellin transform of \(g(u)e(\beta u)\) on the half-line is \(O(Z/\sqrt x)\). Integration by parts restricts the ordinate to an interval of length \(O(T)\) about \(\pm2\pi\beta x\), with sign depending on the Mellin convention. Its starting height is \(O(T^2)\), and \(T>(x/Z)\mathcal L^{O(1)}\) with power slack. Do the same on the reference with \(\beta=0\). In the trilinear integrals a prime polynomial of length \(P\ge w_0/2\) saves any log power relative to \(P^{1/2}\) for nonprincipal characters at these ordinates and for the principal character at \(|t|\ge T_0=\exp(\sqrt{\mathcal L})\). This follows from the prime polynomial estimate (5.6) of Matomäki–Maynard–Shao, allowing the usual principal main term \(O(P^{1/2}/(1+|t|))\) and partial intervals by differencing. The rest of its group has divisor-bounded logarithmic loss. Split unit ordinate intervals into three classes and take a maximum in each interval to apply the well-spaced estimates.

On the low principal strip replace \(u^{-1/2+it}\) by \(x^{-1/2+it}\) within the Mellin transform. The total error is \(O(Z(Z/x)T_0^2\mathcal L^{O(1)})\) on the short interval and on the reference the corresponding relative factor is \((Y_0/x)T_0^2=\exp(-\sqrt{\mathcal L})\). The remaining scalar, including each free-factor pole, is independent of the testing interval. Evaluation against \(g_1\) identifies their sum to arbitrary log precision with
\[
 C_x=\frac{\sum_k w_x(k)g_1(k)}{\int g_1}.
\]
All nonzero weights are units modulo any polylogarithmic \(q\). Character orthogonality therefore gives \((\mu(q)/\varphi(q)) C_x V_{I_R}(\beta)\) for the principal term of the raw sieve exponential sum. Passing from the integral of the exponential to its integer sum costs \(O(1+Z|\beta|)\), negligible throughout this band because \(Z^2/x\) grows by a power. Outside the logarithmic major arcs the part of this band with \(|\beta|>\mathcal L^{B'}/Z\) saves by \(|V_{I_R}(\beta)|\ll1/|\beta|\). The remaining Dirichlet approximants have far denominators. Together these estimates apply to the same physical weight on the entire circle. [Matomäki–Maynard–Shao, (5.6) and the reference-interval comparison in Lemma 5.11](https://arxiv.org/pdf/1610.02017#page=23)

## 7. The reference density and the smaller exponent

For a final prime in a fixed ordered factorization on the reference interval the relative interval length is comparable to \(Y_0/x\) and the prime scale is \(u\gg x^\lambda\). The published Vinogradov–Korobov prime number theorem has relative error \(\exp(-c(\log u)^{3/5}(\log\log u)^{-1/5})\), which is \(o((Y_0/x)\mathcal L^{-K})\) for every fixed \(K\). Partial summation handles the smooth bump. Successively summing earlier primes gives reciprocal-prime measures \(da_i/a_i\). The final prime contributes \(1/(1-\sum a_i)\) after normalizing by \(\mathcal L/\int g_1\). The number of factors is bounded by \(1/\lambda\). One may first use fixed inner and outer boxes of the exponent polytope and then let their widths tend to zero. Its ordering faces and the finitely many tree faces have measure zero. Divisor sums cost powers of \(\mathcal L\) in the prime number theorem errors. Thus the final integrations give a limit or one-sided bound without needing a log-power convergence rate for its value. [Johnston–Yang, *Some explicit estimates for the error term in the prime number theorem*, J. Math. Anal. Appl., Theorem 1.4](https://doi.org/10.1016/j.jmaa.2023.127460)

Write \(c'=1-a-b\). The loss against the true prime has outer measure \(da\,db/(ab)\) on \(\lambda\le b\le a\le1/2,\ a+2b\le1\). In the original pair a unit residual puts both divisors within \(O(1+Y_0/\sqrt x)\) of \(\sqrt x\), at total cost \(O((1+Y_0/\sqrt x)^2)=o(Y_0/\mathcal L)\). In an expanded leaf the checker requires either \(2(a_1+b_1)<1\) or \(a_1+3b_1<1\), excluding a unit residual in the four-prime tail near \(x\). Here subscripts 0 and 1 mean lower and upper cell endpoints. The fully rough residual contributes \(\omega(c'/b)/b\), by least-prime separation, where \(\omega(u)=1/u\) on \([1,2]\) and \((u\omega(u))'=\omega(u-1)\) above 2. For recovery slabs, least-prime counting gives integrand \(\omega((c'-r)/r)/r^2\) after the outer measure. For doubly expanded tails it gives \(\omega((c'-r-v)/v)/(rv^2)\).

**Bounds for Buchstab's function.** On \([2,3]\), \(\omega(u)=(1+\log(u-1))/u\). Let \(m=71/125\). The minimum of \(m(v+1)-1-\log v\) occurs at \(v=1/m\) and is positive since \(\log(1/m)<m\). It follows that \(\omega\le m=0.568\) on \([2,3]\). Integrating the delay equation on successive intervals extends this bound to \(u\ge2\). On \([2,5/2]\) the derivative has the sign of \(1/(u-1)-\log(u-1)>0\). This proves the first two entries below using their right endpoints. On \([3,4]\), \(u\omega(u)\le1+\log2+(u-3)m\). The resulting upper envelope increases to \((1+\log2+m)/4<0.566\), and the delay equation propagates the bound to \(u\ge4\). Thus the following rational caps apply to the indicated range of the *rough portion* of every cell.

| Range of \(u\) | Upper cap |
|---|---:|
| \(2\le u\le9/4\) | \(544/1000\) |
| \(2\le u\le5/2\) | \(563/1000\) |
| \(u\ge3\) | \(566/1000\) |
| \(u\ge2\) | \(568/1000\) |

For \(1\le v\le2,\ t=(v-1)/(v+1)\), an exact upper bound for \(\log v\) is
\[
  2\sum_{j=0}^{7}\frac{t^{2j+1}}{2j+1}+\frac{2t^{17}}{17(1-t^2)}.
\]
All endpoint inequalities just used pass rational arithmetic. Also \(\omega(u)\le1-1/u\) for \(u\ge2\), from \(\log(u-1)\le u-2\) up to 3 and \(m\) thereafter. The lower bound \(\omega(u)\ge1/u\) counts the prime residual. Also \(\omega(u)\ge1/2\) on \([1,2]\), then on successive intervals by integration. [Rational arithmetic for the density bounds](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Darboux.lean)

**Outward Darboux computation.** All following exponents are in ordinary units, with indices represented as integers divided by \(D\). Write \(c_0=1-a_1-b_1,\ c_1'=1-a_0-b_0\). A slab uses closed endpoints for its inequalities. The cost of each leaf bounds the integral of the omitted part of (10).

1. A plain leaf charges the maximum over the possible prime and rough regimes. Use \(1/c_0\) when \(c_0\le2b_1\). When \(c_1'\ge2b_0\) use \(\min(m_{\rm cell},1-b_0/c_1')/b_0\), choosing the appropriate cap above on \([c_0/b_1,c_1'/b_0]\cap[2,\infty)\). Divide by \(a_0b_0\) and multiply by the clipped cell area. Direct and outside leaves charge zero with their respective guards.
2. For a doubly expanded tail the actual domain has \(\lambda\le v<r<b,\ c'-r-v\ge v\). It suffices to cover \(r\) up to \(\max(\lambda,\min(b_1,c_1'-2\lambda))\). A stored five-factor witness is checked throughout \([l,t]\times[\lambda,t]\). On an omitted slab charge \(\Phi(t)-\Phi(l)\) where \(\Phi(r)=(r-\lambda)^2/(2r\lambda^2)\). Indeed the integral in \(v\) is bounded by \((r-\lambda)/(r^2\lambda)\le\Phi'(r)\). When \(c_0\ge4t\), the Buchstab argument is at least 2 and \(4/7\) times this bound suffices.
3. A recovered leaf charges \(1/c_0\) for the prime residual. On a rejected \(r\)-slab \([l,t]\), charge \(1/l-1/t\) times the maximum of \(t/(c_0-t)\) when \(c_0\le3t\), and the applicable rough cap on \([(c_0-t)/t,(c_1'-l)/l]\) when \(c_1'\ge3l\). A five-factor slab recovers the composite part, so charge only the prime cap. The extra least factor lies in \([l,(c_1'-l)/2]\) with endpoints rounded outwards. Fully recovered slabs cost zero.
4. An independent upper bound for this same leaf subtracts a lower bound for fully recovered slabs from the plain loss. Intersect each fully recovered slab with \([b_1,c_0/2]\) and round the intersection *inward*. For \([l,t]\) left over, a credit per unit area is \((1/l-1/t)\max(1/2,l/(c_1'-l))/(a_1b_1)\). Take the smaller of the two upper bounds.
5. In integer grid coordinates, for a cell \((a,b)\) of side \(v\), write \(d=D-a-2b,\ u=\max(0,\min(v,D/2-a))\). Integrating the linear cross section gives four times the area in \(a'\le D/2,\ a'+2b'\le D\) as
\(d_+^2-(d-u)_+^2-(d-2v)_+^2+(d-u-2v)_+^2\).
On the diagonal also bound four times the area by \(2v^2\). The uniform per-area bounds permit this clipping. Round all losses upward, all credits downward, then round the clipped charge upward.

The certificate has 27,715 forks and 83,146 leaves. The leaf counts in table order are 2,770 outside, 19,485 plain, 10,378 direct, 9,381 expanded and 41,132 recovered. Each stored witness passes its actual closed-box test. The root charge and the normalized reference bound are
\[
 \mathrm{charge}=\frac{995556184977}{10^{12}},\qquad
 \liminf_{x\to\infty}\mathcal L C_x\ \ge\
 1-\mathrm{charge}=\frac{4443815023}{10^{12}}=2c_1>0.
\]
The check uses minimum outer side 8, inner step 36 and compaction penalty 95,000. The recursive tree specifies the arithmetic weight as well as its cost. Finally set \(\nu=(c_1/C_x)w_x1_{I_R}\) when \(C_x>0\) and the multiplier is at most \(\log(\min I_R)\). Otherwise set \(\nu=0\). The positive margin makes this convention active in its first branch eventually. Scaling preserves the pointwise inequality with \(\Lambda'\), costs at most one extra log power in §6, and proves (3) with the fixed coefficient \(c_1\). This finishes the common-arc construction required in §2. [Machine-readable tree](results.json) · [Kernel-checked certificate root](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Certificate.lean)

The unchanged predecessor at \(337/600\) has cutoff \(7392/60000\) and independently replayed upper charge \(990505402340/10^{12}\). Its corresponding coefficient is \(474729883/10^{11}\). Applying §§1–4 with that weight also proves the requested endpoint directly.

**Lower search.** At \(14/25\) the independently reproducible mesh with cutoff \(7196/60000\), minimum side 32, inner step 56 and penalty 280,000 costs \(1.074516091623\). To test a second stage of composite recovery, select disjoint interior products on 256 unrecovered outer slabs, select the next three ordered primes in disjoint exponent boxes, and require the final cofactor to be prime. This represents \(pqr v\ell p_6\) with the last four ordered. All 27,183 boxes use both a far test and a three-group narrow test. Exactly 26,993 satisfy both. The lower credit sums an inward bound for \(da\,db\,dr\,dv\,d\ell/(abrv\ell(1-a-b-r-v-\ell))\) on accepted boxes. It is \(1535375/10^{12}\). The resulting upper charge \(1.074514556248\) exceeds one. That test establishes no positive coefficient at \(14/25\), \(19/34\), or \(67/120\). Applying Watt's fourth-moment estimate here would require control of translated ordinate intervals. A mean taken from height zero up to \(T\) does not directly bound an interval of length \(O(T)\) centered at \(O(T^2)\) with the same power of \(T\). Harman's proof describes precisely this distinction. The selected certificate uses the shifted bound (12). [Watt, *Kloosterman sums and a mean value for Dirichlet polynomials*, J. Number Theory 53 (1995), 179–210](https://doi.org/10.1006/jnth.1995.1086) · [Harman, Section 5 and proof of Lemma 7](https://pure.royalholloway.ac.uk/ws/files/26615648/BeattyprimesinshortsMathematikav2.pdf#page=14)

## 8. Finite verification and interpretation

The Lean package uses Lean 4.36.0 and its standard library. It supplies the actual prime indicator, the signed sieve weight, its rational density budget, exact integer windows, and the finite progression and Fourier inequalities. In the transfer formalization the mass is divided by \(Y\). A pair then costs at most \(\log^2(2X)/Y\). On each even CRT class the theorem returns explicit exception lists, an inequality for their sizes, the tilted Euler-product bound on the first list, a count bound for a prime-filtered list, and both primes with their exact center conditions. The composed concentration theorem evaluates the Euler product internally under the explicit size condition on the moment. Analytic estimates (3), (5), and identification of the reference integrals are mathematical proofs in the manuscript. Their finite hypotheses appear explicitly in Lean. Membership, monotonicity of convolution, character orthogonality, the model floor and the two exceptional estimates are derived in the finite theory.

| Calculation | Implementation |
|---|---|
| Exact four-tile cover, reflection, doubled distance | [Windows](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Windows.lean) |
| Plancherel, convolution energy, orthogonality from a primitive phase | [Fourier](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Fourier.lean) · [Circle](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Circle.lean) |
| Divisor identity, actual CRT buckets, local character cancellation | [Conditioning](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Conditioning.lean) · [Periods](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Periods.lean) |
| AP row envelopes, full and incomplete periods, even-power Markov bound | [Progressions](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Progressions.lean) · [Moments](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Moments.lean) |
| Euler product over incidence masks, AP transfer, genuine centered pairs | [Euler](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Euler.lean) · [Transfer](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Transfer.lean) · [Goldbach](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Goldbach.lean) |
| Number of good CRT classes, even local density, composed theorem with its Euler-product error | [LocalDensity](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/LocalDensity.lean) · [Endpoint](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Endpoint.lean) |
| Full finite concentration bound, including its geometric rate and incomplete periods | [Concentration](../../lean/UnconditionalSub916Centered1Plus1/UnconditionalSub916Centered1Plus1/Concentration.lean) |

The finite period used automatically by the tuple estimator can be \(\prod_i s_i\). The general cancellation lemma also applies to the minimal common period by taking the cofactor \(\ell/p\). Both choices are \(\le Q^k\). The Euler product sums over all labeled subsets of \(k\) rows except those of size one. This gives the binomial sum of (9). The finite DFT uses a grid period greater than the largest possible \(p+q\) to avoid aliasing. A primitive phase is instantiated mathematically with cosine and sine of multiples of \(2\pi/K\).

The Python 3 lab uses NumPy for the mesh and quadrature. It checks 3,182,076 support and center cases across both base parities, computes the physical signed sieve and Fourier convolution on four centered windows, and tests conditioning with actual prime progressions. The Fourier samples use a numerical quadrature for \(C_x\). The smallest two select the zero-weight branch. At \(X=16{,}777{,}217\) and \(\theta=9/16\), the right interval has 11,585 sites, including positive, zero and negative sieve values. The sampled maximum discrepancy is 20.681 to three decimals. The derivative mesh allowance is 1.949 rounded up, obtained after centering the Fourier phase. At the same height and the new endpoint \(8419/15000\), the right support has 11,351 integers, the multiplier is positive, and the sampled maximum is 18.595 with an additive mesh allowance below 0.659. A direct physical convolution also satisfies the DFT energy bound. These numerical checks diagnose normalization and support. The uniform estimate on growing \(X\) is (4). The progression experiment uses integer-rounded log weights, exact rational CRT masses for \(W=6,Q=11\), and full-period moments \(2,4,6\) computed both by direct enumeration and by summing surviving ordered tuples. It also uses the composite row 35 alongside 5 and 7, enumerating the exact conditional CRT period and retaining the joint mass in that row. [Verification lab](unconditional_sub916_lab.py) · [Full evidence](results.json)

To reproduce, use the project root for the Python command and the package directory for the three Lean commands. The verification mode reads the saved tree, checks every witness and loss, compares the generated Lean tiles byte for byte, and recomputes the progression and Fourier samples. The regeneration mode, invoked with `--regenerate`, also rebuilds the selected tree from its search parameters and writes the generated artifacts in the two track directories. The scoped commands are shown below. The audit enumerates package declarations and checks every transitive axiom against the three listed Lean foundations. [Transitive audit](../../lean/UnconditionalSub916Centered1Plus1/VerifyAxioms.lean)

~~~sh
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh UnconditionalSub916Centered1Plus1
systemd-run --user --scope -p MemoryMax=12G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 tracks/wave13_1plus1_unconditional_sub916_centered/unconditional_sub916_lab.py --verify
~~~

The four commands passed with the 12 GiB scope and single-thread settings shown above. The Lean build completed 228 jobs. The transitive audit covered 3,015 declarations in 112 modules and found only `propext`, `Classical.choice` and `Quot.sound`. The independent fresh kernel check exited with status zero. Python replay reproduced the saved report. A separate reconstruction from the selected search parameters reproduced every leaf of the tree. The Lean package manifest has no external package dependencies.

The historical comparison requires specifying the representation and its quantifier. Baker–Harman's 1998 Theorem 1.1 concerns representations of every sufficiently large odd integer by **three** almost equal primes. The theorem proved here counts representations of almost all even targets by **two** primes. [Baker–Harman, *The three primes theorem with almost equal summands*, Theorem 1.1](https://doi.org/10.1098/rsta.1998.0184)
