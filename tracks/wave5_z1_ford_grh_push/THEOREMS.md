# Track T · The mixed term at the Ford exponent

Let \(Q=\sqrt N,\ U=\log N,\ V=\log U,\ S(n)=n/\varphi(n)\) for \(n\ge1\).
The weights \(w,\omega\) and the projection \(Z_1\) are those of Track F.
All statements about \(N\) are uniform for sufficiently large even \(N\).
Constants may depend on the fixed smooth weights. Define
\[
 A=1/\log2,\qquad \delta_0=1-(1+\log\log2)/\log2.
\]

**Uniform refinement.** Without RH or GRH,
\[
 \boxed{\displaystyle
 \left|\sum_{q\le Q}Z_1(q)\right|
 \ll N\,S(N)\,\frac{(\log\log N)^{\delta_0-1}}{(\log N)^{\delta_0}} .}                 \tag{T1}
\]
In particular the uniform bound is \(N(V/U)^{\delta_0}\), up to a constant, since \(S(N)\ll V\). When \(S(N)\) stays bounded, the endpoint has a further saving \(V^{-(1-\delta_0)}\).
A single critical smooth block costs \(N S(N)S(\ell)^C U^{-\delta_0}/V\).
The proof uses Ford's order-statistic integral to count occupied cells at each prime-factor layer, chooses the smoothness cutoff by the product, and adds the harmonic cofactor weights before bounding the critical range.
Track F gave \(NU^{-\delta_0}V^C\) with an unspecified power. [Track F, (F5)–(F12)](../wave2_spectral_large_sieve/THEOREMS.md)

**Optimality and open question.** The best exponent of the two tilted estimates is exactly \(2-\delta_0\).
Ford's isolated divisors give the same leading power as a *lower* bound for the full-cell majorant in (F9), including its Möbius signs. The corresponding lower bound for the prime sum is unknown here. Individual Dirichlet GRH tests and the Track D compensation construction do not furnish it. No improvement of the power of \(U\) in (T1) for the true primes is established, under either regime.

**Varying the target.** For even \(N\) in \((X,2X]\), the root mean square of the actual mixed sum is \(O_A(X/\log^A X)\) for every fixed \(A>0\) unconditionally. Under Dirichlet GRH it is \(O(X^{3/4}\log^2 X)\). Section 6 gives the exceptional-set bound and keeps the \(N\)-dependent weights throughout the proof.

## 1. The four-parameter minimum

The feasible tilts satisfy \(0<r\le1,\ u,v>0,\ uv\ge1\). Equality in the last constraint corresponds to the untilted high-count indicator. Write
\[
 B_-=2r-\alpha\log r,\qquad
 B_+=\tfrac12+\tfrac u2+v-\tfrac\alpha2\log(uv).
\]
For \(\alpha>0\) the first branch has its minimum at \(r=\min(1,\alpha/2)\). At fixed \(s=uv\), AM–GM minimizes \(u/2+v\) at \(u=\sqrt{2s},\ v=\sqrt{s/2}\). Minimizing in \(s\ge1\) gives \(u=\max(\sqrt2,\alpha),\ v=u/2\). In particular the high minimum is constant \(\tfrac12+\sqrt2\) below \(\sqrt2\), and the low minimum is constant 2 above 2. In the interior their difference (low minus high) is \((\alpha\log2-1)/2\).

Here is a proof of global uniqueness which also covers the endpoints. Put \(R=A/2\) and \(D(t,s)=t-s-s\log(t/s)\). The tangent inequality for the natural logarithm gives \(D\ge0\) with equality precisely at \(t=s\). At \(\alpha=A\),
\[
 B_--(2-\delta_0)=2D(r,R),\qquad
 B_+-(2-\delta_0)=\tfrac12D(u,A)+D(v,R).
\]
Both anchors equal \(2-\delta_0\), since \(A\log2=1\). If \(\alpha>A\), the low branch increases weakly, and increases strictly at its only candidate for equality \(r=R<1\). If \(\alpha<A\), the high branch increases weakly, and increases strictly at \(u=A,v=R\) since \(AR>1\). Consequently
\[
 \min\max(B_-,B_+)=2-\delta_0,\qquad
 (\alpha,r,u,v)=(A,A/2,A,A/2)
\]
is the unique minimizing quadruple. This proof also permits all real \(\alpha\).
For fixed nonzero \(\tau\), PNT and partial summation give \(\sum_{p\le z}\cos(\tau\log p)/p=O_\tau(1)\). For fixed \(\ell\), the log of the (F12) Euler product is therefore \(2v\log\log z+O_{\tau,v,\ell}(1)\). A stronger prime number theorem in this step preserves that leading power. [Lean saddle and logarithm certificates](../../lean/MixedTermFordGRH/MixedTermFordGRH/FordExponentCert.lean)

## 2. An upper and a lower bound for the localized divisor sum

Let \(z=e^L,\ T=\log L\), with \(T\) large. Use the compactly supported smooth \(\kappa\), frequencies \(\lambda_j=O(1+|j|)\), and \(F_{h,j}\) of (F8). Sum over all integer unit cells, including cells without an actual prime triple. For \(0\le\sigma\le1/L\) we claim
\[
 \sum_{P^+(h)\le z}\frac{S(h)}{h^{1-\sigma}}
      \sum_i\sup_{[i,i+1]}|F_{h,j}|
 \ll (1+|j|)^C S(\ell)^C\,L^{2-\delta_0}/T .                                  \tag{T2}
\]
The term \(h=1\) is included. All Euler products below have finitely many prime sites, with all positive powers included at each site. Set
\(a_p=S(p)/(p^{1-\sigma}-1)\). Mertens and \(\sum_{p\le z}\log p/p\ll L\) give
\[
 \sum_{p\le z}a_p=T+O(1),\quad
 \sum_{p\le z}|a_p-1/p|\ll1,\quad
 \sum_{p\le z}S(p)\sum_{m\ge1}m\log(p)p^{-m(1-\sigma)}\ll L.
\]
Indeed \(p^\sigma-1\ll\sigma\log p\) here. All constants are uniform in \(\sigma\).

**Low counts.** For \(k=\omega(h)\le AT\), the cell sum costs at most \(C\sum_{s\mid h}|f_\ell(s)|\), since each divisor meets boundedly many cells. Its weighted sum on this layer is at most \(C(2T+C_1)^k/k!\) by expanding distinct prime subsets. This uses \(f_\ell(p^i)=0\) for \(i\ge2\) and \(\sum_p a_p(1+|f_\ell(p)|)\le2T+O(1)\). Earlier layers form a geometric tail relative to the final one since \(A/2<1\). Stirling at \(\lfloor AT\rfloor\) gives \(O(L^{2-\delta_0}/\sqrt T)\).

**High counts.** For each \(k\), apply Cauchy–Schwarz to \((h,i)\) with weight \(S(h)h^{-1+\sigma}\). The first squared norm \(M_k\) counts at most \(C(1+\log h)\) relevant cells per \(h\). The second squared norm \(P_k\) sums their squared suprema. Write \(B=\sum a_p\). Marking the prime which contributes \(m\log p\) in \(\log h\) gives
\[
 M_k\ll B^k/k!+L B^{k-1}/(k-1)!\quad (k\ge1).
\]
By one-dimensional Sobolev and Plancherel, \(P_k\) is bounded by the integral of
\(C(1+\tau^2)|\widehat\kappa(\tau-\lambda_j)|^2\) times the degree-\(k\) elementary symmetric sum of \(a_p|1+f_\ell(p)p^{i\tau}|^2\) (the sign of \(\tau\) is immaterial). The sum of the prime-site coefficients is at most
\[
 2T+C\{1+\log(2+|\tau|)+\log S(\ell)\}.
\]
This follows from the cosine lower bound in (F12), the bounded total error in replacing \(a_p\) by \(1/p\), and \(\sum_{p\mid\ell}1/p\le\log S(\ell)\).
For \(k\le8T\), raise this bound to the \(k\)-th power and divide by \(k!\).
The factor over \((2T)^k\) is \(O((2+|\tau|)^C S(\ell)^C)\). Rapid Fourier decay now gives
\[
 (M_kP_k)^{1/2}\ll (1+|j|)^C S(\ell)^C L^{1/2}(\sqrt2\,T)^k/k!.
\]
Above \(AT\), consecutive terms have ratio at most \(\sqrt2/A<1\). Stirling at the first such layer gives \(L^{2-\delta_0}/\sqrt T\).
For \(k>8T\) insert \(2^{k-8T}\) and use Cauchy in \(k\).
The generating series \(\sum2^k M_k\ll L e^{2T}\) follows from the marked-prime bound. The Fourier Euler product gives \(\sum 2^k P_k\ll(1+|j|)^C S(\ell)^C e^{4T}\).
The resulting \(L^{7/2-8\log2}\) is negligible. Up to here the result is \(O((1+|j|)^C S(\ell)^C L^{2-\delta_0}/\sqrt T)\).

**Occupied cells and Ford's integral.** In the first squared norm \(M_k\), count only cells meeting the translate of the support of \(\kappa\) at a squarefree divisor. All other cells have zero supremum. Suppose the prime sites of \(h\) are \(p_1<\cdots<p_k\). Fix the subset of the last \(k-i\) primes in a divisor. The logarithms contributed by the first \(i\) primes lie in an interval of length at most \(\sum_{t\le i}\log p_t\). The number of occupied cells is therefore at most
\[
 C_\kappa 2^k \min_{0\le i\le k}2^{-i}
                   \left(1+\sum_{t\le i}\log p_t\right).
\]
On each fixed set of prime sites, the harmonic weight summed over all multiplicities is exactly \(\prod_{t\le k}a_{p_t}\). In increasing prime order, assign each prime a consecutive real interval of length \(a_p\), starting from zero. For any \(s\) in the interval assigned to \(p\), we have \(\log p\ll e^s\). Indeed Mertens and the bounded total replacement error above give \(\sum_{r<p}a_r=\log\log p+O(1)\). The total length is at most \(T+C_0\) with an absolute constant.

Let \(m=\lceil(T+C_0)/\log2\rceil=AT+O(1)\). The boxes corresponding to different increasing \(k\)-tuples have disjoint interiors in the ordered simplex \(0\le s_1\le\cdots\le s_k\le m\log2\). Bound each box using the cell count, enlarge to the simplex, and rescale \(s_t=m(\log2)\xi_t\). This yields
\[
 M_k\ll (2m\log2)^k U_k(m;1),\qquad
 U_k(m;1)=
 \int_{0\le\xi_1\le\cdots\le\xi_k\le1}
  \min_{0\le i\le k}2^{-i}\left(1+\sum_{t\le i}2^{m\xi_t}\right)d\boldsymbol\xi.
\]
For \(0\le k\le8T\) we have \(k\le10m\). Ford's Lemma 3.6 at parameter \(1\), and \(m\log2=T+O(1)\), now give
\[
 M_k\ll \frac{(2T)^k}{k!}\,
          \frac{1+(m-k)^2}{(k+1)(1+2^{k-m})}.
\]
The Fourier estimate above gives \(P_k\ll (1+|j|)^C S(\ell)^C(2T)^k/k!\) throughout this range. Thus, apart from the same polynomial factors, the layer contributes at most
\[
 \frac{(2T)^k}{k!}\frac{1+|k-m|}{\sqrt{k+1}\sqrt{1+2^{k-m}}}.
\]
For \(k\le m\), the factorial term decays to the left relative to its value at \(m\) with geometric ratio at most \(m/(2T)<1-c\). The terms below \(m/2\) are exponentially small. For \(k>m\), include the factor \(2^{-(k-m)/2}\), giving ratio at most \(\sqrt2\,T/(m+1)<1-c'\). The factor \(1+|k-m|\) is summable against either geometric tail. Stirling at \(k=m\) therefore bounds the sum by \(O(L^{2-\delta_0}/T)\). Together with the far tail this proves (T2). The two inverse square roots of \(T\) come from Stirling and from Ford's factor \(1/(k+1)\) in the first squared norm. [Ford, (3.9) and Lemma 3.6](https://arxiv.org/pdf/math/0401223#page=20)

**A matching power from isolated divisors.** Take \(\ell=1\) and any nonzero \(\kappa\) of compact support. Choose \(t_*\) with \(|\kappa(t_*)|>0\), and a fixed \(\eta>\max(1,\operatorname{diam}\operatorname{supp}\kappa)\). Ford's \(I(h;\eta)\) counts divisors with no other divisor within logarithmic distance \(\eta\), with the endpoint convention in his (4.1). For a squarefree \(h\) and such a divisor \(d\), put \(v=\log d-t_*\). At this point (F8) has just one term, of modulus \(S(d)|\kappa(t_*)|\). The selected points occupy distinct unit cells. Ford's (5.5), with his \(y=z,\ \alpha=1,\ g=1,\ \sigma=\eta,\ u=\eta/\log z\), gives
\[
 \sum_{\substack{h\le z\\ \mu^2(h)=1}}\frac{I(h;\eta)}h
 \gg_\eta \frac{L^{2-\delta_0}}{T^{3/2}} .
\]
The additional lower cutoff on \(P^-(h)\) in Ford's sum only reduces it. Thus the unrestricted-cell left side of (F9) already exceeds a constant times this expression whenever \(z\le N^{1/8}\), even for \(j=0\). Together with (T2) this determines its log-power and leaves a factor \(O(\sqrt T)\) between the bounds. The lower bound uses no information about which cells contain a prime triple. [Ford, §5, equation (5.5)](https://arxiv.org/pdf/math/0401223#page=29)

Ford's \(H(x,y,2y)\) counts integers up to \(x\) that have a divisor in \((y,2y]\). For sufficiently large \(y\le\sqrt{x}\), its order is \(x/[(\log y)^{\delta_0}(\log\log y)^{3/2}]\). The ordinary mean of the **number of occupied dyadic intervals**, \(\tau^+(n)\), has order \((\log x)^{1-\delta_0}(\log\log x)^{-3/2}\). [Ford, Corollaries 2 and 5](https://arxiv.org/pdf/math/0401223#page=7)

Hooley's unsigned \(\Delta(h)\) counts the largest number of divisors in one logarithmic unit interval. Its ordinary mean satisfies \(\sum_{h\le x}\Delta(h)\ll x(\log\log x)^{5/2}\). In (F9) one first takes a supremum in each cell and then **sums** those suprema. The isolated-divisor argument above supplies the lower bound for this last operation. [De la Bretèche–Tenenbaum, Acta Arithmetica 219 (2025)](https://tenenb.perso.math.cnrs.fr/PPP/MeanDeltaUp.pdf)

## 3. Recovering the log-log saving on a prime block

Use the critical dyadic block (F6). Write \(b=sb_0,\ k=tk_0,\ h=st\).
For \(h\le N^{1/8}\), every contributing cell for \(v=\log(D/b_0)\) has \(b_0\asymp B,\ k_0\asymp K'\), where \(BK'=N/h\) and \(B,K'\gg N^{1/3}\). Constants can absorb the fixed support width and the powers of \(\log N\) in the dyadic range. The candidate \(N-hb_0k_0\) stays fixed throughout the \(s\)-sum. The following two details allow \(L\) of order \(U\) at the first cutoff.

**Two sieve depths.** Choose a fixed small \(\epsilon>0\), \(w_1=N^\epsilon\), and \(z\le w_1\). In an interval of scale \(Y\gg N^{1/4}\), the number of \(z\)-rough \(m\) is \(O(Y/L)\). If \(N-a m\) must also be a prime in \([N/4,3N/4]\), the count is
\[
 \ll \frac{Y}{L\,U}\,S(N)S(a).                                                   \tag{T3}
\]
Here one sifts the prime condition to \(w_1\) and roughness to \(z\).
For \(p\le z\) two distinct classes are excluded unless \(p\mid Na\). Each nonempty exceptional case excludes at least one class. For \(z<p\le w_1\) one class is excluded unless \(p\mid a\). A form identically zero mod \(p\) gives an empty sifted set in the required prime range. Comparing to \((1-1/p)^2\) and \(1-1/p\), respectively, costs at most one factor \(S(p)\) per exceptional prime. Mertens yields (T3).

The upper sieve used here has a uniform constant for these changing local conditions. Take divisor cutoff \(R_1=N^{1/32}\) in the Selberg square. If \(g_p=\nu_p/p<1\) is the excluded density, omit zero-density primes. The diagonal denominator is \(\sum_{d\le R_1}\mu^2(d)\prod_{p\mid d}g_p/(1-g_p)\) on the retained sites. Divide by its unrestricted product. The resulting probability law includes each site independently with probability \(g_p\). Its mean \(\log d\) is \(\le2\sum_{p\le w_1}\log p/p\ll\log w_1\). Choose \(\epsilon\) small enough that this is at most \(\tfrac12\log R_1\). Markov retains at least half of the unrestricted product. The optimal square weights have modulus at most one. CRT counting errors are \(O(2^{\omega([d,e])})\), so their sum is \(O(R_1^2(1+\log R_1)^2)\), using \(2^{\omega(d)}\le\tau(d)\). This is negligible for \(Y\gg N^{1/4}\), even after both sieve-density losses. The one-dimensional assertion uses the same upper sieve. [Finite Selberg denominator and weight bound, Track O](../../lean/UnitBoundedRigidity/README.md)

For \(z\)-rough \(a\le O(N)\), \(S(a)\le \exp(O(U/(z\log z)))\). Our smallest \(z\) below tends to infinity faster than every power of \(U\). Count \(b_0\) first and apply (T3) with \(a=hb_0\) to \(k_0\). Including \(\log p\le U\) and \(|f_\ell(b_0)|\le S(b_0)\), the cost of the cell is at most
\[
                 C\,N S(N) S(h)/(hL^2).                                        \tag{T4}
\]
This estimate also holds with an additional factor \(1/d\) if \(d\le N^{1/32}\) is \(z\)-rough and divides one specified rough variable. For \(d\mid b_0\) first count \(b_0/d\). For \(d\mid k_0\) use \(a=hb_0d\) and count \(k_0/d\). The shortened intervals still have scale \(\gg N^{1/4}\).

**Choosing the cutoff by the product.** Fix \(K_0\) large with \(K_0>64\) and \(1/K_0\le\epsilon\). Put
\[
 L_j=U/(K_0 2^j),\quad z_j=e^{L_j},\quad
 J=\lceil\log_2(V^2)\rceil,\quad h_j=(bk)_{\le z_j},
\]
where the subscript retains all powers of primes \(\le z_j\).
Assign \(bk\) to the first \(j\le J\) with \(h_j\le N^{1/8}\). Membership in a layer depends only on \(bk\), so that all divisor reallocations conserve it. If \(h_J>N^{1/8}\), the smooth part of \(b\) or \(k\) exceeds \(N^{1/16}\).
The count in either dyadic interval of scale \(X\) is at most
\[
 C X e^{-U/(16L_J)}
 \prod_{p\le z_J}(1-p^{-1+1/L_J})^{-1}
 \ll X L_J e^{-U/(16L_J)} .
\]
This follows by counting multiples of large smooth divisors. Trivial bounds for the other variable and the weights give \(O_A(N/U^A)\) for every fixed \(A\).

At \(j=0\), combine (T2) at \(\sigma=0\) with (T4). Sum the rapidly decreasing Fourier coefficients in (F8).
For a layer \(j\ge1\) write \(h=h_j\).

* If \(h>N^{1/16}\), insert \(h^{1/L_j}\exp(-U/(16L_j))\) before applying (T2). This costs only its displayed exponential.
* If \(h\le N^{1/16}\), the part of \(b_0k_0\) supported on \(z_j<p\le z_{j-1}\) exceeds \(N^{1/16}\), since \(h_{j-1}>N^{1/8}\). One of the two variables has band part exceeding \(N^{1/32}\). Multiply its band prime factors, with multiplicity, until the product \(d\) first exceeds \(N^{1/64}\). Then \(d\le N^{1/64}z_{j-1}\le N^{1/32}\). Use the divisibility variant of (T4) and sum over all eligible \(d\). Their harmonic mass is
\[
 \le e^{-U/(64L_{j-1})}
 \prod_{z_j<p\le z_{j-1}}(1-p^{-1+1/L_{j-1}})^{-1}
 \ll e^{-U/(64L_{j-1})}.
\]
The product is bounded since \(\log z_{j-1}/\log z_j=2\), and \(p^{1/L_{j-1}}\le e\). There are two choices of the variable containing \(d\).

For every layer \(\log L_j\asymp V\). Beyond the first, the bound is at most
\(C N S(N)S(\ell)^C L_j^{-\delta_0} V^{-1}\exp(-U/(128L_j))\).
The exponential makes the sum over all \(j\) bounded by a constant times the bound at the first scale. This proves the single-block estimate.

In (F5), take \(B_0=Q/U^B\). Below \(2B_0\) use the maximal Bombieri–Vinogradov estimate with \(B\) sufficiently large, as in Track F §2. Above \(B_0\) its smooth progression main term contributes \(O_A(N/U^A)\) per block by Track F §2.3. There are \(O_B(V)\) blocks and \(\ell\ll U^B\). The harmonic coefficient sum, including the exceptional primes in (T2), satisfies
\[
 \sum_{\ell\ll U^B}\frac{\mu^2(\ell)S(\ell)^C}{\varphi(\ell)}
 \le \prod_{p\ll U^B}(1+S(p)^C/(p-1))\ll_B V .
\]
Together these two factors and \(V^{-1}\) give \(V\). The \(O_\epsilon(N^{1/2+\epsilon})\) reduction error is absorbed. This gives the preliminary bound with the factor \(S(N)V\). The next section treats the harmonic cofactor before summing the blocks.

## 4. Summing the cofactor weights and widening the divisor window

Summing the harmonic convolution factor of the cofactor distribution gives a cutoff that is smooth on growing logarithmic intervals.

### 4.1. A scaled version of (T2)

Let \(1\le H\ll_B V\), \(H\ll L\), and \(T'=\log(L/H)\asymp V\) in the layers of §3. In the signed sum for a smooth \(H\)-wide block replace \(\kappa(\log s-v)e^{i\lambda_j(\log s-v)}\) by
\(K_j((\log s-v)/H)\), with \(K_j(t)=\kappa(t)e^{i\lambda_j t}\).
The cell variable \(v\) is still counted in **unit** intervals. Uniformly for \(0\le\sigma\le1/L\), the resulting left side of (T2) is
\[
 \ll (1+|j|)^C S(\ell)^C\, H\, (L/H)^{2-\delta_0}/T'.                         \tag{T6}
\]
More generally a second parameter \(p/N\) may occur in a compactly supported normalized bump. Uniform bounds on sufficiently many derivatives in its first variable give (T6) by the Fourier-series localization (F8) on the normalized coordinate.

To prove this, factor \(h=a d'\) at \(Y=e^H\), with all prime factors of \(a\) at most \(Y\) and all those of \(d'\) above \(Y\). In the coordinate \(t=v/H\), the small primes replace the kernel by
\[
 K_{a,j}(t)=\sum_{c\mid a} f_\ell(c)K_j(t+\log c/H).
\]
For any fixed derivative order \(m\), put
\(\|K\|_m=\max_{0\le r\le m}\sup_t(1+t^2)|K^{(r)}(t)|\). Then
\[
 \sum_{P^+(a)\le Y}\frac{S(a)}{a^{1-\sigma}}\|K_{a,j}\|_m
       \ll_m (1+|j|)^{C_m}S(\ell)^{C_m}.                                      \tag{T7}
\]
Indeed the Fourier multiplier is \(D_a(\xi)=\prod_{p\mid a}(1+f_\ell(p)e^{\pm i\xi\log p/H})\). At an unmarked prime \(p\nmid\ell\),
\[
 |1+f_\ell(p)e^{i\xi\log p/H}|
 \ll p^{-1}+\min(2,|\xi|\log p/H).
\]
Splitting at \(\log p=H/(1+|\xi|)\) bounds the sum with weights \(a_p\ll1/p\) by \(O(1+\log(2+|\xi|))\). Use the first prime logarithmic moment below that point and Mertens above. For \(p\mid\ell\) add \(O(\log S(\ell))\). This bounds the harmonic sum of \(|D_a|\) by an Euler product polynomial in \(2+|\xi|\) and \(S(\ell)\). Differentiating \(D_a\) once or twice marks at most two prime sites. Each marked site costs a factor with prime sum \(O(\sum_{p\le Y}(\log p/H)^i/p)=O(1)\) for \(i=1,2\). The unrestricted unmarked Euler product bounds the remaining sites. Fourier inversion, with zero or two integrations by parts in frequency, proves (T7) because the derivatives of \(\xi^r\widehat\kappa(\xi-\lambda_j)\) have arbitrarily fast decay away from \(\lambda_j\). This argument takes the absolute value *after* summing the small-prime divisor signs.

For \(e^H<p\le e^L\), the proof of (T2) works in the normalized coordinate with \(L\) replaced by \(L/H\) and \(T\) by \(T'\). Indeed the harmonic prime sum is \(T'+O(1)\) and the marked logarithmic moment is \(O(L/H)\). In Ford's integral argument the prime interval now begins at \(\sum_{e^H<r<p}a_r=\log(\log p/H)+O(1)\), uniformly in \(p,H,\sigma\). Consequently \(\log p/H\ll e^s\) on that interval and its simplex has parameter \(m=AT'+O(1)\). Grouping the largest prime sites counts occupied normalized cells with the same constants. The cosine sum on this range at frequency \(\xi/H\) is bounded below by \(-C\log(2+|\xi|)\), uniformly also at \(\xi=0\). Up to \(\log p=H(2+|\xi|)^2\) this follows from Mertens. On the remaining interval partial summation with PNT gives a bounded error, and the cosine integral has a uniform constant lower bound as in (F12). Thus the two geometric tails and the far tail from §2 apply.

For a general \(K_{a,j}\), use a smooth unit partition \(\sum_m\psi(t-m)=1\). For each translated piece the required compact-kernel derivative bounds are at most \(C\|K_{a,j}\|_{m_0}/(1+m^2)\), with a fixed sufficiently large \(m_0\), by the product rule. Translation does not affect the number of cells or the size of the Fourier estimates on that piece. Sum over \(m\), then apply (T7). Returning to the original unit cells costs \(O(H)\) per normalized cell, including the two boundary cells. This proves (T6).

### 4.2. Exact harmonic convolution in (F5)

Choose a smooth cutoff for the critical \(b\)-sum. In the variable \(\log(Q/b)\) it is one below \(BV\) and zero above \(2BV\), with derivatives of order \(i\) bounded by \(C_i V^{-i}\). The complementary portion has \(b\le Q/U^B\) and bounded variation for each progression weight. Maximal Bombieri–Vinogradov therefore treats it as in §3. The critical progression center can still be subtracted using Track F §2.3 on ordinary dyadic blocks with arbitrary log savings. It suffices to handle the critical **prime** sum.

Expand \(\mathbf1_{(b,\ell)=1}=\sum_{d\mid(b,\ell)}\mu(d)\), then put \(b=d b'\), \(\ell=d c\). Squarefreeness imposes \((b',d)=(c,d)=1\). This leaves independent sums over \(b'\) and \(c\). The coefficient becomes
\[
 \frac{\mu^2(d) S(d)}{\varphi(d)}\, f_d(b')\,w_d(c),\qquad
 w_d(c)=\frac{\mu^2(c)}{\varphi(c)}\mathbf1_{(c,d)=1}.
\]
Write \(w_d=(m\mapsto1/m)*h_d\). For \(p\nmid d\), \(h_d(p)=1/[p(p-1)]\), \(h_d(p^2)=-1/[p(p-1)]\). For \(p\mid d\) the only nonzero positive-power value is \(h_d(p)=-1/p\). These formulas follow by multiplying the local series of \(w_d\) by \(1-X/p\). In particular \(\sum_e|h_d(e)|\ll S(d)\), uniformly. At fixed \(d,e,b'\), summing \(m\) gives the weight
\[
 \mathcal K(x,y)=\sum_{m\ge1}g_{me^{-x}}(y)/m,\qquad
 x=\log(Q/(d^2 b'e)),\qquad y=(N-d b' k)/N .
\]
It vanishes for \(x\le0\). For \(x\ge1\), \(\mathcal K=g_0(y)x+C(y)+O_A(e^{-Ax})\), and its first derivative is \(g_0(y)+O_A(e^{-Ax})\). Each higher fixed derivative is \(O_A(e^{-Ax})\). Indeed \(\partial_x\mathcal K=-e^{-x}\sum_{m\ge1}g'_{me^{-x}}(y)\) with prime denoting the derivative in the positive scale argument. The summand function is smooth and compactly supported on the half-line, flat at both endpoints by Track F §1. Poisson summation gives the integral \(-\int_0^\infty g'_t(y)\,dt=g_0(y)\) and arbitrary powers of the mesh as error. The same argument applies after scale differentiation, or by differentiating the rapidly decaying Fourier tails. Integrating the first derivative gives the asserted constant and remainder. All estimates are uniform in \(y\).

### 4.3. Assembling (T1)

The support implies \(d,e\le U^{2B}\) and \(0\le x\le2BV\).
Use one smooth interval near \(x=0\), and a smooth partition \(x\asymp H\) for dyadic \(1\le H\ll_B V\), with bounded overlap. At each scale the normalized sup norm and every fixed derivative in \(x/H\) of the weight (including the partition and critical cutoff) are \(O_B(H)\). The wide transition for the lower \(b\)-cutoff is essential for this bound. The derivative estimates just proved apply wherever \(x\asymp H\). On the first compact interval use bounded-order derivatives directly. The Fourier coefficient bounds in (F8) therefore cost \(O(H)\).

Apply §3 to the variables \(b',k\) and candidate \(p=N-d b' k\). Both variables still have size \(N^{1/2+o(1)}\). At each adaptive cutoff use \(h=(b'k)_{\le z_j}\). The reallocation preserves the layer. In an original unit cell the two rough lengths have product \(N/(dh)\). The leading coefficient in (T3) has an additional factor \(d\). Thus (T4) holds with \(N S(N)S(d)/d\) in place of \(N S(N)\). For a band divisor on either rough variable the same \(1/d_{\rm band}\) saving applies. On a wide window, apply the sieve to the original unit cells that contain a contributing triple. Their rough lengths satisfy the size conditions in §3. After the sieve bound, summing the nonnegative suprema over every cell permits the use of (T6). The discarded final smooth tail can be estimated by splitting the enlarged \(b'\)-range into \(O_B(V)\) dyadic intervals, each with product of the two lengths \(O(N/d)\). The arbitrary log saving absorbs these costs.

Multiply this cell bound by (T6), by the \(O(H)\) weight norm, and sum over the adaptive layers. Since \(\log(L_j/H)\asymp V\), the bound at fixed \(d,e,H\), before the outer coefficients, is
\[
 \ll (N/d) S(N) S(d)^C\, U^{-\delta_0}V^{-1}\,H^{\delta_0}.
\]
Here \(H^2(L_j/H)^{2-\delta_0}/L_j^2=L_j^{-\delta_0}H^{\delta_0}\). The exponential tails from §3 sum uniformly. The dyadic \(H\)-sum is \(O_B(V^{\delta_0})\) because \(\delta_0>0\). Finally \(\sum_e|h_d(e)|\ll S(d)\) and
\[
 \sum_{d\ge1}\frac{\mu^2(d) S(d)^{C+2}}{d\varphi(d)}<\infty
\]
by the Euler product. This proves (T1) with its displayed negative power of \(V\) relative to \(S(N)\). Prime powers and the other projection corrections retain the error term of (F5). The improvement comes from the explicit smooth weight and the cofactor coefficients.

## 5. What the rough Möbius sign tests

Fixing \(p=N-hb_0k_0\) and \(h\) leaves a divisor sum on \(M'=(N-p)/h\) with a moving window for \(b_0\). GRH for character sums in an interval gives no divisor-sum estimate on this fixed integer by direct substitution. Alternatively, prior to fixing \(p\), the summand is
\[
 f_\ell(b_0)\,\mathbf1_{P^-(k_0)>z}\theta(N-hb_0k_0)
       \sum_{s\mid h} f_\ell(s) W(\log(sb_0/D), (N-hb_0k_0)/N).
\]
The sign of \(b_0\) is present at this point. It disappears in (T4).

**A one-variable control.** At the original \(L=U/V^2\), for \(X\in[N^{1/3},N]\),
\[
 \sum_{b\le X,\ P^-(b)>z} f_\ell(b) \ll_A X U^{-A}\qquad(\ell\ll U^B).
\]
In fact \(\ell\)'s primes are then below \(z\). Write the coefficient as \(\mu*g\).
For \(p\le z\), \(g(p^i)=1\) for \(i\ge1\). For \(p>z\), \(g(p^i)=1-p/(p-1)\).
Thus \(\sum |g(d)|d^{-1+1/L}\ll L\), by the same Mertens calculation and absolute convergence on the large primes. In the convolution the part \(d>\sqrt X\) costs \(O(XL e^{-(\log X)/(2L)})\). For smaller \(d\) apply the usual Möbius PNT of arbitrary log-saving strength to \(\sum_{m\le X/d}\mu(m)\). Smooth partial summation gives the same control on a dyadic window. This proves cancellation of the rough coefficient in isolation even without RH. The factor \(\theta(N-hb_0k_0)\) is an additional, correlated test.

**Dirichlet characters.** For \((b,N)=1\) expand the progression error in characters modulo \(b\). The individual GRH estimate for a smoothed prime sum, of size \(O(\sqrt N\log^2(2bN))\), survives the average over the \(\varphi(b)\) characters with normalization \(1/\varphi(b)\). Summing this bound over \(b\asymp\sqrt N\) costs \(O(N\log^2 N)\), even before aggregating dyadic blocks. Applying the multiplicative large sieve directly to the primitive-conductor coefficients gives \(O(N\sqrt U)\) on the top block, as calculated after (F5). Neither bound yields a sign-sensitive bilinear estimate. The cited large-modulus estimates impose prescribed divisor sizes or well-factorable weights. Applying them to the full \(\mu(b)S(b)\) sum in (F5) would require another decomposition. [Maynard, Theorems 1.1–1.2](https://arxiv.org/pdf/2006.08250#page=3) · [Lichtman, large moduli and Goldbach](https://arxiv.org/abs/2309.08522)

**A transfer bound for the Track D model.** Write \(\mathcal M_N(F)\) for the centered right side of (F5) with prime weight \(F\) and the original progression center. If a perturbation \(\Delta\) satisfies Track D (16), then
\[
 |\mathcal M_N(\theta+\Delta)-\mathcal M_N(\theta)|
          \ll_w N^{3/4}\log^{3/2}(2N).                                          \tag{T5}
\]
Indeed the \(g_x\) have uniformly bounded variation. For each \(b\), partial summation costs \(O_w((\sqrt{N/b}+1)\log^{3/2}(2N))\). Drop absolute coefficient signs and use \(\sum_{b\le Y}S(b)\ll Y\) and \(\sum_{b\le Y}S(b)/\sqrt b\ll\sqrt Y\). The first estimate follows by expanding \(S(b)=\sum_{d\mid b}\mu^2(d)/\varphi(d)\), the second by partial summation. Finally \(\sum_{\ell\ge1}1/(\sqrt\ell\varphi(\ell))<\infty\) by Euler products. Every compensation satisfying (16) therefore preserves the mixed observable up to a power saving. The quadratic Goldbach observable in Track D can change on order \(N\). This comparison does **not** impose (16) on arbitrary weights passing only the individual GRH-scale tests. [Track D, Theorem 6 and equations (16)–(17)](../zero_explicit_bridge/THEOREMS.md)

For the independent sign choices themselves, the deterministic coefficient of each \(\Delta(n)\) in the linear observable is \(O_\epsilon(N^\epsilon)\) on the support, by the divisor bound before (F5). Each two-point orbit contributes one independent centered sign with coefficient \(O_\epsilon(N^\epsilon)\), including its endpoint logarithms after adjusting \(\epsilon\). The fixed midpoint costs \(O_\epsilon(N^\epsilon)\). Hoeffding gives a change \(O_\epsilon(N^{1/2+\epsilon})\) with probability \(1-O_{A,\epsilon}(N^{-A})\) for each fixed \(A\). Neither this typical estimate nor (T5) constructs a counterexample to a better log exponent. Whether an alternative model satisfying just GRH-scale character tests can force such an obstruction remains unresolved.

## 6. An averaged GRH bound for varying even targets

Put \(Z(N)=\sum_{q\le\sqrt N} Z_1(q)\), \(U_X=\log X\), and
\(\|G\|_{2,X}=(X^{-1}\sum_{X<N\le2X,\ 2\mid N}|G(N)|^2)^{1/2}\).
Then
\[
 \|Z\|_{2,X}\ll_A X U_X^{-A}\quad(A>0),\qquad
 \|Z\|_{2,X}\ll X^{3/4}U_X^2 \quad\text{under Dirichlet GRH}.                 \tag{T8}
\]
In particular under GRH at most \(O_\gamma(X^{1/2}U_X^{4+2\gamma})\) even targets in this interval can have \(|Z(N)|>N/(\log N)^\gamma\), for any fixed \(\gamma>0\).

For \(b\le Y=\sqrt{2X}\) and \((a,b)=1\), put \(D_b(t,a)=\theta(t;b,a)-t/\varphi(b)\), with \(\theta(t;b,a)=\sum_{p\le t,\ p\equiv a\bmod b}\log p\). For \(N\sim X\) with \((N,b)>1\), the prime sum on the support vanishes because its primes exceed \(b\). For the other targets integrate \(D_b(t,N\bmod b)\) against the derivative of \(g_{b\ell/\sqrt N}(t/N)\). This derivative is uniformly \(O(1/X)\), with support in \(I=[X/4,2X]\). Cauchy's inequality in \(t\) and the bound \(O(X/b)\) for the number of targets in each residue class give
\[
 \big\|\mathbf1_{b\ell\le\sqrt N} E_b(g_{b\ell/\sqrt N})\big\|_{2,X}^2
 \ll \frac1{bX}\int_I\sum_{a\bmod b}^{*}|D_b(t,a)|^2\,dt .                    \tag{T9}
\]
This estimate allows \(g\), its scale, and the upper cutoff to change with \(N\). The normalization \(c_Q^*\) is uniformly bounded. In (F5) the total absolute outer weight at \(b\) is bounded by \(S(b)\sum_{\ell\le Y/b}\mu^2(\ell)/\varphi(\ell)\).

Under GRH the character estimate for \(\theta(t,\chi)-\mathbf1_{\chi=\chi_0}t\) is \(O(\sqrt X\,U_X^2)\) on \(I\), including imprimitive characters and prime-power removal. Parseval on the reduced residue classes gives \(\sum_a^* |D_b(t,a)|^2\ll X U_X^4\) for each \(b\). Thus the norm in (T9) is \(O(\sqrt{X/b}\,U_X^2)\). Minkowski in (F5) now suffices, since
\[
 \sum_{\ell\le Y}\frac{\mu^2(\ell)}{\varphi(\ell)}
       \sum_{b\le Y/\ell}\frac{S(b)}{\sqrt b}
 \ll \sqrt Y\sum_{\ell\ge1}\frac{\mu^2(\ell)}{\sqrt\ell\,\varphi(\ell)}
 \ll \sqrt Y.
\]
The pointwise reduction error \(O_\epsilon(X^{1/2+\epsilon})\) is absorbed by choosing \(\epsilon<1/4\). Chebyshev's inequality gives the count of exceptional targets.

Unconditionally, for each fixed \(E>0\) the Barban–Davenport–Halberstam theorem gives \(\sum_{b\le Y}\sum_a^* |D_b(t,a)|^2\ll_E X^2 U_X^{-E}\) uniformly on \(I\). Indeed one can enlarge the nonnegative sum to \(b\le t/(\log t)^{E+2}\) and apply the classical estimate there. Apply Cauchy's inequality to the \(b\)-sum after Minkowski and (T9). Its coefficient norm is bounded by
\[
 \left(\sum_{b\le Y}\frac{S(b)^2}{b}
 \left(\sum_{\ell\le Y/b}\frac{\mu^2(\ell)}{\varphi(\ell)}\right)^2\right)^{1/2}
 \ll U_X^{3/2}\log U_X,
\]
using \(S(b)\ll\log U_X\) and the harmonic bound for the inner sum. The integrated variance contributes \(O_E(XU_X^{-E/2})\). Choosing \(E\) proves the first assertion in (T8). The calculation uses the same prime sequence for all targets. A model that chooses a different perturbation for each \(N\) need not satisfy this averaged conclusion. [Hooley, *The distribution of sequences in arithmetic progressions*, Theorem 2 and (5), p. 360](https://www.mathunion.org/fileadmin/ICM/Proceedings/ICM1974.1/ICM1974.1.ocr.pdf)

## 7. Finite checks and kernel scope

The Python program recomputes the actual pole–zero pairing, including its prime-power projection and trivial term. It independently sums the centered \(\theta\) projection by \(q\) and by \((b,\ell)\). At \(N=512,4096,32768\) the largest discrepancy between the two centered forms is below \(1.5\cdot10^{-11}\). Doubling the Fourier bandwidth from 384 to 768 changes either reported quantity by less than \(5.5\cdot10^{-8}\). The differences between the actual \(Z_1\) sum and the centered \(\theta\) sum are retained in the data. Three finite targets give no exponent estimate. [Experiment](z1_ford_lab.py) · [Machine-readable results](results.json)

The rough-factor experiment uses its own stated smooth critical block with \(\ell=1\). At \(N=32768\), retaining all signs gives \(105.8869\). Replacing only the rough sign by its absolute value gives \(452.9798\). Taking absolute values after (F7) gives \(2256.6693\). The experiment checks 2,400 exact rational reallocation identities, including \(b=6,k=2,z=2\) with \(s=t=2,b_0=3\). For a tent-shaped localization it evaluates every breakpoint and integer endpoint to test the isolated-divisor lower bound. For every smooth \(h\le10^4\) at the four specified cutoffs it counts occupied cells and verifies the upper bound obtained by grouping the largest prime sites. It also compares 5,793 coefficients in the harmonic convolution of §4.2 against the original coprimality-restricted coefficients using exact fractions. The proof of (T2) uses smooth localization. [Results](results.json)

To reproduce the JSON from this directory with Python 3 and NumPy, run

```sh
OPENBLAS_NUM_THREADS=1 python3 z1_ford_lab.py
```

The dyadic experiment also computes \(Z(N)\) for every even target in \(128<N\le512\). Each interval records both normalizations of the root mean square, the maximum, and the change when the Fourier bandwidth doubles. [Dyadic data](results.json)

The Lean package certifies the finite algebra, the numerical bracket and the global saddle. The sieve, Fourier, and prime-distribution estimates in (T1)–(T9) have mathematical proofs in this report. [Lean package and verification commands](../../lean/MixedTermFordGRH/README.md)
