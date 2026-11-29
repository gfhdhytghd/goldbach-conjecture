# A dyadic RMS estimate with a cutoff that varies with the target

Assume Dirichlet GRH. Write \(E_t(n)=((\Lambda-\Lambda_t)*(\Lambda-\Lambda_t))(n)\) for the ordered, positive-index convolution. Let \(Y=\lfloor2X\rfloor\), \(Q=\lfloor\sqrt Y\rfloor\). Suppose that the cutoffs for \(X<n\le2X\) belong to \([T_0,T_1]\), where \(Y^{1/4}\ll T_0\le T_1\le Q/2\) and \(T_1/T_0\ll1\). Then, for each \(\epsilon>0\),
\[
 \sum_{X<n\le2X}|E_{R(n)}(n)|^2\ll_\epsilon X^{5/2+\epsilon}.       \tag{1}
\]
The implied constant also depends on the constants in the cutoff conditions. Both \(R(n)=\sqrt n/(\log n)^B\), for fixed \(B>0\), and \(R(n)=n^{1/2-\delta}\), for fixed \(0<\delta<1/4\), meet them for sufficiently large \(X\). In particular the lab's second radius has \(\delta=1/20\). The raw RMS on the even targets is \(O_\epsilon(X^{3/4+\epsilon})\). The RMS after division by \(n\mathfrak S(n)\) is \(O_\epsilon(X^{-1/4+\epsilon})\), since \(\mathfrak S(n)\ge2C_2\) on even inputs. A fixed positive threshold for the absolute normalized residual can therefore be exceeded at \(O_\epsilon(X^{1/2+\epsilon})\) inputs per dyadic interval. This allows exceptional individual targets.

## Prime and divisor sums near a rational

Use \(e(x)=e^{2\pi i x}\), Lebesgue measure of total mass one on the circle, and \(I(\beta)=\int_0^Y e(u\beta)\,du\). Select measurably for each \(\alpha\) a reduced \(a/q\) with \(q\le Q,\ |\beta|=|\alpha-a/q|\le1/(qQ)\) on the circle. Dirichlet approximation gives such a choice. Fix it independently of the sieve radius.

Let \(P(\alpha)=\sum_{n\le Y}\Lambda(n)e(n\alpha)\), with positive indices. The GRH lemma in §7 of Vaughan's paper gives
\[
 P(\alpha)-c_qI(\beta)
 \ll \sqrt{qY}\log^2(2qY)+\sqrt q\,Y|\beta|^{1/2}\log(2qY)
 \ll Y^{3/4}\log^2(2Y),\qquad c_q=\mu(q)/\varphi(q).
\]
Here \(|\beta|\ll\log^{-2}(2qY)\) as required. The geometric sum through \(Y\) and \(I(\beta)\) differ by \(O(1)\) in this range. Parseval bounds \(\int|P|^2\le Y\log^2Y\). Integrating \(|c_q I|^2\) over the selected arcs gives at most \(Y\sum_{q\le Q}\varphi(q)|c_q|^2\ll_\epsilon Y^{1+\epsilon}\), by Plancherel on the real line. Consequently, multiplying the squared supremum bound by the second moment,
\[
                   \int_0^1|P-c_qI|^4\ll_\epsilon Y^{5/2+\epsilon}.       \tag{2}
\]
[Vaughan, §7, GRH lemma for the prime exponential sum](https://personal.science.psu.edu/rcv4/personal/Publications/vrprapg.pdf)

For fixed \(t\in[T_0,T_1]\) define
\[
 G_t=\sum_{n\le Y}\Lambda_t(n)e(n\alpha),\qquad
 B_t=\sum_{n\le Y}\left(\sum_{d\mid n,\,d\le t}\mu(d)\right)e(n\alpha).
\]
In either sum let \(b_d=\mu(d)\log(t/d)\) or \(b_d=\mu(d)\), respectively. Summing over the multiples of each \(d\) gives
\[
 \sum_{d\le t}b_d\sum_{k\le Y/d}e(kd\alpha)
    = A_t(q) I(\beta)+O\big((t+q)\log^2(2Y)\big),\qquad
 A_t(q)=\sum_{q\mid d,\,d\le t}b_d/d .                                  \tag{3}
\]
Indeed \(d|\beta|\le1/(2q)\). For \(q\mid d\), the inner geometric sum is \(I(\beta)/d+O(1)\), uniformly also at \(\beta=0\). This follows by comparison with its integral, since \(|d\beta|\le1/2\). For \(q\nmid d\), the distance of \(d\alpha\) to the nearest integer is at least half that of \(da/q\). Within each block of \(q\) consecutive \(d\)'s the reciprocal distances for the latter nonzero residues sum to \(O(q\log(2q))\). There are at most \(1+t/q\) blocks, and \(|b_d|\le1+\log t\).

For the first sum in (3) put \(c=c_q\); for the second put \(c=0\). Uniformly on these arcs,
\[
                           |A_t(q)-c|\ll_\epsilon
                                  \frac{Y^\epsilon}{\sqrt{qt}}.             \tag{4}
\]
For a nonsquarefree \(q\) both sides being compared on the left vanish. For squarefree \(q\), write \(d=qm\) with \((m,q)=1\); \(A_t(q)\) is \(\mu(q)/q\) times the coprime version of \(U(t/q)\) or \(V(t/q)\) from §3 of [the pointwise derivation](THEOREMS.md). To see uniformity in \(q\), the coprime series factors as
\[
 \zeta(1+s)^{-1}\prod_{p\mid q}(1-p^{-1-s})^{-1}.
\]
The second factor has nonnegative coefficients \(b_q(j)\) with total \(q/\varphi(q)\) and \(\sum_j b_q(j)j^\sigma\ll_{\sigma,\epsilon}q^\epsilon\) for \(0<\sigma<1/2\). This follows by bounding each Euler factor at \(-\sigma\), as in (6) of the pointwise derivation. Convolving \(U(y/j)-1\), respectively \(V(y/j)\), with those coefficients gives errors \(O_{\sigma,\epsilon}(q^\epsilon y^{-\sigma})\) for every \(y>0\). This includes \(y<1\), where both finite coprime sums vanish. Take \(\sigma\) sufficiently close to \(1/2\), \(y=t/q\), and absorb the small remaining powers into \(Y^\epsilon\). The RH bound for \(U,V\) follows from the Mertens estimate. [Maier–Montgomery, §1](https://doi.org/10.1112/blms/bdn119)

Since \(|I(\beta)|\le\min(Y,1/(\pi|\beta|))\), its fourth power integrates to \(O(Y^3)\) on the line. Sum (4) to the fourth power over the arcs, extending each integral to the whole line:
\[
       \int_0^1 |(A_t(q)-c)I|^4
       \ll_\epsilon Y^{3+\epsilon}t^{-2}
                        \sum_{q\le Q}\frac{\varphi(q)}{q^2}
       \ll_\epsilon Y^{3+\epsilon}t^{-2}.                                  \tag{5}
\]
Logarithms are absorbed by decreasing the intermediate epsilon. The uniform remainder in (3) contributes \(O(Y^2\log^8(2Y))\) to the fourth moment. Combining (2), (3) and (5), and using \(t\gg Y^{1/4}\), gives
\[
                 \|P-G_t\|_4^4+\|B_t\|_4^4\ll_\epsilon Y^{5/2+\epsilon}     \tag{6}
\]
uniformly throughout the cutoff interval.

## Passing to the moving cutoff

For \(n\le Y\), \(E_t(n)\) is exactly Fourier coefficient \(n\) of \((P-G_t)^2\). With respect to \(\log t\), \(G_t\) is continuous and piecewise linear. At a divisor entering the sum the logarithmic weight starts at zero. Its derivative almost everywhere is \(B_t\). Hence \(dE_t(n)/d\log t\) is coefficient \(n\) of \(-2(P-G_t)B_t\) almost everywhere. Parseval and Hölder bound the \(\ell^2\) norms of the coefficient vectors of both polynomials by \(O_\epsilon(Y^{5/4+\epsilon})\), using (6).

Start each target at \(T_0\) and integrate its derivative to \(R(n)\). Equivalently integrate to \(T_1\) after multiplying each coordinate by \(1_{t\le R(n)}\). This coordinate projection has \(\ell^2\) operator norm at most one. Minkowski's integral inequality therefore bounds the moving vector by \(O_\epsilon((1+\log(T_1/T_0))Y^{5/4+\epsilon})\) in \(\ell^2\). Squaring and rescaling epsilon proves (1). This last step is necessary because different Fourier coefficients in the experiment use different cutoffs.
