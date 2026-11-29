# Track N — the critical half-window exponent

Put \(C(a)=C^-(1/2,a,1/2-a)\) and \(a_*=\sup\{a<1/2:C(a)>0\}\). Both endpoint certificates apply to the **continuous** Ford–Maynard factor simplices. Positivity for the shifted-prime Goldbach sequence is conditional on the full Type I, Type II, growth and comparison hypotheses. The zero endpoint gives comparison sequences with vanishing limiting prime coefficient. [Ford–Maynard, §§4, 6–7](https://arxiv.org/html/2407.14368v1) · [Track I, §2](../wave2_harman_lp_duality/THEOREMS.md)

**Theorem.** The critical exponent satisfies
\[
 \boxed{\frac{119}{262}\ \le a_*\le\ \frac{58}{127}},\qquad
 \frac{83}{33274}\approx 0.00249444\quad\text{(interval width)}.
\]
Larger \(a\) gives a smaller Type II window, so \(C(a)\) is nonincreasing. The previous width was \(0.0331\). The two new certificates reduce it by more than \(92.4\%\). The exact transition inside this interval remains open.

| Endpoint or restricted construction | Certified result |
|---|---|
| Optimized dual at \(\frac{119}{262}\) | \(C(a)\ge \frac{97678761040969493}{50000048500000000000}>0.00195357\) |
| Three-, five- and seven-factor seeds at \(\frac{6}{13}\) | Prime mass before final scaling \(\le -0.005320<0\), hence \(C(a)=0\) |
| Including four-factor donors at \(\frac{58}{127}\) | Prime mass before final scaling \(\le -0.003434<0\), hence \(C(a)=0\) |

Dropping every seven-factor seed from the restricted construction leaves a pre-clipping prime mass \(\le -0.005317<0\). Thus the three- and five-factor layers alone prove the restricted endpoint. Dropping that layer at the sharper endpoint also works, with upper bound \(-0.003433\). The checker uses only seven-factor withdrawals in the marginal capacity tests, so deleting the layer relaxes them.

The positive witness uses 5,728 nonzero bin values and includes every dimension from 2 to 10. At the zero endpoint, 21,601 five-factor slices and 1,089 seven-factor slices carry mass. The four-factor semiprime withdrawal is at most \(0.446059\) of its local reference. All paired and tripled marks satisfy their pointwise capacity constraints. [Exact witnesses and per-dimension bounds](results.json)

## 1. Positive endpoint

Call a split *blind* if every proper subsum avoids \([a,1-a]\). Write \(e=1-2a\). Equation (4.3) preserves \(C(a)\) when the width is changed to \(\omega\in[1/2-a,e)\). For a blind subvector \(S\) of total weight \(<a\), add compatible coordinates smaller than \(\omega\) one at a time. The first crossing of \(a\) would hit \([a,a+\omega]\). Thus \(|S|+\psi(S)\le a<1/2\). This holds also for the empty vector. Restrict the prices below to the subvector set \(\mathcal Z\), with every selected coordinate at least \(\omega\). [Ford–Maynard, (4.3), (7.1), Theorem 7.3 and Lemma 7.6](https://arxiv.org/html/2407.14368v1#S7)

For bin denominator \(B\), index \(x\) by \(\lfloor Bx\rfloor\). For each sorted tuple of bin indices the witness gives a deficit \(z(S)\ge0\), with default zero. Put \(q(\varnothing)=1\), \(q(S)=-z(S)\) otherwise. On visible \(T\) of total weight \(<a\), set
\[
 G(T)=\sum_{S\subseteq T}(-1)^{\ell(T)-\ell(S)}q(S).
\]
Here \(\ell\) counts positions. Elsewhere set \(G=0\). In particular \(G(x)=-1-z(x)\) and \(G(x,y)=1+z(x)+z(y)-z(x,y)\). Larger tuples have independent variables as well. On a tuple with a coordinate larger than \(1-a\), the convolution \(\mathbf1\star G\) equals \(q\) of the small remainder. With all coordinates small, expand the same sum over every small subvector. Both expressions are affine in the deficits.

The search maximizes the certified box objective subject to the pointwise minorant rows and \(0\le z\le8\) on its finite set of variables. HiGHS proposes the prices. The certificate uses only row feasibility and the resulting objective. If rounding incurs excess at most \(\delta\), mix with weight \(\delta/(1+\delta)\) of the price with \(G(\varnothing)=1,\ G(x)=-2\) and zero higher prices. Its convolution on every blind composite is at most \(-1\). Replay evaluates the final prices in rational arithmetic.

**Mesh boundaries and the rough cutoff.** Write \(w\) for the certified lower coordinate cutoff. If \(w=e\), apply the theorem with \(\omega=e-\epsilon\). On configurations with all coordinates at least \(e\), use the table. For a small singleton on any integration-mesh boundary or in \([\omega,e)\), use \(-K\), and set all higher prices containing that singleton to zero. Choose \(K>1+2^{\lfloor2/e\rfloor}\max |G|\), uniformly for \(0<\epsilon<e/2\). A composite containing such a singleton satisfies the pointwise minorant. The mesh hyperplanes have zero section measure. Each strip of width \(\epsilon\) has volume \(O(\epsilon)\), with bounded density and dimension, so let \(\epsilon\downarrow0\). If \(w<e\), use \(\omega=w\) directly and use the same rule only on mesh boundaries. A boundary value of the giant alone leaves its small remainder unchanged. All these prices are piecewise constant on finitely many polytopes, including lower-dimensional ones.

**Box certificate.** In dimension \(k\), let \(j_i=\lfloor M t_i\rfloor,\ u_i=M t_i-j_i,\ r=M-\sum j_i\). Interior boxes have \(1\le r<k\). For a subset of \(h\) coordinates with left numerator \(v\), its actual numerator lies in
\[
 [v+\max(0,r-k+h),\ v+\min(h,r)] .
\]
Discard a box if any such interval lies in the forbidden band. A subset of a blind point is small exactly when \(v<Ma\). In fact \(h\le\min(k,\lfloor(\lceil Ma\rceil-1)/\lfloor Mw\rfloor\rfloor)\le M(1-2a)\) for such a subset, as checked by the program. Thus its right endpoint is below \(M(1-a)\). The convolution is constant on the blind portion of the box. Every \(k\) through \(\lfloor1/w\rfloor\) enters the proof.

A giant in a coagulation of a fundamental seed splits into two or three small fragments. To see this, repeatedly merge two of its fragments of combined size \(<1/2\). All surviving fragments remain \(<a\). At termination every pair has sum \(>1-a\), excluding four surviving fragments. Each individual fragment plus any subset of the other, small coordinates must avoid the band. If that subset has numerator interval \([l,h]\), exclude fragment numerators in \([Ma-l,M(1-a)-h]\). For the remaining outer union \(D\subset[0,Ma]\), the giant interval must meet \(D+D\) or \(D+D+D\). This test safely discards additional boxes.

Let \(B_k\) denote the density of the sum of \(k\) independent uniforms on \([0,1]\). The unit-cube section volume in the eliminated-coordinate convention is \(B_k(r)\), the Eulerian slice formula from Track I. For each small \(h\)-subset the clipped volume is at most
\[
 \int_0^{Ma-v} B_h(t)B_{k-h}(r-t)\,dt .
\]
For each cardinality take the largest available \(v<Ma\), then take the minimum with the full volume. On each knot interval the integrand has degree at most \(k-2\). Rational Lagrange interpolation at \(k-1\) interior nodes integrates it exactly, including the case of \(B_1\).

The minimum of \(\prod(j_i+u_i)\) occurs at a vertex by log-concavity. At a minimizing vertex the \(r\) largest \(j_i\)'s receive the unit increments. Multiply the upper section volume by \(M\) and divide by this minimum product and by the factorials of repeated bin counts. The factor \(M\) combines the density with the section Jacobian.

For a full-slice bound in dimensions 2–4, sharpen this Darboux estimate. The reciprocal product \(d(u)=1/\prod(j_i+u_i)\) is log-convex and therefore convex. Write \(u\) as a convex combination of the slice vertices. Apply Jensen's inequality after permuting its coordinates and average over all permutations. Every vertex has the same permutation orbit, so the orbit average of \(d(u)\) is at most the mean of \(d(v)\) over the vertices. The slice measure is permutation invariant. The vertex mean has numerator \([X^r]\prod_i((j_i+1)+j_i X)\) and denominator \(\binom{k}{r}\prod_i j_i(j_i+1)\). All mass estimates round upward. Multiply them by the nonnegative deficit \(-(\mathbf1\star G)\), and sum to obtain \(U_k\). Theorem 7.3 gives \(C(a)\ge1-\sum_k U_k\). The complete prices, meshes and dimensionwise charges are in [results.json](results.json).

A finer verification of a trial price at \(249/548\) gave a negative lower bound. A separate \(B=330\) search at \(5/11\) was stopped after 25 minutes without a rational witness. Positivity at these interior points remains unresolved by these experiments.

## 2. Zero endpoint

The reference on the sorted \(k\)-simplex is \(d\nu_k=dt_1\cdots dt_{k-1}/\prod t_i\), with unit prime atom. In a blind seed of sign \(s=\pm1\), let \(\mathcal D\) be the downward-closed family of small labelled subsets, including the empty subset. For each \(U\in\mathcal D\), the signed mass added at \((t_U,1-\sum_U t_i)\) is
\[
 c_U=-s\sum_{V\in\mathcal D,\ U\subseteq V}(-1)^{\ell(V)-\ell(U)} .
\]
The empty \(U\) gives the prime atom. All complementary residuals exceed \(1-a\). For any visible mark \(W\), binomial inversion gives \(s+\sum_{U\supseteq W}c_U=0\), including the empty observation. No large residual is visible at level \(1/2\). The checker verifies these identities for each transport family used. [Ford–Maynard, Definition 6.2 and Theorem 6.3(b)](https://arxiv.org/html/2407.14368v1#S6)

* **Three factors.** Remove unit relative density on the all-small triple region of mass \(T(a)\). A unit removal transfers \(+1\) to each of three semiprimes and \(-2\) to the prime. Full removal is optimal in this family because other withdrawals occur on disjoint regions and the semiprime marginals increase. With \(v(x)=\max(x,1-x-a)\), the ordered triple mass is \(\int_e^{1/3}\log((1-x-v(x))/v(x))\,dx/[x(1-x)]\). The Track I logarithm enclosure and one-dimensional Darboux sum give a rational lower bound for this integral.
* **Five factors.** Let \(b\) count the large pairs. They pairwise intersect, so \(b\le4\), and their \(b\) complements are exactly the small triples. For a positive seed, the prime change is \(-(6-2b)\), each singleton gets \(3-b\), each small triple gets \(-1\), and each small pair \(U\) gets \(-1+\#\{V\text{ small triple}:U\subseteq V\}\). Use the positive sign through \(b=3\) and the negative sign for \(b=4\). A negative seed must fit its local five-factor reference. Pair withdrawals and credits share a single capacity constraint. The seed is piecewise constant relative to labelled Lebesgue measure, hence piecewise polynomial relative to \(\nu_5\).
* **Seven factors.** Remove mass where every three-subset is small. Per labelled subset of size \(0,1,2,3\), the changes are \(-20,+10,-4,+1\). The local seven-factor reference caps the withdrawal. The certificate can discard the positive three-mark credits.
* **Four factors.** A further transport removes a constant fraction of the reference on blind all-small quadruples with all coordinates at least \(e\). Each of three complementary pair splits has exactly one small side. Each small pair deposits \(+1\) on its giant triple. Each singleton of small-pair degree \(d_i\) receives \(1-d_i\). The prime change is zero. These deposits help pay the five- and seven-factor withdrawals.

**Exact pointwise capacities.** For a sorted multiset \(j\) of seed bins, draw uniformly on its labelled cube section and then forget labels. Its ordered volume is \(B_k(r)/(M^{k-1}\prod_v n_v(j)!)\), where \(n_v\) denotes bin multiplicity. A negative seed of total mass \(m_j\) satisfies
\[
 m_j\le\frac{M B_k(r)}{\prod_v n_v(j)!\ \max_{\sum u_i=r}\prod_i(j_i+u_i)} .
\]
The maximum allocates increments to the smallest coordinates first, dividing a partial increment equally among equal coordinates. This follows by increasing a smaller coordinate at the expense of a larger one whenever their box constraints permit.

For \(h\) fixed marked slots in bins \(p\), let \(z\) be their fractional sum. Their ordered marginal per unit seed mass is
\[
 \Big(\prod_v n_v(p)!\Big)\frac{M^h B_{k-h}(r-z)}{B_k(r)} .
\]
This follows by projecting out the unmarked coordinates. The factorial accounts for permutations within tied marked bins. Sum over all choices of marked positions with their signed coefficients. In particular constraints for different seed arities are imposed on the same marginal.

Within a fractional-sum strip, \(B_2\) is linear and \(B_3,B_5\) have degree at most four. For a quartic Bernstein expansion the endpoint values, endpoint derivatives and midpoint determine all five coefficients. Use \(B_n'(v)=B_{n-1}(v)-B_{n-1}(v-1)\). A coefficientwise majorant is a pointwise majorant because the Bernstein basis is nonnegative and sums to one.

Put \(P(z)=\max_{\sum u_i=z}\prod_i(p_i+u_i)\). The reference density for the marked vector and giant residual is at least
\[
 R(z)=\frac{M^{h+1}}{P(z)(M-\sum_i p_i-z)} .
\]
On a single knot interval only one equal-coordinate group is partially filled. The logarithm of \(R\) is convex there. A tangent at the rational midpoint is therefore an affine lower bound. The replay also tests a constant lower bound. While the marked sum is at most \(1/2\), increasing a partially filled coordinate at the expense of the larger complement increases their product, so the right endpoint bounds the full product above. For a strip that passes \(1/2\), bound the marked product at its right end and the complement at its left end. Either complete Bernstein comparison proves the capacity for an entire strip.

**The four-factor deposit.** Every billed coordinate is at least \(e\). In a balanced five- or seven-factor seed, removing one coordinate leaves two disjoint small subsets that cover its complement. Its value therefore exceeds \(1-2a\). The checker enforces the cutoff directly on the other five-factor bins. The verifier bounds the semiprime withdrawal by an upper Darboux sum over every possible blind four-box. It charges \(\max(0,d_i-1)\) to each singleton and projects the box density upper bound using \(B_3\). The ratio to the semiprime reference fixes one admissible scale for all four-factor donors.

For a billed pair \(x,y\), put \(Z=1-x-y\) and write the other two factors as \(u,Z-u\), with \(e<u\le Z/2\) and \(Z-u<a\). Both \(x+u\) and \(y+u\) must avoid the band. This tests all complementary pair splits. On the whole marked cell retain only common interior intervals \((l,v)\) for \(u\). If \(Z_+\) bounds \(Z\) above and \(X\) bounds \(xy\) above, each interval deposits at least
\[
 \frac{1}{XZ_+}\log\frac{v(Z_+-l)}{l(Z_+-v)}
\]
before the common donor scale. Use the rational lower logarithm endpoint. Thus the giant triple is paid pointwise. The four-factor layer with three small marks uses its own reference and is disjoint from the all-small four-factor withdrawal.

**Passage to the arithmetic construction.** Open the coordinate bins and omit coincidences between two small coordinates. Do this also in the unboxed three- and four-factor layers. In each projected kernel use the same conventions on its retained small coordinates. Every seed with \(h\) marked coordinates that contributes to a giant projection has at least two unmarked coordinates. After fixing their sum, a grid face or a coincidence involving a free coordinate has zero fibre measure. When the exceptional coordinate or pair is fixed by the mark, all its contributions vanish together. Window walls fixed by the mark exclude the whole fibre when the mark or its complement hits the band. On the remaining marks the signed Möbius identity gives (6.2), including the empty mark.

All supported shapes are coagulations of blind vectors with entries \(<1/2\), and have entries bounded away from zero. The boxed polynomial pieces and the unboxed reference projections are piecewise Lipschitz. For the latter, subdivide marked space by the combinatorial type of the polyhedral fibre and triangulate it. Its vertices depend affinely on the fixed coordinates. On each resulting simplex the integrand and its derivatives are bounded, and the affine change of variables to a fixed simplex has a polynomial Jacobian. This gives a Lipschitz bound on each chamber, including one-sided limits. Ford–Maynard allow strict faces in the polytopes. Scale the signed perturbation by the reciprocal of the magnitude of its prime change. This number lies in \((0,1)\) because the certified pre-clipping prime mass is negative. The resulting density is nonnegative on every stratum and zero at the prime. Theorem 6.3(b) gives \(C(a)=0\). [Ford–Maynard, Definition 5.7](https://arxiv.org/html/2407.14368v1#S5.SS3) · [Definition 6.2 and Theorem 6.3](https://arxiv.org/html/2407.14368v1#S6)

## 3. Lean kernel results

The Lean 4.36.0 package uses `Std`. Its default target builds the proofs and audits their axiom dependencies.

For arbitrary finite rational \(A,r,c\) and a frozen column set \(H\), `FiniteLP.weakDuality` proves
\[
 Ax=Ar,\quad x_H=r_H,\quad x\ge0,\quad A^{\mathsf T}y+\mathbf1_Hh\le c
 \quad\Longrightarrow\quad
 (Ar)^{\mathsf T}y+r_H^{\mathsf T}h_H\le c^{\mathsf T}x .
\]
The proof transposes the finite sum and multiplies each dual column inequality by \(x_\lambda\). Both multipliers are unrestricted. On the complete partition grid of 12 the following minima have explicit primal and dual witnesses. The frozen multiplier equals cost minus Type I price.

| Type I cutoff | Window indices | Minimum |
|---:|:---:|---:|
| 6 | 4–6 | \(1\) |
| 6 | 5–6 | \(15/16\) |
| 6 | 6–6 | \(119/400\) |
| 7 | 6–6 | \(43/80\) |
| 6 | empty | \(0\) |

* `Parity.bidirectional` holds for **every** \(L\), every \(|\eta|+2\le L\), and every rational test on the other partition. The same joint weight has nonnegative entries and prime–prime entry zero. The proof identifies the sum on the actual grid with a product of signed cycle-index kernels. For size \(j\), the coefficients \(w_{j,m}=(-1)^m/(j^m m!)\) satisfy \(jm w_{j,m}=-w_{j,m-1}\). For the finite product this gives \(nP_n=-\sum_{i<n}P_i\) through the cutoff. Hence \(P_0=1,\ P_1=-1,\ P_n=0\) for \(n\ge2\). `Parity.cycleIndex_vanishes` gives the literal partition sum \(\sum_{\lambda\vdash m}(-1)^{\ell(\lambda)}/z_\lambda=0\) for \(m\ge2\). Removing marked cycles factors out their weights and shifts the residual degree by \(|\eta|\).
* `Chen.chen_lower` takes the ten signed Li inequalities as a `LiVectorSieveInputs` parameter and a feasible mass for the conservative LP (10). The dual coefficients are \((3,1,1,1)/4\) with the positive-part penalty on each of 65 grouped rows. Kernel arithmetic gives \(116160309433467791/157874062500000000\ge7357783/10000000\). Python reconstructs every Lean capacity from all 102 analytic regions at mesh 16384. Li's estimates and the analytic switching bounds enter as inputs to this rational theorem. [Li, original sieve estimates](https://arxiv.org/html/2405.05727v4#S4) · [Track I, §§5.2–5.3](../wave2_harman_lp_duality/THEOREMS.md)

## Reproduction

From this track directory, run `python critical_threshold.py --verify results.json`. Replay uses rational arithmetic for the continuous endpoint certificates and the checked integer convolution from Track I for the Chen capacities. NumPy is required. With SciPy installed, `python critical_threshold.py --search --output fresh.json` reruns witness discovery at the published mesh settings. The search used Python 3.14.10, NumPy 2.5.5 and SciPy 1.18.1. A different optimal basis can give different valid rational witnesses.

From the [Lean package](../../lean/HarmanSieveLP/), run `~/.elan/bin/lake build`. Run `~/.elan/bin/lake env lean VerifyAxioms.lean` to print the dependencies separately.
