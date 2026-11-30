# Wave 21 AO2. Centered binary Goldbach with two prime summands

Let \(H=\lfloor X^\theta\rfloor\). For even \(N\in(X,X+H]\), define
\[
 r_H(N)=\#\{(p,q)\in\mathbb P^2:p+q=N,\ |2p-N|\le 2H,\ |2q-N|\le 2H\}.
\]
Order matters. At a diagonal representation the pair occurs once. The finite certificates below concern the density of a signed minorant of the prime indicator. Applying the analytic estimates described below gives, for each fixed admissible exponent and each \(A>0\), a constant \(c_\theta>0\) such that \(r_H(N)\ge c_\theta H/(\log X)^2\) outside \(O_{A,\theta}(H/(\log X)^A)\) even targets. The multiplicity constant is chosen before \(A\). The Lean implication takes the measured progression and Fourier estimates for this same minorant as an explicit hypothesis. A derivation of those asymptotic estimates inside Lean remains open.

## Exponents and charges

<!-- ledger-start -->
| Large-value inputs | Endpoint numerator | Cutoff numerator | Leaves | Gross charge | Applied recovery | Net charge |
|---|---:|---:|---:|---:|---:|---:|
| Published articles | 33,147 | 6,293 | 53,656 | 1,010,582,468,206 | 10,597,809,105 | 999,984,659,101 |
| Published articles and CGL v2 | 33,027 | 6,053 | 64,120 | 1,011,983,666,272 | 12,068,182,495 | 999,915,483,777 |
| Published articles and CGL v2, landmark | 33,000 | 5,999 | 70,522 | 1,047,684,464,741 | 15,174,375,051 | 1,032,510,089,690 |

The published-input endpoint is **33147/60000 = 0.55245000**. Its improvement over 33251/60000 is 104/60000. Adding CGL v2 gives **33027/60000 = 0.55045000**, an improvement of 82/60000 over 33109/60000. The respective positive transfer coefficients are 15,340,899/(2 × 10¹²) and 84,516,223/(2 × 10¹²). The table gives the endpoints of the two sharded positive policies. At the two recorded cutoffs, the kernel proves that the strict cutoff inequality holds exactly for numerators at least 33147 and 33027, respectively. [Published root](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Published/Certificate.lean) · [CGL-inclusive root](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Preprint/Certificate.lean)

| Endpoint | Four groups, boxes / credit | Five groups, boxes / credit | Six groups, boxes / credit | Seven groups, boxes / credit |
|---:|---:|---:|---:|---:|
| 33147 | 5,498 / 5,242,786,325 | 81,528 / 4,899,306,730 | 8,086 / 454,744,667 | 160 / 971,383 |
| 33027 | 5,373 / 5,118,440,160 | 51,719 / 6,170,327,947 | 16,578 / 774,713,130 | 822 / 4,701,258 |
| 33000 | 7,016 / 7,876,096,030 | 51,510 / 6,323,101,954 | 15,016 / 963,917,458 | 1,731 / 11,259,609 |

At 11/20 the plain leaves contribute 532,881,349,273, the recovery leaves contribute 494,892,409,413, and the expanded leaves contribute 4,736,331,004 after supplemental recovery. Direct and exterior leaves contribute zero. The net loss exceeds the unit by **32,510,089,690**, or **0.032510089690** of the unit. These are charges of the particular verified strategy. [Diagnostic root](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Diagnostic/Certificate.lean)

The checked root needs a saving of at least **32,510,089,691** integer units for a strictly positive coefficient. Removing the whole expanded-leaf charge would still leave an excess of 27,773,758,686. At the same gross price, tripling the applied supplemental recovery would still leave an excess of 2,161,339,588. [Exact saving criterion](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1.lean)

| Additional numerical trials | Numerator | Cutoff numerator | Outer side / inner step / length mesh | Net loss divided by 10¹² |
|---|---:|---:|---|---:|
| CGL v2, landmark | 33059 | 6117 | 16 / 24 / 30 | 0.990310443495 |
| CGL v2, landmark | 33090 | 6177 | 32 / 40 / 40 | 0.987292884172 |
| CGL v2, lower endpoint trial | 32999 | 5996 | 32 / 42 / 40 | 1.086633165064 |
| Published, lower endpoint trial | 33119 | 6237 | 16 / 36 / 40 | 1.033068095909 |
| Published, lower endpoint trial | 33143 | 6285 | 16 / 22 / 25 | 1.001717359271 |
| Published, cutoff sweep | 33149 | 6255 | 32 / 40 / 40 | 1.022435834242 |
| Published, cutoff sweep | 33149 | 6279 | 32 / 40 / 40 | 1.017044499383 |
| Published, cutoff sweep | 33149 | 6297 | 32 / 40 / 40 | 1.019771927742 |
| CGL v2, cutoff sweep | 33000 | 5980 | 32 / 32 / 30 | 1.068518967974 |
| CGL v2, refined policy | 33030 | 6059 | 16 / 21 / 20 | 0.999182523977 |
| CGL v2, guided outer mesh | 33027 | 6053 | 16 / 24 / 25 | 1.015649187294 |
| CGL v2, cutoff sweep | 33000 | 5960 | 32 / 32 / 30 | 1.069896504036 |
| CGL v2, cutoff sweep | 33000 | 5999 | 32 / 32 / 30 | 1.069195827856 |
| Published, refined policy | 33147 | 6293 | 16 / 25 / 30 | 0.999737907853 |
| CGL v2, refined policy | 33029 | 6057 | 16 / 21 / 20 | 0.998007066148 |
| CGL v2, refined policy | 33028 | 6055 | 16 / 21 / 20 | 0.999596484923 |
| CGL v2, compact policy | 33030 | 6059 | 16 / 21 / 20 | 0.999846551169 |
| CGL v2, refined policy | 33027 | 6053 | 16 / 21 / 20 | 1.000428912637 |
| Published, refined policy | 33119 | 6237 | 16 / 21 / 20 | 1.018443657366 |
| CGL v2, compact policy | 33028 | 6055 | 16 / 21 / 20 | 0.999916551463 |
| CGL v2, second supplemental pass | 33027 | 6053 | 16 / 21 / 20 | 1.000115682205 |
| CGL v2, third supplemental pass | 33027 | 6053 | 16 / 21 / 20 | 0.999563398860 |
| CGL v2, third pass, refined | 33027 | 6053 | 16 / 21 / 20 | 0.999421071524 |
| CGL v2, refined policy | 32999 | 5980 | 16 / 17 / 15 | 1.020976677441 |

The published cutoff sweep uses the same mesh and window at 33149. The CGL cutoff sweep uses the same mesh at 11/20 before the deeper harvesting and refinement of the diagnostic tree. The archived policies record the selected height and cardinality steps, the extraction of the supplemental boxes, and every retained endpoint. [Numerical policies and hashes](results.json)
<!-- ledger-end -->

All exponents and cutoff numerators use denominator 60,000. The cost unit is \(U=10^{12}\). For a final charge \(L<U\), the normalized coefficient in the transfer is \((U-L)/(2U)\). The independent verifier checks that each of the two quoted endpoints is the smallest numerator with a subunit charge among the archived policies for its input family. The searches rebuild the square tree and the inner least-prime slabs at the specified cutoffs. The strict inequality \(\lambda<2\theta-1\) is checked at each endpoint. Optimization over all possible cutoffs, partitions and weight constructions remains open.

The outer search compares a direct ticket, a plain charge, recovery, expansion and a four-way subdivision. It then visits expensive squares again and compares the complete policies with their own disjoint supplemental boxes. A further pass splits paid five-group or unpaid slabs to recover admissible four-group terminal residuals. At a common square, policies from two passes can be selected by their exact local charges. The search can coarsen a policy subject to a specified price ceiling. Rounding takes place before the subtrees are added. Consequently a global difference between two trees does not license a credit at any individual leaf. [Search, directed pricing and audit](sub550_centered_lab.py)

The published search at 33147 used outer side 16, inner step 25, length mesh 30, height step 52 and cardinality step 46. The first supplementary pass used a limit of 25,000, inner step 17 and box mesh 165. A refinement with step 34 preceded the second supplementary pass with settings 32,000, 13 and 120. Blending the two harvested trees used ceiling 999,965,000,000 and the final compaction used 999,985,000,000. The independent CGL searches on the four successive numerators 33027 through 33030 use outer side 16, inner step 21, length mesh 20, height step 43 and cardinality step 38. Each run uses cutoff numerator twice the window numerator minus 60,001. Its supplemental pass uses 24,000, 16 and 155, followed by a refinement with step 25. At 33000 the outer side was 16, the inner step 24, the length mesh 25, the height step 45 and the cardinality step 40. That supplemental pass used 22,000, 16 and 165, followed by a refinement with step 25. The window and cutoff are fresh search parameters in all three runs. [Search implementation](sub550_centered_lab.py)

The finer published-input trial at 33119 uses the same five grid parameters and the same cutoff rule as the four consecutive CGL trials. Its loss fell from 1.033068095909 to 1.018443657366. At 33027 a second CGL supplemental pass selected up to 32,000 large-charge squares, used inner step 13 and box mesh 120, and then split recovery intervals down to step 16. This reduced the upper charge from 1.000428912637 to 1.000115682205. A third supplemental pass used 44,000 squares, inner step 10 and box mesh 90. It brought the charge to 0.999563398860. A final refinement to step 8 gave 0.999421071524. Both positive policies use the same window and cutoff.

The finest trial strictly below 11/20 uses \(s=32999/60000\) and \(\lambda=5980/60000\). It rebuilds the outer tree with side 16, inner step 17, length mesh 15, height step 30 and cardinality step 25. The initial supplemental search used 14,000, 180 and 75,000 as its limit, box mesh and cap, with subdivision penalty 18,000. It produced 89,896 leaves with net charge 1.028059832724. Harvesting up to 30,000 squares with inner step 13 and box mesh 120 gave 1.023428116458. Splitting recovery intervals to step 16 gave **1.020976677441** on 77,878 leaves. It uses a different cutoff and partition from the 33000 diagnostic tree, so the two excesses describe different strategies. The lowest positive CGL endpoint in the archived search is 33027/60000.

## Published large-value inputs

The published-input profile takes its external large-value bounds from journal articles. The stationary-phase combination, the use of the length transition and the two-prime application are deductions in this project. The second profile adds Theorem 1.1 of the specified Chen–Gupta–Li preprint. [Guth–Maynard journal publication](https://annals.math.princeton.edu/2026/203-2/p06) · [Chen–Gupta–Li, version history](https://arxiv.org/abs/2507.08296)

Write \(x\asymp X\) for the height of the comparison, \(Z\asymp H\) for its length, and \(T=x/Z\). At a reduced approximation \(a/q+\beta\), put \(W=\max(T,|\beta|Z)\), \(h=\log_x(qW)\), and \(\kappa=\log_x q\). A block of length \(x^p\) has large value \(x^{p-v}\) on \(x^\rho\) character–ordinate pairs. Powers and products have coefficients bounded by a fixed divisor function. Split the product into dyadic blocks and divide the coefficients and the threshold by their common \(x^{o(1)}\) majorant when applying a theorem for 1-bounded coefficients. Translation of the common time interval multiplies the coefficients by a single phase. The large-value inequalities absorb \(x^{o(1)}\) at positive cardinality.

The mean-value and Huxley alternatives give \(\rho\le\max(2v,h-p+2v)\) and \(\rho\le\max(2v,h-2p+6v)\). If the original amplitude restriction on the Huxley estimate fails, the mean-value estimate supplies the latter inequality. Jutila's fixed-modulus estimate, with coefficient second moment \(G\ll x^{p+o(1)}\), gives for each \(1\le j\le 8\)
\[
 \rho\le\max\{2v,\ h+j(8v-2p),\ j(h-2p+4v)\}.
\]
These inequalities apply to the pairs for one modulus. The logarithmic normalization in the underlying Dirichlet series can be shifted across a dyadic coefficient interval. [Jutila, Acta Arithmetica 32, (1.2) and (1.9)](https://matwbn.icm.edu.pl/ksiazki/aa/aa32/aa3216.pdf)

For the Guth–Maynard bounds, choose a character supporting at least \(x^{\rho-\kappa+o(1)}\) pairs. Absorb the character into the coefficients and use its time width \(W\). Theorem 1.1 gives three alternatives,
\[
 \rho\le\kappa+2v,\qquad
 5\rho\le5\kappa-2p+20v,\qquad
 5\rho\le5h-8p+20v .
\]
A further published option uses Proposition 12.1 for \(6p>5h\). For each \(j=1,2,3\), the proposition gives the disjunction of the inequalities
\[
 10v\ge3p,\quad \rho\le\kappa+2v,\quad
 2\rho\le h+\kappa-2p+8v,\quad
 (j+1)\rho\le\kappa+j(h-2p+6v),\quad
 (4j+3)\rho\le(4j+1)\kappa+2h-4jp+24jv .
\]
The first alternative handles amplitudes below the proposition's range. If the polynomial length exceeds the per-character time width, the per-character mean value gives the second alternative. At the narrow height the character loss in exponent units is zero. [Guth and Maynard, Annals of Mathematics 203 (2026), 623–675](https://annals.math.princeton.edu/2026/203-2/p06) · [Proposition 12.1, statement and proof](https://arxiv.org/html/2405.20552v2#S12)

There is also a published bound across the length transition. Split at \(6p=5(h-\kappa)\), which uses the width for the individual character. On the shorter side, the middle limb of Theorem 1.1 satisfies \(5\kappa-2p+20v\le 5h-8p+20v\). On the longer side use Proposition 12.1 as above. Consequently the five long alternatives together with \(5\rho\le5h-8p+20v\) form a valid disjunction at **every** length. If the certificate proves \(6p>5h_{\max}\), it drops this last limb throughout that rectangle. This deduction also handles height cells intersecting the transition. [Kernel implication for both length regimes](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/ProfileSound.lean) · [Guth–Maynard, Theorem 1.1 and Proposition 12.1](https://annals.math.princeton.edu/2026/203-2/p06)

When \(3p>2h\), the Chen–Gupta–Li hybrid estimate gives
\[
 \rho\le\max(2v,h/2-p+4v,h-8p/5+4v).
\]
Partition characters by their primitive conductor \(f\mid q\) and impose the coprimality indicator on the coefficients. Apply Theorem 1.1 for modulus \(f\) with its auxiliary divisor equal to \(f\). Summing over the divisors costs \(x^{o(1)}\). The extra conductor limb is at most \(h+\kappa/3-2p+4v\), dominated by the last displayed exponent when \(\kappa/3\le 2p/5\). The modulus and length guards here imply that inequality. In the published profile the validator requires the CGL flag to be false. [Chen, Gupta and Li, Theorem 1.1, v2](https://arxiv.org/html/2507.08296v2#S1)

## The stationary-phase test and the profile certificate

Use \(Q=\lfloor Z/\sqrt{x}\rfloor\) in Dirichlet approximation. The Gauss coefficient on units has size at most \(\sqrt{q}/\varphi(q)\). The Mellin transform of the smooth interval is bounded by \((Z/x)\min(1,\sqrt{T/(|\beta|Z)})\). The second derivative of the phase in \(\log y\) has size \(\asymp |\beta|x\) in the stationary range. Away from the slightly enlarged frequency interval, repeated integration by parts gives a negligible tail. Since \(qW\ll\sqrt{x}\), the product of the two gains saves \((h-\log_x T)/2\) in exponent units. The remaining large-level condition for group deficits \(d_i\) is
\[
                    \rho < \sum_i d_i+(h-t)/2 .
\]
The padded \(t\) equals \((60000-s+8)/60000\) on far arcs for endpoint numerator \(s\). The top height is \(30010/60000\). For the fixed-time narrow test use \((60000-s+2)/60000\). Tiny levels use the three-group Gram estimate for small moduli and the Gauss saving for larger moduli. Principal low frequencies are retained for comparison on the long smooth interval. The published-only calculation uses this stationary-phase argument with the published alternatives above. [Derivation, smoothing, Gram estimate and low principal terms, AN3 §2](../wave20_1plus1_sub5535_typeI2_centered/THEOREMS.md) · [Matomäki, Shao, Tao and Teräväinen, Lemma 3.9](https://doi.org/10.1017/fmp.2023.28)

For physical exponents from either new endpoint up to \(33251/60000\), the choices of \(Q\) and \(W\ge T\) give the conservative upper bounds \(60000\kappa\le3265\) and \(60000\kappa\le60000h-26740\), including height padding. The compensated height is \(\max(t,h+\varepsilon)\) with \(\varepsilon\) inside the stated padding. The kernel uses the same affine majorant throughout a rectangle, taking \(h_{\rm grid}-26740\) if the top is at most 30005, or 3265 otherwise. This matters when interpolating across the intersection of the two bounds. Larger fixed physical exponents may use the prior AJ3 comparison. [AJ3, sections 1–6](../wave16_1plus1_unconditional_sub55_centered/THEOREMS.md)

For every chosen mask, raise the product to an integer power \(k\), through 12 at the narrow height and 8 on far arcs. Invert every limb of one applicable theorem and take their minimum. The deficit of that mask is at least this minimum divided by \(k\). A cover may depend on the height/cardinality rectangle. Its masks, counted with multiplicity, cover every group exactly \(d=1\) or \(d=2\) times. Thus their total deficit lower bound may be divided by \(d\). In particular, the three edges of a triangle each have weight one half. Both the shape of the cover and the strict power and conductor guards enter the verifier.

The integer 2,794,176,000 clears the denominators of every selected limb. At all four corners the kernel checks the surplus of the certified cover after clearing these denominators. Equality is permitted on the \(\rho=0\) face. A minimum of affine functions is concave. Equivalently, fix one limb from each minimum and interpolate the resulting affine sum on both axes. For real heights and cardinalities the same affine sum is a convex combination of the corner values. At positive cardinality the upper face has positive weight unless the point already lies on a positive lower face. Thus the strict surplus holds on the positive part of the rectangle. The upper length guards are tested at the largest height and the smallest admissible lengths. Increasing an actual group length strengthens the selected inverse bounds. Every successful lookup returns an entry with a proof at a componentwise lower tuple. A proof by induction handles the clipped boundary \(\rho\le h\). [Profile rules](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Profile.lean) · [Affine, Jutila and fixed-character implications](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/ProfileSound.lean) · [Coverage of the diagonal strip](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Coverage.lean)

## Signed arithmetic, prices and transfer

Two Buchstab identities give an exact signed expression for the prime indicator. Its first two terms are retained. Each positive \(pq\) term has two explicit prime divisors. A direct leaf keeps the whole sift. A recovery leaf keeps the indicated least-prime subfamilies of a composite residual. An expansion keeps its initial term and every subtraction and marks a subset of its positive terms. The upper bounds on the logs of the factors exclude a unit cofactor where the analytic estimates require a macroscopic group. The series of cutoffs in the negative terms implements the same sift as the corresponding positive interval. The half-open outer boxes choose a unique policy at shared boundaries. These operations give a pointwise signed minorant on ordinary integers, including prime powers. [Buchstab identity and finite prime tests](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Arithmetic.lean) · [Original sieve and comparison proof, AH3 §§3–6](../wave14_1plus1_unconditional_sub56_centered/THEOREMS.md)

An extra box fixes one through four further least-prime intervals in addition to the two outside intervals. The residual makes four through seven groups. The checker verifies the order of their endpoints, existence of a positive residual, containment in the gaps of the parent's already recovered slabs, disjointness at the first differing coordinate, and the large-value ticket. A box is paid only once. For normalized exponents \([l_i,h_i]\), write \(c_+=1-\sum l_i\), \(c_-=1-\sum h_i\), and let \(j\) be the last explicit interval. Its inward credit comes from the larger of two lower bounds on the rough density, using the prime terminal bound and an enclosure of \(\omega\) on \([c_-/h_j,c_+/l_j]\). Products of widths and all divisions use directed integer rounding. The amount subtracted at a leaf is capped by that leaf's original charge. The independent Python path recomputes the rational Buchstab enclosure and each charge. [Buchstab enclosure and its proof](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Envelope.lean) · [Independent verification and search](sub550_centered_lab.py)

For the kernel certificates, each leaf records which of the coarse or four-child quadratures to use. Each recovery rectangle also specifies one of two proved upper bounds, either the raw charge minus certified credit or terminal mass plus unrecovered mass. The kernel recomputes the chosen bound on every required rectangle. Choosing either bound gives a valid outward estimate, even if the alternate would be smaller. Python computes both bounds independently and takes the smaller result. For an unpaid expanded slab the kernel can apply an elementary outward bound with denominator \(2abz^2lh\) and numerator \(D\,10^{12}w^2(h-l)(lh-z^2)\), with factor \(4/7\) when \(c_-\ge 4h\). If the clipped inner range is empty it contributes zero. The supplementary credits and rough densities still use the rational Buchstab enclosure. [Reciprocal, terminal and subdivision inequalities](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Quadrature.lean)

The main-term mass on the long smooth reference interval follows by partial summation over the fixed boxes. Its normalized lower coefficient is \(1-L/U+o(1)\). The physical signed weight is scaled to half the positive main coefficient. Alweiss–Luo's progression minorant supplies a positive lower bound for the left prime mass, and the upper sieve supplies a uniform upper bound on reduced classes. The small-prime wheel is \(W_1=\prod_{p\le w}p\) with \(w\asymp_A\log\log X\). On an even class, a prime occurring in only one factor of an even moment contributes zero complete mean. Bounding the remaining incidences gives the model exceptional-set estimate. Parseval bounds the exceptions due to the discrepancy of the actual signed weight from its Ramanujan model. Each ordered pair carries weight at most \(\log^2(2X)\). [Alweiss–Luo, Theorem 2.3](https://doi.org/10.1007/s40993-018-0109-y) · [MMS, progression comparison](https://doi.org/10.1112/plms.12040) · [Finite wheel and Fourier transfer](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/FiniteTransfer.lean)

To see the required error scales, put \(L=\log X\). On the smooth reference interval let \(C_X\) be the actual average of the sieve weight in the normalization of the prime number theorem. Scale that weight by \(c/C_X\) with \(c=(1-L_{\rm tree}/U)/2\). For sufficiently large \(X\) this scale is positive and respects the prime logarithmic majorant. On the low principal terms the Ramanujan coefficient is \(c\mu(q)/\varphi(q)\). For every fixed \(J\), the Fourier estimate required of the scaled weight minus this model is \(O_J(HL^{-J})\). The left progression lower and upper constants are denoted by \(\delta,C>0\). In the even-moment estimate choose \(v\delta\ge16C\) and an even \(j\) with \(16jv^2\le w-1\). The complete-period contribution is at most \((2C/v)^j\), while the relative incomplete-period error is \(O(C^jW_1L^{2Bj}/H)\) for maximum row modulus \(L^B\). Taking \(w=D_A\log\log X\) with sufficiently large fixed \(D_A\) gives the required saving after Markov's inequality. The Fourier contribution has energy \(O_J(H^3 L^{2-2J})\), so \(2J>A+2\) suffices at threshold proportional to \(H\). This calculation identifies the estimates that must be established for the physical minorant. [Analytic comparison and parameter choices, AN3 §6](../wave20_1plus1_sub5535_typeI2_centered/THEOREMS.md) · [Concentration theorem](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/FiniteTransfer.lean)

In Lean, `measuredAt` requests progression bounds, the Fourier bound for the specified physical weight and total error allowances. From this hypothesis the final theorem controls the list of **all** even deficient targets in \((X,X+H]\). It takes any rational upper exponent \(n/d<1\) and integer width satisfying \(X^s<(H+1)^{60000}\) and \(H^d\le X^n\), where \(s\) in this integer formula is the endpoint numerator. The counted first summands are distinct, and membership of the explicit ordered-pair list is equivalent to the two prime predicates, the sum equation and both center conditions above. [Window assumptions and quantified implication](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/PowerWindows.lean) · [Ordered pairs](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/OrderedPairs.lean)

The specialization `endpoint_ordered_counts` selects the endpoint itself through \(H^{60000}\le X^s<(H+1)^{60000}\). Its conclusion includes the logarithmic exception bound and the ordered-pair lower bound at that integer width. [Endpoint statements for both positive policies](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1.lean)

For each group, `estimate_le_limb` unfolds the specific large-value rule and bounds its signed integer minimum by every eligible affine limb. This includes the additional Guth–Maynard limb in the length transition. The kernel checks divisibility of the common multiplier for all twelve polynomial powers and all eight moment orders. The theorem `cell_stationary` interpolates the four checked margins to any rational height and positive cardinality in the cell. If each actual powered product satisfies one permitted limb, this gives \(\rho<\sum_i d_i+(h-t)/2\) for those same factor deficits. The kernel also checks that the factor multiplicity of the covering law is exactly one or two. Both positive root theorems and the diagnostic root include this implication for each of their four lookup functions. [Limb bounds and the stationary-phase implication](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/LargeValueTransfer.lean) · [Interior interpolation](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Interpolation.lean) · [Fractional multiplicities](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Fractional.lean)

For the diagnostic tree at \(11/20\), an unpaid expanded slab stores a two-bit choice among the elementary bound, the shape bound, the rectangle bound and the sum over six subintervals. A coarse leaf stores one sequence of choices. A subdivided leaf stores a separate sequence for each of its four children. Lean evaluates the selected formula and the independent Python audit computes the minimum over all four. The decision bits supply no numeric charge. The list of ordered prime pairs has no duplicates and is closed under swapping its entries. [Diagnostic quadrature](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Diagnostic/Grid.lean) · [Ordered pairs and symmetry](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/OrderedPairs.lean)

## The obstruction at 11/20

At \(h=t=9/20\) take \(\rho=3/10\), three prime-factor lengths \(a+b+c=1\) with \(\max(a,b,c)\le11/32\), and three deficits equal to \(1/10\). Their sum exactly exhausts \(\rho\). A mixed monomial of total degree at least two satisfies the common alternative \(\rho\le2v\). For a singleton the mean-value, Huxley, CGL, fixed-character Guth–Maynard and every integral Jutila moment are feasible at the displayed point. The long-length guard of Proposition 12.1 fails for a singleton. Every length is at least \(5/16\), every pair of lengths exceeds \(11/20\), and the expansion geometry fails. A prime terminal residual has no additional least prime that can earn a supplemental credit. [Universal mixed-monomial and geometry lemmas](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1/Obstruction.lean)

The allowed ordered outer region has \(b\le a,c\). In coordinates \(11/32-a,11/32-b,11/32-c\) the full triangle has coordinate area \((1/32)^2/2\). The condition that the middle displayed coordinate is the largest selects one third, giving \(1/6144\). The prime terminal density is \(1/(abc)\ge27\) by AM–GM. This establishes a lost contribution of at least \(27/6144\) for these terminal words. The global deficit in the ledger is an exact property of the specified policy. This local example alone leaves the optimal global threshold undetermined.

## Replay

<!-- audit-start -->
| Kernel policy | Profile entries | Height and cardinality rectangles | Checked tile blocks | Tile modules | Verified internal joins |
|---|---:|---:|---:|---:|---:|
| Published | 8,879 | 127,255 | 6,880 | 668 | 2,293 |
| Preprint | 14,684 | 178,891 | 6,661 | 698 | 2,220 |
| Diagnostic | 12,879 | 155,808 | 10,042 | 1,049 | 3,347 |

A rectangle can use several large-value rules on different group products. The following counts record the selected group rules in the checked certificates.

| Policy | Mean value | Huxley | Jutila (1.2) | Guth–Maynard Thm 1.1 | Guth–Maynard Prop 12.1 with transition | CGL v2 |
|---|---:|---:|---:|---:|---:|---:|
| Published | 422,315 | 57,500 | 12,313 | 2,362 | 26,089 | 0 |
| Preprint | 597,657 | 1,090 | 1,099 | 4,395 | 0 | 123,990 |
| Diagnostic | 518,775 | 1,226 | 1,110 | 5,278 | 0 | 108,722 |

The two positive `finite_certificate` theorems take no hypotheses. Each supplies the root repricing, strict positivity of the residual mass and the four stationary-phase catalogue implications. Every profile entry contains a reduced equality for its rectangle proof. Each priced tile contains a reduced equality for its concrete plan, geometric origin and outward-rounded charge. The joins preserve the four-child order and produce the root equality. The data definitions are transparent to kernel reduction and omit separately compiled executable copies. The Python verifier decodes the archived quadtree, matches its plan to every Lean block, reprices it, verifies the join coordinates and order, and sums to the root. [Root theorems](../../lean/Sub550CenteredGoldbach1Plus1/Sub550CenteredGoldbach1Plus1.lean) · [Axiom audit](../../lean/Sub550CenteredGoldbach1Plus1/VerifyAxioms.lean)

The results file contains 27 policies and pins 4,615 source files. Its SHA-256 digest is `8eea29a9e3593affeab35f4750239cff59e85e8abf0725c98cc2b35682cd319c`. The canonical payload has SHA-256 `8bbb45d715610c6f91e29f466756cad2baca041b142c5070bd9875b30a0fbe6e`. [Complete numerical certificate](results.json)

| Final verification | Exit | Elapsed time | Cgroup peak memory |
|---|---:|---:|---:|
| Independent Python verifier | 0 | 38 min 34.608 s | 6.730 GiB |
| Lake build | 0 | 0 min 03.140 s | 0.711 GiB |
| Axiom inventory | 0 | 0 min 03.366 s | 0.620 GiB |
| Fresh whole-package kernel check | 0 | 256 min 33.484 s | 4.308 GiB |

Audited 154183 declarations in 4594 modules. Foundations [propext, Classical.choice, Quot.sound]. All four commands ran in user cgroups with `MemoryMax=10G`, `LEAN_NUM_THREADS=1` and `OPENBLAS_NUM_THREADS=1`.

An earlier whole-package run ended with SIGTERM after 2 h 33 min and a systemd-reported memory peak of 2.3 GiB. The final check in the table started with a fresh environment under an independent systemd user service and the same 10 GiB scope.

All 10,840 project-local imports resolve to the final Lean sources. Lake and the axiom inventory also passed after removal of build-cache entries from earlier candidate policies.

| Policy | Catalogue shards | Median build | Longest build |
|---|---:|---:|---:|
| Published | 496 | 4.85 s | 34 s |
| Preprint | 818 | 2.9 s | 17 s |
| Diagnostic | 717 | 5 s | 33 s |

These times include contention during parallel builds. Each catalogue entry has its own kernel equality inside its shard.

Separate calls to the Lean front end checked the three longest catalogue shards from these parallel builds, `Published/Rows/HM0426` in 17.753 s, `Diagnostic/Rows/HM0544` in 16.529 s, `Preprint/Rows/HM0643` in 16.648 s.

The published-input transfer also passed a separate fresh kernel check at 33147/60000 in 97.96 minutes with a cgroup peak of 4.416 GiB.
<!-- audit-end -->

From the track directory, run the first command. Run the remaining commands from the standalone Lean package directory.

The Python audit uses NumPy and the Wave 16 integer sieve and rational Buchstab enclosure. Its unbounded-integer pass also parses the Lean catalogue and validates the four corners of every accepted rectangle. The source manifest identifies the exact routines and generated statements by SHA-256. The Lean package uses the pinned toolchain and an empty Lake dependency manifest. The exporter reads any of the three named policies directly from the archive and regenerates its Lean modules. Its native search selects candidate proofs. Each emitted proof carries its own kernel equality. [Exporter](../../lean/Sub550CenteredGoldbach1Plus1/Export.py) · [Search code](sub550_centered_lab.py)

In the vectorized pass write \(D=60000\) and \(K=120000\). The verifier bounds the grouped lower length by \(14D\), the power by 12, and each height and cardinality by \(2D\). The absolute value of every scaled affine numerator is at most \(K(32\cdot12\cdot14D+40\cdot2D)<4\cdot10^{13}\). The largest denominator is at most \(72\cdot12\cdot2D\). Both fit in signed 64-bit integers. The unbounded-integer pass checks the specific rules selected by each of the three kernel catalogues.

```sh
test -f results.json || (cat results.json.gz.part-* | gunzip > results.json)
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 python3 sub550_centered_lab.py --verify
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake build
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env lean VerifyAxioms.lean
systemd-run --user --scope -p MemoryMax=10G env PATH="$HOME/.elan/bin:$PATH" LEAN_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 lake env leanchecker --fresh Sub550CenteredGoldbach1Plus1
```
