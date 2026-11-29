import ChenSubTenGRH.RawBounds
import ChenSubTenGRH.LowerIntegral

namespace ChenSubTenGRH

def lowerMain (k : Nat) := (logSum 4 k + baseCorrection)/5 - penalty/32

def baseSample (k : Nat) := (logSum 4 k + baseDouble k)/5 - penalty/32

theorem lower_log_enclosure (n k : Nat) (hk : n ≤ k) : lowerMain n ≤ baseSample k := by
  have l := log_lower (x := 4) (by decide +kernel) hk
  have b := base_integral_lower k
  unfold lowerMain baseSample
  grind

def mediumSplit := theta-3*aCut
def mediumArgs : Nat → Rat
  | 0 => mediumSplit/aCut
  | 1 => (theta-aCut)/(theta-mediumSplit)
  | 2 => (theta-2*aCut)/(theta-aCut-mediumSplit)
  | 3 => bCut/mediumSplit
  | _ => (theta-mediumSplit)/(theta-bCut)

def mediumExpression (v : Nat → Rat) :=
  let p := 7*aCut/(2*theta)
  let q := 2*aCut/(theta-aCut)
  ((1/2-p+q+3*penalty/8)*v 0 - p*v 1 + q*v 2 +
    (aCut/theta+penalty)*v 3 + (aCut/theta)*v 4)/2

/-- Same Taylor prefix for each true logarithm. Its limit is the antiderivative. -/
def mediumSample (k : Nat) := mediumExpression (fun i => logSum (mediumArgs i) k)

/-- Outward enclosure. The coefficient of the second logarithm is negative. -/
def mediumMain (k : Nat) := mediumExpression (fun i =>
  if i=1 then logSum (mediumArgs i) k else logUpper (mediumArgs i) k)

theorem medium_log_enclosure (n k : Nat) (hk : n ≤ k) : mediumSample k ≤ mediumMain n := by
  let p := 7*aCut/(2*theta)
  let q := 2*aCut/(theta-aCut)
  have upper (i : Nat) (hz : 0 ≤ logZ (mediumArgs i)) (hc : 2*(logZ (mediumArgs i))^2 ≤ 1) :=
    log_taylor (x := mediumArgs i) (C := 2) hz (by decide) (show _ ≤ 2-1 by grind) n k
  have u₀ := Rat.mul_le_mul_of_nonneg_left (upper 0 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ 1/2-p+q+3*penalty/8 by decide +kernel)
  have u₁ := Rat.mul_le_mul_of_nonneg_left (log_lower (x := mediumArgs 1) (by decide +kernel) hk)
    (show 0 ≤ p by decide +kernel)
  have u₂ := Rat.mul_le_mul_of_nonneg_left (upper 2 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ q by decide +kernel)
  have u₃ := Rat.mul_le_mul_of_nonneg_left (upper 3 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ aCut/theta+penalty by decide +kernel)
  have u₄ := Rat.mul_le_mul_of_nonneg_left (upper 4 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ aCut/theta by decide +kernel)
  change ( _ - p*_ + q*_ + _ + _)/2 ≤ ( _ - p*_ + q*_ + _ + _)/2
  simp only [ite_true,ite_false,reduceCtorEq]
  grind

def switchFactor : Rat := (1+3/(2*bCut*10777))*(1+eta)*(1+1/10^28)/2
def endpointAllowance : Rat := 14*eta/10777+1/10^26
def switchMain (c : Rat) := switchFactor*aCut*(1/theta+penalty/bCut)*(c+endpointAllowance)
def ordinary (j : Nat) := 14/(blockStart j)^2
def rectangles (j : Nat) := 7200/(blockStart j)^2+expCharge
def reserve (j : Nat) := 200/(blockStart j)^2
def slack : Rat := 1/10^23
def primeMeasure : Rat := 1/10^24
def mainTermsOrder : Nat := 48
def upperTotal := mediumMain mainTermsOrder + switchMain volumeCap

def margin (j : Nat) :=
  lowerMain mainTermsOrder-upperTotal-(17/50+upperTotal)*tau j-ordinary j-rectangles j-
    reserve j-primeMeasure-6*slack

def certifiedSurplus : Rat := 1228981980/10^15

theorem numerical_margin : certifiedSurplus < margin 0 := by decide +kernel

private theorem margin_after_decrease (fixed e p q : Rat) {f₀ fj a₀ aj b₀ bj c₀ cj : Rat}
    (f : fj ≤ f₀) (a : aj ≤ a₀) (b : bj ≤ b₀) (c : cj ≤ c₀) :
    fixed-f₀-a₀-(b₀+e)-c₀-p-q ≤ fixed-fj-aj-(bj+e)-cj-p-q := by grind

/-- The certified bound increases across every jump of the Bonferroni order. -/
theorem margin_step (j : Nat) : margin j ≤ margin (j+1) := by
  have pos : 0 < blockStart j := by have := block_min j; grind
  have grow : blockStart j ≤ blockStart (j+1) := by
    have eq : blockStart (j+1)=2*blockStart j := by simp only [blockStart,Rat.pow_succ]; grind
    grind
  have a := inverse_square_le pos grow 14 (by decide)
  have b := inverse_square_le pos grow 7200 (by decide)
  have c := inverse_square_le pos grow 200 (by decide)
  have decay : tau (j+1) ≤ tau j := by
    have d := delta_decrease j
    have nn := delta_nonneg (j+1)
    exact Rat.mul_le_mul_of_nonneg_left (show delta (j+1) ≤ delta j by grind)
      (show 0 ≤ invFloor by decide +kernel)
  have f := Rat.mul_le_mul_of_nonneg_left decay (show 0 ≤ 17/50+upperTotal by decide +kernel)
  exact margin_after_decrease _ _ _ _ f a b c

theorem uniform_margin (j : Nat) : margin 0 ≤ margin j := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih => exact Rat.le_trans ih (margin_step j)

structure RunFamily where
  base : SieveRun
  medium : List SieveRun
  switched : List SieveRun

/-- Precisely the external finite data and estimates. The rows to which the
    middle sieve is applied carry the exact tiny-prime filter in their weights.
    errorSum always uses original tail intersections, before either truncation.
    No final bracket, Chen count lower bound or representation is an input. -/
structure AnalyticEstimates (N j : Nat) where
  family : RunFamily
  L : Rat
  scale : Rat
  missed : Rat
  gapMultiplier : Rat
  level : 2 ≤ L
  scale_pos : 0 < scale
  gap_range : 0 ≤ gapMultiplier ∧ gapMultiplier ≤ 5
  base_valid : family.base.Valid L mertensUpper
  upper_valid : ∀ s ∈ family.medium ++ family.switched, s.Valid L mertensUpper
  base_tail : ∀ p ∈ family.base.small, family.base.dens p ≤ 1/31
  upper_tail : ∀ s ∈ family.medium ++ family.switched, ∀ p ∈ s.small, s.dens p ≤ 1/31
  bjs_lower : family.base.lowerEven (order j)
  bjs_gap : family.base.upperDifference (7+2*j) gapMultiplier
  bjs_upper : ∀ s ∈ family.medium ++ family.switched, s.upperEven (order j)
  lower_counts : family.base.sifted ≤ total (List.range N) (roughWeight N)
  medium_counts : total (List.range N) (mediumWeight N) ≤ total family.medium SieveRun.sifted
  triple_counts : total (List.range N) (tripleWeight N) ≤ total family.switched SieveRun.sifted + missed
  base_model : ∀ lo, (∃ n, ∀ k, n ≤ k → lo ≤ baseSample k) →
    scale*(lo-slack) ≤ family.base.mainTerm
  gap_model : family.base.modelMass*avoid family.base.dens family.base.small*gapMultiplier ≤ scale*(17/50)
  medium_model : ∀ hi, (∃ n, ∀ k, n ≤ k → mediumSample k ≤ hi) →
    total family.medium SieveRun.mainTerm ≤ scale*(hi+slack+primeMeasure)
  switch_model : ∀ c, (∀ i, switchSample i ≤ c) →
    total family.switched SieveRun.mainTerm ≤ scale*(switchMain c+slack)
  block_proxy : blockStart j ≤ L
  normalization : 8*(N : Rat) ≤ scale*L^2
  base_raw : family.base.errorSum (order j)*L^5 ≤ 3*(N : Rat)
  medium_raw : total family.medium (fun s => s.errorSum (order j))*L^5 ≤ (3/2)*(N : Rat)
  rectangle_count : (family.switched.length : Rat) ≤ 240*L
  rectangle_characters : ∀ s ∈ family.switched, Nonempty (CharacterRemainders N L (s.errorSum (order j)))
  exceptional_raw : (missed + total (List.range N) (defectWeight N))*expTerm (aCut*L) 6 ≤ 4*(N : Rat)

/-- This predicate is a hypothesis on a proof consumer. Its paper derivation
    uses GRH, the explicit linear sieve, the prime estimates and the large sieve.
    It is not a definition of the Dirichlet zero-location statement. -/
structure ExplicitAnalyticInputs : Prop where
  estimates : ∀ N j, 2 ∣ N → InBlock N j → CheckedBlock j → Nonempty (AnalyticEstimates N j)

private theorem sum_upper (xs : List SieveRun) (q L : Rat) (m : Nat)
    (h : ∀ s ∈ xs, s.sifted ≤ (1+q)*s.mainTerm+10*L*s.errorSum m) :
    total xs SieveRun.sifted ≤ (1+q)*total xs SieveRun.mainTerm+
      10*L*total xs (fun s => s.errorSum m) := by
  rw [← total_scale,← total_scale,← total_add]
  exact total_mono _ h

/-- Rational accounting, kept polymorphic in the numerical entries so that
    assembling the terms does not recompute the large quadrature fraction. -/
private theorem count_ledger {l t b m s g eb em es bs ms ss r med tr miss defect count : Rat}
    (hb : b-t*g-30*l*eb ≤ bs) (hm : ms ≤ (1+t)*m+10*l*em)
    (hs : ss ≤ (1+t)*s+10*l*es) (h₁ : bs ≤ r) (h₂ : med ≤ ms) (h₃ : tr ≤ ss+miss)
    (weights : r-med-tr-defect ≤ count) :
    b-t*g-(1+t)*m-(1+t)*s-10*l*(3*eb+em)-10*l*es-(miss+defect) ≤ count := by
  grind

private theorem model_ledger {scale l t b m s g eb em es losses count H M B G O R E e u : Rat}
    (low : scale*(H-u) ≤ b) (gap : t*g ≤ t*(scale*G))
    (med : (1+t)*m ≤ (1+t)*(scale*(M+u+e))) (sw : (1+t)*s ≤ (1+t)*(scale*(B+u)))
    (ord : 10*l*(3*eb+em) ≤ scale*O) (rect : 10*l*es ≤ scale*R)
    (loss : losses ≤ scale*(E+u))
    (counted : b-t*g-(1+t)*m-(1+t)*s-10*l*(3*eb+em)-10*l*es-losses ≤ count)
    (rounding : scale*((4+2*t)*u+(1+t)*e) ≤ scale*(6*u+e)) :
    scale*(H-(M+B)-(G+(M+B))*t-O-R-E-e-6*u) ≤ count := by
  grind

private theorem strict_le {x y z : Rat} (a : x < y) (b : y ≤ z) : x < z := by grind

theorem chen_block_lower {N j : Nat} (A : AnalyticEstimates N j) (gate : CheckedBlock j) :
    A.scale*certifiedSurplus < (chenCount N : Rat) := by
  let F := A.family
  have transfer (s : SieveRun) (ok : s.Valid A.L mertensUpper)
      (small : ∀ p ∈ s.small, s.dens p ≤ 1/31) :
      (s.upperEven (order j) → s.sifted ≤ (1+tau j)*s.mainTerm+10*A.L*s.errorSum (order j)) ∧
      (∀ cap, 0 ≤ cap ∧ cap ≤ 5 → s.lowerEven (order j) → s.upperDifference (7+2*j) cap →
        s.mainTerm-tau j*(s.modelMass*avoid s.dens s.small*cap)-30*A.L*s.errorSum (order j)
          ≤ s.sifted) := by
    have valid : s.Valid A.L massBound := {ok with smallMass := Rat.le_trans ok.smallMass gate.mass}
    have r := s.positive_transfer (3+j) A.L massBound invFloor A.level valid
      (run_inverse_floor ok small j gate.toSieveGates)
    have eq : 2*(3+j)+2=order j := by unfold order; omega
    have odd : 2*(3+j)+1=7+2*j := by omega
    simpa only [eq,odd,tau,delta] using r
  have base := (transfer F.base A.base_valid A.base_tail).2 A.gapMultiplier A.gap_range
    A.bjs_lower A.bjs_gap
  have up (s : SieveRun) (h : s ∈ F.medium++F.switched) :=
    (transfer s (A.upper_valid s h) (A.upper_tail s h)).1 (A.bjs_upper s h)
  have med := sum_upper F.medium (tau j) A.L (order j)
    (fun s hs => up s (List.mem_append_left _ hs))
  have sw := sum_upper F.switched (tau j) A.L (order j)
    (fun s hs => up s (List.mem_append_right _ hs))
  have lowMain := A.base_model (lowerMain mainTermsOrder) ⟨mainTermsOrder,lower_log_enclosure mainTermsOrder⟩
  have medMain := A.medium_model (mediumMain mainTermsOrder) ⟨mainTermsOrder,medium_log_enclosure mainTermsOrder⟩
  have swMain := A.switch_model volumeCap switch_midpoint_upper
  have tj := tau_nonneg j
  have tcap : tau j ≤ 1/500 := Rat.le_trans (tau_uniform j) (by decide +kernel)
  have cost := Rat.mul_le_mul_of_nonneg_left A.gap_model tj
  have plus : 0 ≤ 1+tau j := by grind
  have medCap := Rat.mul_le_mul_of_nonneg_left medMain plus
  have swCap := Rat.mul_le_mul_of_nonneg_left swMain plus
  have counted := count_ledger base med sw A.lower_counts A.medium_counts A.triple_counts (chen_weights N)
  have budget : (4+2*tau j)*slack+(1+tau j)*primeMeasure ≤ 6*slack+primeMeasure := by
    dsimp [slack,primeMeasure]; grind
  have corrected := Rat.mul_le_mul_of_nonneg_left budget (Rat.le_of_lt A.scale_pos)
  have hx : 0 < blockStart j := by have := block_min j; grind
  have ordinaryBd := normalized_ordinary hx A.block_proxy A.scale_pos A.normalization
    A.base_raw A.medium_raw
  have arg : 0 < aCut*A.L/8 := Rat.mul_pos (Rat.mul_pos (by decide +kernel)
    (show 0 < A.L by have := A.level; grind)) (by decide +kernel)
  have termPositive : 0 < expTerm (aCut*A.L/8) 48 :=
    Rat.mul_pos (Rat.pow_pos arg) (Rat.inv_pos.mpr (fac_pos _))
  have perRectangle (s : SieveRun) (hs : s ∈ A.family.switched) :
      s.errorSum (order j) ≤ (N : Rat)*(33*A.L/expTerm (aCut*A.L/8) 48+24/A.L^6) := by
    obtain ⟨costs⟩ := A.rectangle_characters s hs
    exact conductor_row_bound costs Rat.natCast_nonneg (by have := A.level; grind)
  have rectBd := normalized_rectangles A.family.switched (fun s => s.errorSum (order j))
    Rat.natCast_nonneg hx A.block_proxy A.scale_pos termPositive A.normalization
    A.rectangle_count perRectangle (gate.exponential A.L A.block_proxy)
  have exceptBd := normalized_exceptional (block_min j) A.block_proxy A.scale_pos
    A.normalization A.exceptional_raw
  have allowance : A.missed + total (List.range N) (defectWeight N) ≤ A.scale*(reserve j+slack) := by
    have h := Rat.mul_nonneg (Rat.le_of_lt A.scale_pos) (show 0 ≤ slack by decide +kernel)
    dsimp only [reserve]
    grind
  have finished : A.scale*margin j ≤ (chenCount N : Rat) :=
    model_ledger lowMain cost medCap swCap ordinaryBd rectBd
      allowance counted corrected
  exact strict_le (Rat.mul_lt_mul_of_pos_left (strict_le numerical_margin (uniform_margin j))
    A.scale_pos) finished

theorem chen_above_log_threshold (inputs : ExplicitAnalyticInputs) (N : Nat) (even : 2 ∣ N)
    (large : ExpLE 10777 N) : 0 < chenCount N := by
  obtain ⟨j,hj⟩ := locate_block large
  have gate := checked_block j
  obtain ⟨A⟩ := inputs.estimates N j even hj gate
  have lower := chen_block_lower A gate
  have pos := Rat.mul_pos A.scale_pos (show 0 < certifiedSurplus by decide +kernel)
  exact Rat.natCast_pos.mp (show 0 < (chenCount N : Rat) by grind)

/-- The even integer is a sum of a prime and a prime or semiprime. Either the
    exact log threshold or the outward-rounded log-log threshold suffices. -/
theorem chen_theorem_sub_ten (inputs : ExplicitAnalyticInputs) (N : Nat) (even : 2 ∣ N)
    (large : ExpLE 10777 N ∨ AboveLogLog N lambda) :
    ∃ p m, Prime p ∧ P2 m ∧ N=p+m := by
  apply (chenCount_pos_iff N).mp
  apply chen_above_log_threshold inputs N even
  rcases large with h | h
  · exact h
  · exact h 10777 (by decide) ⟨50,Rat.le_of_lt (certified_gates 0).logStart⟩

end ChenSubTenGRH
