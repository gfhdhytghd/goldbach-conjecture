import Std

namespace Sub325FactoredDualShort1Plus1

def cutoff : Rat := 1/5
def candidateBoundary : Rat := 17/150
def slack (θ : Rat) : Rat := min (θ-candidateBoundary) (1/100)
def blockExponent (θ : Rat) := candidateBoundary + slack θ
def derivativeOrder (a : Rat) : Nat := 4*(a.den+1)
def dilation (a : Rat) : Nat := (derivativeOrder a+1)*2^derivativeOrder a
def candidateSaving (a : Rat) : Rat := (a/1000000000000)/(dilation a : Rat)
def candidateRate (θ : Rat) : Rat := candidateSaving (slack θ)/160000000000

theorem schedule_target {θ : Rat} (hθ : candidateBoundary < θ) :
    0 < slack θ ∧ slack θ ≤ 1/100 ∧ blockExponent θ ≤ θ := by
  unfold blockExponent slack
  simp only [Rat.min_def]
  split <;> grind

theorem order_large {a : Rat} (ha : 0 < a) :
    4 ≤ (derivativeOrder a : Rat)*a := by
  have npos : (0 : Int) < a.num := by
    have h := Rat.num_nonneg.mpr (Rat.le_of_lt ha)
    have ne : a.num ≠ 0 := fun h => (Rat.ne_of_gt ha) (Rat.num_eq_zero.mp h)
    omega
  have n1 := Rat.intCast_le_intCast.mpr (show (1 : Int) ≤ a.num by omega)
  have hd := Rat.natCast_pos.mpr a.den_pos
  have eq : a * (a.den : Rat) = (a.num : Rat) := by
    conv => lhs; lhs; rw [← Rat.num_divInt_den a, Rat.divInt_eq_div]
    apply Rat.div_mul_cancel
    simpa using (Rat.ne_of_gt hd)
  unfold derivativeOrder
  simp only [Rat.natCast_mul, Rat.natCast_add]
  grind

theorem candidate_saving_range {a : Rat} (pos : 0 < a) :
    0 < candidateSaving a ∧ candidateSaving a ≤ a/1000000000000 := by
  have hp : 0 < dilation a := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have hp' := Rat.natCast_pos.mpr hp
  have hone : (1 : Rat) ≤ (dilation a : Rat) := Rat.natCast_le_natCast.mpr hp
  have eq := Rat.div_mul_cancel (a := a/1000000000000) (Rat.ne_of_gt hp')
  change candidateSaving a * (dilation a : Rat) = a/1000000000000 at eq
  have positive : 0 < candidateSaving a := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_le_mul_of_nonneg_right (show candidateSaving a ≤ 0 by grind) (Rat.le_of_lt hp')
    grind
  have := Rat.mul_le_mul_of_nonneg_left hone (Rat.le_of_lt positive)
  exact ⟨positive, by grind⟩

theorem rate_pos {θ : Rat} (hθ : candidateBoundary < θ) : 0 < candidateRate θ := by
  have := (candidate_saving_range (schedule_target hθ).1).1
  unfold candidateRate
  grind

theorem rate_le_target {θ : Rat} (hθ : candidateBoundary < θ) : candidateRate θ ≤ θ := by
  obtain ⟨pos,_,hb⟩ := schedule_target hθ
  have hp := (candidate_saving_range pos).2
  unfold blockExponent candidateBoundary at hb
  unfold candidateRate
  grind

/-- Candidate parameters. This arithmetic does not supply the annular estimate. -/
theorem candidate_scales {a : Rat} (pos : 0 < a) (cap : a ≤ 1/100) :
    let y := 17/30+a
    let b := candidateBoundary+a
    let w := a/1000000000000
    let s := candidateSaving a
    let v := s/100000
    let l := v/100000
    let g := l/8
    cutoff*y < b ∧ b < y/4 ∧ 1000000*l < b-cutoff*y ∧
    0 < l/16 ∧ 4*l+g < v/50 ∧ 2*v+6*l+g < w/4 ∧
    w-2*l < a/2 ∧ a/2 < y-b ∧ y-b+8*l < 1/2 ∧
    5*b-y=4*a ∧ 1-y+4*w < 217/500 := by
  obtain ⟨_,_⟩ := candidate_saving_range pos
  dsimp only [candidateBoundary, cutoff]
  repeat' apply And.intro
  all_goals grind

end Sub325FactoredDualShort1Plus1
