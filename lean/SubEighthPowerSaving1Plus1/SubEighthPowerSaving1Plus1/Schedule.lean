import Std

namespace SubEighthPowerSaving1Plus1

def cutoff : Rat := 1/5
def boundary : Rat := 3/25
def slack (θ : Rat) : Rat := min (θ-boundary) (1/100)
def blockExponent (θ : Rat) := boundary + slack θ
def derivativeOrder (a : Rat) : Nat := 4*(a.den+1)
def dilation (a : Rat) : Nat := (derivativeOrder a+1)*2^derivativeOrder a
def physicalSaving (a : Rat) : Rat := (a/1000000000000)/(dilation a : Rat)
def rate (θ : Rat) : Rat := physicalSaving (slack θ)/160000000000

theorem schedule_target {θ : Rat} (hθ : boundary < θ) :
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

theorem physical_rate_range {a : Rat} (pos : 0 < a) :
    0 < physicalSaving a ∧ physicalSaving a ≤ a/1000000000000 := by
  have hp : 0 < dilation a := Nat.mul_pos (Nat.succ_pos _) (Nat.pow_pos (by decide))
  have hp' := Rat.natCast_pos.mpr hp
  have hone : (1 : Rat) ≤ (dilation a : Rat) := Rat.natCast_le_natCast.mpr hp
  have eq := Rat.div_mul_cancel (a := a/1000000000000) (Rat.ne_of_gt hp')
  change physicalSaving a * (dilation a : Rat) = a/1000000000000 at eq
  have positive : 0 < physicalSaving a := by
    apply Classical.byContradiction
    intro bad
    have := Rat.mul_le_mul_of_nonneg_right (show physicalSaving a ≤ 0 by grind) (Rat.le_of_lt hp')
    grind
  have := Rat.mul_le_mul_of_nonneg_left hone (Rat.le_of_lt positive)
  exact ⟨positive, by grind⟩

theorem rate_pos {θ : Rat} (hθ : boundary < θ) : 0 < rate θ := by
  have := (physical_rate_range (schedule_target hθ).1).1
  unfold rate
  grind

theorem rate_le_target {θ : Rat} (hθ : boundary < θ) : rate θ ≤ θ := by
  obtain ⟨pos,_,hb⟩ := schedule_target hθ
  have hp := (physical_rate_range pos).2
  unfold blockExponent boundary at hb
  unfold rate
  grind

theorem scales {a : Rat} (pos : 0 < a) (cap : a ≤ 1/100) :
    let y := 3/5+a
    let b := boundary+a
    let w := a/1000000000000
    let s := physicalSaving a
    let v := s/100000
    let l := v/100000
    let g := l/8
    3/5 < y ∧ y ≤ 61/100 ∧ cutoff*y < b ∧ b < y/4 ∧
    1000000*l < b-cutoff*y ∧ 1-y+4*w ≤ 2/5-a/2 ∧
    0 < l/16 ∧ l/16 < g ∧ l/16 < l/2-g ∧ l/16 < w/2 ∧
    4*l+g < v/50 ∧ 2*v+4*l+g < s ∧ 2*v+6*l+g < w/4 ∧
    5*l < b ∧ w < b-4*l ∧ 3*w < y-g ∧ 1/2+g < y := by
  obtain ⟨h₁,h₂⟩ := physical_rate_range pos
  dsimp only [boundary, cutoff]
  repeat' apply And.intro
  all_goals grind

theorem short_range {h p : Rat} (lo : cutoff < h) (hi : h ≤ 1/4)
    (_small : 0 < p) (slackP : 1000000*p < h-cutoff) :
    1/5 < h-2*p ∧ 4*p < h-2*p ∧ 5*(h-3*p)>1 ∧ 4*(h-3*p)>2/3 ∧
    1-h > 2/3 ∧ 2*p < (1-h)/6 := by
  unfold cutoff at *
  grind

theorem joint_threshold {b : Rat} :
    (∃ y : Rat, 3/5 < y ∧ cutoff*y < b) ↔ boundary < b := by
  unfold cutoff boundary
  constructor
  · rintro ⟨y,_,_⟩; grind
  · intro good
    exact ⟨3/5+(b-3/25), by grind, by grind⟩

theorem benchmarks :
    (3/5 : Rat)*(1/5) = 3/25 ∧ (3/25 : Rat) < 1/8 ∧
    (1/8 : Rat) < 3/23 ∧ (3/23 : Rat) < 2/15 ∧ (2/15 : Rat) < 37/265 := by decide +kernel

end SubEighthPowerSaving1Plus1
