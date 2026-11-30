import Std

/-! AO4 exponent arithmetic. An ordinate deficit is a numerical input here.
The analytic zero distribution enters the manuscript through cited theorems. -/
namespace Sub325SignedMellinShort1Plus1

def candidateBoundary : Rat := 17/150
def slack (θ : Rat) : Rat := min (θ - candidateBoundary) (1/100)
def blockExponent (θ : Rat) : Rat := candidateBoundary + slack θ
def candidateRate (θ : Rat) : Rat := slack θ / 16000000000000

theorem schedule_target {θ : Rat} (hθ : candidateBoundary < θ) :
    0 < slack θ ∧ slack θ ≤ 1/100 ∧ blockExponent θ ≤ θ := by
  unfold slack blockExponent
  simp only [slack, Rat.min_def]
  split <;> grind

theorem rate_pos {θ : Rat} (hθ : candidateBoundary < θ) : 0 < candidateRate θ := by
  have := (schedule_target hθ).1
  unfold candidateRate
  grind

theorem rate_le_target {θ : Rat} (hθ : candidateBoundary < θ) : candidateRate θ ≤ θ := by
  obtain ⟨h, _, hh⟩ := schedule_target hθ
  unfold blockExponent candidateBoundary at hh
  unfold candidateRate
  grind

theorem schedule_projection (b : Rat) :
    (∃ y : Rat, 17/30 < y ∧ y/5 < b) ↔ candidateBoundary < b := by
  unfold candidateBoundary
  constructor
  · rintro ⟨y, h₁, h₂⟩
    grind
  · intro hb
    exact ⟨17/30 + (b - 17/150), by grind, by grind⟩

theorem closed_endpoint {y b : Rat}
    (central : 17/30 ≤ y) (short : y/5 ≤ b) (cap : b ≤ candidateBoundary) :
    y = 17/30 ∧ b = 17/150 := by
  unfold candidateBoundary at cap
  grind

theorem benchmark_membership :
    [3/25, 59/500, 2/17, 7/60, 23/200, 11/95, 29/250].all
      (fun θ => decide (candidateBoundary < θ ∧ blockExponent θ ≤ θ ∧ 0 < candidateRate θ)) := by
  decide +kernel

theorem short_schedule {a : Rat} (ha : 0 < a) (_cap : a ≤ 1/100) :
    let y := 17/30+a
    let b := 17/150+a
    let w := a/100000
    let l := a/1000000000000
    0 < l ∧ 2*l < w ∧ b < y/4 ∧ y/5 + 1000000*l < b ∧
    y-b = 34/75 ∧ 4*l < b ∧ 2*w < y ∧ 2*l < b-4*l ∧
    w < b-4*l ∧ l+w < y ∧ y-b+8*l < 1/2 ∧ w/2 > l/16 := by
  dsimp
  repeat' apply And.intro
  all_goals grind

/-- The CGL first height base is dominated by the second at q ≤ T^12. -/
theorem density_base {c t : Rat} (hc : c ≤ 12*t) :
    7*c/3+2*t ≤ 30*(c+t)/13 := by grind

/-- The zero-free theorem is used only to supply the inequality on u. -/
theorem sparse_modes_empty {u v : Rat} (gap : 1/8 ≤ u) (cut : v < 1/8) :
    ¬ u ≤ v := by grind

theorem central_middle {a u c t : Rat} (ha : 0 < a) (hu : 1/8 ≤ u)
    (hc : c ≤ a/100000) (ht : t ≤ 13/30-a+2*(a/100000)) :
    (30*(c+t)/13-1)*u + 4*(a/100000) ≤ -a/4 := by
  have hu' := Rat.mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 1-30*(c+t)/13 by grind)
  grind

theorem central_endpoints {a : Rat} (ha : 0 < a) (_cap : a ≤ 1/100) :
    1-(17/30+a)+4*(a/100000)-1/2 ≤ -a/4 ∧
    4*(a/100000)-(17/30+a)/8 ≤ -a/4 ∧
    -(a/4)+2*(a/100000) < -(a/5) := by grind

theorem annular_middle {a u c t : Rat} (ha : 0 < a) (_cap : a ≤ 1/100)
    (hu : 1/8 ≤ u) (hc : c ≤ a/1000000000000)
    (ht : t ≤ 34/75+9*(a/1000000000000)) :
    (30*(c+t)/13-2*(17/30+a))*u + 1/1000 ≤ -1/125 := by
  have hu' := Rat.mul_le_mul_of_nonneg_left hu
    (show 0 ≤ 2*(17/30+a)-30*(c+t)/13 by grind)
  grind

theorem annular_total {a c t : Rat} (ha : 0 < a) (_cap : a ≤ 1/100)
    (hc : c ≤ a/1000000000000) (ht : t ≤ 34/75+9*(a/1000000000000)) :
    c+t-(17/30+a)+1/1000 ≤ -1/125 := by grind

/-- Squared short norm to short norm, then all centers, a divisor-bounded long
box and the polylogarithmic box count. Losses are in base X. -/
theorem fourier_pairing_budget {a : Rat} (_ha : 0 < a) (cap : a ≤ 1/100) :
    let l := a/1000000000000;
    -1/125 + l + 1/10000 < -2/300 ∧
    -1/300 + 1/10000 + 2*l + 1/10000 < -1/400 ∧
    l/16 < 1/400 ∧ l/16 < l/2 := by
  dsimp
  repeat' apply And.intro
  all_goals grind

theorem central_density_contact :
    (30/13*(1-17/30)-1)*(3/10 : Rat) = 0 ∧
    (3/(1+3/10)*(1-17/30)-1)*(3/10 : Rat) = 0 := by decide +kernel

end Sub325SignedMellinShort1Plus1
