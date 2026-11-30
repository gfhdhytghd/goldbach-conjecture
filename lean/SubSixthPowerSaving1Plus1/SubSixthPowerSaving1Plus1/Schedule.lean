import Std

namespace SubSixthPowerSaving1Plus1

def cutoff : Rat := 37/159
def boundary : Rat := 74/477
def slack (θ : Rat) := min (θ-boundary) (1/100)
def blockExponent (θ : Rat) := boundary + slack θ
def rate (θ : Rat) := slack θ / 1600000000000000000000

theorem schedule_target {θ : Rat} (hθ : boundary < θ) :
    0 < slack θ ∧ slack θ ≤ 1/100 ∧ blockExponent θ ≤ θ := by
  unfold blockExponent slack
  simp only [Rat.min_def]
  split <;> grind

theorem rate_pos {θ : Rat} (hθ : boundary < θ) : 0 < rate θ := by
  have := (schedule_target hθ).1
  unfold rate
  grind

theorem rate_le_target {θ : Rat} (hθ : boundary < θ) : rate θ ≤ θ := by
  obtain ⟨_,_,h⟩ := schedule_target hθ
  unfold blockExponent boundary at *
  unfold rate
  grind

theorem scales {a : Rat} (pos : 0 < a) (cap : a ≤ 1/100) :
    let y := 2/3+a
    let b := boundary+a
    let w := a/100000000
    let l := a/100000000000000000000
    let v := w/100000
    let g := l/8
    2/3 < y ∧ y < 7/10 ∧ cutoff*y < b ∧ b < y/4 ∧
    1000000*l < b-cutoff*y ∧ 1-y+2*w < 0.34 ∧
    0 < l/16 ∧ l/16 < g ∧ l/16 < l/2-g ∧ l/16 < w/2 ∧
    4*l+g < v/50 ∧ 2*v+4*l+g < w/2000 ∧
    w < 1/1000000000 ∧ 5*l < b ∧ w < b-4*l ∧ 3*w < y-g := by
  dsimp [boundary, cutoff] at *
  repeat' apply And.intro
  all_goals grind

theorem short_range {h p : Rat} (lo : cutoff < h) (hi : h ≤ 1/4)
    (_small : 0 < p) (slackP : 1000000*p < h-cutoff) :
    1/5 < h-2*p ∧ 4*p < h-2*p ∧ 5*(h-3*p)>1 ∧ 4*(h-3*p)>2/3 ∧
    1-h > 2/3 ∧ 2*p < (1-h)/6 := by
  unfold cutoff at *
  grind

theorem joint_threshold {b : Rat} :
    (∃ y : Rat, 2/3 < y ∧ cutoff*y < b) ↔ boundary < b := by
  unfold cutoff boundary
  constructor
  · rintro ⟨y,_,_⟩; grind
  · intro good
    exact ⟨2/3+(b-74/477), by grind, by grind⟩

theorem benchmarks :
    (74/477 : Rat) < 17/107 ∧ (17/107 : Rat) < 7/43 ∧ (7/43 : Rat) < 1/6 ∧
    (1/6 : Rat) < 17/100 ∧ (17/100 : Rat) < 2/11 ∧ (2/11 : Rat) < 3/16 ∧
    (3/16 : Rat) < 8/41 ∧ (37/159 : Rat) < 7/30 ∧ (7/30 : Rat) < 8/33 := by
  decide +kernel

end SubSixthPowerSaving1Plus1
