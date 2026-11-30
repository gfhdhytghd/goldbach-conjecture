import TwoScaleSubQuarter1Plus1.Envelope

namespace TwoScaleSubQuarter1Plus1

def slack (θ : Rat) := min (θ-1/4) (1/12)
def blockExponent (θ : Rat) := min θ (1/2)
def shortScale (θ : Rat) := 3/4+3*slack θ/2
def centralExponent (θ : Rat) := slack θ/1000000
def modulusExponent (θ : Rat) := centralExponent θ/10000
def stripWidth (θ : Rat) := centralExponent θ/100
def gapExponent (θ : Rat) := modulusExponent θ/8
def rate (θ : Rat) := modulusExponent θ/16

theorem slack_bounds {θ : Rat} (h : 1/4 < θ) :
    0 < slack θ ∧ slack θ ≤ 1/12 ∧ slack θ ≤ blockExponent θ-1/4 := by
  unfold slack blockExponent
  simp only [Rat.min_def]
  split <;> split <;> grind

theorem schedule {θ : Rat} (h : 1/4 < θ) :
    let y := shortScale θ
    let b := blockExponent θ
    let w := centralExponent θ
    let l := modulusExponent θ
    let v := stripWidth θ
    let g := gapExponent θ
    let d := rate θ
    3/4 < y ∧ y ≤ 7/8 ∧ 0 < d ∧ d < g ∧ d < l/2-g ∧
    b-y/3 > 12*l ∧ 1-y+2*w < 1/4 ∧ 0 < w ∧ w < 1/10000000 ∧
    0 < v ∧ v < 1/1000 ∧ v/8 > 4*l+g ∧
    (w-2*l)/2 > 2*v+4*l+g ∧ (y-3/4)/2 > 2*v+7*l+g ∧
    1-b+8*l+2*l < 1-y/3 ∧ 4*l < w/2 := by
  obtain ⟨pa, ca, ba⟩ := slack_bounds h
  dsimp only [shortScale,centralExponent,modulusExponent,stripWidth,gapExponent,rate]
  repeat' apply And.intro
  all_goals grind

/-- Annular far edge, including floor slack and the family conductor factor. -/
theorem perturbed_montgomery {y t l u : Rat} (h : 1/5 ≤ u) (edge : t+2*l ≤ 3/4) :
    montgomery (t+2*l) u - (t-1+y)/2 ≤ -(y-3/4)/2 + l := by
  have := uniform_margin (y := y) h edge
  unfold peripheral at *
  grind

theorem near_one_strip {t y k l u : Rat} (id : k = t-1+y)
    (lo : 0 ≤ u) (hi : u ≤ 1/5) (ht : 0 ≤ t) (hy : 3/4 ≤ y) (hl : l ≤ 1/10000) :
    (2.01*(t+2*l)-1)*u-k/2 ≤ max (-k/2) (-7/100) := by
  by_cases s : 0 ≤ 2.01*(t+2*l)-1
  · have p := Rat.mul_le_mul_of_nonneg_left hi s
    grind
  · have p := Rat.mul_nonneg lo (show 0 ≤ 1-2.01*(t+2*l) by grind)
    grind

theorem benchmarks :
    rate (13/50) = 1/16000000000000 ∧ rate (7/25) = 3/16000000000000 ∧
    rate (7/24) = 1/3840000000000 ∧ rate (3/10) = 1/3200000000000 ∧
    (13/50 : Rat) < 7/24 ∧ (7/25 : Rat) < 7/24 := by decide +kernel

end TwoScaleSubQuarter1Plus1
