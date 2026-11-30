import SubFifthPowerSaving1Plus1.Envelope

namespace SubFifthPowerSaving1Plus1

def boundary : Rat := 8/41
def shortScale : Rat := 33/41
def blockExponent (θ : Rat) := min θ (1/4)
def slack (θ : Rat) := blockExponent θ - boundary
def rate (θ : Rat) := slack θ / 16000000000000

theorem block_range {θ : Rat} (h : boundary < θ) :
    boundary < blockExponent θ ∧ blockExponent θ ≤ 1/4 ∧ blockExponent θ ≤ θ := by
  unfold blockExponent boundary at *
  simp only [Rat.min_def]
  split <;> grind

theorem rate_pos {θ : Rat} (h : boundary < θ) : 0 < rate θ := by
  have := (block_range h).1
  unfold rate slack
  grind

theorem annular_schedule {b : Rat} (hb : boundary < b) (cap : b ≤ 1/4) :
    let y := shortScale
    let a := b-boundary
    let w := a/1000000
    let l := a/1000000000000
    let v := w/100
    let g := l/8
    let d := l/16
    0 < d ∧ d < g ∧ d < l/2-g ∧ d < w/2 ∧
    1-y+2*w < 1/4 ∧ 3/4 < y ∧ y < 1 ∧ y < 5*b ∧
    1-b+10*l < y ∧ w < 1/10000000 ∧ v < 1/1000 ∧
    v/25 > 4*l+g ∧ (w-2*l)/2 > 2*v+4*l+g ∧
    (y-3/4)/2 > 2*v+7*l+g ∧ (y-(1-b))/2 > 2*v+11*l+g ∧
    7/100 > 2*v+4*l+g := by
  dsimp [boundary, shortScale] at *
  repeat' apply And.intro
  all_goals grind

theorem short_budget {b t : Rat} (hb : boundary < b) (_cap : b ≤ 1/4)
    (edge : t ≤ 1-b+8*((b-boundary)/1000000000000)) :
    let y := shortScale
    let l := (b-boundary)/1000000000000
    let k := t-1+y
    2.01*(k+2*l) < 2*y-2/25 ∧
    2.5*(k+2*l) < 2*y-2/25 ∧ k+2*l < y-2/25 ∧ 2.01*(k+2*l) < 2 := by
  dsimp [shortScale,boundary] at *
  grind

theorem long_middle_strips {t y u l : Rat} (lo : 1/5 ≤ u) (hi : u ≤ 1/2) :
    montgomery (t+2*l) u - (t-1+y)/2 ≤ max (-(y-3/4)/2+l) ((t-y)/2+2*l) := by
  by_cases edge : t+2*l ≤ 3/4
  · have := uniform_margin (y := y) lo edge
    unfold peripheral at *
    grind
  · have := outer_margin (y := y) lo hi (show 3/4 ≤ t+2*l by grind)
    unfold peripheral at *
    grind

theorem benchmarks :
    rate (49/250) = (49/250-8/41)/16000000000000 ∧
    rate (1/5) = 1/3280000000000000 ∧ (8/41 : Rat) < 49/250 ∧
    (49/250 : Rat) < 1/5 ∧ (7/36 : Rat) < 8/41 ∧
    (3/16 : Rat) < 8/41 ∧ (1/6 : Rat) < 8/41 := by decide +kernel

end SubFifthPowerSaving1Plus1
