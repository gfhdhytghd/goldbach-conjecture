import Std
import Init.Grind.Ordered.Field

set_option maxRecDepth 16384

namespace SubLuEffectiveGoldbach1Plus1.Schedule

abbrev budget : Rat := 3867/1000
abbrev width : Rat := 100/387
abbrev tiny : Rat := 1/100
abbrev z : Rat := 4/45
abbrev b : Rat := 23/200
abbrev bulk : Rat := 5/26
abbrev A : Rat := 12/5

/-- Numerators in Pintz (2.9) over (1-2v)(1-4v), before the 3/4. -/
theorem pintz_diagonal (α v : Rat) :
    (α*(1-4*v)+2*α+2*(1-α)*(1-2*v)) +
    (α*(1-4*v)+2*(1-α)*(1-2*v)) = 4*(1-2*v) := by grind only

/-- The unweighted full-family curve on the strip reaching depth 1/100,
after clearing its two positive denominators. -/
theorem tiny_full_curve {v : Rat} (_hv : 0 ≤ v) (hi : v ≤ tiny) :
    0 < (1-2*v)*(1-4*v) ∧
    3*(3-4*v) ≤ 4*(925/392)*((1-2*v)*(1-4*v)) := by
  have h := Rat.mul_nonneg (show 0 ≤ tiny-v by grind only)
    (show 0 ≤ 2187-3700*(tiny+v) by grind only)
  have hden := Rat.mul_pos (show 0 < 1-2*v by grind only) (show 0 < 1-4*v by grind only)
  constructor
  · exact hden
  · grind only

theorem repulsion_numerators {θ κ : Rat} (hθ : θ ≤ 1/2) (hk : κ ≤ θ) :
    3*(2+3*θ)/8 ≤ 21/16 ∧ 3*(3*θ+2*κ)/8 ≤ 15/16 := by grind only

theorem hybrid_detector {σ : Rat} (h : 21/26 ≤ σ) :
    0 < 13*σ-9 ∧ 3 ≤ 2*(13*σ-9) ∧ 0 < 5*σ-1 ∧ 6 ≤ 2*(5*σ-1) := by grind only

/-- The range and height detector has two affine faces; both meet at alpha=1-t.
No division at the change of face or at t=1. -/
theorem height_polygon {α t : Rat} (_ha : 0 ≤ α) (hb : α ≤ 1) (ht : 0 ≤ t) :
    (t ≤ 1 → (1+α)*t + min t (1-α) ≤ t*(3-t)) ∧
    (1 ≤ t → (1+α)*t + min t (1-α) ≤ 2*t) := by
  constructor
  · intro ht1
    by_cases h : α ≤ 1-t
    · have := Rat.mul_nonneg (a := 1-t-α) (b := t) (by grind only) ht
      have := Std.min_le_left (a := t) (b := 1-α); grind only
    · have := Rat.mul_nonneg (a := α-(1-t)) (b := 1-t) (by grind only) (by grind only)
      have := Std.min_le_right (a := t) (b := 1-α); grind only
  · intro ht1
    have := Rat.mul_nonneg (a := 1-α) (b := t-1) (by grind only) (by grind only)
    have := Std.min_le_right (a := t) (b := 1-α); grind only

/-- Huxley's common-divisor detector in a linear term (x is log_P(d/g),
y is log_P(h/g)). pay is the repulsion surcharge per v. -/
theorem linear_polygon {v κ x y pay : Rat} (_hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (cap : 2*A*v+pay*v ≤ 1) :
    A*(κ+2*x)*v-x-y+pay*x*v ≤ A*κ*v := by
  have := Rat.mul_nonneg hx (show 0 ≤ 1-(2*A*v+pay*v) by grind only)
  grind only

theorem linear_relative_strip {v : Rat} (_lo : 0 ≤ v) (hi : v ≤ 1/10) :
    2*A*v*(1-6*v)+3*v/4 ≤ 1-6*v ∧
    15/16 < (budget-A/2)*(1-6*v) := by
  have h := Rat.mul_nonneg (show 0 ≤ 12/25-2*A*v by grind only) (show 0 ≤ 1-6*v by grind only)
  grind only

theorem linear_page_strip {v : Rat} (lo : 1/10 ≤ v) (hi : v ≤ 1/5) :
    2*A*v ≤ 1 ∧ 1/4 < (budget-A/2)*v := by grind only

theorem regular_relative {v : Rat} (_lo : 0 ≤ v) (hi : v ≤ z) :
    3/2 < (budget-45/32)*(1-4*v) ∧ 21/32 ≤ (45/32)*(1-6*v) := by grind only

theorem jutila_page {v : Rat} (lo : b ≤ v) :
    1/8 < (budget-(3-2*v))*v := by
  have := Rat.mul_nonneg (a := v-b) (b := v+b) (by grind only) (by grind only)
  grind only

theorem huxley_page {v : Rat} (lo : bulk ≤ v) :
    1/8 < (budget-198/65)*v ∧ A ≤ 198/65 ∧ A*(3-A*v)/2 ≤ 198/65 := by grind only

theorem pointed_budgets :
    (925/392 : Rat)+21/16/(1-6*tiny) < budget ∧
    (925/392 : Rat)+(15/8)/10/(1-6*tiny) < budget ∧
    (A+5/4 < budget) ∧ (5/2 : Rat) < budget ∧
    (budget+3/1000 : Rat) = 387/100 ∧
    (5/2 : Rat)-387/100 < -1/2 ∧ (9/2 : Rat)-3*(387/100)/2 < -1/2 ∧
    width < 2/5 ∧ width < 4/9 := by decide +kernel

theorem global_witness : width/2-4/31 = 2/11997 ∧ (31/4 : Rat)*(4/31) = 1 ∧
    (27/31 : Rat) < 109/125 ∧ (109/125 : Rat) < 879/1000 := by decide +kernel

/-- The three-way budget includes the modulus permitted by the fixed-rectangle
estimate. The displayed witness attains its cap. -/
theorem optimum {fw sw η : Rat} (noClose : (31/4)*η ≤ 1)
    (_small : η ≤ sw-fw) (_large : η ≤ fw) : η ≤ 4/31 := by grind only

theorem joint_split (g w : Rat) :
    min g (w-g) ≤ w/2 ∧ min (w/2) (w-w/2) = w/2 := by
  constructor
  · have := Std.min_le_left (a := g) (b := w-g)
    have := Std.min_le_right (a := g) (b := w-g)
    grind only
  · have e : w-w/2 = w/2 := by grind only
    rw [e, Std.min_self]

theorem admissible_splits {f : Rat} (lo : 387/775 < f) (hi : f ≤ 1/2) :
    4/31 < f*width ∧ 4/31 < width-f*width := by grind only

theorem local_split {θ : Rat} (low : 1-width < θ) (high : θ ≤ 1) :
    let g := (θ-1+width)/2
    0 < g ∧ g ≤ width/2 ∧ width-g-(1-θ)=g := by dsimp; grind only

theorem local_witness : (1-width : Rat) = 287/387 ∧ 287/387 < (78/100 : Rat) ∧
    (1/250 : Rat) < (3/4-1+width)/2 ∧ (1/250 : Rat) < 4/31 := by decide +kernel

def transition (v : Rat) := -15468*v*v+2867*v-125

theorem transition_cleared (v : Rat) :
    transition v = 1000*((budget*v-1/8)*(1-4*v)-3*v/2) := by unfold transition; grind only

theorem transition_positive {v : Rat} (lo : z ≤ v) (hi : v ≤ b) : 0 < transition v := by
  have r : 0 < transition b := by decide +kernel
  have t := Rat.mul_nonneg (show 0 ≤ b-v by grind only)
    (show 0 ≤ 15468*(v+b)-2867 by grind only)
  have eqn : transition v = transition b+(b-v)*(15468*(v+b)-2867) := by
    unfold transition; grind only
  rw [eqn]
  exact Std.lt_of_lt_of_le r (by simpa only [Rat.add_zero] using ((Rat.add_le_add_left (c := transition b)).mpr t))

end SubLuEffectiveGoldbach1Plus1.Schedule
