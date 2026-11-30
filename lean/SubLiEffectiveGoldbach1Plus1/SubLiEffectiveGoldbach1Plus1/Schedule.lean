import Std
import Init.Grind.Ordered.Field

namespace SubLiEffectiveGoldbach1Plus1
open Lean.Grind

def critical : Rat := 146881/34336
def cross : Rat := 4/45
def switchDepth : Rat := 47/480
def den (v : Rat) := (1-2*v)*(1-4*v)
def num (v : Rat) := 3*(3-4*v)/4
def fullSlope (v : Rat) := num v / den v
def meanSlope (v : Rat) := 1+fullSlope v/2

private theorem dpos {v : Rat} (hv : v ≤ 1/5) : 0 < den v := by
  exact Rat.mul_pos (by grind only) (by grind only)

private theorem slope_eq {v : Rat} (hv : v ≤ 1/5) : fullSlope v*den v = num v :=
  Rat.div_mul_cancel (Rat.ne_of_gt (dpos hv))

theorem full_monotone {v w : Rat} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ 1/5) :
    fullSlope v ≤ fullSlope w := by
  have ha := slope_eq (Rat.le_trans hvw hw)
  have hb := slope_eq hw
  have hp := Rat.mul_pos (dpos (Rat.le_trans hvw hw)) (dpos hw)
  refine Rat.le_of_mul_le_mul_right ?_ hp
  have ea : fullSlope v*(den v*den w) = num v*den w := by
    have h := congrArg (fun x => x*den w) ha; grind only
  have eb : fullSlope w*(den v*den w) = num w*den v := by
    have h := congrArg (fun x => x*den v) hb; grind only
  rw [ea,eb]
  have factor : 0 ≤ 14-24*w-24*v+32*v*w := by
    have := Rat.mul_nonneg hv (Rat.le_trans hv hvw); grind only
  have := Rat.mul_nonneg (show 0 ≤ w-v by grind only) factor
  unfold num den; grind only

theorem low_regular {B v : Rat} (hB : critical < B) (hv : 0 ≤ v) (hz : v ≤ cross) :
    21/32 < (B-meanSlope v)*(1-6*v) := by
  have m := full_monotone hv hz (show cross ≤ 1/5 by decide +kernel)
  have price : 0 < 1-6*v := by unfold cross at hz; grind only
  have gap : 45/32 < B-meanSlope v := by
    rw [show fullSlope cross = (16065/4292 : Rat) by decide +kernel] at m
    unfold critical at hB; unfold meanSlope; grind only
  have p := (Rat.mul_lt_mul_right price).mpr gap
  unfold cross at hz; grind only

/-- A factored cubic certifies every interior depth of the transition interval. -/
theorem transition_regular {B v : Rat} (hB : critical < B)
    (hz : cross ≤ v) (hb : v ≤ switchDepth) : 1/8 < (B-meanSlope v)*v := by
  unfold cross at hz; unfold switchDepth at hb
  have hu : v ≤ 1/5 := by grind only
  have dp := dpos hu
  have pos : 0 < v := by grind only
  have mon := (Rat.mul_lt_mul_right pos).mpr hB
  suffices h : 1/8 ≤ (critical-meanSlope v)*v by grind only
  refine Rat.le_of_mul_le_mul_right ?_ dp
  have se := slope_eq hu
  have sev := congrArg (fun t => t*v) se
  have eqn : ((critical-meanSlope v)*v-1/8)*den v =
      (v-4/45)*(45/4-289035/2146*v+225090/1073*v*v)/8 := by
    unfold critical meanSlope den num at *; grind only
  have delta : 0 ≤ 47/480-v := by grind only
  have price : 0 ≤ 289035/2146-225090/1073*(47/480+v) := by grind only
  have q := Rat.mul_nonneg delta price
  have factor : 0 ≤ 45/4-289035/2146*v+225090/1073*v*v := by grind only
  have p := Rat.mul_nonneg (show 0 ≤ v-4/45 by grind only) factor
  grind only

/-- The scalar higher-depth and family-wide Tiny strips, including the frozen total count. -/
theorem other_regular {B : Rat} (hB : critical < B) :
    (fullSlope (1/100)+21/32/(1-6*(1/100)) < B) ∧
    3+(1/8)/switchDepth < B ∧ 18/5+(1/8)/(1/5) < B ∧ 3/2+1/8 < B/2 := by
  have h : fullSlope (1/100)+21/32/(1-6*(1/100)) < critical ∧
      3+(1/8)/switchDepth < critical ∧ 18/5+(1/8)/(1/5) < critical ∧
      3/2+1/8 < critical/2 := by decide +kernel
  grind only

/-- Single-modulus counting versus the full family with the ratio weight.
k is the gcd exponent and t >= 7/8 has been weakened to 7/8. -/
theorem linear_polygon {α θ k : Rat} (hk : k ≤ θ) (_hd : k ≤ α) :
    2*α ≤ 42*θ/17 ∨ 4*α-12*(7/8)*(θ+α-2*k) ≤ 42*θ/17 := by
  by_cases e : 2*α ≤ 42*θ/17
  · exact Or.inl e
  · exact Or.inr (by grind only)

theorem linear_strips {B : Rat} (hB : critical < B) :
    2 + (21/16)/(1-6*(1/100)) < B ∧ 21/17 + (21/16)/(1-6*(1/12)) < B ∧
    21/17 + (1/4)/(1/12) < B ∧ 12/5+(1/4)/(1/5) < B ∧ 1+1/4 < B/2 ∧ 4 < B := by
  have h : (2 : Rat)+(21/16)/(1-6*(1/100)) < critical ∧
      21/17+(21/16)/(1-6*(1/12)) < critical ∧ 21/17+(1/4)/(1/12) < critical ∧
      12/5+(1/4)/(1/5) < critical ∧ 1+1/4 < critical/2 ∧ 4 < critical := by decide +kernel
  grind only

theorem tiny_linear {α θ k v : Rat} (hk : k ≤ θ) (hd : k ≤ α)
    (hv : 0 ≤ v) (hc : v ≤ 1/100) :
    4*α*v-(7/8)*(θ+α-2*k) ≤ 4*θ*v := by
  have p := Rat.mul_nonneg (show 0 ≤ α-k by grind only) (show 0 ≤ 7/8-4*v by grind only)
  have q := Rat.mul_nonneg (show 0 ≤ θ-k by grind only) hv
  grind only

theorem tiny_regular {B v : Rat} (hB : critical < B) (hv : 0 ≤ v) (hcut : v ≤ 1/100) :
    21/32 < (B-fullSlope v)*(1-6*v) := by
  have m := full_monotone hv hcut (by decide +kernel)
  rw [show fullSlope (1/100)= (925/392 : Rat) by decide +kernel] at m
  have price : 0 < 1-6*v := by grind only
  have gap : 1 < B-fullSlope v := by unfold critical at hB; grind only
  have := (Rat.mul_lt_mul_right price).mpr gap
  grind only

theorem high_regular {B v : Rat} (hB : critical < B) :
    (switchDepth ≤ v → 1/8 < (B-3)*v) ∧ (1/5 ≤ v → 1/8 < (B-18/5)*v) := by
  obtain ⟨_,hj,hb,_⟩ := other_regular hB
  unfold switchDepth at hj ⊢
  constructor
  · intro h; have := Rat.mul_nonneg (show 0 ≤ v-47/480 by grind only)
        (show 0 ≤ B-3 by grind only); grind only
  · intro h; have := Rat.mul_nonneg (show 0 ≤ v-1/5 by grind only)
        (show 0 ≤ B-18/5 by grind only); grind only

theorem linear_low_all {α θ k v : Rat} (hθ : θ ≤ 1/2) (hk : k ≤ θ) (hd : k ≤ α)
    (hp : 0 ≤ v) (hx : v ≤ 1/12) :
    2*α*v ≤ (21/17)*v ∨ 4*α*v-(7/8)*(θ+α-2*k) ≤ (21/17)*v := by
  have n : 0 ≤ θ+α-2*k := by grind only
  have slack := Rat.mul_nonneg n (show 0 ≤ 1-12*v by grind only)
  rcases linear_polygon hk hd with h | h
  · exact Or.inl (Rat.mul_le_mul_of_nonneg_right (by grind only) hp)
  · have := Rat.mul_le_mul_of_nonneg_right (show 4*α-12*(7/8)*(θ+α-2*k) ≤ 21/17 by grind only) hp
    exact Or.inr (by grind only)

theorem linear_middle_all {α θ k B v : Rat} (hα : α ≤ 1) (hθ : θ ≤ 1/2)
    (hk : k ≤ θ) (hd : k ≤ α) (hx : 1/12 ≤ v) (hB : critical < B) :
    2*α*v-B*v < -1/4 ∨ 4*α*v-(7/8)*(θ+α-2*k)-B*v < -1/4 := by
  obtain ⟨_,_,hmid,_,_,hfour⟩ := linear_strips hB
  have p := Rat.mul_nonneg (show 0 ≤ v-1/12 by grind only) (show 0 ≤ B-2*α by grind only)
  have q := Rat.mul_nonneg (show 0 ≤ v-1/12 by grind only) (show 0 ≤ B-4*α by grind only)
  rcases linear_low_all (v := 1/12) hθ hk hd (by decide +kernel) (by decide +kernel) with h | h
  · exact Or.inl (by grind only)
  · exact Or.inr (by grind only)

theorem concrete_padding :
    critical+(1/10000) < 107/25 ∧ (4 : Rat)+(15/8)/(32*(1-6*(1/100))) < critical := by
  decide +kernel

/-- Huxley--Jutila (5.5) has a strict gap, and the four terms of (5.6)
fit the ceiling on the entire critical length rectangle. -/
theorem restricted_detector_endpoint {A y : Rat} (hA : 4/5 ≤ A) (h₁ : A ≤ 1)
    (hy : 2 ≤ y) (h₃ : y ≤ 3) :
    y*(1+1/200) < (4*A-3)*(16+2-8/3) ∧
    4*(1-A) ≤ 2*(1-A)*y ∧ 8*(1-2*A)+2*y ≤ 2*(1-A)*y ∧
    14-18*A+y/2 ≤ 2*(1-A)*y ∧ 6*(13-18*A)+3*y ≤ 2*(1-A)*y := by
  have hfirst := Rat.mul_nonneg (show 0 ≤ 1-A by grind only) (show 0 ≤ y-2 by grind only)
  have hmid := Rat.mul_nonneg (show 0 ≤ A by grind only) (show 0 ≤ 3-y by grind only)
  have hthird := Rat.mul_nonneg (show 0 ≤ 2*A-3/2 by grind only) (show 0 ≤ 3-y by grind only)
  have hlast := Rat.mul_nonneg (show 0 ≤ 1+2*A by grind only) (show 0 ≤ 3-y by grind only)
  grind only

theorem ordinary_regular_budget {B : Rat} (h : 21/4 < B) :
    3 + (3/2)/(1-6*(1/18)) < B ∧ 3 + (1/8)/(1/18) < B ∧
    15/4+5/8 < B ∧ (19/21 : Rat) = 1-1/(2*(21/4)) := by grind only

theorem completion_budget {f cut loss ν B : Rat}
    (h : cut = 1-f/2-loss) (hs : ν*B < loss) :
    ν*B+cut-1 < -f/2 := by grind only

/-- Each candidate denominator at the crossing depth is affine in f. -/
theorem sharp_within_envelope {saving B f : Rat} (hf : 0 ≤ f) (_hf' : f ≤ 1)
    (he : meanSlope cross + f/(4*cross) ≤ B ∨
      meanSlope cross + (3*(2+3*f)/8)/(2*(1-6*cross)) ≤ B)
    (h₁ : saving*B ≤ f) (h₂ : saving*B ≤ 1-f) : saving ≤ 17168/146881 := by
  rw [show meanSlope cross = (1+(16065/4292:Rat)/2) by decide +kernel] at he
  unfold cross at he
  apply Classical.byContradiction; intro hn
  have ha : 17168/146881 < saving := by grind
  have hp : 0 < B := by rcases he with h | h <;> grind only
  have := (Rat.mul_lt_mul_right hp).mpr ha
  rcases he with h | h <;> grind only

theorem attain_limit {saving : Rat} (h : saving < 17168/146881) :
    ∃ B : Rat, critical < B ∧ saving*B < 1/2 := by
  let B := critical + (17168/146881-saving)
  refine ⟨B, ?_, ?_⟩
  · unfold B; grind only
  · have p := Rat.mul_pos (show 0 < 17168/146881-saving by grind only)
        (show 0 < critical-saving by unfold critical; grind only)
    unfold B critical at *; grind only

theorem fixed_exponents :
    critical < 107/25 ∧ (129713/146881 : Rat) = 1-1/(2*critical) ∧
    (1-1/(2*(107/25 : Rat))) + 11/13375 = 221/250 ∧
    (221/250 : Rat) < 9/10 ∧ (9/10 : Rat) < 10/11 ∧ (10/11 : Rat) < 91/100 ∧ (91/100 : Rat) < 457/500 := by decide +kernel

end SubLiEffectiveGoldbach1Plus1
