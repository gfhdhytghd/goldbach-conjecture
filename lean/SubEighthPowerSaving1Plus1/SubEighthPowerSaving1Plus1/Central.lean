import Std

namespace SubEighthPowerSaving1Plus1

open Std Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem product_defect (a b : K) (ha : a ≤ 1) (hb : b ≤ 1) :
    1-a-b+a*b = (1-a)*(1-b) ∧ 0 ≤ 1-a-b+a*b := by
  have := OrderedRing.mul_nonneg (by grind : 0 ≤ 1-a) (by grind : 0 ≤ 1-b)
  grind

/-- Each J variable includes the smooth physical convolution weight.
The inequalities use integrated terms, so the two linear slots may differ. -/
theorem zero_mixed_lower {square joint main gap : K}
    (s : -1 ≤ square) (pos : 0 ≤ joint) (defect : gap ≤ main-joint) :
    gap ≤ main + square*joint := by
  have := OrderedRing.mul_le_mul_of_nonneg_right s pos
  grind

/-- If exp(D/2) ≥ 1+D/2, the physical integral gives the displayed
rational majorant for the joint slot. This proves a uniform gap. -/
theorem joint_gap {square joint main D : K} (hs : -1 ≤ square)
    (hj : 0 ≤ joint) (lo : 0 ≤ D) (hi : D ≤ 1)
    (majorant : (2+D)*joint ≤ 2*main) :
    D*main ≤ 3*(main+square*joint) := by
  have := OrderedRing.mul_nonneg lo hj
  have defect : 0 ≤ main-joint := by grind
  have := OrderedRing.mul_nonneg (show 0 ≤ 1-D by grind) defect
  have := OrderedRing.mul_le_mul_of_nonneg_right hs hj
  grind

theorem missing_conductor_factor {s j z : K} (hs : -1 ≤ 3*s) (p : 0 ≤ z) (h : z ≤ j) :
    2*j ≤ 3*(j+s*z) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right hs p
  grind

theorem small_mixed_lower {c s j left right both : K}
    (cm : 365*c ≤ 1) (sm : -1 ≤ 365*s)
    (p₁ : 0 ≤ left) (p₂ : 0 ≤ right) (p₃ : 0 ≤ both)
    (h₁ : left ≤ j) (h₂ : right ≤ j) (h₃ : both ≤ j) (pj : 0 < j) :
    99*j < 100*(j-c*(left+right)+s*both) := by
  have := OrderedRing.mul_le_mul_of_nonneg_right cm (show 0 ≤ left+right by grind)
  have := OrderedRing.mul_le_mul_of_nonneg_right sm p₃
  grind

/-- The signed, normalized real model after singular-series completion.
The first branch retains a varying gap; the mixed branch has a constant margin. -/
theorem signed_model_lower {c s j left right both D : K}
    (pj : 0 < j) (pl : 0 ≤ left) (pr : 0 ≤ right) (pb : 0 ≤ both)
    (hl : left ≤ j) (hr : right ≤ j) (hb : both ≤ j) (lo : 0 ≤ D) (hi : D ≤ 1)
    (alternatives : (c=0 ∧ -1 ≤ s ∧ (2+D)*both ≤ 2*j) ∨ (365*c ≤ 1 ∧ -1 ≤ 365*s)) :
    D*j ≤ 4*(j-c*(left+right)+s*both) := by
  obtain ⟨zero, hs, weighted⟩ | ⟨hc, hs⟩ := alternatives
  · have h := joint_gap hs pb lo hi weighted
    have := OrderedRing.mul_nonneg lo (show 0 ≤ j by grind)
    rw [zero]
    grind
  · have h := small_mixed_lower hc hs pl pr pb hl hr hb pj
    have := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0 ≤ j by grind)
    grind

/-- A square comparison suffices for the conductor bound, even over a field
without a square-root operation. -/
theorem conductor_ratio {r c : Rat} (hr : 400000 < r) (hs : c*c*r ≤ 3) :
    c < 1/365 := by
  apply Classical.byContradiction
  intro fail
  have p : 1/365 ≤ c := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right p (by grind : 0 ≤ c)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (c := (1/365 : Rat)) p (by decide +kernel)
  have h₃ : (1/133225 : Rat) ≤ c*c := by grind
  have := Rat.mul_le_mul_of_nonneg_right h₃ (by grind : 0 ≤ r)
  grind

/-- Graham detector at long height up to X^(2/5-a+ω). The larger
number .401 includes the common modulus and the Gamma-tail buffer. -/
theorem detector_margins :
    let h : Rat := 1/1000000
    let u : Rat := 1/1000000000
    4.45*0.401/1000+2/1000000000000 < (0.002 : Rat) ∧
    0.035*(u/h-1)+0.017+0.002 < -0.01 ∧
    0.015*(2*u/h-1)+0.002+0.002 < -0.01 ∧
    (0.07 : Rat)*10/9 < 0.08 ∧ 2.01*0.401/(1-6*u) < 0.81 ∧
    1/4 < (1-6*u)/(8*0.401) ∧
    1-1.05*0.81-0.10 > (0.04 : Rat) ∧ 3/5-1.05*0.01-0.10 > (0.48 : Rat) ∧
    1+2*(0.035-0.015)/0.001 < (100 : Rat) := by decide +kernel

/-- The fixed-modulus Jutila bound can be summed over Q, spending one
extra ω. At the middle-strip left end Montgomery still saves a/4. -/
theorem central_bulk {a t : Rat} (pos : 0 < a) (cap : a ≤ 1/100)
    (ht : t ≤ 2/5-a/2) :
    let w := a/1000000000000
    let u := (1/1000000000 : Rat)
    (1-2.01*t)*u-w > w ∧ (1-2.5*t)/5 ≥ a/4 ∧
    1/2-t > w ∧ (3/5-2.5*(4*w))*u-w > w := by
  dsimp only
  grind

end SubEighthPowerSaving1Plus1
