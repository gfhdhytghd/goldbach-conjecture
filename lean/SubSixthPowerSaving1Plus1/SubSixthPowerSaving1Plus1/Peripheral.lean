import SubSixthPowerSaving1Plus1.MinorArcs

namespace SubSixthPowerSaving1Plus1

open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Cleared short-slot density envelopes; z is the exponent of the weighted count. -/
theorem field_short_bulk {y k l u z : K} (hu : 0 ≤ u)
    (small : 201*(k+2*l) ≤ 200*y-4) (middle : 125*(k+2*l) ≤ 100*y-2)
    (mode : 100*z = (201*(k+2*l)-200*y)*u ∨ 2*z = (5*(k+2*l)-4*y)*u) :
    25*z ≤ -u := by
  rcases mode with h | h
  · have := OrderedRing.mul_le_mul_of_nonneg_right small hu
    grind
  · have := OrderedRing.mul_le_mul_of_nonneg_right middle hu
    grind

theorem field_total {y k l u : K} (ypos : 0 ≤ y) (half : 1 ≤ 2*u)
    (edge : 25*(k+2*l) ≤ 25*y-1) : 25*(k+2*l-2*y*u) ≤ -1 := by
  have := OrderedRing.mul_le_mul_of_nonneg_right half ypos
  grind

theorem field_old_long_edge {t y A : K} (time : 0 ≤ t) (density : 2 ≤ A) :
    2*t ≤ A*t ∧ 2*t-1-(t-1+y) = t-y := by
  have := OrderedRing.mul_le_mul_of_nonneg_right density time
  grind

theorem short_slopes {a k : Rat} (lo : 0 ≤ a) (hi : a ≤ 1/100)
    (edge : k ≤ (2/3+a)-(boundary+a)+8*(a/100000000000000000000)) :
    let y := 2/3+a
    let l := a/100000000000000000000
    201*(k+2*l) ≤ 200*y-4 ∧ 125*(k+2*l) ≤ 100*y-2 ∧
    25*(k+2*l) ≤ 25*y-1 ∧ 2.01*(k+2*l) < 2 := by
  dsimp [boundary] at *
  grind

/-- m is the exponent of the larger bilinear variable. L=Y/N, B=Y/M. -/
theorem physical_lengths {a m : Rat} (lo : 0 < a) (mlo : 1/2 ≤ m) (mhi : m ≤ 2/3) :
    a ≤ 2/3+a-m ∧ 1/6 ≤ 2/3+a-(1-m) ∧ 1/3 ≤ 2/3+a-1/3 := by grind

/-- All three terms of the explicit eighth derivative test, in base X.
Natural interval length is X^j and phase variation is X^f. -/
theorem eighth_derivative {w j f : Rat} (wpos : 0 < w) (wcap : w ≤ 1/100)
    (len : 1/7 ≤ j) (phaseLo : w/2 ≤ f) (phaseHi : f ≤ 1) :
    -j/128 ≤ -w/300 ∧ (f-8*j)/254 ≤ -w/300 ∧ -f/128 ≤ -w/300 := by grind

theorem physical_charge {w : Rat} (pos : 0 < w) :
    (-w/300+10*(w/10000000))/2 + w/10000000 < -w/2000 ∧
    (-w/4+10*(w/10000000))/2 + w/10000000 < -w/2000 := by grind

theorem balanced_physical_obstruction {y : Rat} (hy : y ≤ 2/3) :
    y-(1/3+1/3) ≤ 0 := by grind

/-- The physical prime sum has a smooth large variable, a single bilinear
variable, or a product in the balanced bilinear range. -/
theorem physical_grouping (mob smooth : List Rat)
    (norm : (mob++smooth).sum = 1) (pos : ∀ x ∈ mob++smooth, 0 ≤ x)
    (cut : ∀ x ∈ mob, x ≤ 1/5) :
    (∃ x ∈ smooth, 2/3 < x) ∨
    (∃ x ∈ mob++smooth, 1/3 ≤ x ∧ x ≤ 2/3) ∨
    (∃ left right, mob++smooth = left++right ∧ 1/3 ≤ right.sum ∧ right.sum ≤ 2/3) := by
  by_cases big : ∃ x ∈ smooth, 2/3 < x
  · exact Or.inl big
  by_cases one : ∃ x ∈ mob++smooth, 1/3 ≤ x ∧ x ≤ 2/3
  · exact Or.inr (Or.inl one)
  have tiny : ∀ x ∈ mob++smooth, 0 ≤ x ∧ x < 2*(1/6 : Rat) := by
    intro x mem
    refine ⟨pos x mem, ?_⟩
    have hi : x ≤ 2/3 := by
      rcases List.mem_append.mp mem with a | b
      · have := cut x a; grind
      · apply Classical.byContradiction
        intro h
        exact big ⟨x,b,by grind⟩
    apply Classical.byContradiction
    intro bad
    exact one ⟨x,mem,by grind,hi⟩
  rcases tiny_group _ (by decide +kernel : 0 < (1/6 : Rat)) tiny with low | ⟨r,l,eq,lo,hi⟩
  · grind
  · exact Or.inr (Or.inr ⟨l,r,eq,by grind,by grind⟩)

/-- What changing just the short slope would do in the old two-zero proof.
The unsaved long critical line still requires 1-b < y. -/
theorem old_long_with_this_minor {b : Rat} :
    (∃ y : Rat, 1-b < y ∧ cutoff*y < b) ↔ 37/196 < b := by
  unfold cutoff
  constructor
  · rintro ⟨_,_,_⟩; grind
  · intro h; exact ⟨159/196, by grind, by grind⟩

theorem short_slope_switches (b y : Rat) :
    ((5/2)*(y-b) < 2*y ↔ y < 5*b) ∧
    ((12/5)*(y-b) < 2*y ↔ y < 6*b) ∧
    ((7/3)*(y-b) < 2*y ↔ y < 7*b) ∧
    ((30/13)*(y-b) < 2*y ↔ 2*y < 15*b) := by grind

/-- Logarithms of the two bases in Chen–Gupta–Li Theorem 1.2 and the
remaining excess over the total zero count at the old critical-line edge. -/
theorem conductor_height_density {q t : Rat} (small : q ≤ 12*t) :
    (7*q/3+2*t)-30*(q+t)/13 = (q-12*t)/39 ∧
    7*q/3+2*t ≤ 30*(q+t)/13 ∧ 30*t/(2*13)-t = 2*t/13 := by grind

end SubSixthPowerSaving1Plus1
