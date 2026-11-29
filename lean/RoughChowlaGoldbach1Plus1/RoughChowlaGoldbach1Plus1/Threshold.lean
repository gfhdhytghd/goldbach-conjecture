import Std

namespace RoughChowlaGoldbach1Plus1

/-- Rational strict upper cut of the positive square root of 3. -/
def aboveSqrtThree (t : Rat) : Prop := 0 < t ∧ 3 < t^2

/-- The reflected rational cut for the exact algebraic number 2 − √3. -/
def belowBVRoot (I : Rat) : Prop := aboveSqrtThree (2-I)

theorem rational_BV_threshold (I : Rat) (hI : I ≤ 1) :
    (8*I < (1+I)^2 + (1-I)^2 ↔ 0 < I^2-4*I+1) ∧
    (0 < I^2-4*I+1 ↔ belowBVRoot I) := by
  unfold belowBVRoot aboveSqrtThree
  grind

/-- Strict, integer-checkable isolation of 2 − √3 between adjacent millionths. -/
theorem root_isolation :
    belowBVRoot (267949/1000000) ∧
    (0 : Rat) < 2-267950/1000000 ∧ (2-267950/1000000 : Rat)^2 < 3 := by
  unfold belowBVRoot aboveSqrtThree
  decide +kernel

open Lean.Grind Std in
/-- In *any* linearly ordered commutative ring containing a positive square root
    s of 3, the lower root is the actual element 2 − s. -/
theorem quadratic_threshold {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
    [LawfulOrderLT F] [OrderedRing F] (s I : F) (hs : 0 < s) (hsq : s^2 = 3) (hI : I ≤ 1) :
    (0 < I^2-4*I+1 ↔ I < 2-s) ∧ (2-s)^2-4*(2-s)+1 = 0 := by
  have hplus : 0 < 2-I+s := by grind
  have eqn : (2-I-s)*(2-I+s) = I^2-4*I+1 := by grind
  constructor
  · rw [← eqn, OrderedRing.mul_pos_iff]
    grind
  · grind

open Lean.Grind Std in
theorem bv_quadratic_positive {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
    [LawfulOrderLT F] [OrderedRing F] (s I : F) (hs : 0 < s) (hsq : s^2 = 3)
    (below : I < 2-s) : 0 < I^2-4*I+1 := by
  have h₁ : 0 < 2-I-s := by grind
  have h₂ : 0 < 2-I+s := by grind
  have := OrderedRing.mul_pos h₁ h₂
  grind

open Lean.Grind Std in
/-- A denominator-cleared enclosure of the actual root in any such ring. -/
theorem ordered_root_isolation {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
    [LawfulOrderLT F] [OrderedRing F] (s : F) (hs : 0 < s) (hsq : s^2 = 3) :
    267949 < (2-s)*1000000 ∧ (2-s)*1000000 < 267950 := by
  constructor
  · apply Classical.byContradiction
    intro h
    have h₁ : 0 ≤ 1000000*s-1732051 := by grind
    have h₂ : 0 ≤ 1000000*s+1732051 := by grind
    have := OrderedRing.mul_nonneg h₁ h₂
    grind
  · apply Classical.byContradiction
    intro h
    have h₁ : 0 ≤ 1732050-1000000*s := by grind
    have h₂ : 0 ≤ 1732050+1000000*s := by grind
    have := OrderedRing.mul_nonneg h₁ h₂
    grind

theorem biased_model (I : Rat) :
    (1+I)^2 + (1-I)^2 = 2*(1+I^2) ∧
    2*(1-I^2) + (1+I)^2 + (1-I)^2 = 4 := by grind

end RoughChowlaGoldbach1Plus1
