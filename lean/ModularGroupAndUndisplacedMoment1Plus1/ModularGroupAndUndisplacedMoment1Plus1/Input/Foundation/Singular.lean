prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Stripping

namespace Dispersion
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Partial twin-prime product for odd primes p through t+2. -/
def twinPartial (R : Type) [Field R] : Nat → R
  | 0 => 1
  | t+1 =>
    let n : R := (t: R)+2
    twinPartial R t * (if TruePrime (t+3) then (n-1)*(n+1)/(n*n) else 1)

/-- Comparison with the telescoping product over every integer n >= 2. -/
theorem twin_partial_lower (t : Nat) : (t:R)+2 ≤ (2*((t:R)+1))*twinPartial R t := by
  induction t with
  | zero => simp only [twinPartial, Semiring.natCast_zero]; grind
  | succ t ih =>
    let n : R := (t:R)+2
    have ht := OrderedRing.natCast_nonneg (R := R) (a := t)
    have hn : 0 < n := by dsimp [n]; grind
    have hp : 0 < n+1 := by grind
    have den := OrderedRing.mul_pos hn hn
    let b : R := (n-1)*(n+1)/(n*n)
    have eqn : b*(n*n) = (n-1)*(n+1) := Field.div_mul_cancel (Preorder.ne_of_gt den)
    have b1 : b ≤ 1 := (Field.IsOrdered.mul_le_mul_iff_of_pos_right (c := n*n) den).mp (by grind)
    have prodpos : 0 ≤ twinPartial R t := by
      apply Classical.byContradiction
      intro h
      have hneg : twinPartial R t < 0 := by grind
      have hh := OrderedRing.mul_neg_of_pos_of_neg (by grind : (0:R) < 2*((t:R)+1)) hneg
      grind
    have scaled := OrderedRing.mul_le_mul_of_nonneg_right ih (Std.le_of_lt hp)
    have scaledEq := congrArg (fun z => 2*twinPartial R t*z) eqn
    have bh : n+1 ≤ 2*n*(twinPartial R t*b) := by
      apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (c := n) hn).mp
      dsimp [n] at scaledEq scaled ⊢
      grind
    simp only [twinPartial,Semiring.natCast_succ]
    change (t:R)+1+2 ≤ 2*((t:R)+1+1)*(twinPartial R t*(if TruePrime (t+3) then b else 1))
    split
    next => dsimp [n] at bh; grind
    next =>
      have hb := OrderedRing.mul_le_mul_of_nonneg_left b1 prodpos
      have hnb := OrderedRing.mul_le_mul_of_nonneg_left hb (by grind : (0:R) ≤ 2*n)
      dsimp [n] at bh hnb; grind

/-- Greatest lower bound characterization of the usual infinite product.
Only existence of the scalar limit is supplied by the ambient real model. -/
structure TwinProduct (R : Type) [Field R] [LE R] where
  value : R
  below : ∀ t, value ≤ twinPartial R t
  greatest : ∀ c, (∀ t, c ≤ twinPartial R t) → c ≤ value

theorem twin_constant_lower (C : TwinProduct R) : (1:R)/2 ≤ C.value := by
  apply C.greatest
  intro t
  have ht := OrderedRing.natCast_nonneg (R := R) (a := t)
  have hp := twin_partial_lower (R := R) t
  have den : (0:R) < 2*((t:R)+1) := by grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (c := 2*((t:R)+1)) den).mp
  have half : ((1:R)/2)*2 = 1 := Field.div_mul_cancel (by grind)
  grind

def localFactors (R : Type) [Field R] (N : Nat) : Nat → R
  | 0 => 1
  | j+1 => localFactors R N j *
      if TruePrime (j+3) ∧ (j+3) ∣ N then 1+((j:R)+1)⁻¹ else 1

theorem local_factors_lower (N j : Nat) : (1:R) ≤ localFactors R N j := by
  induction j with
  | zero => exact Std.le_refl _
  | succ j ih =>
    simp only [localFactors]
    split
    next =>
      have hj := OrderedRing.natCast_nonneg (R := R) (a := j)
      have h := Field.IsOrdered.inv_nonneg_iff.mpr (by grind : (0:R) ≤ (j:R)+1)
      have := OrderedRing.mul_nonneg h (a := ((j:R)+1)⁻¹) (b := localFactors R N j) (by grind)
      grind
    next => grind

def singularSeries (C : TwinProduct R) (N : Nat) : R :=
  if 2 ∣ N then 2*C.value*localFactors R N N else 0

theorem singular_series_positive (C : TwinProduct R) (N : Nat) (even : 2 ∣ N) :
    0 < 2*C.value ∧ 2*C.value ≤ singularSeries C N := by
  have low := twin_constant_lower C
  have hh : ((1:R)/2)*2 = 1 := Field.div_mul_cancel (by grind)
  have hpos : 0 < 2*C.value := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left (local_factors_lower (R := R) N N) (Std.le_of_lt hpos)
  exact ⟨hpos,by rw [singularSeries, ite_eq_left even]; grind⟩

end Dispersion
