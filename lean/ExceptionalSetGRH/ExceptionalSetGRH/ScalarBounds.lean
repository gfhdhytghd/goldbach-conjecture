import ExceptionalSetGRH.BesselReduction
import Init.Grind.FieldNormNum
import Init.Grind.Ordered.Field

namespace ExceptionalSetGRH
open Std Lean.Grind Field.NormNum
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem rat_nonneg {q : Rat} (h : 0 ≤ q) : 0 ≤ (ofRat q : R) := by
  have num := OrderedRing.nonneg_intCast_of_nonneg (R := R) _ (Rat.num_nonneg.mpr h)
  have den := OrderedRing.natCast_nonneg (R := R) (a := q.den)
  unfold ofRat
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg num (Field.IsOrdered.inv_nonneg_iff.mpr den)

theorem rat_pos {q : Rat} (h : 0 < q) : 0 < (ofRat q : R) := by
  have num : 0 < q.num := by
    have := Rat.num_nonneg.mpr (Rat.le_of_lt h)
    have hn : q.num ≠ 0 := fun hz => (Preorder.ne_of_gt h) (Rat.num_eq_zero.mp hz)
    omega
  have den := OrderedRing.pos_natCast_of_pos (R := R) q.den (Nat.pos_of_ne_zero q.den_nz)
  unfold ofRat
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ num) (Field.IsOrdered.inv_pos_iff.mpr den)

theorem rat_le {q t : Rat} (h : q ≤ t) : (ofRat q : R) ≤ ofRat t := by
  have := rat_nonneg (R := R) ((Rat.le_iff_sub_nonneg q t).mp h)
  rw [ofRat_sub] at this
  grind

theorem rat_lt {q t : Rat} (h : q < t) : (ofRat q : R) < ofRat t := by
  have := rat_pos (R := R) ((Rat.lt_iff_sub_pos q t).mp h)
  rw [ofRat_sub] at this
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ofRat_one : (ofRat 1 : R) = 1 := (ofNat_eq (α := R) 1).symm

theorem le_of_sq_le_sq {x y : R} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  apply Classical.byContradiction
  intro h'
  have := OrderedRing.mul_pos (a := x-y) (b := x+y) (by grind) (by grind)
  grind

/-- Complete the square before adding the inside and outside arc energies. -/
theorem split_energy {outer core v p q : R}
    (sep : core < outer) (factor : (outer-core)*v = outer*core) :
    core*(p+q)^2 ≤ outer*p^2+v*q^2 := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (c := outer-core) (by grind)).mp
  have h := OrderedRing.sq_nonneg (a := (outer-core)*p-core*q)
  have hq := congrArg (· * q^2) factor
  grind

end ExceptionalSetGRH
