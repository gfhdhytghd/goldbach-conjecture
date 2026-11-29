import ExceptionalSetGRH.GeometricTelescoping

namespace ExceptionalSetGRH
open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- Trial divisibility specification, with the usual exclusion of 0 and 1. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def IsExceptional (k : Nat) : Prop :=
  4 ≤ k ∧ k % 2 = 0 ∧ ¬ ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p+q = k

noncomputable def exceptional (k : Nat) : Bool := @decide _ (Classical.propDecidable (IsExceptional k))

@[simp] theorem exceptional_spec {k : Nat} : exceptional k = true ↔ IsExceptional k := by
  classical
  simp [exceptional]

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Number of exceptional even integers in [4,x]. -/
noncomputable def exceptionalCount (s : RealScale R) (x : R) : Nat :=
  (List.range (s.floorNat x+1)).countP exceptional

/-- Exactly the integer frequencies in (lower,upper], with no repeated endpoint. -/
def blockFrequencies (s : RealScale R) (lower upper : R) : List Nat :=
  (List.range (s.floorNat upper - s.floorNat lower)).map (s.floorNat lower + 1 + ·)

theorem RealScale.floor_mono (s : RealScale R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    s.floorNat a ≤ s.floorNat b := by
  have h := s.floor_le a ha
  have h' := s.lt_succ b
  have := OrderedRing.lt_of_natCast_lt_natCast (R := R) (s.floorNat a) (s.floorNat b+1)
    (Std.lt_of_le_of_lt (Std.le_trans h hab) h')
  omega

theorem count_block (s : RealScale R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    exceptionalCount s b = exceptionalCount s a + (blockFrequencies s a b).countP exceptional := by
  have lower := s.floor_mono ha hab
  have hr : s.floorNat b + 1 = (s.floorNat a + 1) + (s.floorNat b - s.floorNat a) := by omega
  unfold exceptionalCount blockFrequencies
  rw [hr, List.range_add, List.countP_append]

theorem count_mono (s : RealScale R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    exceptionalCount s a ≤ exceptionalCount s b := by
  have := count_block s ha hab
  omega

end ExceptionalSetGRH
