import Std
import Init.Grind.FieldNormNum
import Init.Grind.Ordered.Field

namespace ShortIntervalGoldbach
open Std Lean.Grind Field.NormNum
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Pure Std interface for the three real operations used in the statement. -/
structure RealScale (R : Type) [Field R] [LE R] [LT R] where
  floorNat : R → Nat
  floor_le : ∀ x, 0 ≤ x → (floorNat x : R) ≤ x
  lt_succ : ∀ x, x < ((floorNat x + 1 : Nat) : R)
  sqrt : R → R
  sqrt_nonneg : ∀ x, 0 ≤ x → 0 ≤ sqrt x
  sqrt_sq : ∀ x, 0 ≤ x → sqrt x ^ 2 = x
  log : R → R
  log_mono : ∀ {a b}, 0 < a → a ≤ b → log a ≤ log b
  log_mul : ∀ {a b}, 0 < a → 0 < b → log (a*b) = log a + log b
  log_tangent : ∀ {a}, 0 < a → log a ≤ a - 1

theorem sq_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  have := OrderedRing.mul_nonneg (a := b-a) (b := b+a) (by grind) (by grind)
  grind

theorem le_of_square {a b : R} (hb : 0 ≤ b) (h : a^2 ≤ b^2) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_pos (a := a-b) (b := a+b) (by grind) (by grind)
  grind

theorem cube_mono {a b : R} (ha : 0 ≤ a) (h : a ≤ b) : a^3 ≤ b^3 := by
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right (sq_mono ha h) ha
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left h (OrderedRing.sq_nonneg (a := b))
  grind

theorem rat_nonneg {a : Rat} (h : 0 ≤ a) : 0 ≤ (ofRat a : R) := by
  have hn := OrderedRing.nonneg_intCast_of_nonneg (R := R) _ (Rat.num_nonneg.mpr h)
  have hd := OrderedRing.natCast_nonneg (R := R) (a := a.den)
  unfold ofRat
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg hn (Field.IsOrdered.inv_nonneg_iff.mpr hd)

theorem rat_le {a b : Rat} (h : a ≤ b) : (ofRat a : R) ≤ ofRat b := by
  have hh := rat_nonneg (R := R) ((Rat.le_iff_sub_nonneg a b).mp h)
  rw [ofRat_sub] at hh
  grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem cast_frac (a b : Nat) [IsCharP R 0] :
    (ofRat ((a:Rat)/b) : R) = (OfNat.ofNat a:R)/(OfNat.ofNat b:R) := by
  rw [ofRat_div, ← ofNat_eq, ← ofNat_eq]

theorem RealScale.sqrt_pos (s : RealScale R) {x : R} (hx : 0 < x) : 0 < s.sqrt x := by
  have := s.sqrt_nonneg x (Preorder.le_of_lt hx)
  have := s.sqrt_sq x (Preorder.le_of_lt hx)
  grind

theorem pow_positive {x : R} (hx : 0 < x) (k : Nat) : 0 < x^k := by
  induction k with
  | zero => grind
  | succ k hk =>
    rw [Semiring.pow_succ]
    exact OrderedRing.mul_pos hk hx

theorem RealScale.log_power (s : RealScale R) {x : R} (hx : 0 < x) (n : Nat) :
    s.log (x^n) = (n:R)*s.log x := by
  have h1 := s.log_mul (a := 1) (b := 1) (by grind) (by grind)
  induction n with
  | zero => simp [Semiring.pow_zero, Semiring.natCast_zero, Semiring.zero_mul] <;> grind
  | succ n ih =>
    rw [Semiring.pow_succ, s.log_mul (pow_positive hx n) hx, ih, Semiring.natCast_succ]
    grind

theorem RealScale.log_pow_two (s : RealScale R) (n : Nat) :
    s.log ((2:R)^n) = (n:R)*s.log 2 := s.log_power (by grind) n

/-- Obtain the numerical log(2) brackets from the ordinary log laws.
Both power comparisons are exact closed rational computations. -/
theorem RealScale.log_two (s : RealScale R) :
    (69/100 : R) ≤ s.log 2 ∧ s.log 2 ≤ (1387/2000 : R) := by
  let a : R := 2049387/2048000
  let b : R := 12731/12800
  have a0 : 0 < a := by dsimp [a]; grind
  have b0 : 0 < b := by dsimp [b]; grind
  have p1 : (0:R)<1 := by grind
  have p2 : (0:R)<2 := by grind
  have hi := rat_le (R := R) (by decide +kernel : (2:Rat) ≤ (2049387/2048000:Rat)^1024)
  have low := rat_le (R := R) (by decide +kernel : (1:Rat) ≤ 2*(12731/12800:Rat)^128)
  have one : (ofRat (1:Rat) : R) = 1 := (ofNat_eq _).symm
  have two : (ofRat (2:Rat) : R) = 2 := (ofNat_eq _).symm
  rw [ofRat_npow, show (ofRat (2049387/2048000:Rat) : R)=a from cast_frac 2049387 2048000,two] at hi
  rw [ofRat_mul, ofRat_npow, show (ofRat (12731/12800:Rat) : R)=b from cast_frac 12731 12800,
    one,two] at low
  have upperLog := s.log_mono p2 hi
  rw [s.log_power a0] at upperLog
  have lowerLog := s.log_mono p1 low
  rw [s.log_mul p2 (pow_positive b0 128), s.log_power b0] at lowerLog
  clear hi low one two
  have logOne := s.log_mul p1 p1
  have lo := s.log_tangent b0
  have up := s.log_tangent a0
  dsimp only [a,b] at lo up
  grind

theorem RealScale.log_lower (s : RealScale R) {X : R} (hX : 4000000000000000000 ≤ X) :
    42 ≤ s.log X := by
  have hh := s.log_mono (a := (2:R)^61) (b := X) (by grind) (by grind)
  rw [s.log_pow_two] at hh
  have := s.log_two.1
  grind

theorem le_div_pos {a b c : R} (hc : 0 < c) (h : a*c ≤ b) : a ≤ b/c := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (c := c) hc).mp
  rw [Field.div_mul_cancel (Preorder.ne_of_gt hc)]
  exact h

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def InWindow (x h : R) (p : Nat) : Prop := x-h ≤ (p:R) ∧ (p:R) ≤ x+h

def PrimePair (x h : R) (n : Nat) : Prop :=
  ∃ p q : Nat, IsPrime p ∧ IsPrime q ∧ p+q = 2*n ∧ InWindow x h p ∧ InWindow x h q

noncomputable def exceptional (H : R) (n : Nat) : Bool :=
  @decide _ (Classical.propDecidable (¬ PrimePair (n:R) H n))

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
@[simp] theorem exceptional_spec {H : R} {n : Nat} :
    exceptional H n = true ↔ ¬ PrimePair (n:R) H n := by
  classical
  simp [exceptional]

/-- The ordinary divisor count on positive integers. -/
def divisorCount (k : Nat) : Nat :=
  (List.range' 1 k).countP (fun d => k % d == 0)

/-- Integer midpoints in the half-open interval (a,b]. -/
def midpoints (s : RealScale R) (a b : R) : List Nat :=
  List.range' (s.floorNat a + 1) (s.floorNat b - s.floorNat a)

noncomputable def shortCount (s : RealScale R) (X H : R) : Nat :=
  (midpoints s (X/2) X).countP (exceptional H)

structure Coefficient (R : Type) where
  re : R
  im : R

def distanceSq (a b : Coefficient R) : R := (b.re-a.re)^2+(b.im-a.im)^2

def total (K : List Nat) (f : Nat → R) : R := (K.map f).sum

def energy (K : List Nat) (S M : Nat → Coefficient R) : R :=
  total K (fun n => distanceSq (S n) (M n))

end ShortIntervalGoldbach
