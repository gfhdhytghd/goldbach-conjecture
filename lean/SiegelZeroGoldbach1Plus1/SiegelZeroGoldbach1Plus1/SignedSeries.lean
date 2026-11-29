import SiegelZeroGoldbach1Plus1.Factorization
import Init.Grind.Ordered.Field

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

inductive TwoPart where | one | four | eight deriving DecidableEq

def TwoPart.modulus : TwoPart → Nat
  | .one => 1 | .four => 4 | .eight => 8

/-- Factorization data for a primitive quadratic conductor.
    The results also allow the empty product and either formal parity. -/
structure Conductor where
  two : TwoPart
  hasThree : Bool
  largePrimes : List Nat
  prime : ∀ p ∈ largePrimes, Prime p
  large : ∀ p ∈ largePrimes, 5 ≤ p
  separate : largePrimes.Pairwise Nat.Coprime

def Conductor.star (c : Conductor) := c.largePrimes.prod
def Conductor.modulus (c : Conductor) :=
  c.two.modulus * (if c.hasThree then 3 else 1) * c.star

inductive Parity where | even | odd deriving DecidableEq
inductive Phase where | plus | zero | minus deriving DecidableEq

def Phase.flip : Phase → Phase
  | .plus => .minus | .zero => .zero | .minus => .plus

def Phase.value {R : Type} [Field R] : Phase → R
  | .plus => 1 | .zero => 0 | .minus => -1

/-- Local ratio before multiplication by the global character parity, for even targets. -/
def twoPhase (t : TwoPart) (n : Nat) : Phase :=
  match t with
  | .one => .plus
  | .four => if 4 ∣ n then .plus else .minus
  | .eight => if 8 ∣ n then .plus else if 4 ∣ n then .minus else .zero

/-- The conductor-3 flip is independent of both the parity and the conductor-2 flip. -/
def smallPhase (c : Conductor) (parity : Parity) (n : Nat) : Phase :=
  let b := twoPhase c.two n
  let b := if c.hasThree = true ∧ ¬3 ∣ n then b.flip else b
  match parity with
  | .even => b
  | .odd => b.flip

def missing (c : Conductor) (n : Nat) : List Nat :=
  c.largePrimes.filter fun p => decide (¬p ∣ n)

def denominator (c : Conductor) (n : Nat) : Nat :=
  ((missing c n).map (· - 2)).prod

def numerator (c : Conductor) (parity : Parity) (n : Nat) : Phase :=
  if (missing c n).length % 2 = 0 then smallPhase c parity n else (smallPhase c parity n).flip

/-- A congruence predicate. It does not refer to a correlation or a lower bound. -/
def cancellationLocus (c : Conductor) (parity : Parity) (n : Nat) : Prop :=
  c.star ∣ n ∧ smallPhase c parity n = .minus

def signedRatio (R : Type) [Field R] (c : Conductor) (parity : Parity) (n : Nat) : R :=
  (numerator c parity n).value / (denominator c n : R)

private theorem coprime_prod {a : Nat} {ps : List Nat}
    (h : ∀ p ∈ ps, Nat.Coprime a p) : Nat.Coprime a ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact Nat.coprime_mul_iff_right.mpr ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

private theorem prod_dvd_iff {ps : List Nat} {n : Nat} (hs : ps.Pairwise Nat.Coprime) :
    ps.prod ∣ n ↔ ∀ p ∈ ps, p ∣ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hs
    simp only [List.prod_cons, List.forall_mem_cons, ← ih ht]
    exact ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) h,
      Nat.dvd_trans (Nat.dvd_mul_left ..) h⟩,
      fun h => (coprime_prod hp).mul_dvd_of_dvd_of_dvd h.1 h.2⟩

theorem missing_nil_iff (c : Conductor) (n : Nat) : missing c n = [] ↔ c.star ∣ n := by
  rw [Conductor.star, prod_dvd_iff c.separate]
  simp [missing, List.filter_eq_nil_iff]

private theorem prod_bounds (ps : List Nat) (h : ∀ p ∈ ps, 5 ≤ p) :
    1 ≤ (ps.map (· - 2)).prod ∧ (ps ≠ [] → 3 ≤ (ps.map (· - 2)).prod) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := h p (by simp)
    have ht := (ih (fun a ha => h a (by simp [ha]))).1
    have hm := Nat.mul_le_mul (show 3 ≤ p-2 by omega) ht
    simpa using (show 1 ≤ (p-2)*(ps.map (· - 2)).prod ∧ 3 ≤ (p-2)*(ps.map (· - 2)).prod
      from ⟨by omega, by omega⟩)

theorem denominator_bounds (c : Conductor) (n : Nat) :
    1 ≤ denominator c n ∧ (¬c.star ∣ n → 3 ≤ denominator c n) := by
  have h := prod_bounds (missing c n) (fun p hp => c.large p (List.mem_filter.mp hp).1)
  exact ⟨h.1, fun no => h.2 (fun h' => no ((missing_nil_iff ..).mp h'))⟩

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem ratio_at_star (c : Conductor) (parity : Parity) (n : Nat) (h : c.star ∣ n) :
    signedRatio R c parity n = (smallPhase c parity n).value := by
  simp [signedRatio, numerator, denominator, (missing_nil_iff ..).mpr h]
  grind

private theorem value_bounds (s : Phase) : -(1:R) ≤ s.value ∧ (s.value:R) ≤ 1 := by
  cases s <;> simp only [Phase.value] <;> grind

/-- The numerator has absolute value at most one. Cross multiplication keeps the sign. -/
theorem ratio_off_star (c : Conductor) (parity : Parity) (n : Nat) (h : ¬c.star ∣ n) :
    -(1/3:R) ≤ signedRatio R c parity n ∧ signedRatio R c parity n ≤ 1/3 := by
  let d : R := (denominator c n : R)
  have hd' := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ ((denominator_bounds c n).2 h)
  have hd : (3:R) ≤ d := by dsimp [d]; grind
  have pos : 0 < d := by grind
  have bound := value_bounds (R := R) (numerator c parity n)
  have eq : signedRatio R c parity n * d = (numerator c parity n).value :=
    Field.div_mul_cancel (Preorder.ne_of_gt pos)
  have lower := OrderedRing.mul_le_mul_of_nonneg_left hd (show (0:R) ≤ 1/3 by grind)
  exact ⟨(Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp (by grind),
    (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp (by grind)⟩

theorem ratio_bounds (c : Conductor) (parity : Parity) (n : Nat) :
    -(1:R) ≤ signedRatio R c parity n ∧ signedRatio R c parity n ≤ 1 := by
  by_cases h : c.star ∣ n
  · rw [ratio_at_star c parity n h]
    exact value_bounds _
  · have := ratio_off_star (R := R) c parity n h
    grind

private theorem flip_eq_zero (s : Phase) : s.flip = .zero ↔ s = .zero := by
  cases s <;> decide

theorem zero_class (c : Conductor) (parity : Parity) (n : Nat) (he : n % 2 = 0) :
    signedRatio R c parity n = 0 ↔ c.two = .eight ∧ n % 4 = 2 := by
  have hn := (denominator_bounds c n).1
  have hd := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 _ (show 0 < denominator c n by omega)
  have pos : (0:R) < (denominator c n : R) := by grind
  have eq := Field.div_mul_cancel (x := (numerator c parity n).value (R := R)) (Preorder.ne_of_gt pos)
  have hz : signedRatio R c parity n = 0 ↔ numerator c parity n = .zero := by
    unfold signedRatio
    cases h : numerator c parity n <;> simp [h, Phase.value] at eq ⊢ <;> grind
  have small : numerator c parity n = .zero ↔ twoPhase c.two n = .zero := by
    unfold numerator smallPhase
    cases parity <;> (repeat' split) <;> simp only [flip_eq_zero]
  rw [hz, small]
  cases c.two <;> simp [twoPhase, Nat.dvd_iff_mod_eq_zero] <;>
    (repeat' split) <;> simp_all <;> omega

/-- Complete separation between cancellation and a positive uniform gap. -/
theorem signed_classification (c : Conductor) (parity : Parity) (n : Nat) :
    (1 + signedRatio R c parity n = 0 ↔ cancellationLocus c parity n) ∧
    ((2/3:R) ≤ 1 + signedRatio R c parity n ↔ ¬ cancellationLocus c parity n) := by
  by_cases h : c.star ∣ n
  · rw [ratio_at_star c parity n h]
    cases e : smallPhase c parity n <;> simp [cancellationLocus, h, e, Phase.value] <;> grind
  · have := ratio_off_star (R := R) c parity n h
    simp [cancellationLocus, h] <;> grind

theorem doubling_class (c : Conductor) (parity : Parity) (n : Nat) :
    1 + signedRatio R c parity n = 2 ↔ c.star ∣ n ∧ smallPhase c parity n = .plus := by
  by_cases h : c.star ∣ n
  · rw [ratio_at_star c parity n h]
    cases e : smallPhase c parity n <;> simp [h, Phase.value] <;> grind
  · have := ratio_off_star (R := R) c parity n h
    simp [h] <;> grind

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem full_multiple (c : Conductor) (parity : Parity) (n : Nat) (h : c.modulus ∣ n) :
    1 + signedRatio R c parity n = if parity = .even then 2 else 0 := by
  have hs : c.star ∣ n := Nat.dvd_trans (Nat.dvd_mul_left ..) h
  have ht : c.two.modulus ∣ n :=
    Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)) h
  have h3 : c.hasThree = true → 3 ∣ n := by
    intro yes
    change c.two.modulus * (if c.hasThree then 3 else 1) * c.star ∣ n at h
    simp only [yes, ↓reduceIte] at h
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)) h
  have hb : twoPhase c.two n = .plus := by
    cases e : c.two <;> simp [e, TwoPart.modulus, twoPhase] at ht ⊢ <;> simp [ht]
  rw [ratio_at_star c parity n hs]
  have h3' : ¬ (c.hasThree = true ∧ ¬3 ∣ n) := fun ⟨a,b⟩ => b (h3 a)
  cases parity <;> simp [smallPhase, h3', hb, Phase.flip, Phase.value] <;> grind

end SiegelZeroGoldbach1Plus1
