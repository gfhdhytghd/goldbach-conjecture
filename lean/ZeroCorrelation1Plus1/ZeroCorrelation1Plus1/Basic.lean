import Std
import Init.Grind.Ordered.Field

namespace ZeroCorrelation1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

def ProperPrimePower (m : Nat) : Prop := ∃ p k : Nat, Prime p ∧ 2 ≤ k ∧ m = p^k

def Goldbach (n : Nat) : Prop := ∃ p q, Prime p ∧ Prime q ∧ n = p + q

noncomputable def exceptional (n : Nat) : Bool :=
  @decide (4 ≤ n ∧ n % 2 = 0 ∧ ¬Goldbach n) (Classical.propDecidable _)

@[simp] theorem exceptional_iff (n : Nat) :
    exceptional n = true ↔ 4 ≤ n ∧ n % 2 = 0 ∧ ¬Goldbach n := by
  classical
  simp [exceptional]

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def total {ι : Type} (xs : List ι) (f : ι → R) := (xs.map f).sum

theorem total_le {ι : Type} {xs : List ι} {f g : ι → R}
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun i hi => h i (by simp [hi]))
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

theorem total_mul {ι : Type} (xs : List ι) (c : R) (f : ι → R) :
    total xs (fun x => c * f x) = c * total xs f := by
  induction xs with
  | nil => simp [total, Semiring.mul_zero]
  | cons x xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

theorem sq_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  have := OrderedRing.mul_nonneg (a := b-a) (b := b+a) (by grind) (by grind)
  grind

def convolution (n : Nat) (f : Nat → R) : R :=
  total (List.range (n+1)) fun p => f p * f (n-p)

noncomputable def powerMass (n : Nat) (f : Nat → R) : R := by
  classical
  exact total (List.range (n+1)) fun p =>
    if ProperPrimePower p ∨ ProperPrimePower (n-p) then f p * f (n-p) else 0

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
/-- For a missing representation every nonzero summand has a proper prime power. -/
theorem convolution_eq_powerMass {n : Nat} {f : Nat → R}
    (support : ∀ m, f m ≠ 0 → Prime m ∨ ProperPrimePower m) (missing : ¬Goldbach n) :
    convolution n f = powerMass n f := by
  classical
  unfold convolution powerMass total
  apply congrArg List.sum
  apply List.map_congr_left
  intro p hp
  simp only [List.mem_range] at hp
  by_cases h : ProperPrimePower p ∨ ProperPrimePower (n-p)
  · simp [h]
  · simp [h]
    by_cases h₁ : f p = 0
    · simp [h₁, Semiring.zero_mul]
    by_cases h₂ : f (n-p) = 0
    · simp [h₂, Semiring.mul_zero]
    have hl := support p h₁
    have hr := support (n-p) h₂
    exact False.elim (missing ⟨p, n-p, hl.resolve_right (fun h' => h (.inl h')),
      hr.resolve_right (fun h' => h (.inr h')), by omega⟩)

/-- The signed loss includes all linear terms, double zeros, tails and arc corrections.
The weight can be any prime-power-supported weight, including the smoothed von Mangoldt weight. -/
theorem pointwise_zero_phase_bound_implies_1plus1 {n : Nat} {f : Nat → R}
    {main floor loss powerBudget : R}
    (support : ∀ m, f m ≠ 0 → Prime m ∨ ProperPrimePower m)
    (identity : convolution n f = main - loss) (floor_le : floor ≤ main)
    (power_le : powerMass n f ≤ powerBudget) (phase : loss < floor - powerBudget) :
    ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ n = p₁ + p₂ := by
  apply Classical.byContradiction
  intro missing
  have := convolution_eq_powerMass support missing
  grind

theorem all_even_of_phase_bounds {n₀ : Nat} (small : ∀ n, 4 ≤ n → n < n₀ → n % 2 = 0 → Goldbach n)
    (f : Nat → Nat → R) (main floor loss budget : Nat → R)
    (support : ∀ n m, f n m ≠ 0 → Prime m ∨ ProperPrimePower m)
    (bounds : ∀ n, 4 ≤ n → n₀ ≤ n → n % 2 = 0 →
      convolution n (f n) = main n - loss n ∧ floor n ≤ main n ∧
      powerMass n (f n) ≤ budget n ∧ loss n < floor n - budget n) :
    ∀ n, 4 ≤ n → n % 2 = 0 → Goldbach n := by
  intro n hn he
  by_cases h : n < n₀
  · exact small n hn h he
  · obtain ⟨ha,hb,hc,hd⟩ := bounds n hn (by omega) he
    exact pointwise_zero_phase_bound_implies_1plus1 (support n) ha hb hc hd

/-- Only elementary scale laws are needed by the finite reduction. -/
structure Scale (R : Type) [Field R] [LE R] [LT R] where
  floorNat : R → Nat
  floor_le : ∀ x, 0 ≤ x → (floorNat x : R) ≤ x
  lt_succ : ∀ x, x < ((floorNat x + 1 : Nat) : R)
  log : R → R
  log_nonneg : ∀ x, 1 ≤ x → 0 ≤ log x
  log_double : ∀ x, 1 ≤ x → log x + 1/2 ≤ log (2*x)
  log_large : ∀ x, (2:R)^60 ≤ x → 1 ≤ log x

noncomputable def exceptionalCount (s : Scale R) (x : R) :=
  (List.range (s.floorNat x+1)).countP exceptional

def block (s : Scale R) (x : R) :=
  (List.range (s.floorNat (2*x) - s.floorNat x)).map (s.floorNat x + 1 + ·)

theorem floor_mono (s : Scale R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    s.floorNat a ≤ s.floorNat b := by
  have h := Std.lt_of_le_of_lt (Std.le_trans (s.floor_le _ ha) hab) (s.lt_succ b)
  have := OrderedRing.lt_of_natCast_lt_natCast (R := R) _ _ h
  omega

theorem count_mono (s : Scale R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    exceptionalCount s a ≤ exceptionalCount s b := by
  have h := floor_mono s ha hab
  have heq : s.floorNat b+1 = (s.floorNat a+1) + (s.floorNat b-s.floorNat a) := by omega
  simp only [exceptionalCount, heq, List.range_add, List.countP_append]
  omega

theorem count_double (s : Scale R) {x : R} (hx : 0 ≤ x) :
    exceptionalCount s (2*x) = exceptionalCount s x + (block s x).countP exceptional := by
  have h := floor_mono s hx (b := 2*x) (by grind)
  have heq : s.floorNat (2*x)+1 = (s.floorNat x+1) + (s.floorNat (2*x)-s.floorNat x) := by omega
  unfold exceptionalCount block
  rw [heq, List.range_add, List.countP_append]

end ZeroCorrelation1Plus1
