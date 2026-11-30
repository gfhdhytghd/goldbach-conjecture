import Std

namespace ExplicitLogSquaredGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

section Dyadic
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

private theorem sum_monotone {ι : Type} (I : List ι) (f g : ι → R)
    (h : ∀ i ∈ I, f i ≤ g i) : (I.map f).sum ≤ (I.map g).sum := by
  induction I with
  | nil => simp [le_refl]
  | cons x xs ih =>
    have h1 := h x (by simp)
    have h2 := ih fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.sum_cons]
    grind

private theorem pow_nonneg' (r : R) (hr : 0 ≤ r) (n : Nat) : 0 ≤ r^n := by
  induction n with
  | zero => rw [Semiring.pow_zero]; grind
  | succ i ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih hr

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem sum_last (xs : List R) (a : R) : (xs ++ [a]).sum = xs.sum + a := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih => simp only [List.cons_append, List.sum_cons, ih]; grind

theorem finite_geometric (m : Nat) (r K : R) :
    (1-r) * ((List.range m).map fun j => r^j * K).sum = (1-r^m)*K := by
  induction m with
  | zero => simp [Semiring.pow_zero]; grind
  | succ i ih =>
    rw [List.range_succ, List.map_append]
    change (1-r) * (((List.range i).map fun j => r^j*K) ++ [r^i*K]).sum = _
    rw [sum_last]
    rw [Semiring.pow_succ]
    grind

/-- On a block j, the root scale is r^j * root and the log lies in [0,L].
The exact last geometric term is retained for every finite horizon. -/
theorem dyadic_log_squared (m : Nat) (r root L : R) (ell : Nat → R)
    (hr : 0 ≤ r) (hr1 : r ≤ 1) (hx : 0 ≤ root)
    (hl : ∀ j < m, 0 ≤ ell j ∧ ell j ≤ L) :
    (1-r) * ((List.range m).map fun j => r^j * root * (ell j)^2).sum ≤
      (1-r^m) * (root * L^2) := by
  rw [← finite_geometric]
  apply OrderedRing.mul_le_mul_of_nonneg_left _ (by grind)
  apply sum_monotone
  intro j hj
  obtain ⟨hn, hb⟩ := hl j (List.mem_range.mp hj)
  have := OrderedRing.mul_nonneg (a := L-ell j) (b := L+ell j) (by grind) (by grind)
  have hs : (ell j)^2 ≤ L^2 := by grind
  have hp := OrderedRing.mul_nonneg (pow_nonneg' r hr j) hx
  have := OrderedRing.mul_le_mul_of_nonneg_left hs hp
  grind

/-- A packet of measure 1/(t² L) and height t³ L saturates the two scalar
budgets with X=t⁴. The final identity displays the third logarithm. -/
theorem packet_moments (t L : R) (ht : 0 < t) (hL : 0 < L) :
    (1 / (t^2 * L)) * (t^3 * L)^2 = t^4 * L ∧
    (1 / (t^2 * L)) * (t^3 * L)^4 = t^10 * L^3 := by
  have h := OrderedRing.mul_pos (OrderedRing.mul_pos ht ht) hL
  have hn : t^2 * L ≠ 0 := by grind
  have cancel := Field.inv_mul_cancel hn
  simp only [Field.div_eq_mul_inv, Semiring.one_mul]
  constructor <;> grind
end Dyadic

/-- Rational budgets used by the analytic zero-sum lemma. -/
theorem zero_budget :
    8*(22/7 : Rat)^2 < 81 ∧ (4+5/2*(7/10 : Rat)) / (2+7/5) < 7/4 ∧
    3/(2*(22/7 : Rat)) - 247/1000 ≥ 9/40 ∧
    (1/2 : Rat)*(1+2) + (247/1000)*(1/2) + 6894/1000 < 9 ∧
    (5/3 : Rat)/12 * (9/40) = 1/32 := by decide +kernel

/-- Rational endpoint checks for the short-total corollary. -/
theorem short_budget :
    (33/40 : Rat)^2 * (43/42) ≤ 1 ∧
    (43/42 : Rat) ≤ (85/84)^2 ∧
    (8502741/10000000 : Rat) * (85/84) * (1765/1764)^3 < 431/500 := by decide +kernel

theorem farey_budget :
    1 + 2*(22/7 : Rat) < 8 ∧
    (1/4 : Rat)+(2+21/20)/42 < 1/3 ∧
    8 < (17/6 : Rat)^2 ∧ 4*(43 : Rat)/2000000000 < 1/6 := by decide +kernel

def horizonBudget (m : Nat) (top step bottom step' : Rat) : Rat :=
  (8502741/10000000) * ((List.range m).map fun j =>
    (33/40 : Rat)^j * (top + (m-j : Nat)*step)^3).sum / (bottom + m*step')^2

def upperBudget (m : Nat) :=
  horizonBudget m (42832827/1000000) (38474379/100000000)
    (42832826/1000000) (38474378/100000000)

def lowerBudget (m : Nat) :=
  horizonBudget m (42832826/1000000) (38474378/100000000)
    (42832827/1000000) (38474379/100000000)

/-- Finite endpoint budgets of the inherited cubic segment estimate. -/
theorem finite_endpoint_budgets :
    20 < lowerBudget 1 ∧ upperBudget 1 < 36747/1000 ∧ 50 < lowerBudget 2 ∧
    upperBudget 16 < 207182/1000 ∧ 208 < lowerBudget 17 := by decide +kernel

end ExplicitLogSquaredGRH1Plus1
