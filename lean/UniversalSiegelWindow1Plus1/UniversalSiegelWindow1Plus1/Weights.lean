module

public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace UniversalSiegelWindow1Plus1

open Finset ArithmeticFunction
open scoped ArithmeticFunction ArithmeticFunction.zeta

/-- The local arguments also apply to ramified primes. The character of a
fundamental discriminant supplies this monoid-with-zero homomorphism. -/
structure QuadraticValues where
  χ : ℕ →*₀ ℝ
  signs : ∀ p : ℕ, χ p = -1 ∨ χ p = 0 ∨ χ p = 1

namespace QuadraticValues

variable (x : QuadraticValues)

noncomputable def character : ArithmeticFunction ℝ := ⟨x.χ, map_zero _⟩
noncomputable def lam : ArithmeticFunction ℝ := (ζ : ArithmeticFunction ℝ) * x.character
noncomputable def weight : ArithmeticFunction ℝ := x.character * ArithmeticFunction.log

@[simp] theorem character_apply (n : ℕ) : x.character n = x.χ n := rfl

theorem lam_multiplicative : x.lam.IsMultiplicative :=
  isMultiplicative_zeta.natCast.mul ⟨map_one x.χ, fun _ => map_mul x.χ _ _⟩

theorem lam_prime (p : ℕ) (hp : p.Prime) : x.lam p = 1 + x.χ p := by
  rw [lam, coe_zeta_mul_apply, hp.divisors]
  simp [hp.ne_one.symm]

theorem lam_nonneg (n : ℕ) : 0 ≤ x.lam n := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    simp only [lam, coe_zeta_mul_apply, Nat.sum_divisors_prime_pow hp, character_apply, map_pow]
    rcases x.signs p with h | h | h
    · rw [h, neg_one_geom_sum]
      split <;> norm_num
    · rw [h]
      exact Finset.sum_nonneg fun _ _ => pow_nonneg (le_refl 0) _
    · simp [h]; positivity
  | coprime a b _ _ hab ha hb =>
    rw [x.lam_multiplicative.map_mul_of_coprime hab]
    exact mul_nonneg ha hb

theorem weight_eq_lam_mul : x.weight = x.lam * Λ := by
  rw [weight, lam, mul_comm (ζ : ArithmeticFunction ℝ), mul_assoc, zeta_mul_vonMangoldt]

/-- Erasing the divisor pair (1,n) leaves exactly the terms with m > 1. -/
theorem weight_expansion {n : ℕ} (hn : n ≠ 0) :
    x.weight n = Λ n + ∑ d ∈ n.divisorsAntidiagonal.erase (1,n), x.lam d.1 * Λ d.2 := by
  have mem : (1,n) ∈ n.divisorsAntidiagonal := by simp [hn]
  rw [x.weight_eq_lam_mul, ArithmeticFunction.mul_apply,
    ← Finset.add_sum_erase _ (fun d : ℕ × ℕ => x.lam d.1 * Λ d.2) mem]
  simp [x.lam_multiplicative.map_one]

theorem weight_ge_mangoldt (n : ℕ) : Λ n ≤ x.weight n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [x.weight_expansion hn]
    exact le_add_of_nonneg_right (sum_nonneg fun _ _ => mul_nonneg (x.lam_nonneg _) vonMangoldt_nonneg)

theorem weight_nonneg (n : ℕ) : 0 ≤ x.weight n :=
  vonMangoldt_nonneg.trans (x.weight_ge_mangoldt n)

private theorem weight_divisors (n : ℕ) :
    x.weight n = ∑ d ∈ n.divisors, x.χ d * Real.log (n / d : ℕ) := by
  simp only [weight, ArithmeticFunction.mul_apply, character_apply, log_apply]
  exact Nat.sum_divisorsAntidiagonal (fun a b => x.χ a * Real.log b)

theorem weight_prime {p : ℕ} (hp : p.Prime) : x.weight p = Real.log p := by
  simp [x.weight_divisors, hp.divisors, hp.ne_one.symm, hp.pos]

private theorem divisors_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p*q).divisors = {1,p,q,p*q} := by
  ext d
  simp only [Nat.mem_divisors, ne_eq, Nat.mul_eq_zero, hp.ne_zero, hq.ne_zero, or_self, not_false_eq_true, and_true,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hd
    obtain ⟨i,j,hi,hj,rfl⟩ := Nat.dvd_mul.mp hd
    rcases (Nat.dvd_prime hp).mp hi with rfl | rfl <;>
      rcases (Nat.dvd_prime hq).mp hj with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl) <;> simp

theorem weight_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    x.weight (p*q) = (1+x.χ q)*Real.log p + (1+x.χ p)*Real.log q := by
  have h₁ := hp.ne_one
  have h₂ := hq.ne_one
  have h₃ : p < p*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have h₄ : q < p*q := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hq.pos
  have h₅ : 1 < p*q := hp.one_lt.trans h₃
  rw [x.weight_divisors, divisors_pq hp hq]
  simp [h₁.symm, h₂.symm, h₃.ne, h₄.ne, h₅.ne, hne, hp.pos, hq.pos,
    Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hq.ne_zero),
    Nat.mul_div_cancel_left _ hp.pos, Nat.mul_div_cancel _ hq.pos]
  ring

theorem inert_times_inert {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q)
    (sp : x.χ p = -1) (sq : x.χ q = -1) : x.weight (p*q) = 0 := by
  simp [x.weight_semiprime hp hq hne, sp, sq]

theorem weight_square {p : ℕ} (hp : p.Prime) :
    x.weight (p^2) = (2 + x.χ p) * Real.log p := by
  rw [x.weight_divisors, Nat.sum_divisors_prime_pow hp]
  simp [Finset.sum_range_succ, pow_two, hp.pos, Nat.mul_div_cancel_left _ hp.pos,
    Real.log_mul (Nat.cast_ne_zero.mpr hp.ne_zero) (Nat.cast_ne_zero.mpr hp.ne_zero)]
  ring

end QuadraticValues
end UniversalSiegelWindow1Plus1
