import ExplicitLogSquaredGRH1Plus1.Arithmetic
import ExplicitLogSquaredGRH1Plus1.Budgets
import ExplicitLogSquaredGRH1Plus1.Finite
import ExplicitLogSquaredGRH1Plus1.FiniteHorizon

namespace ExplicitLogSquaredGRH1Plus1

def primeIndicator (n : Nat) : Nat := if Nat.Prime n then 1 else 0

/-- Positivity is exactly a representation by two genuine primes. -/
theorem prime_convolution_iff (N : Nat) :
    0 < convolution primeIndicator primeIndicator N ↔ Goldbach N := by
  unfold convolution
  rw [List.sum_pos_iff_exists_pos_nat]
  constructor
  · rintro ⟨v, hv, pos⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
    have le := List.mem_range.mp hp
    have a : Nat.Prime p := by
      by_cases h : Nat.Prime p
      · exact h
      · simp [primeIndicator, h] at pos
    have b : Nat.Prime (N-p) := by
      by_cases h : Nat.Prime (N-p)
      · exact h
      · simp [primeIndicator, h] at pos
    exact ⟨p, N-p, a, b, by omega⟩
  · rintro ⟨p, q, hp, hq, sum⟩
    have h : N-p = q := by omega
    refine ⟨1, List.mem_map.mpr ⟨p, List.mem_range.mpr (by omega), ?_⟩, by decide⟩
    simp [primeIndicator, h, hp, hq]

end ExplicitLogSquaredGRH1Plus1
