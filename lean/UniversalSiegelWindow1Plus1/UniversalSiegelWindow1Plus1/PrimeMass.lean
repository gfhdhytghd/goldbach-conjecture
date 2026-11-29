module
public import UniversalSiegelWindow1Plus1.Weights
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace UniversalSiegelWindow1Plus1

open Finset ArithmeticFunction Real Filter
open scoped ArithmeticFunction Topology

def Goldbach (N : ℕ) := ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ N = p+q

def pairs (N : ℕ) := (range (N+1)).filter fun p => p.Prime ∧ (N-p).Prime

noncomputable def primeMass (N : ℕ) := ∑ p ∈ pairs N, Λ p * Λ (N-p)

noncomputable def mangoldtMass (N : ℕ) := ∑ p ∈ range (N+1), Λ p * Λ (N-p)

private noncomputable def nonPrimeWeight (m : ℕ) : ℝ := if m.Prime then 0 else Λ m

private theorem nonPrime_sum (N : ℕ) :
    ∑ p ∈ range (N+1), nonPrimeWeight p = Chebyshev.psi N - Chebyshev.theta N := by
  have decomp : range (N+1) = insert 0 (Ioc 0 N) := by
    ext m; simp only [mem_range,mem_insert,mem_Ioc]; omega
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast, decomp, sum_insert (by simp)]
  simp [nonPrimeWeight, Finset.sum_filter]

theorem mangoldt_le_log_target {m N : ℕ} (mN : m ≤ N) (hN : 1 ≤ N) : Λ m ≤ Real.log N := by
  rcases eq_or_ne m 0 with rfl | nz
  · simpa using Real.log_nonneg (by exact_mod_cast hN : (1 : ℝ) ≤ N)
  · exact vonMangoldt_le_log.trans (Real.log_le_log (by positivity) (by exact_mod_cast mN))

/-- Both orientations of a proper prime power are charged, allowing overlap. -/
theorem power_stripping {N : ℕ} (hN : 1 ≤ N) :
    mangoldtMass N - primeMass N ≤ 4*Real.sqrt N*(Real.log N)^2 := by
  let L := Real.log (N : ℝ)
  have Lpos : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hN)
  have mirror : ∑ p ∈ range (N+1), nonPrimeWeight (N-p) = ∑ p ∈ range (N+1), nonPrimeWeight p := by
    simpa using Finset.sum_range_reflect nonPrimeWeight (N+1)
  have upper : mangoldtMass N - primeMass N ≤
      ∑ p ∈ range (N+1), (nonPrimeWeight p + nonPrimeWeight (N-p))*L := by
    unfold mangoldtMass primeMass pairs
    rw [Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply sum_le_sum
    intro p hp
    have left := mangoldt_le_log_target (Nat.le_of_lt_succ (mem_range.mp hp)) hN
    have right := mangoldt_le_log_target (Nat.sub_le N p) hN
    have v₁ : 0 ≤ Λ p := vonMangoldt_nonneg
    have v₂ : 0 ≤ Λ (N-p) := vonMangoldt_nonneg
    change Λ p ≤ L at left
    change Λ (N-p) ≤ L at right
    by_cases pp : p.Prime <;> by_cases pq : (N-p).Prime <;>
      simp [nonPrimeWeight,pp,pq] <;> nlinarith [mul_le_mul_of_nonneg_left right v₁,
        mul_le_mul_of_nonneg_right left v₂, mul_nonneg Lpos v₂]
  rw [← sum_mul, sum_add_distrib, mirror, nonPrime_sum] at upper
  have bound := Chebyshev.psi_sub_theta_le (by exact_mod_cast hN : (1:ℝ) ≤ N)
  change Chebyshev.psi N - Chebyshev.theta N ≤ 2*Real.sqrt N*L at bound
  change _ ≤ 4*Real.sqrt N*L^2
  nlinarith [mul_le_mul_of_nonneg_right bound Lpos]

theorem primeMass_le_count {N : ℕ} (hN : 1 ≤ N) :
    primeMass N ≤ (pairs N).card * (Real.log N)^2 := by
  calc
    _ ≤ ∑ _ ∈ pairs N, (Real.log N)^2 := by
      apply sum_le_sum; intro p hp
      have mN := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
      exact (mul_le_mul (mangoldt_le_log_target mN hN) (mangoldt_le_log_target (Nat.sub_le N p) hN)
        vonMangoldt_nonneg (Real.log_nonneg (by exact_mod_cast hN))).trans_eq (sq _).symm
    _ = _ := by simp

theorem goldbach_of_primeMass_pos {N : ℕ} (pos : 0 < primeMass N) : Goldbach N := by
  have ne : (pairs N).Nonempty := by
    by_contra! empty
    simp [primeMass,empty] at pos
  obtain ⟨p,hp⟩ := ne
  obtain ⟨hpN,pprime,qprime⟩ := mem_filter.mp hp
  exact ⟨p,N-p,pprime,qprime,by have := mem_range.mp hpN; omega⟩

/-- Uniform eventual stripping budget, in units of N, without a cutoff input. -/
theorem eventually_power_budget :
    ∀ᶠ y : ℝ in atTop, 4 * Real.sqrt y * (Real.log y)^2 ≤ y / 6 := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/2)).bound
    (show (0:ℝ) < 1/24 by norm_num)
  filter_upwards [h,eventually_ge_atTop (1:ℝ)] with y hy hy1
  have hy0 := zero_le_one.trans hy1
  simp only [Real.norm_eq_abs, Real.rpow_two, ← Real.sqrt_eq_rpow, abs_of_nonneg (sq_nonneg (Real.log y)),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hy
  nlinarith [mul_le_mul_of_nonneg_left hy (Real.sqrt_nonneg y), Real.sq_sqrt hy0]

end UniversalSiegelWindow1Plus1
