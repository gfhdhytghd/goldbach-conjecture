module
public import UniversalSiegelWindow1Plus1.Extraction
public import UniversalSiegelWindow1Plus1.Congruence

@[expose] public section
namespace UniversalSiegelWindow1Plus1
namespace QuadraticValues
open Finset
open scoped Classical

noncomputable def admissible (x : QuadraticValues) (r N : ℕ) :=
  ((range r) ×ˢ (range r)).filter fun ab =>
    (ab.1 + ab.2) % r = N % r ∧ x.χ ab.1 ≠ 0 ∧ x.χ ab.2 ≠ 0

/-- The last field is the finite, normalized character-sum evaluation (MM 2.5).
It makes no assertion about primes in an additive progression. -/
structure ResidueData (x : QuadraticValues) (r δ : ℕ) : Prop where
  periodic : ∀ n, x.χ (n % r) = x.χ n
  units : ∀ n, n.Coprime r → x.χ n ≠ 0
  mean : ∀ N, Even N → (∑ ab ∈ x.admissible r N, x.χ ab.1 * x.χ ab.2) =
    (x.admissible r N).card * ratio r δ N

theorem locked_on_cancellation {x : QuadraticValues} {r δ N z : ℕ}
    (data : x.ResidueData r δ) (hr : 0 < r) (rz : r < z) (he : Even N) (bad : Cancellation r δ N) :
    x.Locked N z := by
  intro a b target _ _ ra rb
  have nz {m} (hm : Rough z m) : x.χ m ≠ 0 :=
    data.units _ (Nat.coprime_of_dvd fun p hp pm pr =>
      (not_lt_of_ge (hm p hp pm)) ((Nat.le_of_dvd hr pr).trans_lt rz))
  let s := x.admissible r N
  have member : (a%r,b%r) ∈ s := by
    apply mem_filter.mpr
    exact ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hr),mem_range.mpr (Nat.mod_lt _ hr)⟩,
      by simp [← target],
      data.periodic a ▸ nz ra, data.periodic b ▸ nz rb⟩
  have nonneg (ab : ℕ × ℕ) (_ : ab ∈ s) : 0 ≤ 1 + x.χ ab.1 * x.χ ab.2 := by
    rcases x.signs ab.1 with h|h|h <;> rcases x.signs ab.2 with k|k|k <;> norm_num [h,k]
  have sum := data.mean N he
  rw [cancellation_value bad] at sum
  have zero : ∑ ab ∈ s, (1 + x.χ ab.1 * x.χ ab.2) = 0 := by
    simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one]
    change (s.card : ℝ) + _ = 0
    dsimp [s]
    linarith
  have h := (Finset.sum_eq_zero_iff_of_nonneg nonneg).mp zero _ member
  simp only [data.periodic] at h
  linarith

end QuadraticValues
end UniversalSiegelWindow1Plus1
