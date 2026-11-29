module
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace UniversalSiegelWindow1Plus1

def twoPhi (r : ℕ) : ℕ := if 8 ∣ r then 4 else if 4 ∣ r then 2 else 1

def phase (r δ N : ℕ) := δ + (if 3 ∣ r ∧ ¬3 ∣ N then 1 else 0) + N / twoPhi r

def missing (r N : ℕ) := r.primeFactors.filter fun p => 5 ≤ p ∧ ¬p ∣ N

/-- The empty missing-prime set states that every conductor prime at least five divides N. -/
def Cancellation (r δ N : ℕ) := missing r N = ∅ ∧ twoPhi r ∣ N ∧ phase r δ N % 2 = 1

/-- Product (2) in AC2 with the signs collected in the numerator. -/
noncomputable def ratio (r δ N : ℕ) : ℝ :=
  if twoPhi r ∣ N then (if (phase r δ N + (missing r N).card) % 2 = 1 then -1 else 1) /
    ((∏ p ∈ missing r N, (p - 2 : ℕ)) : ℕ) else 0

theorem margin_outside {r δ N : ℕ} (good : ¬Cancellation r δ N) : (2:ℝ)/3 ≤ 1 + ratio r δ N := by
  by_cases two : twoPhi r ∣ N
  · by_cases noMiss : missing r N = ∅
    · have sign : phase r δ N % 2 ≠ 1 := fun h => good ⟨noMiss,two,h⟩
      norm_num [ratio,two,noMiss,sign]
    · obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr noMiss
      have large (q) (hq : q ∈ missing r N) : 5 ≤ q := (Finset.mem_filter.mp hq).2.1
      have d := Finset.single_le_prod (f := fun j : ℕ => j-2)
        (fun j hj => by have := large j hj; omega) hp
      have three : (3:ℝ) ≤ ((∏ j ∈ missing r N, (j-2 : ℕ)) : ℕ) := by
        exact_mod_cast (show 3 ≤ ∏ j ∈ missing r N, (j-2 : ℕ) by have := large p hp; omega)
      have positive := lt_of_lt_of_le (by norm_num : (0:ℝ) < 3) three
      rw [ratio,ite_eq_left two]
      split
      · have low := (le_div_iff₀ positive).mpr (show -(1/3 : ℝ) *
            ((∏ j ∈ missing r N, (j-2 : ℕ)) : ℕ) ≤ -1 by linarith)
        linarith
      · have := div_nonneg (by norm_num : (0:ℝ) ≤ 1) positive.le
        linarith
  · norm_num [ratio,two]

theorem cancellation_value {r δ N : ℕ} (bad : Cancellation r δ N) : ratio r δ N = -1 := by
  obtain ⟨nomiss,two,odd⟩ := bad
  simp [ratio,nomiss,two,odd]

theorem even_unramified {r N : ℕ} (cop : r.Coprime 6) (he : Even N) : ¬Cancellation r 0 N := by
  have miss2 : ¬2 ∣ r := fun h => (by decide : ¬2 ∣ 1)
    (cop ▸ Nat.dvd_gcd h (by decide : 2 ∣ 6))
  have miss3 : ¬3 ∣ r := fun h => (by decide : ¬3 ∣ 1)
    (cop ▸ Nat.dvd_gcd h (by decide : 3 ∣ 6))
  have miss4 : ¬4 ∣ r := fun h => miss2 (dvd_trans (by decide : 2 ∣ 4) h)
  have miss8 : ¬8 ∣ r := fun h => miss2 (dvd_trans (by decide : 2 ∣ 8) h)
  simp [Cancellation,phase,twoPhi,miss8,miss4,miss3,Nat.even_iff.mp he]

end UniversalSiegelWindow1Plus1
