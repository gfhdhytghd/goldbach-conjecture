import Std

namespace SubThird.Blocks

/-- A heavy dyadic slice, including lists of empty blocks and the last
partial block. Multiplication avoids integer-division rounding at the cutoff. -/
theorem heavy (counts : List Nat) (cap : Nat) (over : counts.length*cap < counts.sum) :
    ∃ a ∈ counts, cap < a := by
  induction counts with
  | nil => simp at over
  | cons x xs ih =>
    by_cases hx : cap < x
    · exact ⟨x, by simp, hx⟩
    · simp [Nat.succ_mul] at over
      obtain ⟨y,hy,h⟩ := ih (by omega)
      exact ⟨y, by simp [hy], h⟩

theorem aggregate (counts : List Nat) (cap : Nat) (h : ∀ x ∈ counts, x ≤ cap) :
    counts.sum ≤ counts.length * cap := by
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨x,hx,hc⟩ := heavy counts cap bad
  exact Nat.not_lt_of_ge (h x hx) hc

/-- Both window constraints, using doubled coordinates to include the exact
integer endpoints even when N is odd. -/
abbrev Inside (N H p : Nat) := N ≤ 2*p+2*H ∧ 2*p ≤ N+2*H

theorem partner_inside {p q N H : Nat} (pair : p+q=N) :
    Inside N H p ↔ Inside N H q := by unfold Inside; omega

/-- Discrete version of integrating good and bad starts. Each missing
total appears at least cover times. -/
theorem start_count (good bad : List Nat) (g b cover missing : Nat)
    (hg : ∀ v ∈ good, v≤g) (hb : ∀ v ∈ bad, v≤b)
    (mult : missing*cover ≤ good.sum+bad.sum) :
    missing*cover ≤ good.length*g+bad.length*b :=
  Nat.le_trans mult (Nat.add_le_add (aggregate good g hg) (aggregate bad b hb))

end SubThird.Blocks
