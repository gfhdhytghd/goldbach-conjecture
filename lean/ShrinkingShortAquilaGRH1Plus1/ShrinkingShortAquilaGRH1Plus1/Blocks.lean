import Std

namespace Shrinking.Blocks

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

theorem label_in_heavy_block (blocks : List (List Nat)) (labels cap : Nat)
    (width : ∀ b ∈ blocks, b.length ≤ labels)
    (too_many : blocks.length*(labels*cap) < (blocks.map List.sum).sum) :
    ∃ b ∈ blocks, ∃ a ∈ b, cap < a := by
  obtain ⟨s,hs,h⟩ := heavy (blocks.map List.sum) (labels*cap) (by simpa using too_many)
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hs
  exact ⟨b,hb,heavy b cap (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right cap (width b hb)) h)⟩

/-- Clearing the saving denominators: there is only one square-root scale
on the right once the stronger per-slice saving pays for every label. -/
theorem absorb_labels (exceptions labels per root strong weak : Nat)
    (count : exceptions ≤ labels*per) (slice : per*strong ≤ root)
    (slack : labels*weak ≤ strong) : exceptions*weak ≤ root := by
  calc
    _ ≤ (labels*per)*weak := Nat.mul_le_mul_right _ count
    _ = per*(labels*weak) := by ac_rfl
    _ ≤ per*strong := Nat.mul_le_mul_left _ slack
    _ ≤ root := slice

/-- A rectangular average for each fixed stride can have every adaptive
diagonal entry M times the column mean. -/
def spike (m i j : Nat) := if i=j then m else 0

theorem spike_column (m j : Nat) (hj : j<m) :
    ((List.range m).map (fun i => spike m i j)).sum = m := by
  have aux (xs : List Nat) (h : xs.Nodup) :
      (xs.map (fun i => spike m i j)).sum = if j∈xs then m else 0 := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.nodup_cons] at h
      simp only [List.map_cons, List.sum_cons, List.mem_cons, ih h.2]
      by_cases hx : x=j
      · subst x; simp [spike, h.1]
      · simp [spike, hx, Ne.symm hx]
  simpa [List.mem_range, hj] using aux (List.range m) List.nodup_range

theorem spike_diagonal (m : Nat) :
    ((List.range m).map (fun i => spike m i i)).sum = m*m := by
  simp [spike, List.map_const', List.sum_replicate_nat]

/-- Both window constraints, using doubled coordinates to include the exact
integer endpoints even when N is odd. -/
abbrev Inside (N H p : Nat) := N ≤ 2*p+2*H ∧ 2*p ≤ N+2*H

theorem partner_inside {p q N H : Nat} (pair : p+q=N) :
    Inside N H p ↔ Inside N H q := by unfold Inside; omega

/-- Upper and lower fixed intervals obtained by moving the centre at most s. -/
theorem frozen_window {p c n s H : Int} (center : c-s≤n ∧ n≤c+s) :
    (c-H+s≤p ∧ p≤c+H-s → n-H≤p ∧ p≤n+H) ∧
    (n-H≤p ∧ p≤n+H → c-H-s≤p ∧ p≤c+H+s) := by omega

/-- Discrete version of integrating good and bad starts. Each missing
total appears at least cover times. -/
theorem start_count (good bad : List Nat) (g b cover missing : Nat)
    (hg : ∀ v ∈ good, v≤g) (hb : ∀ v ∈ bad, v≤b)
    (mult : missing*cover ≤ good.sum+bad.sum) :
    missing*cover ≤ good.length*g+bad.length*b :=
  Nat.le_trans mult (Nat.add_le_add (aggregate good g hg) (aggregate bad b hb))

end Shrinking.Blocks
