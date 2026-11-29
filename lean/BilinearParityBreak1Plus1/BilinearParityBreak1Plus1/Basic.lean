import Init

/-! Finite rational sum identities shared with the Track N LP. -/
namespace BilinearParityBreak1Plus1

/-- The index lists specify the finite rows and columns. -/
def sumOn (s : List α) (f : α → Rat) : Rat :=
  match s with
  | [] => 0
  | i :: t => f i + sumOn t f

theorem sum_congr {s : List α} {f g : α → Rat}
    (h : ∀ i ∈ s, f i = g i) : sumOn s f = sumOn s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.forall_mem_cons] at h
    simp only [sumOn, h.1, ih h.2]

theorem sum_mono {s : List α} {f g : α → Rat}
    (h : ∀ i ∈ s, f i ≤ g i) : sumOn s f ≤ sumOn s g := by
  induction s with
  | nil => exact Rat.le_refl
  | cons i s ih =>
    rw [List.forall_mem_cons] at h
    exact Rat.le_trans (Rat.add_le_add_right.mpr h.1) (Rat.add_le_add_left.mpr (ih h.2))

theorem sum_zero (s : List α) : sumOn s (fun _ => 0) = 0 := by
  induction s <;> simp [sumOn, *, Rat.zero_add]

theorem sum_add (s : List α) (f g : α → Rat) :
    sumOn s (fun i => f i + g i) = sumOn s f + sumOn s g := by
  induction s with
  | nil => simp [sumOn, Rat.zero_add]
  | cons i s ih => simp only [sumOn, ih]; ac_rfl

theorem mul_sum (s : List α) (b : Rat) (f : α → Rat) :
    b * sumOn s f = sumOn s (fun i => b * f i) := by
  induction s <;> simp [sumOn, Rat.mul_add, Rat.mul_zero, *]

theorem sum_mul (s : List α) (f : α → Rat) (b : Rat) :
    sumOn s f * b = sumOn s (fun i => f i * b) := by
  simpa only [Rat.mul_comm _ b] using mul_sum s b f

theorem sum_swap (s : List α) (t : List β) (f : α → β → Rat) :
    sumOn s (fun i => sumOn t (f i)) = sumOn t (fun j => sumOn s (fun i => f i j)) := by
  induction s with
  | nil => exact (sum_zero t).symm
  | cons i s ih => simp only [sumOn, ih, sum_add]

end BilinearParityBreak1Plus1
