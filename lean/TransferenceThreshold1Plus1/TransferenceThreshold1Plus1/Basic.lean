import Std

namespace TransferenceThreshold1Plus1

/-- Sum over the integers from 1 through k, including both endpoints. -/
def sumTo : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | k+1, f => sumTo k f + f (k+1)

theorem sumTo_congr {k} {f g : Nat → Rat}
    (h : ∀ n, 0 < n → n ≤ k → f n = g n) : sumTo k f = sumTo k g := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumTo, sumTo, ih (fun n hn hk => h n hn (by omega)), h (k+1) (by omega) (by omega)]

theorem sumTo_add (k : Nat) (f g : Nat → Rat) :
    sumTo k (fun n => f n + g n) = sumTo k f + sumTo k g := by
  induction k <;> simp only [sumTo, *] <;> grind

theorem sumTo_const (k : Nat) (v : Rat) : sumTo k (fun _ => v) = (k : Rat) * v := by
  induction k <;> simp [sumTo, *, Rat.natCast_add] <;> grind

theorem sumTo_nonneg {k} {f : Nat → Rat} (h : ∀ n, 0 < n → n ≤ k → 0 ≤ f n) :
    0 ≤ sumTo k f := by
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    have := ih (fun n hn hk => h n hn (by omega))
    have := h (k+1) (by omega) (by omega)
    simp only [sumTo]; grind

theorem sumTo_split (k l : Nat) (f : Nat → Rat) :
    sumTo (k+l) f = sumTo k f + sumTo l (fun n => f (k+n)) := by
  induction l <;> simp only [Nat.add_zero, Nat.add_succ, sumTo, *] <;> grind

theorem sumTo_reflect (k : Nat) (f : Nat → Rat) :
    sumTo k (fun n => f (k+1-n)) = sumTo k f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change sumTo k (fun n => f (k+2-n)) + f (k+2-(k+1)) = _
    rw [show sumTo k (fun n => f (k+2-n)) = sumTo k (fun n => f (1+(k+1-n))) from
      sumTo_congr (fun n _ hn => congrArg f (by omega)), ih (fun n => f (1+n)),
      show k+2-(k+1) = 1 by omega, show k+1 = 1+k by omega, sumTo_split 1 k]
    simp only [sumTo]; grind

/-- Integer ordered convolution at the target. -/
def conv (N : Nat) (f g : Nat → Rat) : Rat :=
  sumTo (N-1) fun n => f n * g (N-n)

theorem conv_comm (N : Nat) (f g : Nat → Rat) : conv N f g = conv N g f := by
  cases N with
  | zero => rfl
  | succ k =>
    change sumTo k _ = sumTo k _
    rw [← sumTo_reflect k (fun n => g n * f (k+1-n))]
    apply sumTo_congr
    intro n _ hn
    rw [show k+1-(k+1-n) = n by omega, Rat.mul_comm]

/-- Includes the fixed point exactly once and both endpoints of each two-cycle. -/
theorem sumTo_pairs (k : Nat) (f : Nat → Rat) :
    sumTo (2*k+1) f =
      sumTo k (fun n => f n + f (2*k+2-n)) + f (k+1) := by
  rw [show 2*k+1 = (k+1)+k by omega, sumTo_split, sumTo_add, sumTo,
    ← sumTo_reflect k (fun n => f (k+1+n))]
  have e : sumTo k (fun n => f (k+1+(k+1-n))) = sumTo k (fun n => f (2*k+2-n)) :=
    sumTo_congr (fun n _ hn => congrArg f (by omega))
  rw [e]
  grind

end TransferenceThreshold1Plus1
