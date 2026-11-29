import UnitBoundedRigidity.Basic

namespace UnitBoundedRigidity

/-- Positive indices, including both endpoints of 1,...,m. -/
private def firstSum : Nat → (Nat → Rat) → Rat
  | 0, _ => 0
  | m+1, f => firstSum m f + f (m+1)

private theorem first_congr (m) {f u : Nat → Rat} (eqn : ∀ n, 0 < n → n ≤ m → f n = u n) :
    firstSum m f = firstSum m u := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [firstSum, ih (fun n hp hn => eqn n hp (by omega)), eqn (m+1) (by omega) (by omega)]

private theorem first_shift (m) (f : Nat → Rat) :
    firstSum m (fun n => f (n+1)) + f 1 = firstSum (m+1) f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [firstSum] at ih ⊢; grind

private theorem first_reflect (m) (f : Nat → Rat) :
    firstSum m (fun n => f (m+1-n)) = firstSum m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change firstSum m (fun n => f (m+2-n)) + f (m+2-(m+1)) = _
    have he : firstSum m (fun n => f (m+2-n)) =
        firstSum m (fun n => f ((m+1-n)+1)) :=
      first_congr m (fun n _ hn => congrArg f (by omega))
    rw [he, ih (fun n => f (n+1)), show m+2-(m+1) = 1 by omega]
    exact first_shift m f

/-- Track G takes the positive representatives 1 ≤ n < N. -/
def InInterval (N n : Nat) : Prop := 0 < n ∧ n < N

theorem InInterval.reflect (hn : InInterval N n) : InInterval N (N-n) := by
  unfold InInterval at *; omega

def intervalSum (N : Nat) (f : Nat → Rat) : Rat := firstSum (N-1) f

theorem interval_congr {N} {f u : Nat → Rat} (eqn : ∀ n, InInterval N n → f n = u n) :
    intervalSum N f = intervalSum N u :=
  first_congr _ (fun n hp hn => eqn n ⟨hp, by omega⟩)

theorem interval_reflect (N) (f : Nat → Rat) :
    intervalSum N (fun n => f (N-n)) = intervalSum N f := by
  cases N with
  | zero => rfl
  | succ m => exact first_reflect m f

theorem interval_add (N) (f u : Nat → Rat) :
    intervalSum N (fun n => f n + u n) = intervalSum N f + intervalSum N u := by
  unfold intervalSum
  generalize N-1 = m
  induction m <;> simp only [firstSum, *] <;> grind

theorem interval_sub (N) (f u : Nat → Rat) :
    intervalSum N (fun n => f n - u n) = intervalSum N f - intervalSum N u := by
  unfold intervalSum
  generalize N-1 = m
  induction m <;> simp only [firstSum, *] <;> grind

theorem interval_scale (N) (a : Rat) (f : Nat → Rat) :
    intervalSum N (fun n => a * f n) = a * intervalSum N f := by
  unfold intervalSum
  generalize N-1 = m
  induction m <;> simp only [firstSum, *] <;> grind

private theorem first_mono (m) {f u : Nat → Rat} (hle : ∀ n, 0 < n → n ≤ m → f n ≤ u n) :
    firstSum m f ≤ firstSum m u := by
  induction m with
  | zero => exact Rat.le_refl
  | succ m ih =>
    have htail := ih (fun n hp hn => hle n hp (by omega))
    have hlast := hle (m+1) (by omega) (by omega)
    simp only [firstSum]; grind

theorem interval_mono {N} {f u : Nat → Rat} (hle : ∀ n, InInterval N n → f n ≤ u n) :
    intervalSum N f ≤ intervalSum N u :=
  first_mono _ (fun n hp hn => hle n ⟨hp, by omega⟩)

theorem interval_nonneg {N} {f : Nat → Rat} (hn : ∀ n, InInterval N n → 0 ≤ f n) :
    0 ≤ intervalSum N f := by
  have hzero : ∀ m, firstSum m (fun _ => 0) = 0 := by
    intro m; induction m <;> simp [firstSum, *, Rat.zero_add]
  simpa only [intervalSum, hzero] using interval_mono (f := fun _ => 0) hn

theorem interval_single (N k : Nat) (a : Rat) :
    intervalSum N (fun n => if n = k then a else 0) =
      (if 0 < k ∧ k < N then a else 0) := by
  have single (m : Nat) : firstSum m (fun n => if n=k then a else 0) =
      if 0 < k ∧ k ≤ m then a else 0 := by
    induction m with
    | zero => simp only [firstSum, ite_eq_right (show ¬(0 < k ∧ k ≤ 0) by omega)]
    | succ m ih =>
      simp only [firstSum, ih]
      split <;> split <;> split <;> first | omega | grind
  unfold intervalSum
  rw [single]
  split <;> split <;> first | rfl | omega

theorem small_interval_cap (N w : Nat) (L : Rat) (hL : 0 ≤ L) :
    intervalSum N (fun n => if n ≤ w then L else 0) ≤ (w : Rat)*L := by
  have count (m : Nat) : firstSum m (fun n => if n ≤ w then L else 0) = (min m w : Nat)*L := by
    induction m with
    | zero => simp [firstSum]
    | succ m ih =>
      by_cases hm : m+1 ≤ w
      · have hm' : m ≤ w := by omega
        simp only [firstSum, ih, ite_eq_left hm, Nat.min_eq_left hm, Nat.min_eq_left hm']
        grind
      · have hm' : w ≤ m := by omega
        simp only [firstSum, ih, ite_eq_right hm, Nat.min_eq_right hm', Nat.min_eq_right (by omega : w ≤ m+1),
          Rat.add_zero]
  unfold intervalSum
  rw [count]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (Nat.min_le_right ..)) hL

end UnitBoundedRigidity
