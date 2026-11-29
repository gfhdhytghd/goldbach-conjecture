import Std

namespace TruncatedGoldston1Plus1
open Std Lean.Grind

/-- Sum on the positive integers from 1 through m. -/
def sumTo {K : Type u} [Zero K] [Add K] : Nat → (Nat → K) → K
  | 0, _ => 0
  | m+1, f => sumTo m f + f (m+1)

variable {K : Type u} [CommRing K]

theorem sumTo_congr {m} {f g : Nat → K}
    (h : ∀ n, 0 < n → n ≤ m → f n = g n) : sumTo m f = sumTo m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sumTo, sumTo, ih (fun n hp hn => h n hp (by omega)), h (m+1) (by omega) (by omega)]

theorem sumTo_zero (m : Nat) : sumTo m (fun _ => (0 : K)) = 0 := by
  induction m <;> simp [sumTo, *, Semiring.add_zero]

theorem sumTo_add (m : Nat) (f g : Nat → K) :
    sumTo m (fun n => f n + g n) = sumTo m f + sumTo m g := by
  induction m <;> simp only [sumTo, *] <;> grind

theorem sumTo_sub (m : Nat) (f g : Nat → K) :
    sumTo m (fun n => f n - g n) = sumTo m f - sumTo m g := by
  induction m <;> simp only [sumTo, *] <;> grind

private theorem sumTo_shift (m : Nat) (f : Nat → K) :
    sumTo m (fun n => f (n+1)) + f 1 = sumTo (m+1) f := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumTo] at ih ⊢; grind

private theorem sumTo_reflect (m : Nat) (f : Nat → K) :
    sumTo m (fun n => f (m+1-n)) = sumTo m f := by
  induction m generalizing f with
  | zero => rfl
  | succ m ih =>
    change sumTo m (fun n => f (m+2-n)) + f (m+2-(m+1)) = _
    have h : sumTo m (fun n => f (m+2-n)) = sumTo m (fun n => f ((m+1-n)+1)) :=
      sumTo_congr (fun n _ hn => congrArg f (by omega))
    rw [h, ih (fun n => f (n+1)), show m+2-(m+1) = 1 by omega]
    exact sumTo_shift m f

theorem interval_reflection (N : Nat) (f : Nat → K) :
    sumTo (N-1) (fun n => f (N-n)) = sumTo (N-1) f := by
  cases N with
  | zero => rfl
  | succ m => exact sumTo_reflect m f

/-- Ordered pairs with positive entries and sum N. -/
def conv (N : Nat) (f g : Nat → K) : K := sumTo (N-1) fun n => f n * g (N-n)

theorem conv_comm (N : Nat) (f g : Nat → K) : conv N f g = conv N g f := by
  cases N with
  | zero => rfl
  | succ m =>
    change sumTo m _ = sumTo m _
    rw [← sumTo_reflect m (fun n => g n * f (m+1-n))]
    apply sumTo_congr
    intro n _ hn
    rw [show m+1-(m+1-n) = n by omega, CommSemiring.mul_comm]

private theorem conv_sub_left (N : Nat) (f g h : Nat → K) :
    conv N (fun n => f n - g n) h = conv N f h - conv N g h := by
  unfold conv
  rw [← sumTo_sub]
  apply sumTo_congr
  intro n _ _
  grind

private theorem conv_sub_right (N : Nat) (f g h : Nat → K) :
    conv N f (fun n => g n - h n) = conv N f g - conv N f h := by
  unfold conv
  rw [← sumTo_sub]
  apply sumTo_congr
  intro n _ _
  grind

def residual (N : Nat) (f g : Nat → K) : K :=
  conv N (fun n => f n - g n) (fun n => f n - g n)

theorem truncated_decomposition_identity (N : Nat) (f g : Nat → K) :
    conv N f f = 2 * conv N f g - conv N g g + residual N f g := by
  simp only [residual, conv_sub_left, conv_sub_right, conv_comm N g f]
  grind

/-- The error only charges negative products outside the symmetric interior. -/
noncomputable def endpointError [LT K] (N R₀ : Nat) (f w : Nat → K) : K := by
  classical
  exact sumTo (N-1) fun n =>
    let t := (f n - w n) * (f (N-n) - w (N-n))
    if R₀ ≤ n ∧ R₀ ≤ N-n then 0 else if t < 0 then -t else 0

theorem majorant_coefficient_identity (k S : K) :
    2*(k*S) - k^2*S = k*(2-k)*S := by grind

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem sumTo_nonneg {m} {f : Nat → K} (h : ∀ n, 0 < n → n ≤ m → 0 ≤ f n) :
    0 ≤ sumTo m f := by
  induction m with
  | zero => exact Std.le_refl _
  | succ m ih =>
    have := ih (fun n hp hn => h n hp (by omega))
    have := h (m+1) (by omega) (by omega)
    simp only [sumTo]; grind

theorem majorant_lower_bound_1plus1 (N R₀ : Nat) (f w : Nat → K)
    (hw : ∀ n, 0 < n → n < N → R₀ ≤ n → n ≤ N-R₀ → f n ≤ w n) :
    2 * conv N f w - conv N w w - endpointError N R₀ f w ≤ conv N f f := by
  classical
  have idn := truncated_decomposition_identity N f w
  suffices 0 ≤ residual N f w + endpointError N R₀ f w by grind
  unfold residual conv endpointError
  rw [← sumTo_add]
  apply sumTo_nonneg
  intro n hn hN
  dsimp only
  by_cases hi : R₀ ≤ n ∧ R₀ ≤ N-n
  · simp only [hi]
    have a := hw n hn (by omega) hi.1 (by omega)
    have b := hw (N-n) (by omega) (by omega) hi.2 (by omega)
    have h := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr a)
      (OrderedAdd.sub_nonneg_iff.mpr b)
    grind
  · simp only [hi, ite_false]
    split <;> grind

theorem endpointError_nonneg (N R₀ : Nat) (f w : Nat → K) :
    0 ≤ endpointError N R₀ f w := by
  classical
  apply sumTo_nonneg
  intro n _ _
  dsimp only
  split
  · exact Std.le_refl _
  · split <;> grind

theorem endpointError_zero_of_global (N R₀ : Nat) (f w : Nat → K)
    (hw : ∀ n, 0 < n → n < N → f n ≤ w n) : endpointError N R₀ f w = 0 := by
  classical
  apply Eq.trans _ (sumTo_zero (N-1))
  apply sumTo_congr
  intro n hp hn
  dsimp only
  have h := OrderedRing.mul_nonneg (OrderedAdd.sub_nonneg_iff.mpr (hw n hp (by omega)))
    (OrderedAdd.sub_nonneg_iff.mpr (hw (N-n) (by omega) (by omega)))
  split
  · rfl
  · split <;> grind

theorem kappa_four_coefficient : (4 : Rat)*(2-4) = -8 := by grind

/-- Includes both sides of the sign threshold and its exact boundary value. -/
theorem kappa_two_minus_kappa_pos (k : Rat) :
    (0 < 2*k - k^2 ↔ 0 < k ∧ k < 2) ∧
    2*(2 : Rat) - 2^2 = 0 ∧ (2 < k → 2*k - k^2 < 0) := by
  constructor
  · constructor
    · intro h
      by_cases hlo : 0 < k
      · refine ⟨hlo, ?_⟩
        apply Classical.byContradiction
        intro hhi
        have := Rat.mul_nonneg (Rat.le_of_lt hlo) (show 0 ≤ k-2 by grind)
        grind
      · have := Rat.mul_nonneg (show 0 ≤ -k by grind) (show 0 ≤ 2-k by grind)
        grind
    · rintro ⟨hlo,hhi⟩
      have := Rat.mul_pos hlo (show 0 < 2-k by grind)
      grind
  · refine ⟨by grind, ?_⟩
    intro h
    have := Rat.mul_pos (show 0 < k by grind) (show 0 < k-2 by grind)
    grind

end Ordered
end TruncatedGoldston1Plus1
