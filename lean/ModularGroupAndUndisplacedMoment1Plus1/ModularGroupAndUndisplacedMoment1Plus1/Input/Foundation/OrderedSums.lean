prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.ResidueSums
import Init.Grind.Ordered.Field
import Init.Data.Nat.Sqrt.Lemmas

namespace Dispersion
open Std Lean.Grind TrackQ
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sum_mono {n : Nat} {f g : Nat → R} (h : ∀ i < n, f i ≤ g i) :
    sum n f ≤ sum n g := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    have := ih (fun i hi => h i (by omega))
    have := h n (by omega)
    simp only [sum]; grind

theorem sum_nonneg {n : Nat} {f : Nat → R} (h : ∀ i < n, 0 ≤ f i) : 0 ≤ sum n f := by
  simpa only [sum_zero] using (sum_mono (f := fun _ => (0 : R)) h)

theorem prod_le {a b A B : R} (ha : 0 ≤ a) (hB : 0 ≤ B)
    (h₁ : a ≤ A) (h₂ : b ≤ B) : a*b ≤ A*B :=
  Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left h₂ ha)
    (OrderedRing.mul_le_mul_of_nonneg_right h₁ hB)

end Dispersion
