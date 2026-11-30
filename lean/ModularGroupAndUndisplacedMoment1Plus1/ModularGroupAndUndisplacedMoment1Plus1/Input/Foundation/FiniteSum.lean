prelude
import Init.Data.Int.OfNat
import Init.GrindInstances.Nat
import Init.Grind
import Init.GrindInstances.Ring.Rat
import Init.GrindInstances.Ring.Nat
import Init.GrindInstances.Ring.Int
import Init.Data.Nat.Coprime
import Init.Data.Nat.Sqrt.Lemmas
import Init.Data.Nat.Log2
import Init.Data.List.Nat.Sum
import Init.Data.List.Nat.Range
import Init.Omega
import Init.TacticsExtra
import Init.RCases
import Init.Conv
import Init.ByCases
import Init.NotationExtra
import Init.Simproc
import Init.WFTactics

/-! Finite sums on the half-open interval [0,n). -/
namespace TrackQ

def sum {R : Type} [OfNat R 0] [Add R] (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | k + 1 => sum k f + f k

section Ring
variable {R : Type} [Lean.Grind.CommRing R]

theorem sum_congr {n} {f g : Nat → R} (h : ∀ i < n, f i = g i) :
    sum n f = sum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum, sum, ih (fun i hi => h i (by omega)), h n (by omega)]

@[simp] theorem sum_zero (n : Nat) : sum n (fun _ => (0 : R)) = 0 := by
  induction n <;> simp [sum, *] <;> grind

theorem sum_add (n) (f g : Nat → R) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_sub (n) (f g : Nat → R) :
    sum n (fun i => f i - g i) = sum n f - sum n g := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_scale (n) (c : R) (f : Nat → R) :
    sum n (fun i => c * f i) = c * sum n f := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_scale_right (n) (c : R) (f : Nat → R) :
    sum n (fun i => f i * c) = sum n f * c := by
  induction n <;> simp only [sum, *] <;> grind

theorem sum_swap (m n) (f : Nat → Nat → R) :
    sum m (fun i => sum n (f i)) = sum n (fun j => sum m (fun i => f i j)) := by
  induction m with
  | zero => simp [sum]
  | succ m ih => simp only [sum, sum_add, ih]

theorem sum_single (n k) (a : R) :
    sum n (fun i => if i = k then a else 0) = if k < n then a else 0 := by
  induction n with
  | zero => simp [sum]
  | succ n ih =>
    rw [sum, ih]
    split <;> split <;> split <;> first | omega | grind

theorem sum_extend {m n} (f : Nat → R) (hm : m ≤ n)
    (h : ∀ i, m ≤ i → i < n → f i = 0) : sum n f = sum m f := by
  induction n with
  | zero => exact congrArg (fun k => sum k f) (by omega)
  | succ n ih =>
    by_cases he : m = n+1
    · rw [he]
    · rw [sum, ih (by omega) (fun i h₁ h₂ => h i h₁ (by omega)), h n (by omega) (by omega)]
      grind
end Ring

end TrackQ
