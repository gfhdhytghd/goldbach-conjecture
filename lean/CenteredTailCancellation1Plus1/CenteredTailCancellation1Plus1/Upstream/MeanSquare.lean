import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.OrderedSums
import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.Fourier

namespace AC1
open Std Lean.Grind TrackQ Dispersion
attribute [local instance] Semiring.natCast

section Gram
variable {R : Type} [CommRing R]

/-- Bilinear Parseval for a primitive finite cyclic additive phase.
Taking the opposite phase and conjugate coefficients gives the usual energy. -/
theorem cyclic_parseval {q : Nat} (E : AdditivePhase q R) (f g : Int → R)
    (hg : ∀ {a b}, Cong q a b → g a = g b) :
    sum q (fun m => fourier E f (-(m:Int)) * fourier E g m) =
      (q:R) * sum q (fun a => f a * g a) := by
  calc
    _ = sum q (fun m => sum q (fun a =>
        f a * (E.e (-(m:Int)*a) * fourier E g m))) := by
          apply sum_congr
          intro m _
          unfold fourier
          rw [← sum_scale_right]
          apply sum_congr
          intro a _
          have h : (a:Int)* (-(m:Int)) = -(m:Int)*a := by grind
          rw [h]
          grind
    _ = _ := by
          rw [sum_swap, ← sum_scale]
          apply sum_congr
          intro a _
          rw [sum_scale, fourier_recover E g hg]
          grind

def synthesis (J : Nat) (A : Nat → Nat → R) (c : Nat → R) (i : Nat) :=
  sum J fun j => A i j * c j

def gram (I : Nat) (A : Nat → Nat → R) (j k : Nat) :=
  sum I fun i => A i j * A i k

theorem energy_identity (I J : Nat) (A : Nat → Nat → R) (c : Nat → R) :
    sum I (fun i => (synthesis J A c i)^2) =
    sum J (fun j => sum J (fun k => c j*c k*gram I A j k)) := by
  calc
    _ = sum I (fun i => sum J (fun j => sum J (fun k =>
        (A i j*c j)*(A i k*c k)))) := by
          apply sum_congr
          intro i _
          simp only [sum_scale, sum_scale_right, synthesis, Semiring.pow_two]
    _ = sum J (fun j => sum J (fun k => c j*c k*gram I A j k)) := by
          rw [sum_swap]
          apply sum_congr
          intro j _
          rw [sum_swap]
          apply sum_congr
          intro k _
          unfold gram
          rw [← sum_scale]
          apply sum_congr
          intro i _
          grind

theorem parseval (I J : Nat) (A : Nat → Nat → R) (c : Nat → R) (D : R)
    (ortho : ∀ j < J, ∀ k < J, gram I A j k = if j = k then D else 0) :
    sum I (fun i => (synthesis J A c i)^2) = D * sum J (fun j => (c j)^2) := by
  rw [energy_identity, ← sum_scale]
  apply sum_congr
  intro j hj
  calc
    _ = sum J (fun k => if k = j then D*(c j)^2 else 0) := by
          apply sum_congr
          intro k hk
          rw [ortho j hj k hk]
          by_cases h : j = k <;> grind
    _ = _ := by rw [sum_single,ite_eq_left hj]
end Gram

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem pair_bound (a b g m : R) (lo : -m ≤ g) (hi : g ≤ m) :
    2*(a*b*g) ≤ a^2*m + m*b^2 := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ m+g by grind)
    (OrderedRing.sq_nonneg (a := a-b))
  have h₂ := OrderedRing.mul_nonneg (show 0 ≤ m-g by grind)
    (OrderedRing.sq_nonneg (a := a+b))
  grind

/-- A finite Schur bound. Sine and cosine columns encode the real part
of complex synthesis. Row and column estimates are for the actual Gram matrix. -/
theorem bessel (I J : Nat) (A : Nat → Nat → R) (c : Nat → R)
    (M : Nat → Nat → R) (D : R)
    (entry : ∀ j < J, ∀ k < J, -M j k ≤ gram I A j k ∧ gram I A j k ≤ M j k)
    (rows : ∀ j < J, sum J (M j) ≤ D)
    (cols : ∀ k < J, sum J (fun j => M j k) ≤ D) :
    sum I (fun i => (synthesis J A c i)^2) ≤ D * sum J (fun j => (c j)^2) := by
  rw [energy_identity]
  have h := sum_mono (n := J) (fun j hj =>
    sum_mono (n := J) (fun k hk => pair_bound (c j) (c k) _ _
      (entry j hj k hk).1 (entry j hj k hk).2))
  simp only [sum_scale, sum_add] at h
  have left := sum_mono (n := J) (fun j hj =>
    OrderedRing.mul_le_mul_of_nonneg_left (rows j hj) (OrderedRing.sq_nonneg (a := c j)))
  have right := sum_mono (n := J) (fun k hk =>
    OrderedRing.mul_le_mul_of_nonneg_right (cols k hk) (OrderedRing.sq_nonneg (a := c k)))
  have flip := sum_swap J J (fun j k => M j k*(c k)^2)
  simp only [sum_scale_right] at flip left
  simp only [sum_scale] at right
  grind

/-- Count indices whose squared signed error reaches the specified square. -/
noncomputable def badCount (I : Nat) (value : Nat → R) (thresholdSq : R) : Nat := by
  classical
  exact ((List.range I).filter (fun i => decide (thresholdSq ≤ (value i)^2))).length

theorem exceptional_energy (I : Nat) (value : Nat → R) (thresholdSq : R) :
    (badCount I value thresholdSq : R)*thresholdSq ≤ sum I (fun i => (value i)^2) := by
  classical
  induction I with
  | zero => simp [badCount,sum,Semiring.natCast_zero,Semiring.zero_mul]
  | succ n ih =>
    unfold badCount at ih ⊢
    simp only [List.range_succ, List.filter_append, List.length_append, sum]
    by_cases h : thresholdSq ≤ (value n)^2
    · simp [h,Semiring.natCast_succ]
      grind
    · simp [h]
      have := OrderedRing.sq_nonneg (a := value n)
      grind

/-- Index i enumerates the consecutive even targets 2*(first+i).
The synthesis equality may be supplied by a physical projection identity. -/
theorem even_exceptional_bessel (first I J : Nat) (err : Nat → R)
    (A : Nat → Nat → R) (c : Nat → R) (M : Nat → Nat → R) (D epsilon Y : R)
    (expand : ∀ i < I, err (2*(first+i)) = synthesis J A c i)
    (entry : ∀ j < J, ∀ k < J, -M j k ≤ gram I A j k ∧ gram I A j k ≤ M j k)
    (rows : ∀ j < J, sum J (M j) ≤ D)
    (cols : ∀ k < J, sum J (fun j => M j k) ≤ D) :
    (badCount I (fun i => err (2*(first+i))) ((epsilon*Y)^2) : R)*(epsilon*Y)^2 ≤
      D * sum J (fun j => (c j)^2) := by
  apply Std.le_trans (exceptional_energy ..)
  rw [sum_congr (fun i (hi : i < I) => congrArg (·^2) (expand i hi))]
  exact bessel _ _ _ _ _ _ entry rows cols

/-- Write Y = y^4. A total square bound C*Y^(5/2) gives the
exceptional count C*Y^(1/2)/epsilon^2 in division-free form. -/
theorem exceptional_three_quarters (I : Nat) (value : Nat → R) (y epsilon C : R)
    (pos : 0 < y) (energy : sum I (fun i => (value i)^2) ≤ C*y^10) :
    (badCount I value ((epsilon*y^4)^2) : R)*epsilon^2 ≤ C*y^2 := by
  have h := Std.le_trans (exceptional_energy I value ((epsilon*y^4)^2)) energy
  have hpos : 0 < y^8 := by
    have h₂ := OrderedRing.mul_pos pos pos
    have h₄ := OrderedRing.mul_pos h₂ h₂
    have h₈ := OrderedRing.mul_pos h₄ h₄
    grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hpos).mp
  grind
end AC1
