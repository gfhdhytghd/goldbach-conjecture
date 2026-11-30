import SqrtLogGamma0UncondMoment1Plus1.Input.Foundation.MeanSquare

namespace AH1
open Std Lean.Grind TrackQ Dispersion AC1
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def energy (I : Nat) (v : Nat → R) := sum I fun i => (v i)^2

/-- Each array has its own Gram matrix and coefficient sequence.
The row index can enumerate even targets; real and imaginary columns may be separate. -/
structure Frame (I J : Nat) (v : Nat → R) where
  samples : Nat → Nat → R
  coeff : Nat → R
  majorant : Nat → Nat → R
  D : R
  matchSamples : ∀ i < I, v i = synthesis J samples coeff i
  entry : ∀ j < J, ∀ k < J, -majorant j k ≤ gram I samples j k ∧ gram I samples j k ≤ majorant j k
  rows : ∀ j < J, sum J (majorant j) ≤ D
  cols : ∀ k < J, sum J (fun j => majorant j k) ≤ D

def Frame.budget {I J : Nat} {v : Nat → R} (f : Frame I J v) := f.D * energy J f.coeff

theorem Frame.bound {I J : Nat} {v : Nat → R} (f : Frame I J v) : energy I v ≤ f.budget := by
  unfold energy
  rw [sum_congr (fun i (hi : i < I) => congrArg (·^2) (f.matchSamples i hi))]
  exact bessel _ _ _ _ _ _ f.entry f.rows f.cols

theorem low_energy {I : Nat} {full low high : Nat → R}
    (split : ∀ i < I, full i = low i + high i) :
    energy I low ≤ 2*(energy I full + energy I high) := by
  have h := sum_mono (n := I) (f := fun i => (low i)^2)
      (g := fun i => 2*((full i)^2+(high i)^2)) (by
    intro i hi
    have id := split i hi
    have sq := OrderedRing.sq_nonneg (a := full i + high i)
    have diff : low i = full i - high i := by grind only
    have algebra : 2*((full i)^2+(high i)^2) = (full i-high i)^2 + (full i+high i)^2 := by grind
    rw [diff,algebra]
    grind only)
  simpa only [energy,sum_scale,sum_add] using h

/-- Independent Bessel control of the full trace and the actual cancelled prefix.
No independence of the two target sequences is assumed. -/
theorem decoupled_bessel {I J L : Nat} {full low high prefixMass : Nat → R}
    (split : ∀ i < I, full i = low i + high i)
    (cancel : ∀ i < I, high i = -prefixMass i)
    (allFrame : Frame I J full) (prefixFrame : Frame I L prefixMass) :
    energy I high ≤ prefixFrame.budget ∧
    energy I low ≤ 2*(allFrame.budget+prefixFrame.budget) := by
  have eqn : energy I high = energy I prefixMass := by
    apply sum_congr
    intro i hi
    rw [cancel i hi]
    grind
  have hb := prefixFrame.bound
  rw [← eqn] at hb
  have hf := allFrame.bound
  have hl := low_energy split
  constructor <;> grind only

theorem decoupled_exceptions {I J L : Nat} {full low high prefixMass : Nat → R}
    (split : ∀ i < I, full i = low i + high i)
    (cancel : ∀ i < I, high i = -prefixMass i)
    (allFrame : Frame I J full) (prefixFrame : Frame I L prefixMass) (threshold : R) :
    (badCount I high (threshold^2) : R)*threshold^2 ≤ prefixFrame.budget ∧
    (badCount I low (threshold^2) : R)*threshold^2 ≤ 2*(allFrame.budget+prefixFrame.budget) := by
  obtain ⟨hi,lo⟩ := decoupled_bessel split cancel allFrame prefixFrame
  exact ⟨Std.le_trans (exceptional_energy ..) hi, Std.le_trans (exceptional_energy ..) lo⟩

/-- Cross-multiplied power count with a positive level: an energy bound
K² sum high² ≤ C Y² P² gives K² count (epsilon Y)² ≤ C Y² P². -/
theorem high_band_count (I : Nat) (high : Nat → R) (K Y P ε C : R) (ypos : 0 < Y)
    (bound : K^2 * energy I high ≤ C*Y^2*P^2) :
    K^2 * (badCount I high ((ε*Y)^2) : R) * ε^2 ≤ C*P^2 := by
  have he := OrderedRing.mul_le_mul_of_nonneg_left
    (exceptional_energy I high ((ε*Y)^2)) (OrderedRing.sq_nonneg (a := K))
  have yy := OrderedRing.mul_pos ypos ypos
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right yy).mp
  unfold energy at bound
  grind only

end AH1
