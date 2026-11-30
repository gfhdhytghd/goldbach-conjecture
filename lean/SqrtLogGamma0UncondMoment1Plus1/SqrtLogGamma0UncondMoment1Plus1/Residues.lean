import SqrtLogGamma0UncondMoment1Plus1.Cofactor
import SqrtLogGamma0UncondMoment1Plus1.Input.TargetEnergy

namespace AN5.Residues
open Std TrackQ Lean.Grind AH1 Dispersion

section Local
variable {R : Type} [CommRing R]

/-- Local numerators after removal of the unrestricted cofactor series.
x, y, z are the three local inverse prime powers; u is the inverse prime. -/
theorem generic (x y z u : R) :
    (1-y)-x*(1-z) = 1-x-y+x*z ∧
    (1-x)*((1-z)+(1-u)*z-(1-u)*y) = (1-x)*(1-z*u-(1-u)*y) ∧
    1-x-y+x*z-(1-x)*(1-y)*(1-x*y) = x*z-x*x*y-x*y*y+x*x*y*y := by
  grind only

def ordinary (u y : R) := 1-u*u-(1-u)*y
def forced (u x y : R) := u*(1-u)*(1-(1-u)*x-y)

theorem forced_factor (u x y : R) :
    (1-x)*(1-y)*(1-u)*u + x*u*(1-u)*(u-y) = forced u x y := by
  grind [forced]

theorem odd_flat (u x B : R) : (1-x)*B-x*u*B+x*u*B = (1-x)*B := by grind only

end Local

/-- Imaginary part after x=a+ib, y=a-ib, xy=1/2. The inverse-zeta
factor in the unit Euler product is zero at a conjugate pair. -/
theorem conjugate_nonzero {a b A B : Rat} (phase : b ≠ 0) (positive : 0 < A+B) :
    let scalarImag := A*(-3*b/8+b/2)+B*(-b/8+b/4)
    scalarImag = (A+B)*b/8 ∧ scalarImag ≠ 0 ∧
      A*(7/8-3*a/8-a/2)+B*(1/4-a/8-a/4) =
      A*(7/8-7*a/8)+B*(1/4-3*a/8) := by
  dsimp only
  have hn : (A+B)*b ≠ 0 := by
    intro h
    rcases Rat.mul_eq_zero.mp h with h₁ | h₂ <;> grind only
  grind only

section Finite
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
def probe (I : Nat) (f g : Nat → R) := sum I fun i => f i*g i

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem gram_determinant (I : Nat) (f g : Nat → R) :
    sum I (fun i => sum I fun j => (f i*g j-g i*f j)^2) =
      2*(energy I f*energy I g-(probe I f g)^2) := by
  have inner (i : Nat) : sum I (fun j => (f i*g j-g i*f j)^2) =
      (f i)^2*energy I g+(g i)^2*energy I f-(2*probe I f g)*(f i*g i) := by
    change _ = (f i)^2*sum I _ + (g i)^2*sum I _ - (2*sum I _)*(f i*g i)
    rw [show (2*sum I (fun j => f j*g j))*(f i*g i) =
      (2*(f i*g i))*sum I (fun j => f j*g j) by grind only]
    rw [← sum_scale,← sum_scale,← sum_scale,← sum_add,← sum_sub]
    apply sum_congr
    intro j _
    grind only
  rw [sum_congr (fun i (_ : i < I) => inner i),sum_sub,sum_add,
    sum_scale_right,sum_scale_right,sum_scale]
  unfold energy probe
  grind only

theorem probe_lower (I : Nat) (f g : Nat → R) :
    (probe I f g)^2 ≤ energy I f*energy I g := by
  have nonneg := sum_nonneg (n := I) fun i _ => sum_nonneg (n := I)
    fun j _ => OrderedRing.sq_nonneg (a := f i*g j-g i*f j)
  rw [gram_determinant] at nonneg
  grind only

theorem transfer_probe {I : Nat} {v f w : Nat → R} {main err B : R}
    (e : -err ≤ probe I (fun i => f i-v i) w)
    (signal : main ≤ probe I v w) (pos : 0 ≤ main-err) (cap : energy I w ≤ B) :
    (main-err)^2 ≤ energy I f*B := by
  have split : probe I (fun i => f i-v i) w = probe I f w-probe I v w := by
    unfold probe
    rw [← sum_sub]
    apply sum_congr
    intro i _
    grind only
  have h : main-err ≤ probe I f w := by grind only
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_left h pos
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right h (show 0 ≤ probe I f w by grind only)
  have h₃ := OrderedRing.mul_le_mul_of_nonneg_left cap (sum_nonneg (n := I)
    (fun i _ => OrderedRing.sq_nonneg (a := f i)))
  have h₄ := probe_lower I f w
  change energy I f*energy I w ≤ energy I f*B at h₃
  grind only
end Finite
end AN5.Residues
