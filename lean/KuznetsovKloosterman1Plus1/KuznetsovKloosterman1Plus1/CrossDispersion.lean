import KuznetsovKloosterman1Plus1.Foundation.Dispersion

namespace AA1
open Std Lean.Grind TrackQ Dispersion
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R]

/-- u,t are the real and imaginary parts *including* the modulus multiplier.
Every (q,r) coefficient remains signed. -/
def crossEnergy (M D : Nat) (v : Nat → R) (u t : Nat → Nat → R) : R :=
  sum M fun m => v m * sum D (fun q => sum D fun r => u q m*u r m+t q m*t r m)

def energy (M : Nat) (v u t : Nat → R) : R :=
  sum M fun m => v m*((u m)^2+(t m)^2)

theorem cross_energy_identity (M D : Nat) (v : Nat → R) (u t : Nat → Nat → R) :
    crossEnergy M D v u t = energy M v (fun m => sum D (u · m)) (fun m => sum D (t · m)) := by
  apply sum_congr
  intro m _
  simp only [sum_add,sum_scale,sum_scale_right]
  grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Complex bilinear Cauchy via the two real coordinates of the Lagrange identity. -/
theorem complex_cauchy (M : Nat) (v a b u t : Nat → R) (hv : ∀ m<M, 0 ≤ v m) :
    (sum M fun m => v m*(a m*u m-b m*t m))^2 +
    (sum M fun m => v m*(a m*t m+b m*u m))^2 ≤ energy M v a b * energy M v u t := by
  let A := fun m => v m*((a m)^2+(b m)^2)
  let D := fun m => v m*((u m)^2+(t m)^2)
  let X := fun m => v m*(a m*u m-b m*t m)
  let Y := fun m => v m*(a m*t m+b m*u m)
  let H := fun i j => A i*D j+D i*A j-((2*X i)*X j+(2*Y i)*Y j)
  have h : 0 ≤ sum M (fun i => sum M (H i)) := by
    apply sum_nonneg
    intro i hi
    apply sum_nonneg
    intro j hj
    have hr := OrderedRing.sq_nonneg (a := a i*u j+b i*t j-a j*u i-b j*t i)
    have hs := OrderedRing.sq_nonneg (a := b i*u j-a i*t j-b j*u i+a j*t i)
    have hh := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hv i hi) (hv j hj))
      (show 0 ≤ (a i*u j+b i*t j-a j*u i-b j*t i)^2 +
        (b i*u j-a i*t j-b j*u i+a j*t i)^2 by grind)
    dsimp only [H,A,D,X,Y]
    grind
  dsimp only [H] at h
  simp only [sum_sub,sum_add,sum_scale,sum_scale_right] at h
  change (sum M X)^2 + (sum M Y)^2 ≤ sum M A * sum M D
  grind

theorem m_only_dispersion (M D : Nat) (v a b : Nat → R) (u t : Nat → Nat → R)
    (hv : ∀ m<M, 0 ≤ v m) :
    let U := fun m => sum D (u · m)
    let T := fun m => sum D (t · m)
    (sum M fun m => v m*(a m*U m-b m*T m))^2 +
    (sum M fun m => v m*(a m*T m+b m*U m))^2 ≤ energy M v a b * crossEnergy M D v u t := by
  rw [cross_energy_identity]
  exact complex_cauchy M v a b _ _ hv

end AA1
