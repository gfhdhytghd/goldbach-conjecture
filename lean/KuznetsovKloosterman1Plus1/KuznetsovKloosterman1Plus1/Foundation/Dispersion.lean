import KuznetsovKloosterman1Plus1.Foundation.OrderedSums
import KuznetsovKloosterman1Plus1.Foundation.Paired

namespace Dispersion
open Std Lean.Grind TrackQ
attribute [local instance] Semiring.natCast

section FiniteFourier
variable {R : Type} [CommRing R] {q : Nat}

/-- Group an arbitrary finite window by frequency. The dual weight has the minus sign. -/
theorem finite_poisson (E : AdditivePhase q R) (T : Nat) (W : Nat → R) (f : Int → R)
    (per : ∀ {m n}, Cong q m n → f m = f n) :
    (q:R) * sum T (fun m => W m * f m) =
    sum q (fun ell => (sum T fun m => W m * E.e (-(ell:Int)*m)) * fourier E f ell) := by
  rw [← sum_scale]
  calc
    _ = sum T (fun m => W m * sum q (fun ell => E.e (-(ell:Int)*m) * fourier E f ell)) := by
      apply sum_congr
      intro m _
      rw [fourier_recover E f @per]
      grind
    _ = sum T (fun m => sum q (fun ell => (W m * E.e (-(ell:Int)*m)) * fourier E f ell)) := by
      apply sum_congr
      intro m _
      rw [← sum_scale]
      exact sum_congr fun _ _ => (Semiring.mul_assoc ..).symm
    _ = _ := (sum_swap _ _ _).trans (sum_congr fun _ _ => sum_scale_right ..)

private theorem kl_periodic (E : AdditivePhase q R) (s : Int) {t u : Int} (h : Cong q t u) :
    kloosterman E s t = kloosterman E s u := by
  apply sum_congr
  intro x _
  split
  next => exact E.periodic ((show Cong q (s*x) (s*x) from rfl).add
    (h.mul (show Cong q (inverse q x) (inverse q x) from rfl)))
  next => rfl

theorem poisson_paired_window (E : AdditivePhase q R) (T : Nat) (W : Nat → R)
    (i j : KlIndex) (N : Int) :
    (q:R) * sum T (fun m => W m * (kloosterman E i.s (i.h*(N-m*i.k)) *
        kloosterman E (-j.s) (-(j.h*(N-m*j.k))))) =
    sum q (fun ell => (sum T fun m => W m * E.e (-(ell:Int)*m)) * closedPair E i j ell N) := by
  let f := fun m : Int => kloosterman E i.s (i.h*(N-m*i.k)) * kloosterman E (-j.s) (-(j.h*(N-m*j.k)))
  have per {m n : Int} (h : Cong q m n) (k : Int) : Cong q (N-m*k) (N-n*k) :=
    (show Cong q N N from rfl).add ((h.mul (show Cong q k k from rfl)).neg)
  have hf {m n : Int} (h : Cong q m n) : f m = f n := by
    unfold f
    rw [kl_periodic E i.s ((show Cong q i.h i.h from rfl).mul (per h i.k)),
      kl_periodic E (-j.s) (((show Cong q j.h j.h from rfl).mul (per h j.k)).neg)]
  rw [finite_poisson E T W f @hf]
  apply sum_congr
  intro ell _
  apply congrArg (_ * ·)
  have he := paired_kloosterman_completion E i j ell N
  simpa only [fourier, f, Int.mul_comm (ell:Int)] using he
end FiniteFourier

section Cauchy
variable {R : Type} [CommRing R]

def moment (n : Nat) (v x y : Nat → R) := sum n (fun i => v i*x i*y i)

/-- Double-sum Lagrange identity for a smooth (or arbitrary) sampled weight v. -/
theorem weighted_lagrange (n : Nat) (v x y : Nat → R) :
    sum n (fun i => sum n fun j => v i*v j*(x i*y j-x j*y i)^2) =
    2*(moment n v x x * moment n v y y - (moment n v x y)^2) := by
  let a := fun i => v i*x i*x i
  let b := fun i => v i*y i*y i
  let c := fun i => v i*x i*y i
  calc
    _ = sum n (fun i => sum n fun j => a i*b j + b i*a j - (2*c i)*c j) :=
      sum_congr fun i _ => sum_congr fun j _ => by dsimp [a,b,c]; grind
    _ = _ := by
      simp only [sum_sub, sum_add, sum_scale, sum_scale_right, moment]
      dsimp [a,b,c]
      grind

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem weighted_cauchy (n : Nat) (v x y : Nat → R) (hv : ∀ i < n, 0 ≤ v i) :
    (moment n v x y)^2 ≤ moment n v x x * moment n v y y := by
  have hz := sum_nonneg (n := n) fun i hi => sum_nonneg (n := n) fun j hj =>
    OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (hv i hi) (hv j hj))
      (OrderedRing.sq_nonneg (a := x i*y j-x j*y i))
  rw [weighted_lagrange] at hz
  grind

/-- Flatten the finite set of (q,m) rows. The coefficient x is real, the inner
sum has real part u and imaginary part z. The weights v include the modulus factor. -/
theorem dispersion_cauchy_schwarz (n : Nat) (v x u z : Nat → R) (hv : ∀ i < n, 0 ≤ v i) :
    (moment n v x u)^2 + (moment n v x z)^2 ≤
      moment n v x x * (moment n v u u + moment n v z z) := by
  have := weighted_cauchy n v x u hv
  have := weighted_cauchy n v x z hv
  grind

end Cauchy
end Dispersion
