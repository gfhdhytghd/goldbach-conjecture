import Std

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

section Convolution
variable {R : Type} [CommSemiring R]

/-- Sum over all ordered nonnegative pairs with total N. A sequence supported
on the positive integers is extended by zero at 0. -/
def convolution (f g : Nat → R) (N : Nat) : R :=
  ((List.range (N + 1)).map fun n => f n * g (N - n)).sum

private theorem factor_sum {ι : Type} (I : List ι) (f : ι → R) (c : R) :
    (I.map fun i => c * f i).sum = c * (I.map f).sum := by
  induction I with
  | nil => simp [Semiring.mul_zero]
  | cons a I ih => simp only [List.map_cons, List.sum_cons, ih, Semiring.left_distrib]

theorem weighted_convolution (w f g : Nat → R)
    (wadd : ∀ i j, w (i + j) = w i * w j) (N : Nat) :
    convolution (fun n => w n * f n) (fun n => w n * g n) N =
      w N * convolution f g N := by
  unfold convolution
  rw [← factor_sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro n hn
  have hn' := List.mem_range.mp hn
  have he : n + (N - n) = N := by omega
  have hw := wadd n (N - n)
  rw [he] at hw
  rw [hw, Semiring.mul_assoc, Semiring.mul_assoc, CommSemiring.mul_left_comm (f n)]

theorem geometric_convolution (r : R) (f g : Nat → R) (N : Nat) :
    convolution (fun n => r^n * f n) (fun n => r^n * g n) N =
      r^N * convolution f g N :=
  weighted_convolution (fun n => r^n) f g (Semiring.pow_add r) N
end Convolution

/-- Instantiating exp with the real exponential gives the Laplace weight.
Only its addition law enters this homogeneous coefficient identity. -/
theorem laplace_convolution {R : Type} [Field R] (exp : R → R)
    (exp_add : ∀ x y, exp (x + y) = exp x * exp y)
    (X : R) (f g : Nat → R) (N : Nat) :
    convolution (fun n => exp (-(n : R) / X) * f n)
      (fun n => exp (-(n : R) / X) * g n) N =
        exp (-(N : R) / X) * convolution f g N := by
  apply weighted_convolution (fun n => exp (-(n : R) / X))
  intro i j
  rw [← exp_add, Semiring.natCast_add]
  simp only [Field.div_eq_mul_inv]
  congr 1
  grind

section Bessel
variable {R ι : Type} [Field R]

def dot (nodes : List ι) (f g : ι → R) : R :=
  (nodes.map fun x => f x * g x).sum

private theorem dot_symm (P : List ι) (f g : ι → R) : dot P f g = dot P g f := by
  unfold dot
  exact congrArg List.sum (List.map_congr_left fun x _ => CommSemiring.mul_comm (f x) (g x))

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem dot_sub (P : List ι) (f u v : ι → R) (c : R) :
    dot P (fun x => f x - c * u x) v = dot P f v - c * dot P u v := by
  induction P with
  | nil => simp [dot]; grind
  | cons x P ih =>
    simp only [dot, List.map_cons, List.sum_cons] at ih ⊢
    grind

private theorem dot_self_nonneg (P : List ι) (f : ι → R) : 0 ≤ dot P f f := by
  induction P with
  | nil => simp [dot, le_refl]
  | cons x P ih =>
    have := OrderedRing.sq_nonneg (a := f x)
    simp only [dot, List.map_cons, List.sum_cons] at ih ⊢
    grind

/-- Finite Bessel inequality for an orthonormal list of real test vectors.
This proof subtracts one projection at a time. -/
theorem finite_bessel (P : List ι) (rows : List (ι → R)) (f : ι → R)
    (unit : ∀ u ∈ rows, dot P u u = 1)
    (orth : rows.Pairwise fun u v => dot P u v = 0) :
    (rows.map fun u => (dot P f u)^2).sum ≤ dot P f f := by
  induction rows generalizing f with
  | nil => simpa using dot_self_nonneg P f
  | cons u rows ih =>
    obtain ⟨perp, tail⟩ := List.pairwise_cons.mp orth
    let c := dot P f u
    let residual := fun x => f x - c * u x
    have same : ∀ v ∈ rows, dot P residual v = dot P f v := by
      intro v hv
      change dot P (fun x => f x - c * u x) v = _
      rw [dot_sub, perp v hv, Semiring.mul_zero]
      grind
    have a := ih residual (fun v hv => unit v (by simp [hv])) tail
    have maps : (rows.map fun v => (dot P residual v)^2) =
        (rows.map fun v => (dot P f v)^2) :=
      List.map_congr_left fun v hv => by rw [same v hv]
    rw [maps] at a
    have huu := unit u (by simp)
    have rf : dot P residual f = dot P f f - c * c := by
      change dot P (fun x => f x - c * u x) f = _
      rw [dot_sub, dot_symm P u f]
    have ru : dot P residual u = 0 := by
      change dot P (fun x => f x - c * u x) u = _
      rw [dot_sub, huu]
      dsimp [c]
      grind
    have rr : dot P residual residual = dot P residual f - c * dot P residual u := by
      calc
        dot P residual residual = dot P f residual - c * dot P u residual :=
          dot_sub P f u residual c
        _ = _ := by rw [dot_symm P f residual, dot_symm P u residual]
    rw [rr, rf, ru] at a
    simp only [List.map_cons, List.sum_cons]
    dsimp [c] at a
    grind

end Bessel
end SubUnitAndKPPExplicitGRH1Plus1
