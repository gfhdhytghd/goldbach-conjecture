import RigidityAndVariational.FiniteSum

namespace TrackL.Ritz
abbrev Vec := Nat → Rat
abbrev Mat := Nat → Nat → Rat

section Ring
open Lean.Grind
variable {R : Type} [CommRing R]

def lin (n : Nat) (a v : Nat → R) : R := sum n fun i => a i * v i

def form (n : Nat) (a : Nat → Nat → R) (v : Nat → R) : R :=
  sum n fun i => sum n fun j => a i j * v i * v j

theorem form_congr {n} {A B : Nat → Nat → R} (v : Nat → R) (h : ∀ i < n, ∀ j < n, A i j = B i j) :
    form n A v = form n B v :=
  sum_congr fun i hi => sum_congr fun j hj => by rw [h i hi j hj]

theorem form_add (n) (A B : Nat → Nat → R) (v : Nat → R) :
    form n (fun i j => A i j + B i j) v = form n A v + form n B v := by
  simp only [form, Semiring.right_distrib, sum_add]

theorem form_scale (n) (s : R) (A : Nat → Nat → R) (v : Nat → R) :
    form n (fun i j => s*A i j) v = s * form n A v := by
  unfold form
  rw [← sum_scale]
  apply sum_congr
  intro i _
  rw [← sum_scale]
  exact sum_congr fun _ _ => by grind

def gram (d : Nat) (w : Nat → R) (U V : Nat → Nat → R) : Nat → Nat → R :=
  fun i j => sum d fun k => w k * U k i * V k j

/-- A rectangular congruence; no eigenvalue or spectral theorem is assumed. -/
theorem gram_form (n d) (w : Nat → R) (U V : Nat → Nat → R) (v : Nat → R) :
    form n (gram d w U V) v =
      sum d (fun k => w k * lin n (U k) v * lin n (V k) v) := by
  unfold form gram
  simp only [← sum_scale_right]
  have swap (i) := sum_swap n d (fun j k => w k * U k i * V k j * v i * v j)
  simp only [swap]
  rw [sum_swap]
  apply sum_congr
  intro k _
  unfold lin
  rw [← sum_scale n (w k) (fun i => U k i * v i), ← sum_scale_right]
  apply sum_congr
  intro i _
  rw [← sum_scale]
  apply sum_congr
  intro j _
  grind

theorem form_sub (n) (A B : Nat → Nat → R) (v : Nat → R) :
    form n (fun i j => A i j - B i j) v = form n A v - form n B v := by
  unfold form
  rw [← sum_sub]
  apply sum_congr
  intro i _
  rw [← sum_sub]
  exact sum_congr fun _ _ => by grind

end Ring

theorem lin_comp (m n) (a : Vec) (U : Mat) (v : Vec) :
    lin m a (fun k => lin n (U k) v) =
      lin n (fun j => sum m fun k => a k * U k j) v := by
  simp only [lin, ← sum_scale, ← sum_scale_right]
  rw [sum_swap]
  apply sum_congr
  intro i _
  exact sum_congr fun _ _ => by grind

theorem sum_head {R : Type} [Lean.Grind.CommRing R] (n) (f : Nat → R) :
    sum (n+1) f = f 0 + sum n (fun k => f (k+1)) := by
  induction n with
  | zero => simp only [sum]; grind
  | succ n ih =>
    change sum (n+1) f + f (n+1) = f 0 + (sum n _ + f (n+1))
    rw [ih]; grind

theorem component_le_sum {n i} {f : Vec} (h : ∀ k < n, 0 ≤ f k) (hi : i < n) :
    f i ≤ sum n f := by
  have hh := sum_mono (n := n) (f := fun k => if k=i then f i else 0) (g := f)
    (fun k hk => by by_cases he : k=i <;> simp [he, h k hk])
  simpa [sum_single,hi] using hh

theorem rat_sq_nonneg (z : Rat) : 0 ≤ z^2 := by
  simpa only [Rat.pow_succ, Rat.pow_zero, Rat.one_mul] using square_nonneg z

/-- Bidiagonal LDLᵀ expansion. The right endpoint is a 1 by 1 block. -/
theorem bidiagonal_squares (n) (p l x : Vec) :
    (sum n fun i => p i * (x i + l i * x (i+1))^2) + p n * (x n)^2 =
      (sum (n+1) fun i => p i * (x i)^2) +
      (sum n fun i => p i * (l i)^2 * (x (i+1))^2) +
      2*(sum n fun i => p i*l i*x i*x (i+1)) := by
  rw [sum]
  have h := sum_congr (n := n) (f := fun i => p i * (x i + l i*x (i+1))^2)
    (g := fun i => p i * (x i)^2 + p i*(l i)^2*(x (i+1))^2 + 2*(p i*l i*x i*x (i+1)))
    (fun _ _ => by grind)
  rw [h]
  simp only [sum_add,sum_scale]
  exact (show ∀ a b c d : Rat, a+b+2*c+d=(a+d)+b+2*c by intro a b c d; grind) _ _ _ _

end TrackL.Ritz
