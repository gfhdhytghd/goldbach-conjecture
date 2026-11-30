import AquilaAdditiveEnergyLiLiu1Plus1.Energy
import AquilaAdditiveEnergyLiLiu1Plus1.Schur

namespace Aquila.Matrix
open Std Lean.Grind Energy

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (k n : Nat) := Fin k → Fin n → Rat

def pair {k n : Nat} (A : Mat k n) (x : Vec k) (y : Vec n) : Rat :=
  sumF (List.finRange k) (fun i => x i*sumF (List.finRange n) (fun j => A i j*y j))

private theorem plusSum (l : List α) (f g : α→Rat) :
    sumF l (fun a => f a+g a) = sumF l f+sumF l g := by
  induction l <;> simp_all [sumF] <;> grind only

private theorem sameSum (l : List α) (f g : α→Rat) (h : ∀ i, f i=g i) :
    sumF l f=sumF l g := by rw [funext h]

theorem head_linear (A : Mat k n) (x y : Vec k) (v : Vec n) :
    pair A (fun i => x i+y i) v = pair A x v+pair A y v := by
  unfold pair
  rw [← plusSum]
  apply sameSum; intro i; grind only

theorem tail_linear (A : Mat k n) (u : Vec k) (x y : Vec n) :
    pair A u (fun i => x i+y i) = pair A u x+pair A u y := by
  unfold pair
  rw [← plusSum]
  apply sameSum; intro i
  have exp := sameSum (List.finRange n)
    (fun j => A i j*(x j+y j)) (fun j => A i j*x j + A i j*y j) (fun j => by grind only)
  rw [exp,plusSum]; grind only

theorem square_shift (A : Mat n n) (symm : ∀ x y, pair A x y=pair A y x) (u v : Vec n) :
    pair A (fun i => u i+v i) (fun i => u i+v i) =
      pair A u u + 2*pair A u v + pair A v v := by
  rw [head_linear,tail_linear,tail_linear,symm v u]
  grind only

private theorem zeroPair (A : Mat n n) :
    pair A (fun _ => 0) (fun _ => 0) = 0 := by
  have h := head_linear A (fun _ => 0) (fun _ => 0) (fun _ => 0)
  simp only [Rat.zero_add] at h
  grind only

/-- Exact block Schur equivalence for actual rational matrices of independent
head and tail dimensions. Solver is any solution of the tail normal equations. -/
theorem finite_schur (D : Mat k k) (C : Mat k n) (H : Mat n n) (solver : Vec k→Vec n)
    (symm : ∀ x y, pair H x y=pair H y x) (psd : ∀ v, 0≤pair H v v)
    (normal : ∀ x v, pair H (solver x) v=pair C x v) :
    (∀ x y, 0≤pair D x x + 2*pair C x y + pair H y y) ↔
    (∀ x, 0≤pair D x x-pair H (solver x) (solver x)) := by
  apply schur_iff (tail := fun y => pair H y y)
    (shift := fun x y i => solver x i+y i) (cancel := fun x i => -(solver x i))
  · intro x y
    rw [square_shift H symm,normal]
    grind only
  · exact psd
  · intro x
    have neg : (fun i => solver x i + -solver x i) = (fun _ => (0:Rat)) := by funext i; grind
    rw [neg]; exact zeroPair H

/-- Gerschgorin in three real dimensions, applied to the true invariant-mode
Gram enclosure. The same identity works on real and imaginary parts. -/
theorem dominance3 (a b c u v w t x y z : Rat)
    (h1 : t*(u+v)≤a) (h2 : t*(u+w)≤b) (h3 : t*(v+w)≤c)
    (t0 : 0≤t) {uv uw vw : Rat} (hu : -u≤uv ∧ uv≤u)
    (hv : -v≤uw ∧ uw≤v) (hw : -w≤vw ∧ vw≤w) :
    0≤a*x^2+b*y^2+c*z^2+2*t*(uv*x*y+uw*x*z+vw*y*z) := by
  have edge (s e f g : Rat) (he : -s≤e ∧ e≤s) :
      0≤s*(f^2+g^2)+2*e*f*g := by
    have p := Rat.mul_nonneg (show 0≤s+e by grind) (OrderedRing.sq_nonneg (a:=f+g))
    have q := Rat.mul_nonneg (show 0≤s-e by grind) (OrderedRing.sq_nonneg (a:=f-g))
    grind only
  have e1 := Rat.mul_nonneg t0 (edge u uv x y hu)
  have e2 := Rat.mul_nonneg t0 (edge v uw x z hv)
  have e3 := Rat.mul_nonneg t0 (edge w vw y z hw)
  have q1 := Rat.mul_nonneg (show 0≤a-t*(u+v) by grind) (OrderedRing.sq_nonneg (a:=x))
  have q2 := Rat.mul_nonneg (show 0≤b-t*(u+w) by grind) (OrderedRing.sq_nonneg (a:=y))
  have q3 := Rat.mul_nonneg (show 0≤c-t*(v+w) by grind) (OrderedRing.sq_nonneg (a:=z))
  grind only
end Aquila.Matrix
