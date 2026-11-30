import SubThreeQuartersEffective1Plus1.PrimePairs

namespace SubThreeQuartersEffective1Plus1
open Lean.Grind

variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
  [Std.IsLinearOrder F] [OrderedRing F]

/-- Real inner products also cover the realification of complex L². For a
complex Fourier coefficient the two real modes are e_n and i*e_n. -/
structure FourierSpace (F V : Type) [Field F] [LE F] where
  dot : V → V → F
  remove : V → F → V → V
  symm : ∀ f g, dot f g = dot g f
  linear : ∀ f c e g, dot (remove f c e) g = dot f g-c*dot e g
  positive : ∀ f, 0 ≤ dot f f

namespace FourierSpace
variable {V ι : Type} (L : FourierSpace F V)

def residual (L : FourierSpace F V) (e : ι → V) : List ι → V → V
  | [], f => f
  | i::is, f => residual L e is (L.remove f (L.dot f (e i)) (e i))

/-- Exact finite Parseval decomposition with its orthogonal remainder. -/
theorem parseval (xs : List ι) (e : ι → V) (f : V) (distinct : xs.Nodup)
    (unit : ∀ i ∈ xs, L.dot (e i) (e i) = 1)
    (orth : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → L.dot (e i) (e j) = 0) :
    total xs (fun i => (L.dot f (e i))^2) +
      L.dot (L.residual e xs f) (L.residual e xs f) = L.dot f f := by
  induction xs generalizing f with
  | nil => simp [total,residual]; grind only
  | cons i xs ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp distinct
    let c := L.dot f (e i)
    let g := L.remove f c (e i)
    have residual_dot (v) : L.dot g v = L.dot f v-c*L.dot (e i) v := L.linear ..
    have one := unit i (by simp)
    have gg : L.dot g g = L.dot f f-c^2 := by
      rw [residual_dot, L.symm f g, residual_dot, L.symm (e i) g, residual_dot, one, L.symm (e i) f]
      dsimp [c]; grind only
    have same (j) (hj : j ∈ xs) : L.dot g (e j) = L.dot f (e j) := by
      have ne : i ≠ j := fun h => apart (h ▸ hj)
      rw [residual_dot,orth i (by simp) j (by simp [hj]) ne]
      grind only
    have vals : total xs (fun j => (L.dot g (e j))^2) =
        total xs (fun j => (L.dot f (e j))^2) :=
      congrArg List.sum (List.map_congr_left (fun j hj => by rw [same j hj]))
    have h := ih g tail (fun j hj => unit j (by simp [hj]))
      (fun j hj k hk hne => orth j (by simp [hj]) k (by simp [hk]) hne)
    rw [vals,gg] at h
    change c^2 + total xs (fun j => (L.dot f (e j))^2) +
      L.dot (L.residual e xs g) (L.residual e xs g) = _
    grind only

theorem bessel (xs : List ι) (e : ι → V) (f : V) (distinct : xs.Nodup)
    (unit : ∀ i ∈ xs, L.dot (e i) (e i) = 1)
    (orth : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → L.dot (e i) (e j) = 0) :
    total xs (fun i => (L.dot f (e i))^2) ≤ L.dot f f := by
  have p := L.parseval xs e f distinct unit orth
  have r := L.positive (L.residual e xs f)
  grind only

end FourierSpace

structure Plane (F : Type) where
  re : F
  im : F

namespace Plane
def normSq (v : Plane F) := v.re^2+v.im^2
def plus (u v : Plane F) : Plane F := ⟨u.re+v.re,u.im+v.im⟩
def minus (u v : Plane F) : Plane F := ⟨u.re-v.re,u.im-v.im⟩
def prod (u v : Plane F) : Plane F := ⟨u.re*v.re-u.im*v.im,u.re*v.im+u.im*v.re⟩

def error (m v : Plane F) : Plane F := minus (prod (plus m v) (plus m v)) (prod m m)

theorem norm_nonneg (v : Plane F) : 0 ≤ normSq v := by
  have := OrderedRing.sq_nonneg (a := v.re)
  have := OrderedRing.sq_nonneg (a := v.im)
  unfold normSq; grind only

omit [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F] in
theorem norm_prod (u v : Plane F) : normSq (prod u v) = normSq u*normSq v := by
  unfold prod normSq; grind only

end Plane

/-- A bounded measurable sector supplies positivity and homogeneity only on
its admissible functions. The domain of integration can be a genuine arc. -/
structure SectorIntegral (F X : Type) [Field F] [LE F] where
  eval : (X → F) → F
  admissible : (X → F) → Prop
  scaled : ∀ c f, admissible f → admissible (fun x => c*f x)
  mono : ∀ f g, admissible f → admissible g → (∀ x, f x ≤ g x) → eval f ≤ eval g
  hom : ∀ c f, admissible f → eval (fun x => c*f x) = c*eval f

/-- The supremum is on the unfiltered factor. The mass is that of the selected sign. -/
theorem asymmetric_outer {X : Type} (I : SectorIntegral F X) (selected plain : X → Plane F)
    {supSq mass : F} (hs : 0 ≤ supSq)
    (supremum : ∀ x, Plane.normSq (plain x) ≤ supSq)
    (measProduct : I.admissible fun x => Plane.normSq (Plane.prod (selected x) (plain x)))
    (measMass : I.admissible fun x => Plane.normSq (selected x))
    (energy : I.eval (fun x => Plane.normSq (selected x)) ≤ mass) :
    I.eval (fun x => Plane.normSq (Plane.prod (selected x) (plain x))) ≤ supSq*mass := by
  have pointwise (x) : Plane.normSq (Plane.prod (selected x) (plain x)) ≤
      supSq*Plane.normSq (selected x) := by
    rw [Plane.norm_prod]
    have h := OrderedRing.mul_le_mul_of_nonneg_right (supremum x) (Plane.norm_nonneg (selected x))
    grind only
  have h := I.mono _ _ measProduct (I.scaled supSq _ measMass) pointwise
  rw [I.hom supSq _ measMass] at h
  exact Std.le_trans h (OrderedRing.mul_le_mul_of_nonneg_left energy hs)

end SubThreeQuartersEffective1Plus1
