import SubFiveSixthsEffective1Plus1.PrimePairs

namespace SubFiveSixthsEffective1Plus1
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

/-- Square the difference after retaining the full real-model square. -/
theorem residual_majorant (m v : Plane F) :
    normSq (error m v) ≤ (8*normSq m+2*normSq v)*normSq v := by
  have id : error m v = prod (plus (plus m m) v) v := by
    unfold error prod plus minus
    congr 1 <;> grind only
  rw [id,norm_prod]
  apply OrderedRing.mul_le_mul_of_nonneg_right _ (norm_nonneg v)
  have hr := OrderedRing.sq_nonneg (a := 2*m.re-v.re)
  have hi := OrderedRing.sq_nonneg (a := 2*m.im-v.im)
  unfold plus normSq
  grind only

end Plane

/-- A bounded measurable sector supplies positivity and homogeneity only on
its admissible functions. The domain of integration can be a genuine arc. -/
structure SectorIntegral (F X : Type) [Field F] [LE F] where
  eval : (X → F) → F
  admissible : (X → F) → Prop
  scaled : ∀ c f, admissible f → admissible (fun x => c*f x)
  mono : ∀ f g, admissible f → admissible g → (∀ x, f x ≤ g x) → eval f ≤ eval g
  hom : ∀ c f, admissible f → eval (fun x => c*f x) = c*eval f

theorem integrated_sector {X : Type} (I : SectorIntegral F X) (m v : X → Plane F)
    {M V mass : F} (hM : 0 ≤ M) (hV : 0 ≤ V)
    (hm : ∀ x, (m x).normSq ≤ M) (hv : ∀ x, (v x).normSq ≤ V)
    (me : I.admissible (fun x => (Plane.error (m x) (v x)).normSq))
    (ve : I.admissible (fun x => (v x).normSq))
    (energy : I.eval (fun x => (v x).normSq) ≤ mass) :
    I.eval (fun x => (Plane.error (m x) (v x)).normSq) ≤ (8*M+2*V)*mass := by
  have point (x) : (Plane.error (m x) (v x)).normSq ≤ (8*M+2*V)*(v x).normSq := by
    apply Std.le_trans (Plane.residual_majorant ..)
    apply OrderedRing.mul_le_mul_of_nonneg_right _ (Plane.norm_nonneg ..)
    have := hm x; have := hv x; grind only
  have q := I.mono _ _ me (I.scaled _ _ ve) point
  rw [I.hom _ _ ve] at q
  exact Std.le_trans q (OrderedRing.mul_le_mul_of_nonneg_left energy (by grind only))

/-- One outer sector and a disjoint intermediate annulus. Each intermediate
sector carries the exact scalar bounds used on its two factors. -/
structure SectorBound (F : Type) where
  modelSq : F
  regularSq : F
  regularMass : F

def SectorBound.cost (s : SectorBound F) := (8*s.modelSq+2*s.regularSq)*s.regularMass

/-- A torus integral on its admissible (e.g. bounded measurable) densities. -/
structure AdditiveIntegral (F X : Type) [Field F] [LE F] extends SectorIntegral F X where
  zero_ok : admissible (fun _ => 0)
  add_ok : ∀ f g, admissible f → admissible g → admissible (fun x => f x+g x)
  eval_zero : eval (fun _ => 0) = 0
  eval_add : ∀ f g, admissible f → admissible g → eval (fun x => f x+g x) = eval f+eval g

def restrictCell {X : Type} (cell : X → Nat) (i : Nat) (f : X → F) (x : X) : F :=
  if cell x = i then f x else 0

omit [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F] in
private theorem sum_of_masks (cells : List Nat) (label : Nat) (v : F) (nd : cells.Nodup) :
    total cells (fun i => if label = i then v else 0) = if label ∈ cells then v else 0 := by
  induction cells with
  | nil => simp [total]
  | cons i cells ih =>
    obtain ⟨apart,tail⟩ := List.nodup_cons.mp nd
    change (if label=i then v else 0)+total cells _ = _
    rw [ih tail]
    by_cases same : label = i
    · subst label
      simp [apart]; grind only
    · by_cases mem : label ∈ cells <;> simp [same,mem] <;> grind only

omit [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F] in
private theorem integral_sum {X : Type} (I : AdditiveIntegral F X) (cells : List Nat)
    (f : Nat → X → F) (ok : ∀ i ∈ cells, I.admissible (f i)) :
    I.admissible (fun x => total cells (fun i => f i x)) ∧
      I.eval (fun x => total cells (fun i => f i x)) = total cells (fun i => I.eval (f i)) := by
  induction cells with
  | nil => exact ⟨I.zero_ok,I.eval_zero⟩
  | cons i cells ih =>
    obtain ⟨tail,h⟩ := ih (fun j hj => ok j (by simp [hj]))
    have head := ok i (by simp)
    exact ⟨I.add_ok _ _ head tail, (I.eval_add _ _ head tail).trans (congrArg (I.eval (f i)+·) h)⟩

omit [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F] in
/-- Exact integral over finitely many disjoint measurable cells. Choosing a
label is the only support-disjointness hypothesis. -/
theorem disjoint_integral {X : Type} (I : AdditiveIntegral F X) (cells : List Nat)
    (label : X → Nat) (f : X → F) (nd : cells.Nodup) (cover : ∀ x, label x ∈ cells)
    (ok : ∀ i ∈ cells, I.admissible (restrictCell label i f)) :
    I.eval f = total cells (fun i => I.eval (restrictCell label i f)) := by
  have eqn : f = fun x => total cells (fun i => restrictCell label i f x) := by
    funext x
    unfold restrictCell
    rw [sum_of_masks cells (label x) (f x) nd,ite_eq_left (cover x)]
  exact (congrArg I.eval eqn).trans (integral_sum I cells (fun i => restrictCell label i f) ok).2

/-- Cell 0 is the outer minor arc together with the zero-error core. Each
listed inner mass is identified with its sector integral, in the same order. -/
structure DisjointMass (F : Type) [Field F] [LE F] (norm outer : F) (masses : List F) where
  X : Type
  integral : AdditiveIntegral F X
  density : X → F
  label : X → Nat
  inner : List Nat
  distinct : (0::inner).Nodup
  cover : ∀ x, label x ∈ 0::inner
  measurable : ∀ i ∈ 0::inner, integral.admissible (restrictCell label i density)
  identifyNorm : norm = integral.eval density
  identifyInner : inner.map (fun i => integral.eval (restrictCell label i density)) = masses
  outerBound : integral.eval (restrictCell label 0 density) ≤ outer

theorem DisjointMass.bound {norm outer : F} {masses : List F} (d : DisjointMass F norm outer masses) :
    norm ≤ outer+masses.sum := by
  rw [d.identifyNorm,disjoint_integral d.integral _ d.label d.density d.distinct d.cover d.measurable]
  change d.integral.eval (restrictCell d.label 0 d.density) +
    (d.inner.map (fun i => d.integral.eval (restrictCell d.label i d.density))).sum ≤ _
  rw [d.identifyInner]
  have h := d.outerBound
  grind only

end SubFiveSixthsEffective1Plus1
