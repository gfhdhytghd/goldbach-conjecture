import LiLiuSubspaceProjection1Plus1.Extraction
namespace Window
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem sum_le {ι : Type} (xs : List ι) {f g : ι → R}
    (h : ∀ i ∈ xs, f i ≤ g i) : totalOn xs f ≤ totalOn xs g := by
  induction xs with
  | nil => exact Std.le_refl _
  | cons a xs ih =>
    have := h a (by simp)
    have := ih (fun i hi => h i (by simp [hi]))
    simp only [totalOn,List.map_cons,List.sum_cons] at *
    grind

theorem sum_linear {ι : Type} (xs : List ι) (f g : ι→R) (a b : R) :
    totalOn xs (fun i => a*f i+b*g i) = a*totalOn xs f+b*totalOn xs g := by
  induction xs with
  | nil => simp [totalOn,List.sum_nil,Semiring.mul_zero] <;> grind
  | cons i xs ih => simp only [totalOn,List.map_cons,List.sum_cons] at *; grind

theorem sum_scale {ι : Type} (xs : List ι) (f : ι→R) (a : R) :
    totalOn xs (fun i => a*f i) = a*totalOn xs f := by
  simpa [Semiring.zero_mul, Semiring.add_zero] using sum_linear xs f f a 0

theorem sum_swap {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι→κ→R) :
    totalOn xs (fun i => totalOn ys (f i)) =
    totalOn ys (fun j => totalOn xs (fun i => f i j)) := by
  induction xs with
  | nil =>
    simp only [totalOn,List.map_nil,List.sum_nil]
    induction ys with
    | nil => rfl
    | cons y ys ih => simp [ih.symm,List.sum_cons] <;> grind
  | cons x xs ih =>
    change totalOn ys (f x) + totalOn xs (fun i => totalOn ys (f i)) =
      totalOn ys (fun j => f x j + totalOn xs (fun i => f i j))
    rw [ih]
    simpa [Semiring.one_mul] using
      (sum_linear ys (f x) (fun j => totalOn xs (fun i => f i j)) 1 1).symm

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_zero {X : Type} (xs : List X) : totalOn xs (fun _ => (0:R))=0 := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [totalOn,List.map_cons,List.sum_cons] at *; rw [ih]; grind

theorem sum_nonnegative {X : Type} (xs : List X) {f : X→R} (h : ∀ x∈xs, 0≤f x) :
    0≤totalOn xs f := by simpa [sum_zero] using sum_le xs (f:=fun _ => 0) h

theorem sum_add {X : Type} (xs : List X) (f g : X→R) :
    totalOn xs (fun x => f x+g x)=totalOn xs f+totalOn xs g := by
  simpa only [Semiring.one_mul] using sum_linear xs f g 1 1

theorem finite_cauchy {X : Type} (xs : List X) (w f g : X→R) (hw : ∀ x∈xs, 0≤w x) :
    (totalOn xs (fun x => w x*f x*g x))^2 ≤
    totalOn xs (fun x => w x*(f x)^2)*totalOn xs (fun x => w x*(g x)^2) := by
  let A := totalOn xs (fun x => w x*(f x)^2)
  let B := totalOn xs (fun x => w x*f x*g x)
  let C := totalOn xs (fun x => w x*(g x)^2)
  have quad (t : R) : 0≤t^2*A-2*t*B+C := by
    have h := sum_nonnegative xs (f:=fun x =>
      (t^2*(w x*(f x)^2)+(-2*t)*(w x*f x*g x)) + w x*(g x)^2) (by
      intro x hx
      have := OrderedRing.mul_nonneg (hw x hx) (OrderedRing.sq_nonneg (a:=t*f x-g x))
      grind)
    rw [sum_add,sum_linear] at h
    dsimp [A,B,C]; grind
  have ap : 0≤A := sum_nonnegative xs (fun x h =>
    OrderedRing.mul_nonneg (hw x h) OrderedRing.sq_nonneg)
  change B^2≤A*C
  by_cases az : A=0
  · by_cases bz : B=0
    · grind
    · have := quad ((C+1)/(2*B))
      rw [az] at this
      have cz : (2*B)*((C+1)/(2*B))=C+1 := by grind
      grind
  · have hh := quad (B/A)
    have mul := OrderedRing.mul_nonneg ap hh
    have eq : A*(B/A)=B := by grind
    have identity (t : R) : A*(t^2*A-2*t*B+C)=(A*t)^2-2*(A*t)*B+A*C := by grind
    rw [identity,eq] at mul
    exact (show B^2≤A*C from by grind only)

/-- Cauchy--Schwarz on each fibre followed by integration. This is the
finite-measure version for every step kernel, with independent cell weights. -/
theorem finite_op_le_hs_sq {X Z : Type} (xs : List X) (ys : List Z)
    (p : X→R) (q f : Z→R) (K : X→Z→R) (hp : ∀ x∈xs, 0≤p x) (hq : ∀ y∈ys, 0≤q y) :
    totalOn xs (fun x => p x*(totalOn ys (fun y => q y*K x y*f y))^2) ≤
    totalOn xs (fun x => p x*totalOn ys (fun y => q y*(K x y)^2)) *
      totalOn ys (fun y => q y*(f y)^2) := by
  let C := totalOn ys (fun y => q y*(f y)^2)
  have upper := sum_le xs
    (f:=fun x => p x*(totalOn ys (fun y => q y*K x y*f y))^2)
    (g:=fun x => C*(p x*totalOn ys (fun y => q y*(K x y)^2))) (by
    intro x hx
    have := OrderedRing.mul_le_mul_of_nonneg_left (finite_cauchy ys q (K x) f hq) (hp x hx)
    dsimp [C]; grind)
  rw [sum_scale] at upper
  dsimp [C] at upper; grind

/- Interchange a finite target sum with any linear integral on the tested
functions. Additivity is required only of the supplied functional. -/
omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem sum_integral {X Z : Type} (targets : List X)
    (integrate : (Z→R)→R) (f : X→Z→R)
    (zero : integrate (fun _ => 0)=0)
    (add : ∀ a b, integrate (fun z => a z+b z)=integrate a+integrate b) :
    totalOn targets (fun x => integrate (f x)) =
    integrate (fun z => totalOn targets (fun x => f x z)) := by
  induction targets with
  | nil => simpa only [totalOn,List.map_nil,List.sum_nil] using zero.symm
  | cons x xs ih =>
    change integrate (f x) + totalOn xs (fun j => integrate (f j)) =
      integrate (fun z => f x z+totalOn xs (fun i => f i z))
    rw [add,ih]

theorem common_box_moment {X Z : Type} (targets : List X)
    (integrate : (Z→R)→R) (f : X→Z→R) (norm : X→R) {scale budget : R}
    (zero : integrate (fun _ => 0)=0)
    (add : ∀ a b, integrate (fun z => a z+b z)=integrate a+integrate b)
    (major : ∀ x∈targets, (norm x)^2≤scale*integrate (f x))
    (moment : scale*integrate (fun z => totalOn targets (fun x => f x z))≤budget) :
    totalOn targets (fun x => (norm x)^2)≤budget := by
  have h := sum_le targets major
  rw [sum_scale,sum_integral targets integrate f zero add] at h
  exact Std.le_trans h moment

theorem shrinking_threshold_count {X : Type} (xs : List X) (exception : X→Bool)
    (op hs : X→R) {h budget : R} (pos : 0<h)
    (threshold : ∀ x∈xs, exception x=true → 1≤h*op x)
    (compare : ∀ x∈xs, op x≤hs x)
    (moment : totalOn xs (fun x => (hs x)^2)≤budget) :
    (xs.countP exception:R)≤h^2*budget := by
  have count := exceptional_moment xs exception (fun x => h*hs x)
    (gap:=1) (by grind) (by
      intro x hx hit
      have := OrderedRing.mul_le_mul_of_nonneg_left (compare x hx) (Std.le_of_lt pos)
      have := threshold x hx hit; grind)
  have eq (x : X) : (h*hs x)^2=h^2*(hs x)^2 := by grind
  simp only [eq,sum_scale] at count
  have := OrderedRing.mul_le_mul_of_nonneg_left moment (OrderedRing.sq_nonneg (a:=h))
  grind

end Window
