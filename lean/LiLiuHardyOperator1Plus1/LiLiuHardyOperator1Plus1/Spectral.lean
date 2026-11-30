import Std

namespace LiLiu
open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- u=2 Re(q)-1 and v=2 Im(q) on any complex slice. m is the
squared eigenvalue, normalized by the squared determinant scale. -/
def FactorZero (m u v : R) : Prop := m*(1-u^2+v^2)=1 ∧ u*v=0

structure Quaternion (R : Type) where
  re : R
  i : R
  j : R
  k : R

def quaternionMul (p q : Quaternion R) : Quaternion R :=
  ⟨p.re*q.re-p.i*q.i-p.j*q.j-p.k*q.k,
   p.re*q.i+p.i*q.re+p.j*q.k-p.k*q.j,
   p.re*q.j-p.i*q.k+p.j*q.re+p.k*q.i,
   p.re*q.k+p.i*q.j-p.j*q.i+p.k*q.re⟩

/-- Vanishing of 1-4m q(1-q) under Hamilton multiplication. -/
def quaternionZero (m : R) (q : Quaternion R) : Prop :=
  let p := quaternionMul q ⟨1-q.re,-q.i,-q.j,-q.k⟩
  1-4*m*p.re=0 ∧ 4*m*p.i=0 ∧ 4*m*p.j=0 ∧ 4*m*p.k=0

theorem quaternion_slice {m v : R} (hm : 0<m) (q : Quaternion R)
    (imaginary : v^2=4*(q.i^2+q.j^2+q.k^2)) :
    quaternionZero m q ↔ FactorZero m (2*q.re-1) v := by
  rcases q with ⟨r,i,j,k⟩
  dsimp [quaternionZero,quaternionMul,FactorZero] at *
  have ni := OrderedRing.sq_nonneg (a:=i)
  have nj := OrderedRing.sq_nonneg (a:=j)
  have nk := OrderedRing.sq_nonneg (a:=k)
  have qi : v=0 ↔ i=0 ∧ j=0 ∧ k=0 := by
    constructor
    · intro h
      have ei : i^2=0 := by grind
      have ej : j^2=0 := by grind
      have ek : k^2=0 := by grind
      grind
    · rintro ⟨hi,hj,hk⟩; grind
  have scaled := congrArg (m*·) imaginary
  by_cases hu : 2*r-1=0
  · have ri := congrArg (i*·) hu
    have rj := congrArg (j*·) hu
    have rk := congrArg (k*·) hu
    constructor
    · rintro ⟨h,_,_,_⟩; constructor <;> grind
    · rintro ⟨h,_⟩; refine ⟨?_,?_,?_,?_⟩ <;> grind
  · have ip : ∀ a : R, 4*m*(a*(1-2*r))=0 → a=0 := by
      intro a h
      have hm' : 4*m≠0 := by grind
      grind
    constructor
    · rintro ⟨h,h1,h2,h3⟩
      have hi := ip i (by grind)
      have hj := ip j (by grind)
      have hk := ip k (by grind)
      have hv := qi.mpr ⟨hi,hj,hk⟩
      constructor <;> grind
    · rintro ⟨h,hp⟩
      have hv : v=0 := by grind
      obtain ⟨hi,hj,hk⟩ := qi.mp hv
      refine ⟨?_,?_,?_,?_⟩ <;> grind

theorem slice_classification {m u v : R} (_hm : 0<m) :
    FactorZero m u v ↔
      (v=0 ∧ m*u^2=m-1) ∨ (u=0 ∧ m*v^2=1-m) := by
  constructor
  · rintro ⟨h, huv⟩
    by_cases hv : v=0
    · left; exact ⟨hv,by grind⟩
    · right
      have hu : u=0 := by grind
      exact ⟨hu,by grind⟩
  · rintro (⟨hv,h⟩ | ⟨hu,h⟩) <;> constructor <;> grind

theorem exceptional_is_real {m u v : R} (hm : 0<m) (z : FactorZero m u v) (hu : u≠0) :
    v=0 ∧ 1<m ∧ u^2<1 := by
  rcases (slice_classification hm).mp z with ⟨hv,h⟩ | ⟨he,_⟩
  · have pos : 0<u^2 := by
      have := OrderedRing.sq_nonneg (a:=u)
      grind
    have := OrderedRing.mul_pos hm pos
    have hh : u^2<1 := by
      apply Classical.byContradiction
      intro hh
      have := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤u^2 by grind) (Std.le_of_lt hm)
      grind
    exact ⟨hv,by grind,hh⟩
  · exact (hu he).elim

/-- This is the only square-root existence property used by the converse.
It allows the dictionary to apply to any Euclidean ordered field. -/
def HasRoots (R : Type) [OfNat R 0] [HPow R Nat R] [LE R] :=
  ∀ x : R, 0≤x → ∃ y : R, 0≤y ∧ y^(2:Nat)=x

theorem quaternion_zero_dictionary (roots : HasRoots R) {m : R} (hm : 0<m) (q : Quaternion R) :
    quaternionZero m q ↔ ∃ v : R, 0≤v ∧ v^2=4*(q.i^2+q.j^2+q.k^2) ∧
      FactorZero m (2*q.re-1) v := by
  constructor
  · intro h
    have hi := OrderedRing.sq_nonneg (a:=q.i)
    have hj := OrderedRing.sq_nonneg (a:=q.j)
    have hk := OrderedRing.sq_nonneg (a:=q.k)
    obtain ⟨v,hv,e⟩ := roots (4*(q.i^2+q.j^2+q.k^2)) (by grind)
    exact ⟨v,hv,e,(quaternion_slice hm q e).mp h⟩
  · rintro ⟨_,_,e,z⟩
    exact (quaternion_slice hm q e).mpr z

theorem central_sphere {m : R} (roots : HasRoots R) (hp : 0<m) (hs : m<1) :
    ∃ v : R, 0<v ∧ FactorZero m 0 v ∧ FactorZero m 0 (-v) := by
  have eq : m*((1-m)/m)=1-m := by grind
  have pos : 0<(1-m)/m := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (show (1-m)/m≤0 by grind) (Std.le_of_lt hp)
    grind
  obtain ⟨v,hv,z⟩ := roots _ (Std.le_of_lt pos)
  have e := congrArg (m*·) z
  refine ⟨v, by grind,(slice_classification hp).mpr (.inr ⟨rfl,?_⟩),
    (slice_classification hp).mpr (.inr ⟨rfl,?_⟩)⟩ <;> grind

theorem threshold_zero {u v : R} : FactorZero 1 u v ↔ u=0 ∧ v=0 := by
  rw [slice_classification (show (0:R)<1 by grind)]
  constructor
  · rintro (⟨_,_⟩ | ⟨_,_⟩) <;> grind
  · rintro ⟨rfl,rfl⟩; left; constructor <;> grind

private theorem ratio_root (roots : HasRoots R) {m : R} (hm : 1<m) :
    ∃ u : R, 0<u ∧ m*u^2=m-1 := by
  have mpos : 0<m := by grind
  have cancel : m*((m-1)/m)=m-1 := by grind
  have hpos : 0<(m-1)/m := by
    apply Classical.byContradiction
    intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_left (show (m-1)/m≤0 by grind) (Std.le_of_lt mpos)
    grind
  obtain ⟨u,hn,hs⟩ := roots _ (Std.le_of_lt hpos)
  exact ⟨u,by grind,by grind⟩

theorem exceptional_pair {m : R} (roots : HasRoots R) (hm : 1<m) :
    ∃ u : R, 0<u ∧ u<1 ∧ FactorZero m u 0 ∧ FactorZero m (-u) 0 := by
  obtain ⟨u,hp,he⟩ := ratio_root roots hm
  have mpos : 0<m := by grind
  have z : FactorZero m u 0 := (slice_classification mpos).mpr (.inl ⟨rfl,he⟩)
  have h := (exceptional_is_real mpos z (by grind)).2.2
  have lt : u<1 := by
    apply Classical.byContradiction
    intro hh
    have := OrderedRing.mul_le_mul_of_nonneg_left (show 1≤u by grind) (Std.le_of_lt hp)
    grind
  exact ⟨u,hp,lt,z,(slice_classification mpos).mpr (.inl ⟨rfl,by grind⟩)⟩

/-- Open half-space: equality at the boundary is allowed.
b=1-2 eta. m is a *squared* normalized eigenvalue. -/
theorem factor_halfspace {m b : R} (roots : HasRoots R) (hm : 0<m)
    (hb : 0≤b) (_h1 : b<1) :
    (∀ u v, FactorZero m u v → u≤b) ↔ m*(1-b^2)≤1 := by
  have sq := OrderedRing.sq_nonneg (a:=b)
  constructor
  · intro free
    by_cases h : m≤1
    · have := OrderedRing.mul_nonneg (Std.le_of_lt hm) sq
      grind
    · obtain ⟨u,hp,_,hz,_⟩ := exceptional_pair roots (show 1<m by grind)
      have hu := free _ _ hz
      have hs := OrderedRing.mul_nonneg (a:=b-u) (b:=b+u) (by grind) (by grind)
      have hsq : u^2≤b^2 := by grind
      have := OrderedRing.mul_le_mul_of_nonneg_left hsq (Std.le_of_lt hm)
      obtain ⟨eq,_⟩ := hz
      grind
  · intro budget u v hz
    rcases (slice_classification hm).mp hz with ⟨_,he⟩ | ⟨he,_⟩
    · apply Classical.byContradiction
      intro ng
      have hu : b<u := by grind
      have hs := OrderedRing.mul_pos (a:=u-b) (b:=u+b) (by grind) (by grind)
      have hsq : b^2<u^2 := by grind
      have := OrderedRing.mul_lt_mul_of_pos_left hsq hm
      grind
    · grind

/-- Product zero set supplied by absolute convergence. Set m=(mu/scale)^2.
The spectrum predicate permits an infinite spectrum and the zero operator. -/
def ProductZero (spec : R → Prop) (u v : R) := ∃ m, spec m ∧ FactorZero m u v

theorem spectral_halfspace {spec : R → Prop} (roots : HasRoots R)
    (positive : ∀ m, spec m → 0<m) {b : R} (hb : 0≤b) (h1 : b<1) :
    (∀ u v, ProductZero spec u v → u≤b) ↔ ∀ m, spec m → m*(1-b^2)≤1 := by
  constructor
  · intro h m hm
    exact (factor_halfspace roots (positive m hm) hb h1).mp
      (fun u v z => h u v ⟨m,hm,z⟩)
  · rintro h u v ⟨m,hm,z⟩
    exact (factor_halfspace roots (positive m hm) hb h1).mpr (h m hm) u v z

theorem critical_line {spec : R → Prop} (roots : HasRoots R)
    (positive : ∀ m, spec m → 0<m) :
    (∀ u v, ProductZero spec u v → u=0) ↔ ∀ m, spec m → m≤1 := by
  constructor
  · intro h m hs
    by_cases le : m≤1
    · exact le
    · obtain ⟨u,hp,_,z,_⟩ := exceptional_pair roots (show 1<m by grind)
      have := h u 0 ⟨m,hs,z⟩
      grind
  · rintro h u v ⟨m,hs,z⟩
    by_cases eq : u=0
    · exact eq
    · have := (exceptional_is_real (positive _ hs) z eq).2.1
      have := h _ hs
      grind

theorem zero_width_identity {t r : R} (h : r^2=1-t) :
    (1-r)*(1+r)=t ∧ 4*((1-r)/2)*(1-(1-r)/2)=t := by
  constructor <;> grind

theorem rationalized_width {t r : R} (h : r^2=1-t) (hr : 0≤r) :
    (1-r)/2=t/(2*(1+r)) := by
  have hn : 2*(1+r)≠0 := by grind
  have eq := (zero_width_identity h).1
  grind

/-- For a compact selfadjoint operator the supremum of the nonzero squared
eigenvalues is attained, unless it is zero. This states the exact input. -/
def TopSquare (spec : R→Prop) (M : R) :=
  (∀ m, spec m → m≤M) ∧ (M=0 ∨ spec M)

theorem line_iff_norm {spec : R→Prop} {M : R} (roots : HasRoots R)
    (positive : ∀ m, spec m → 0<m) (top : TopSquare spec M) :
    (∀ u v, ProductZero spec u v → u=0) ↔ M≤1 := by
  rw [critical_line roots positive]
  obtain ⟨cap,ht⟩ := top
  constructor
  · intro h; rcases ht with h0 | hs
    · grind
    · exact h M hs
  · exact fun h m hm => Std.le_trans (cap m hm) h

theorem halfspace_iff_norm {spec : R→Prop} {M : R} (roots : HasRoots R)
    (positive : ∀ m, spec m → 0<m) (top : TopSquare spec M)
    {eta : R} (e0 : 0<eta) (e1 : 2*eta<1) :
    (∀ u v, ProductZero spec u v → u≤1-2*eta) ↔ 4*M*eta*(1-eta)≤1 := by
  rw [spectral_halfspace roots positive (by grind) (by grind)]
  obtain ⟨cap,ht⟩ := top
  have hp := OrderedRing.mul_pos e0 (show 0<1-eta by grind)
  constructor
  · intro h; rcases ht with h0 | hs
    · subst M; grind
    · have := h M hs; grind
  · intro h m hm
    have := OrderedRing.mul_le_mul_of_nonneg_right (cap m hm) (Std.le_of_lt hp)
    grind

theorem rescaled_strip {spec : R→Prop} {M C b : R} (roots : HasRoots R)
    (positive : ∀ m, spec m → 0<m) (top : TopSquare spec M)
    (hb : 0≤b) (hb1 : b<1) (_hC : 0<C) (width : C^2*(1-b^2)=1) :
    (∀ u v, ProductZero spec u v → u≤b) ↔ M≤C^2 := by
  rw [spectral_halfspace roots positive hb hb1]
  have gt := OrderedRing.mul_pos (a:=1-b) (b:=1+b) (by grind) (by grind)
  have pos : 0<1-b^2 := by grind
  obtain ⟨cap,ht⟩ := top
  constructor
  · intro H
    rcases ht with z|hs
    · have := OrderedRing.sq_nonneg (a:=C); grind
    · have z := H M hs
      by_cases le : M≤C^2
      · exact le
      · have := OrderedRing.mul_lt_mul_of_pos_right (show C^2<M by grind) pos
        grind
  · intro h m hm
    have := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans (cap m hm) h) (Std.le_of_lt pos)
    grind

end LiLiu
