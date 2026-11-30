import LiLiuEvenTraceClass1Plus1.EvenForm

namespace Window.Even
open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Positivity of an arbitrary real Hermitian two-by-two compression.
A complex slice uses the real part of its off-diagonal after fixing the phases. -/
theorem two_by_two {a b z : R} (ha : 0≤a) (hb : 0≤b) (det : z^2≤a*b) (x y : R) :
    0≤a*x^2+2*z*x*y+b*y^2 := by
  have hy := OrderedRing.sq_nonneg (a:=y)
  by_cases h : a=0
  · have hz : z=0 := by have := OrderedRing.sq_nonneg (a:=z); grind
    have := OrderedRing.mul_nonneg hb hy
    grind only
  · have pos : 0<a := by grind
    have sq := OrderedRing.sq_nonneg (a:=a*x+z*y)
    have rem := OrderedRing.mul_nonneg (show 0≤a*b-z^2 by grind only) hy
    apply Classical.byContradiction
    intro neg
    have := OrderedRing.mul_lt_mul_of_pos_left (show a*x^2+2*z*x*y+b*y^2<0 by grind) pos
    grind only

/-- The sharp determinant test. The two constraints on the off-diagonal are
the determinants of D and of dI-D. -/
theorem schur_lower {m g d h z t : R}
    (range : 0≤t ∧ t≤m ∧ t≤g ∧ t≤d) (h0 : 0≤h)
    (low : z^2≤m*h) (high : z^2≤(d-m)*(d-h))
    (root : 0≤g*m-(g+d)*t+t^2) (x y : R) :
    t*(x^2+y^2) ≤ g*y^2+(m*x^2+2*z*x*y+h*y^2) := by
  have determinant : z^2≤(m-t)*(h+g-t) := by
    by_cases hc : h≤d-m
    · have := OrderedRing.mul_nonneg range.1 (show 0≤d-m-h by grind)
      grind only
    · have := OrderedRing.mul_nonneg (show 0≤d-t by grind) (show 0≤h-(d-m) by grind)
      grind only
  have := two_by_two (show 0≤m-t by grind) (show 0≤h+g-t by grind) determinant x y
  grind only

/-- Unit trial vectors, variational supremum, distinguished ground vector and
the two PSD constraints on the restriction of D to each ground/trial plane. -/
structure GroundModel (U : Type) (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] where
  a : R
  g : R
  d : R
  m : R
  top : R
  score : U→R
  e : U
  gap : 0<g ∧ g≤a
  mass : 0≤m ∧ m≤d
  sup : PositiveTop score top
  onGround : score e=a-m
  plane : ∀ u, ∃ x y h z : R, x^2+y^2=1 ∧ 0≤h ∧ h≤d ∧
    z^2≤m*h ∧ z^2≤(d-m)*(d-h) ∧ score u≤a-(g*y^2+(m*x^2+2*z*x*y+h*y^2))

namespace GroundModel
variable {U : Type} (M : GroundModel U R)

theorem top_drop_sharp {t : R} (range : 0≤t ∧ t≤M.m ∧ t≤M.g ∧ t≤M.d)
    (root : 0≤M.g*M.m-(M.g+M.d)*t+t^2) : t≤M.a-M.top := by
  have cap : M.top≤M.a-t := by
    apply M.sup.least _ (by have := M.gap; grind)
    intro u
    obtain ⟨x,y,h,z,unit,h0,_,low,high,form⟩ := M.plane u
    have := schur_lower range h0 low high root x y
    rw [unit] at this
    grind only
  grind only

theorem rayleigh_reverse : M.a-M.top≤M.m := by
  have := M.sup.upper M.e
  rw [M.onGround] at this
  grind only

/-- No equivalence with identical numerical thresholds is needed. This sandwich
transfers positive uniform lower bounds in either direction. -/
theorem two_way : M.g*M.m≤(M.g+M.d)*(M.a-M.top) ∧ M.a-M.top≤M.m := by
  let t := M.g*M.m/(M.g+M.d)
  have g0 := M.gap.1
  have m0 := M.mass.1
  have md := M.mass.2
  have d0 : 0≤M.d := Std.le_trans m0 md
  have pos : 0<M.g+M.d := by grind
  have eq : t*(M.g+M.d)=M.g*M.m := by dsimp [t]; grind
  have gm := OrderedRing.mul_nonneg (Std.le_of_lt g0) m0
  have dm := OrderedRing.mul_nonneg d0 m0
  have gd := OrderedRing.mul_nonneg (Std.le_of_lt g0) (show 0≤M.g+M.d-M.m by grind)
  have t0 : 0≤t := by
    apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right (show t<0 by grind) pos
    grind only
  have tm : t≤M.m := by
    apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right (show M.m<t by grind) pos
    grind only
  have tg : t≤M.g := by
    apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_lt_mul_of_pos_right (show M.g<t by grind) pos
    grind only
  have root := OrderedRing.sq_nonneg (a:=t)
  have drop := M.top_drop_sharp ⟨t0,tm,tg,Std.le_trans tm md⟩ (by grind only)
  have := OrderedRing.mul_le_mul_of_nonneg_left drop (Std.le_of_lt pos)
  exact ⟨by grind only,M.rayleigh_reverse⟩

theorem equality_iff : M.top=M.a ↔ M.m=0 := by
  have bounds := M.two_way
  have gm := M.gap.1
  have mm := M.mass.1
  have d := M.mass.2
  constructor
  · intro eq
    apply Classical.byContradiction; intro bad
    have := OrderedRing.mul_pos gm (show 0<M.m by grind)
    grind
  · intro eq
    have pos : 0<M.g+M.d := by grind
    apply Classical.byContradiction; intro bad
    have hr : M.a-M.top<0 := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left hr pos
    grind

/-- Ground mass fraction implies a contraction with an explicit converted margin. -/
theorem contraction_of_mass {k eps : R} (mass : k*M.a≤M.m)
    (conversion : eps*M.a*(M.g+M.d)≤M.g*(k*M.a)) : M.top≤(1-eps)*M.a := by
  have b := M.two_way
  have g := M.gap.1
  have := OrderedRing.mul_le_mul_of_nonneg_left mass (Std.le_of_lt g)
  have pos : 0<M.g+M.d := by have := M.mass; grind
  apply Classical.byContradiction; intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right (show M.a-M.top<eps*M.a by grind) pos
  grind only

theorem mass_of_contraction {eps : R} (contract : M.top≤(1-eps)*M.a) :
    eps*M.a≤M.m := by have := M.rayleigh_reverse; grind only

end GroundModel

def Supported (N n : Nat) := N<3*n ∧ 3*n<2*N ∧ Nat.Coprime n N ∧
  Nat.Coprime (N-n) N ∧ PrimePower n ∧ PrimePower (N-n)

def active (N : Nat) := (List.range (N+1)).filter fun n =>
  decide (N<3*n ∧ 3*n<2*N ∧ mangoldtBase N n ≠ 0 ∧ mangoldtBase N (N-n) ≠ 0)

theorem base_support (N n : Nat) : mangoldtBase N n≠0 ↔ Nat.Coprime n N ∧ PrimePower n := by
  constructor
  · intro h
    obtain ⟨cp,pr,e,ep,val⟩ := (mangoldtBase_spec (N:=N) (n:=n) (p:=mangoldtBase N n)
      (by omega)).mp rfl
    exact ⟨cp,_,e,pr,ep,val⟩
  · rintro ⟨cp,p,e,pr,ep,val⟩
    have hp := pr.1
    have eq := (mangoldtBase_spec (N:=N) (n:=n) (p:=p) (by omega)).mpr ⟨cp,pr,e,ep,val⟩
    omega

theorem active_iff (N n : Nat) : n∈active N ↔ Supported N n := by
  simp only [active,List.mem_filter,List.mem_range,decide_eq_true_eq,base_support,Supported]
  constructor <;> intro h <;> (repeat' apply And.intro) <;> first | omega | grind only

private theorem gram_zero_list {I : Type} (xs : List I) (w F : I→R)
    (weights : ∀ i∈xs, 0<w i) (ground : ∀ i∈xs, 0<F i) : gram xs w F=0 ↔ xs=[] := by
  cases xs with
  | nil => simp [gram,totalOn]
  | cons i xs =>
    have a := weights i (by simp)
    have b := ground i (by simp)
    have pos := OrderedRing.mul_pos a (OrderedRing.mul_pos b b)
    have tail := psd xs w F (fun j hj => Std.le_of_lt (weights j (by simp [hj])))
    change w i*(F i)^2+gram xs w F=0 ↔ _
    grind

theorem exact_ground_dichotomy {U : Type} (M : GroundModel U R) (N : Nat) (w F : Nat→R)
    (weights : ∀ n∈active N, 0<w n) (positive : ∀ n∈active N, 0<F n)
    (mass : M.m=gram (active N) w F) : M.top=M.a ↔ ¬∃ n, Supported N n := by
  rw [M.equality_iff,mass,gram_zero_list _ _ _ weights positive]
  constructor
  · rintro h ⟨n,hn⟩
    have mem := (active_iff N n).mpr hn
    simp [h] at mem
  · intro h
    cases eq : active N with
    | nil => rfl
    | cons n ns => exact False.elim (h ⟨n,(active_iff N n).mp (by simp [eq])⟩)


/-- Apply on any family of targets, in particular an arbitrary tail of a sequence. -/
theorem uniform_contraction_iff {I U : Type} (M : I→GroundModel U R) (gamma : R)
    (positive : 0<gamma) (ratio : ∀ i, gamma*((M i).g+(M i).d)≤(M i).g) :
    (∃ k : R, 0<k ∧ ∀ i, k*(M i).a≤(M i).m) ↔
    ∃ eps : R, 0<eps ∧ ∀ i, (M i).top≤(1-eps)*(M i).a := by
  constructor
  · rintro ⟨k,k0,hm⟩
    refine ⟨k*gamma,OrderedRing.mul_pos k0 positive,fun i => ?_⟩
    apply (M i).contraction_of_mass (hm i)
    have ap := (M i).gap
    have ka := OrderedRing.mul_nonneg (Std.le_of_lt k0) (show 0≤(M i).a by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_left (ratio i) ka
    grind only
  · rintro ⟨eps,ep,h⟩
    exact ⟨eps,ep,fun i => (M i).mass_of_contraction (h i)⟩

/-- In the second example the trial vector (2,-1) has quotient 4/5. -/
theorem no_single_threshold (top₂ threshold : Rat) (trial : 4/5≤top₂) :
    ¬(((1/2:Rat)≤1/4 ↔ 3/4≤threshold) ∧ ((1/2:Rat)≤1/2 ↔ top₂≤threshold)) := by
  intro h
  have t := h.2.mp (Std.le_refl _)
  have low : (3/4:Rat)≤threshold := by grind
  have := h.1.mpr low
  grind

end Window.Even
