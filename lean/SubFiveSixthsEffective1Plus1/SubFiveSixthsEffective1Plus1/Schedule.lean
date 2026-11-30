import Std
import Init.Grind.Ordered.Field

namespace SubFiveSixthsEffective1Plus1.Schedule

abbrev R : Rat := 5/26
abbrev A : Rat := 12/5
abbrev core : Rat := 1/4
abbrev small : Rat := 1/100
abbrev wide : Rat := 2/5
abbrev eps : Rat := 1/1000000
abbrev U : Rat := 1-eps
abbrev nu : Rat := 1+2*eps
abbrev mu : Rat := nu/2
abbrev tiny : Rat := 1/1000
abbrev cross : Rat := 4/33
abbrev switchDepth : Rat := 19/125

def K (r w : Rat) := 3*(3*r+2*w)/8
def den (v : Rat) := (1-2*v)*(1-4*v)

inductive Strip where
  | shallow | intercept | ratio | absolute | ratioAbs | blended | fixed | localFixed
  deriving Repr, DecidableEq

def edges : Strip → Rat × Rat
  | .shallow => (0,tiny)
  | .intercept | .ratio => (tiny,cross)
  | .absolute | .ratioAbs => (cross,switchDepth)
  | .blended => (switchDepth,1/4)
  | .fixed => (1/4,1/2)
  | .localFixed => (switchDepth,1/2)

def surplus : Strip → Rat → Rat
  | .shallow, v => 4*den v*(U*(1-6*v)-nu*K R core)-3*core*(3-4*v)*(1-6*v)
  | .intercept, v => (1-2*v)*(U*(1-6*v)-nu*9*R/8)-3*R*(1-6*v)/4
  | .ratio, v => (1-6*v)*(4*den v-3*v*(3-4*v))-3*nu*v*den v
  | .absolute, v => (1-2*v)*(U*v-nu*R/2)-3*R*v/4
  | .ratioAbs, v => 4*den v-3*v*(3-4*v)
  | .blended, v => (2-A*v)*(U*v-nu*R/2)-A*core*v
  | .fixed, v => (U-A*core)*v-nu*R/2
  | .localFixed, v => (U-A*wide)*v-nu*small/2
structure Coeffs where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat

def coeffs (s : Strip) : Coeffs :=
  let (a,b) := edges s
  let f := surplus s
  let c := f a
  let d := f b
  let p := 27*f ((2*a+b)/3)-8*c-d
  let q := 27*f ((a+2*b)/3)-c-8*d
  ⟨c,(2*p-q)/18,(2*q-p)/18,d⟩

def bern (c : Coeffs) (u v : Rat) :=
  c.c0*u^3 + 3*c.c1*u^2*v + 3*c.c2*u*v^2 + c.c3*v^3

theorem positive_coefficients (s : Strip) :
    let c := coeffs s
    0 < c.c0 ∧ 0 < c.c1 ∧ 0 < c.c2 ∧ 0 < c.c3 := by
  cases s <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem interpolate (s : Strip) (v : Rat) :
    let (a,b) := edges s
    (b-a)^3 * surplus s v = bern (coeffs s) (b-v) (v-a) := by
  cases s <;> simp only [edges, coeffs, bern, surplus, K, den] <;> grind only

/-- Positivity between the endpoints, including endpoints themselves. -/
theorem every_depth (s : Strip) {v : Rat} (lo : (edges s).1 ≤ v) (hi : v ≤ (edges s).2) :
    0 < surplus s v := by
  let a := (edges s).1
  let b := (edges s).2
  have hab : a < b := by cases s <;> decide +kernel
  obtain ⟨h0,h1,h2,h3⟩ := positive_coefficients s
  have hu : 0 ≤ b-v := by change v ≤ b at hi; grind only
  have ht : 0 ≤ v-a := by change a ≤ v at lo; grind only
  have u2 := Rat.mul_nonneg hu hu
  have t2 := Rat.mul_nonneg ht ht
  have cross₁ := Rat.mul_nonneg (Rat.mul_nonneg (Std.le_of_lt h1) u2) ht
  have cross₂ := Rat.mul_nonneg (Rat.mul_nonneg (Std.le_of_lt h2) hu) t2
  have left := Rat.mul_nonneg (Std.le_of_lt h0) (Rat.mul_nonneg u2 hu)
  have right := Rat.mul_nonneg (Std.le_of_lt h3) (Rat.mul_nonneg t2 ht)
  have eqn : (b-a)^3 * surplus s v = bern (coeffs s) (b-v) (v-a) := interpolate s v
  have pos : 0 < bern (coeffs s) (b-v) (v-a) := by
    by_cases h : v < b
    · have p : 0 < b-v := by grind only
      have := Rat.mul_pos h0 (Rat.mul_pos (Rat.mul_pos p p) p)
      unfold bern; grind only
    · have p : 0 < v-a := by grind only
      have := Rat.mul_pos h3 (Rat.mul_pos (Rat.mul_pos p p) p)
      unfold bern; grind only
  have p : 0 < b-a := by grind only
  have p3 : 0 < (b-a)^3 := by have := Rat.mul_pos (Rat.mul_pos p p) p; grind only
  exact (Rat.mul_pos_iff_of_pos_left p3).mp (eqn ▸ pos)

/-- The two support prices cross before the end of the repulsion range. -/
theorem support_envelope {k r v : Rat} (hr : 0 < r) (hk : r/2 < k) (_hv : 0 < v) :
    (v < 1/7 ∧ k ≤ (k+3*r)*(1-6*v)) ∨ r/2 ≤ (k+3*r)*v := by
  by_cases p : r/2 ≤ (k+3*r)*v
  · exact .inr p
  · left
    have h : 0 < k+3*r := by grind only
    constructor
    · apply Classical.byContradiction
      intro hi
      have := Rat.mul_nonneg (a := k+3*r) (b := v-1/7) (by grind only) (by grind only)
      grind only
    · grind only

/-- Blend the trivial twist count with Huxley's count on multiples of k. -/
theorem blend {v t h w : Rat} (hl : A*v ≤ 1)
    (trivial : h ≤ t) (huxley : h ≤ A*(w+t)*v-t) :
    (2-A*v)*h ≤ A*w*v := by
  have := Rat.mul_le_mul_of_nonneg_left trivial (show 0 ≤ 1-A*v by grind only)
  grind only

structure Ring where
  lo : Rat
  hi : Rat
  power : Rat
  deriving Repr, DecidableEq

inductive Band where | first | second | third | fourth deriving Repr, DecidableEq

def ring : Band → Ring
  | .first => ⟨core,7/25,21/50⟩
  | .second => ⟨7/25,8/25,1/3⟩
  | .third => ⟨8/25,9/25,1/4⟩
  | .fourth => ⟨9/25,39/100,1/8⟩

def ringTests (s : Ring) : Prop :=
  let a := s.lo
  let b := s.hi
  let l := s.power
  let k := K R b
  a < b ∧ b ≤ wide ∧ 0 < l ∧ l < 1/2 ∧
  2*b+l*(k+3*R) < U ∧ A*b+5*l*R/2 < U ∧ b+l*R/2 < 1/2 ∧
  4*b+2*l*(k+3*R) < 2*U ∧ 2*A*b+5*l*R < 2*U ∧ 2*b+l*R < 1 ∧
  R < a-(1-2*l)*R ∧ R < 2*a-(2-l)*R ∧
  (a+b)/2+l*R/2 < 1 ∧ 3*b+l*R < 2

instance (s : Ring) : Decidable (ringTests s) := by unfold ringTests; infer_instance

theorem each_annulus (i : Band) : ringTests (ring i) := by cases i <;> decide +kernel

theorem adjacent :
    (ring .first).lo = core ∧ (ring .first).hi = (ring .second).lo ∧
    (ring .second).hi = (ring .third).lo ∧ (ring .third).hi = (ring .fourth).lo ∧
    (ring .fourth).hi = 39/100 := by decide +kernel

def coreTests (r w : Rat) : Prop :=
  let k := K r w
  let z := r/(2*(k+3*r))
  0 < z ∧ z < 1/7 ∧ k/(1-6*z) = k+3*r ∧ r/(2*z) = k+3*r ∧
  4*w+nu*(k+3*r) < 2*U ∧ 2*A*w+5*nu*r/2 < 2*U ∧
  2*w+nu*r/2 < 1 ∧ w+nu*r/2 < 1/2 ∧ 3*w/2+nu*r/2 < 1

instance (r w : Rat) : Decidable (coreTests r w) := by unfold coreTests; infer_instance

theorem two_cores : coreTests R core ∧ coreTests small wide := by decide +kernel

theorem low_conductor_strips :
    let v := tiny
    let a : Rat := 1/8
    let k := K small wide
    (3/4)*(3*a/den v+2*(wide-a)/(1-4*v))+mu*k/(1-6*v) < U ∧
    9*a/(4*den v)+nu*k/(1-6*v) < U ∧
    4*wide*tiny < 1/500 ∧ 2/500+nu*small/2 < 1/32 ∧
    small+1/500 < 1/16 ∧ small+1/500 < 3/5 := by decide +kernel

theorem endpoints :
    (26/5)*R = 1 ∧ 1-R = 21/26 ∧ (21/26 : Rat) < 17/21 ∧ (17/21 : Rat) < 5/6 ∧
    (26/5 : Rat) < 21/4 ∧ 2*R < (ring .fourth).hi ∧ 3*R/2 < (ring .fourth).hi ∧
    3*small/2 < wide ∧ 2*wide < 1 ∧ wide < 4/9 ∧
    1-wide = 3/5 ∧ 1/125 < small ∧ (2/125 : Rat) < 13/20-3/5 ∧
    (13/20-1/125 : Rat) = 321/500 := by decide +kernel

/-- Global rates also hold at each smaller conductor. -/
theorem conductor_rates (i : Band) {r : Rat} (hr : r ≤ R) :
    R < (ring i).lo-(1-2*(ring i).power)*r ∧
    R < 2*(ring i).lo-(2-(ring i).power)*r := by
  have h := each_annulus i
  dsimp [ringTests] at h
  have h₁ := Rat.mul_nonneg (a := 1-2*(ring i).power) (b := R-r) (by grind only) (by grind only)
  have h₂ := Rat.mul_nonneg (a := 2-(ring i).power) (b := R-r) (by grind only) (by grind only)
  grind only

theorem local_split {theta d : Rat} (cap : d < small)
    (interior : 2*d < theta-3/5) :
    ∃ g : Rat, d < g ∧ g ≤ small ∧ 3/5+g < theta-d := by
  let g := min small ((theta-3/5)/2)
  refine ⟨g,?_,Std.min_le_left,?_⟩
  · change d < min _ _
    exact (Std.lt_min_iff).2 ⟨cap,by grind only⟩
  · have h : g ≤ (theta-3/5)/2 := Std.min_le_right
    grind only

abbrev smallGlobalWidth : Rat := 8/25

theorem small_global_core :
    let w := smallGlobalWidth
    coreTests small w ∧
    9*w/(4*den tiny)+nu*K small w/(1-6*tiny) < U ∧
    A*w+nu*small/(2*switchDepth) < U ∧
    3*small/2 < w ∧ R < w-small := by decide +kernel

inductive Route where | noClose | smallConductor | intermediate | progression
  deriving DecidableEq, Repr

def route : Option Rat → Route
  | none => .noClose
  | some c => if c ≤ small then .smallConductor else if c ≤ R then .intermediate else .progression

theorem route_spec (o : Option Rat) :
    match route o with
    | .noClose => o = none
    | .smallConductor => ∃ c, o = some c ∧ c ≤ small
    | .intermediate => ∃ c, o = some c ∧ small < c ∧ c ≤ R
    | .progression => ∃ c, o = some c ∧ R < c := by
  cases o with
  | none => rfl
  | some c =>
    by_cases low : c ≤ small
    · simp [route,low]
    · by_cases mid : c ≤ R
      · simp [route,low,mid]; grind only
      · simp [route,low,mid]; grind only

end SubFiveSixthsEffective1Plus1.Schedule
