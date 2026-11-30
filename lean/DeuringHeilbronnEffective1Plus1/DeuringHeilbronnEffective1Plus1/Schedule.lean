import Std
import Init.Grind.Ordered.Field

namespace DeuringHeilbronnEffective1Plus1.Schedule

abbrev B : Rat := 327777/100000
abbrev width : Rat := 100000/327777
abbrev U : Rat := 655553/200000
abbrev A : Rat := 12/5
abbrev tau : Rat := 1/1000000
abbrev mu : Rat := 1/2+tau
abbrev nu : Rat := 1+tau
abbrev tiny : Rat := 1/1000
abbrev z : Rat := 4/45
abbrev switchDepth : Rat := 49/500
abbrev x : Rat := 4/33

inductive Strip where
  | shallowRegular | shallowSoft | shallowSmallRatio | shallowLargeRatio
  | regularRepulsion | regularPage | regularJutila | regularHuxley
  | linearRepulsion | linearRatio | linearPage | linearCommon | linearFixed
  deriving Repr, DecidableEq

def edges : Strip → Rat × Rat
  | .shallowRegular | .shallowSoft | .shallowSmallRatio | .shallowLargeRatio => (0,tiny)
  | .regularRepulsion => (tiny,z)
  | .regularPage => (z,switchDepth)
  | .regularJutila => (switchDepth,1/5)
  | .regularHuxley => (1/5,1/2)
  | .linearRepulsion | .linearRatio => (tiny,x)
  | .linearPage => (x,5/24)
  | .linearCommon => (5/24,1/3)
  | .linearFixed => (1/3,1/2)

def den (v : Rat) := (1-2*v)*(1-4*v)

def relative (budget scale charge v : Rat) :=
  4*den v*(budget*(1-6*v)-charge)-3*scale*(3-4*v)*(1-6*v)

/-- Cleared slope surplus on the full closed strip. The two relative powers
include the extra margin needed before the close-zero cutoff is decreased. -/
def surplus : Strip → Rat → Rat
  | .shallowRegular, v => relative U 1 (mu*(21/16)) v
  | .shallowSoft, v => relative U 1 (3/16) v
  | .shallowSmallRatio, v => relative U (11/20) (nu*(39/40)) v
  | .shallowLargeRatio, v => relative (U+1) 1 (nu*(21/16)) v
  | .regularRepulsion, v => relative U (1/2) (mu*(21/16)) v
  | .regularPage, v => 4*den v*(U*v-mu/4)-3*v*(3-4*v)/2
  | .regularJutila, v => (U-2)*v-mu/4
  | .regularHuxley, v => (U-A)*v-mu/4
  | .linearRepulsion, v => (U-A/2)*(1-6*v)-nu*(9/16)
  | .linearRatio, v => (1-6*v)*(1-2*A*v)-nu*3*v/4
  | .linearPage, v => (U-A/2)*v-nu/4
  | .linearCommon, v => (U-3*A/2)*v+1/2-nu/4
  | .linearFixed, v => (U-A)*v-nu/4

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
  cases s <;> simp only [edges, coeffs, bern, surplus, relative, den] <;> grind only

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

/-- Worst primitive-family slope after multiplying by the two positive
denominators. Equality occurs at the upper conductor endpoint. -/
theorem sliced_height {a v : Rat} (ha : a ≤ 1) :
    a*(1-4*v)+2*a+2*(1-a)*(1-2*v) ≤ 3-4*v := by grind only

theorem matched_repulsion {theta k t : Rat} (htheta : theta ≤ 1/2) (hk : k ≤ theta) :
    3*(2*theta+k+2*t)/8 ≤ 9/16+3*t/4 ∧ 3*(3*theta+2*t)/8 ≤ 9/16+3*t/4 := by grind only

theorem linear_coefficient {v k t pay : Rat} (ht : 0 ≤ t)
    (cap : (2*A+pay)*v ≤ 1) :
    A*(k+2*t)*v-t+pay*t*v ≤ A*k*v := by
  have := Rat.mul_nonneg ht (show 0 ≤ 1-(2*A+pay)*v by grind only)
  grind only

theorem common_face {v k t : Rat} (hk : k ≤ 1/2) (ht : k+t ≤ 1)
    (lo : 5/24 ≤ v) (hi : v ≤ 1/3) :
    A*(k+2*t)*v-t ≤ 3*A*v/2-1/2 := by
  have := Rat.mul_nonneg (show 0 ≤ 2*A*v-1 by grind only) (show 0 ≤ 1-k-t by grind only)
  have := Rat.mul_nonneg (show 0 ≤ 1-A*v by grind only) (show 0 ≤ 1/2-k by grind only)
  grind only

theorem bulk_and_rates :
    U/2 > 1+nu/4 ∧ A < U ∧ B-U = 1/200000 ∧
    5/2-B < -(1/4) ∧ 9/2-3*B/2 < -(1/4) ∧
    1/40 > tiny ∧ width < 2/5 ∧ 2/5 < (4/9 : Rat) ∧
    width/2-9/59 = 7/19338843 ∧ (21/4 : Rat)*(9/59) < 1 ∧
    1-(9/59 : Rat) = 50/59 ∧ (50/59 : Rat) < 17/20 ∧ (17/20 : Rat) < 6/7 ∧
    1-width < 41/59 ∧ (1/400 : Rat) < (7/10-41/59)/2 ∧
    (21/4)*width/2 < 1 ∧ 1-width/2 = 277777/327777 ∧
    1-width = 227777/327777 := by decide +kernel

/-- Exact crossing of the two relative estimates, local conductor constants
and the reserve for a truncated regular column paired with the real model. -/
theorem repulsion_parameters :
    ((21/16)/(1-6*z) : Rat) = 1/(4*z) ∧
    3*(3-4*z)/(8*den z)+mu/(4*z) < U ∧
    (3*(2+3*(1/2))/8 : Rat) = 21/16 ∧ (3*(2+3)/8 : Rat) = 15/8 ∧
    (3*(3*(1/2)+2*(11/20))/8 : Rat) = 39/40 ∧
    (3*(2*(1/2)+1/2)/8 : Rat) = 9/16 ∧
    x < 1/7 ∧ 2*A*(5/24) = 1 ∧
    5/2-B < -nu/4 ∧ 9/2-3*B/2 < -nu/4 ∧
    (27/25 : Rat) < 12/11-1/100 := by decide +kernel

theorem local_split {θ : Rat} (low : 1-width < θ) (high : θ ≤ 1) :
    let g := (θ-1+width)/2
    0 < g ∧ g ≤ width/2 ∧ width-g-(1-θ)=g := by dsimp; grind only

end DeuringHeilbronnEffective1Plus1.Schedule
