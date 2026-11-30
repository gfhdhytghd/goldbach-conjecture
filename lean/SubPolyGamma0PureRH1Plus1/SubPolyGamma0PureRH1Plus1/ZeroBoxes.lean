import Std

namespace AO5.ZeroBoxes

/-- Coordinates in units of 10^(-10). Every disc has radius 10^(-7).
The numerical laboratory proves existence, index and simplicity by Euler--Maclaurin,
Rouche and the argument principle. The following checks operate on enclosures. -/
def centers : List Int := [141347251417,210220396388,250108575801,304248761259,
  329350615877,375861781588,409187190121,433270732809,480051508812,497738324777]

def first : Int := 141347251417
def signedCenters := centers ++ centers.map (fun x => -x)
def radius : Int := 1000

def separated (a b : Int) : Bool :=
  (a == first && b == -first) || decide (16*radius < (5*a+8*b+3*first).natAbs)

theorem finite_table : signedCenters.length = 20 ∧
    signedCenters.all (fun a => signedCenters.all (fun b => separated a b)) = true := by decide +kernel

theorem finite_exclusion {a b : Int} (ha : a ∈ signedCenters) (hb : b ∈ signedCenters)
    (other : ¬(a=first ∧ b= -first)) : (16*radius:Int) < (5*a+8*b+3*first).natAbs := by
  have rows := List.all_eq_true.mp finite_table.2 a ha
  have test := List.all_eq_true.mp rows b hb
  simp [separated] at test
  exact test.resolve_left other

/-- No actual points of the three boxes can satisfy the equation. The third
coordinate may vary throughout the first-zero box as well. -/
theorem no_collision_in_boxes {a b : Int} (ha : a ∈ signedCenters) (hb : b ∈ signedCenters)
    (other : ¬(a=first ∧ b= -first)) {x y g : Rat}
    (ax : (a:Int)-radius ≤ x) (xa : x ≤ (a:Int)+radius)
    (by' : (b:Int)-radius ≤ y) (yb : y ≤ (b:Int)+radius)
    (fg : (first:Int)-radius ≤ g) (gf : g ≤ (first:Int)+radius) : 5*x+8*y+3*g ≠ 0 := by
  have out := finite_exclusion ha hb other
  let z : Int := 5*a+8*b+3*first
  have either : 16*radius < z ∨ z < -(16*radius) := by
    change 16*radius < (z.natAbs:Int) at out
    generalize z = w at out ⊢
    cases w <;> simp [Int.natAbs] at out ⊢ <;> omega
  rcases either with hp | hn
  · change 16*radius < 5*a+8*b+3*first at hp
    have h := (Rat.intCast_lt_intCast).2 hp
    push_cast at h
    grind only
  · change 5*a+8*b+3*first < -(16*radius) at hn
    have h := Rat.intCast_lt_intCast.mpr hn
    push_cast at h
    grind only

/-- Outside the resonant pair, two different slopes cannot give a collision
for the same signed ordinates. Taking the countable union is analytic prose. -/
theorem at_most_one_slope {a b g v β β' : Rat} (speed : 0 < v)
    (other : ¬ (a=g ∧ b= -g))
    (h : v*a+β*b = (v-β)*g) (h' : v*a+β'*b = (v-β')*g) : β = β' := by
  have prod : (β-β')*(b+g)=0 := by grind only
  rcases Rat.mul_eq_zero.mp prod with equal | same
  · grind only
  · have off : v*(a-g)=0 := by grind only
    rcases Rat.mul_eq_zero.mp off <;> grind only

/-- Four remaining source pairs at the two signs have distinct conjugate frequency. -/
theorem filtered_frequency {v β g a b : Rat} (hv : 0 < v) (sep : v < β) (hg : 0 < g)
    (sa : a=g ∨ a= -g) (sb : b=g ∨ b= -g) (hit : v*a+β*b = (v-β)*g) :
    a=g ∧ b= -g := by
  have nz : g ≠ 0 := by grind only
  rcases sa with rfl | rfl <;> rcases sb with rfl | rfl <;> grind only [Rat.mul_eq_zero]

/-- Positive imaginary part from the first-zero interval, elementary log and pi
bounds, and the alternating Taylor bounds for sin(t) and cos(t) at t in (0,1). -/
theorem first_phase {γ log2 pi amplitude t sinT cosT : Rat}
    (glo : 141347250417/10000000000 ≤ γ) (ghi : γ ≤ 141347252417/10000000000)
    (ll : 69314/100000 ≤ log2) (lh : log2 ≤ 69315/100000)
    (pl : 314159/100000 ≤ pi) (ph : pi ≤ 314160/100000)
    (rootL : 7071/10000 ≤ amplitude) (rootH : amplitude ≤ 7072/10000)
    (angle : t=γ*log2-3*pi)
    (sinL : t-t^3/6 ≤ sinT) (sinH : sinT ≤ t)
    (cosL : 1-t^2/2 ≤ cosT) (cosH : cosT ≤ 1-t^2/2+t^4/24) :
    1/4 ≤ amplitude*sinT ∧ amplitude*sinT ≤ 27/100 ∧
      -67/100 ≤ -amplitude*cosT ∧ -amplitude*cosT ≤ -64/100 := by
  have pos : 0 ≤ γ := by grind only
  have t₁ := Rat.mul_le_mul_of_nonneg_left ll pos
  have t₂ := Rat.mul_le_mul_of_nonneg_left lh pos
  have lo : 37/100 ≤ t := by grind only
  have hi : t ≤ 38/100 := by grind only
  have sqL := Rat.mul_le_mul_of_nonneg_left lo (show 0 ≤ t by grind only)
  have sqH := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ t by grind only)
  have cube := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ t*t by grind only [Rat.mul_nonneg])
  have fourth := Rat.mul_le_mul_of_nonneg_left hi (show 0 ≤ t*(t*t) by grind only [Rat.mul_nonneg])
  have sl : 36/100 ≤ sinT := by grind only
  have cl : 92/100 ≤ cosT := by grind only
  have ch : cosT ≤ 94/100 := by grind only
  have r₁ := Rat.mul_le_mul_of_nonneg_right rootL (show 0 ≤ sinT by grind only)
  have r₂ := Rat.mul_le_mul_of_nonneg_right rootH (show 0 ≤ sinT by grind only)
  have r₃ := Rat.mul_le_mul_of_nonneg_right rootL (show 0 ≤ cosT by grind only)
  have r₄ := Rat.mul_le_mul_of_nonneg_right rootH (show 0 ≤ cosT by grind only)
  grind only

end AO5.ZeroBoxes
