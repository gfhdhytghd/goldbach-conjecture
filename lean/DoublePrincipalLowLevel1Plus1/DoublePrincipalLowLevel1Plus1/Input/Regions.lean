import Std

namespace AH4.Regions

/-- x is log_N H0, a is log_N A and z is log_N L. -/
def point (x a z : Rat) := 1 + max (x/2-z) (max (x-a/2-3*z/2) (2*x-1/2-(a+z)/2))
def rms (x a z : Rat) := 1 + max (max (x-1/2-z/2) (2*x-1/2-(a+z)/2)) (x/2-1/4-3*z/2)
def pointCap (x a : Rat) := max (x/2) (max ((2*x-a)/3) (4*x-1-a))
def momentCap (x a : Rat) := max (max (2*x-1/2) (4*x-1/2-a)) (x/3)

/-- Local-to-global accounting for each row of the endpoint table. The theta
on the left pays for summing all g in its dyad. -/
theorem lift_budgets (x a z theta nu e tau h : Rat)
    (dg : 0 ≤ e ∧ e ≤ nu ∧ nu ≤ theta) (support : z-e ≤ tau ∧ tau ≤ x-theta)
    (mode : h ≤ x-theta) :
    let m := 1/2-theta-tau
    let t := theta-nu
    let f := z-e
    let osc := h+(m-theta-(1/2+x)-f)/2
    let mean := h-m-(theta+a+f)/2
    theta+1+osc ≤ 1+x/2-z ∧
      theta+1+t/2-m+osc ≤ 1/2+x-z/2 ∧
      theta+1/2+t+m/2+osc ≤ 3/4+x/2-3*z/2 ∧
      theta+1/2+3*(t+m)/2+osc ≤ 5/4+x/2-5*z/2 ∧
      theta+1/2+t/2+m+mean ≤ 1/2+x-(a+z)/2 ∧
      theta+1/2+t+2*m+mean ≤ 1+x-a/2-3*z/2 ∧
      theta+1+mean ≤ 1/2+2*x-(a+z)/2 := by
  dsimp only
  grind only

theorem singleton_divisor_count (theta e z localPower : Rat) (ep : 0 ≤ e) :
    theta-e+localPower-(z-e)/2 ≤ theta+localPower-z/2 := by grind only

theorem complete_point_region (x a z : Rat) : point x a z < 1 ↔ pointCap x a < z := by
  grind [point,pointCap]
theorem complete_moment_region (x a z : Rat) : rms x a z < 3/4 ↔ momentCap x a < z := by
  grind [rms,momentCap]
theorem fixed_point_region (x a z : Rat) :
    point x a z - z/2 < 1 ↔ x < 3*z ∧ 2*x-a < 4*z ∧ 4*x-1-a < 2*z := by grind [point]
theorem fixed_moment_region (x a z : Rat) :
    rms x a z - z/2 < 3/4 ↔
      x-1/4 < z ∧ 2*x-1/4-a/2 < z ∧ x/4 < z := by grind [rms]
theorem supported {z h x nu theta e : Rat}
    (dz : z-e ≤ h) (hmax : h ≤ x-theta) (ed : e ≤ nu) (dg : nu ≤ theta) :
    z ≤ x-theta+nu ∧ z ≤ x := by grind only

/-- Project out the lengths on the closed high-level diagram. -/
theorem uniform {x a z v cut : Rat} (xx : x ≤ 1/2) (aa : v ≤ a) (zz : cut ≤ z)
    (cz : 0 ≤ cut) (vz : v ≤ 1/4) :
    point x a z ≤ 3/2-(v+cut)/2 ∧ rms x a z ≤ 3/2-(v+cut)/2 := by
  grind [point,rms]
theorem sharp {v cut : Rat} (hv : 0 ≤ v ∧ v ≤ 1/4) (hz : 0 ≤ cut ∧ cut ≤ 1/2) :
    point (1/2) v cut = 3/2-(v+cut)/2 ∧ rms (1/2) v cut = 3/2-(v+cut)/2 := by
  grind [point,rms]
theorem singleton_uniform {v z x a : Rat} (xx : x ≤ 1/2) (aa : v ≤ a)
    (vv : v ≤ 1/4) (cut : (1-v)/2 < z) : point x a z-z/2 < 1 := by
  rw [fixed_point_region]; grind only

theorem canonical_examples :
    point (3/8) (81/128) (3/8) = 13/16 ∧ rms (3/8) (81/128) (3/8) = 191/256 ∧
    point (1/2) (15/64) (3/8) = 153/128 ∧ rms (1/2) (15/64) (3/8) = 153/128 := by grind [point,rms]

/-- The right primitive principal projection is the explicit arithmetic correction. -/
def rightRemainderPoint (x a z : Rat) :=
  max (5/4+x/2-5*z/2) (1+x-a/2-3*z/2)
def rightRemainderRMS (x a z : Rat) :=
  max (3/4+x/2-3*z/2) (1/2+x-(a+z)/2)

theorem canonical_right_remainder {x a z : Rat} (hx : x ≤ 1/2)
    (ha : 15/64 ≤ a) (hz : 3/8 ≤ z) :
    rightRemainderPoint x a z ≤ 105/128 ∧ rightRemainderRMS x a z ≤ 89/128 := by
  grind [rightRemainderPoint,rightRemainderRMS]

theorem uniform_low_conductor {x a z v : Rat} (hx : x ≤ 1/2) (ha : v ≤ a)
    (hv : 0 < v ∧ v < 1/4) (hz : 1/2-v < z) :
    rightRemainderPoint x a z < 1 ∧ rightRemainderRMS x a z < 3/4 := by
  grind [rightRemainderPoint,rightRemainderRMS]

def outerSaving (v rho p : Rat) := min ((v-rho)/2) (v/2-p)
theorem outer_price {v rho p : Rat} (hr : 0 ≤ rho) (hp : rho < p) :
    outerSaving v rho p = v/2-p := by grind [outerSaving]
theorem canonical_outer :
    outerSaving (15/64) (1/256) (7/64) = 1/128 ∧
    (1/2:Rat)+7/64 = 39/64 ∧ 2+2*(7/64:Rat) = 71/32 := by grind [outerSaving]

/-- AF2 used two further old-slow inequalities. Their dual certificate concerns that LP. -/
theorem old_lp_cap {s rho v : Rat} (vsmall : v < 1/4)
    (tail : s ≤ rho/2) (old : s ≤ v/2-2*rho-3/256) : s < 29/1280 := by grind only

structure PowerLedger (s rho v p : Rat) : Prop where
  range : 0 < rho ∧ rho < v ∧ v < 1/4
  speed : rho+1/256 < p ∧ p < v/2
  prices : s ≤ rho/2 ∧ s ≤ v/4 ∧ s ≤ (v-rho)/2 ∧ s ≤ (1/2-v)/4 ∧ s ≤ v/2-p

theorem revised_lp_cap {s rho v p : Rat} (h : PowerLedger s rho v p) : s < 31/768 := by
  have := h.prices
  have := h.range
  have := h.speed
  grind only

theorem revised_lp_approach (t : Rat) (pos : 0 < t) (small : t < 1/128) :
    let v := 1/4-t
    let rho := (v-2/256)/3
    let p := rho+1/256+t
    let s := rho/2-t
    PowerLedger s rho v p ∧ s = 31/768-7*t/6 := by
  dsimp only
  constructor
  · constructor <;> grind only
  · grind only

end AH4.Regions
