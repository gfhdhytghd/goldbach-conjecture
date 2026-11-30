import SubQuarterLowLevelGamma01Plus1.Input.Regions

namespace AI2.Regions

/-- b is log_N M for the reduced denominator m ~ M before the t-lifts. -/
def meanBound (a z b : Rat) := 3/2-2*b-(a+z)/2
def nonconstantRMS (z b : Rat) := 1-b-z/2
def resolvedPoint (a z b : Rat) := max (1-z/2) (meanBound a z b)
def resolvedRMS (a z b : Rat) :=
  max (nonconstantRMS z b) (max (meanBound a z b) (3/4-z))

/-- The smallest admissible denominator exponent maximizes both bounds. -/
def point (x a z : Rat) := resolvedPoint a z (1/2-x)
def rms (x a z : Rat) := resolvedRMS a z (1/2-x)

theorem rows (x a z theta nu e tau rho : Rat)
    (levels : 0 ≤ e ∧ e ≤ nu ∧ nu ≤ theta ∧ theta ≤ rho)
    (length : z-e ≤ tau ∧ tau ≤ x-theta) :
    let b := 1/2-theta-tau
    let t := theta-nu
    let f := z-e
    let nonconstant := (x-theta+tau)/2+(b-theta-(1/2+x)-f)/2
    let mean := tau-b-(theta+a+f)/2
    theta+1+nonconstant ≤ 1-z/2 ∧
      theta+1+t/2-b+nonconstant ≤ nonconstantRMS z b ∧
      theta+1/2+t+b/2+nonconstant ≤ 3/4-z ∧
      theta+1/2+3*(t+b)/2+nonconstant ≤ 5/4-2*z ∧
      theta+1/2+t/2+b+mean ≤ 1-b-(a+z)/2 ∧
      theta+1/2+t+2*b+mean ≤ 1+min rho (x-z)/2-(a+z)/2 ∧
      theta+1+mean ≤ meanBound a z b := by
  dsimp only
  grind [nonconstantRMS,meanBound]

theorem point_region (x a z : Rat) :
    point x a z < 1 ↔ 0 < z ∧ 4*x-1 < a+z := by
  grind [point,resolvedPoint,meanBound]

theorem moment_region (x a z : Rat) :
    rms x a z < 3/4 ↔ 0 < z ∧ 2*x-1/2 < z ∧ 4*x-1/2 < a+z := by
  grind [rms,resolvedRMS,meanBound,nonconstantRMS]

theorem denominator_regions (a z b : Rat) :
    (resolvedPoint a z b < 1 ↔ 0 < z ∧ 1-a-z < 4*b) ∧
    (resolvedRMS a z b < 3/4 ↔ 0 < z ∧ 1/4-z/2 < b ∧ 3/2-a-z < 4*b) := by
  grind [resolvedPoint,resolvedRMS,meanBound,nonconstantRMS]

theorem project_lengths {x a z b : Rat} (active : 1/2-x ≤ b) :
    resolvedPoint a z b ≤ point x a z ∧ resolvedRMS a z b ≤ rms x a z := by
  grind [point,rms,resolvedPoint,resolvedRMS,meanBound,nonconstantRMS]

theorem improve {x a z : Rat} (active : z ≤ x) :
    point x a z ≤ AH4.Regions.point x a z ∧ rms x a z ≤ AH4.Regions.rms x a z := by
  grind [point,rms,resolvedPoint,resolvedRMS,meanBound,nonconstantRMS,AH4.Regions.point,AH4.Regions.rms]

theorem high_envelope {v cut x a z : Rat} (hv : 0 ≤ v ∧ v ≤ 1/4)
    (hc : 0 ≤ cut ∧ cut ≤ 1/2) (hx : x ≤ 1/2) (ha : v ≤ a) (hz : cut ≤ z) :
    let cap := 3/2-(v+cut)/2
    point x a z ≤ cap ∧ rms x a z ≤ cap ∧ point (1/2) v cut = cap ∧ rms (1/2) v cut = cap := by
  grind [point,rms,resolvedPoint,resolvedRMS,meanBound,nonconstantRMS]

/-- Canonical prices for R-P (two norms), R-D (pointwise), and the two
denominator cutoffs for D (pointwise) and P-D (RMS). -/
theorem canonical {x a z b rho delta : Rat} (hx : x ≤ 1/2) (ha : 15/64 ≤ a)
    (hz : 3/8 ≤ z) (hr : rho ≤ 1/256) (active : 1/2-x ≤ b) :
    max (5/4-2*z) (1+min rho (x-z)/2-(a+z)/2) ≤ 357/512 ∧
    max (3/4-z) (1-b-(a+z)/2) ≤ 89/128 ∧
    max (1-z/2) (1+min rho (x-z)/2-(a+z)/2) ≤ 13/16 ∧
    (25/256+delta ≤ b → meanBound a z b ≤ 1-2*delta) ∧
    (1/16+delta ≤ b → nonconstantRMS z b ≤ 3/4-delta) := by
  grind [meanBound,nonconstantRMS]

/-- In the mean, after explicitly extracting the continuous free-prime
main term, the remaining scalar has X in place of A. -/
theorem free_prime_error {x z b : Rat} (hx : x ≤ 1/2) (active : 1/2-x ≤ b) :
    meanBound (1/2+x) z b ≤ nonconstantRMS z b ∧
    meanBound (1/2+x) z b ≤ 1-z/2 := by
  grind [meanBound,nonconstantRMS]

theorem unresolved_corner :
    point (1/2) (15/64) (3/8) = 153/128 ∧
    rms (1/2) (15/64) (3/8) = 153/128 ∧
    nonconstantRMS (3/8) 0 = 13/16 ∧
    meanBound (15/64) (3/8) 0 > 1 := by
  grind [rms,point,resolvedPoint,resolvedRMS,meanBound,nonconstantRMS]

theorem refined_examples :
    resolvedPoint (15/64) (3/8) (1/8) = 121/128 ∧
    resolvedRMS (15/64) (3/8) (1/8) = 121/128 ∧
    point (1/4) (1/2) (1/16) = 31/32 ∧ AH4.Regions.point (1/4) (1/2) (1/16) > 1 := by
  grind [point,resolvedPoint,resolvedRMS,meanBound,nonconstantRMS,AH4.Regions.point]

/-- The exponent conversion for a second-moment count at a linear threshold. -/
theorem exceptional_power (epsilon : Rat) : (5/2+epsilon)-2 = 1/2+epsilon := by grind

end AI2.Regions
