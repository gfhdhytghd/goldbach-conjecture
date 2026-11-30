import Std

namespace MinorantPowerSavingSub325Short1Plus1

/-- Integer upper Riemann sums in units of 10⁻⁹, in ordered simplex coordinates.
Each entry (i,l) represents a subset with total coordinate in [i/N,(i+l)/N]. -/
def subsetBoxes : List Nat → List (Nat × Nat)
  | [] => [(0,0)]
  | i :: tail =>
    let rest := subsetBoxes tail
    rest ++ rest.map (fun (s,l) => (s+i,l+1))

def gridCell (N low used : Nat) (xs : List Nat) : Nat :=
  let last := max low (N-used-xs.length)
  let medium := fun i => 30*i < 13*N
  let loss := ((last :: xs).countP (fun i => decide (medium i))) - 1
  if loss = 0 || (subsetBoxes xs).any (fun (s,l) => 13*N ≤ 30*s && 30*(s+l) ≤ 17*N)
  then 0
  else
    let den := last * xs.prod
    (10^9*N*loss + den-1) / den

/-- Given the current sum and the last lower endpoint, visit every admissible
next endpoint. The hidden final coordinate is at least the preceding one. -/
def gridTree (N : Nat) : Nat → Nat → Nat → List Nat → Nat
  | 0, low, used, xs => gridCell N low used xs
  | r+1, low, used, xs =>
    let hi := (N-used)/(r+2)
    ((List.range' low ((hi+1)-low)).map fun i =>
       gridTree N r i (used+i) (i :: xs)).sum

def gridUpper (N k : Nat) := gridTree N (k-1) (2*N/15) 0 []

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem three_factor_grid : gridUpper 600 3 = 814955419 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem four_factor_grid : gridUpper 180 4 = 113379391 := by decide +kernel

set_option maxRecDepth 15000 in
set_option maxHeartbeats 0 in
theorem five_factor_grid : gridUpper 90 5 = 16031779 := by decide +kernel

def simplexTail (k : Nat) : Rat :=
  ((k-1 : Nat) : Rat) * (1 - k*(2/15 : Rat))^(k-1) /
    (((List.range' 1 (k-1)).prod : Nat) * ((List.range' 1 k).prod : Nat) * (2/15 : Rat)^k)

def lossUpper : Rat :=
  ((gridUpper 600 3 + gridUpper 180 4 + gridUpper 90 5 : Nat) : Rat)/10^9 +
  simplexTail 6 + simplexTail 7

theorem density_certificate : lossUpper < 19/20 := by
  unfold lossUpper
  rw [three_factor_grid, four_factor_grid, five_factor_grid]
  decide +kernel

theorem retained_density {d : Rat} (h : d ≤ lossUpper) : 1/20 < 1-d := by
  have := density_certificate
  grind

/-- For an exceptional conductor use the long character value -1.
Here o and e are the odd and even discarded masses. -/
theorem restricted_model {o e z : Rat} (_ho : 0 ≤ o) (he : 0 ≤ e)
    (hz : 0 ≤ z) (hm : o+e ≤ 24/25) :
    (1+z)/50 ≤ ((1-o-e)+z*(1-o+e))/2 := by
  have pos := Rat.mul_le_mul_of_nonneg_right (show (1/25 : Rat) ≤ 1-o+e by grind) hz
  grind

theorem unmasked_obstruction :
    let loss : Rat := 1/5
    let z : Rat := 9/10
    let remaining := 1-loss
    let twist := -z-loss*z
    remaining + twist < 0 := by decide +kernel

end MinorantPowerSavingSub325Short1Plus1

namespace MinorantPowerSavingSub325Short1Plus1

theorem residue_pair_margin {muG muF corr z : Rat} (g : muG ≤ 1/365)
    (f : muF ≤ 1/365) (c : -(1/3) ≤ corr) (low : 0 ≤ z) (high : z ≤ 1) :
    724/1095 ≤ 1-muG-z*muF+z*corr := by
  have hf := Rat.mul_le_mul_of_nonneg_left f low
  have hc := Rat.mul_le_mul_of_nonneg_left c low
  grind

theorem smallest_gap_margin {muG z d : Rat} (g : muG ≤ 1/365)
    (short : d/4 ≤ 1-z) (hd : 0 ≤ d) :
    d/5 ≤ (1-z)*(1-muG) := by
  have h := Rat.mul_le_mul_of_nonneg_right short (show 0 ≤ 1-muG by grind)
  have j := Rat.mul_le_mul_of_nonneg_left (show (4/5 : Rat) ≤ 1-muG by grind)
    (show 0 ≤ d/4 by grind)
  grind

end MinorantPowerSavingSub325Short1Plus1
