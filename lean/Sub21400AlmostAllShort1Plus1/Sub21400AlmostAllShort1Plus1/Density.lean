import Std

namespace Sub21400AlmostAllShort1Plus1.Buchstab

abbrev Ticks := Nat × Nat

def scale : Nat := 10^10

def up (a b : Nat) := (a+b-1)/b

/-- Endpoints for the next unit interval of H(v)=v*omega(v), using
    the lower left and upper right endpoints of H on the previous unit. -/
def nextEndpoints (j : Nat) (h : Ticks) : List Ticks → List Ticks
  | prev :: next :: tail =>
    h :: nextEndpoints (j+1) (h.1 + prev.1/(j+1), h.2 + up next.2 j) (next :: tail)
  | _ => [h]

def endpoints (n : Nat) : List Ticks :=
  let a := List.replicate (n+1) (scale, scale)
  let b := nextEndpoints n (scale, scale) a
  let c := nextEndpoints (2*n) (b.getLastD (0,0)) b
  let d := nextEndpoints (3*n) (c.getLastD (0,0)) c
  a ++ b.drop 1 ++ c.drop 1 ++ d.drop 1

/-- The array of cell bounds starts at index j=n, corresponding to v=1. -/
def omegaCells (n j : Nat) : List Ticks → List Ticks
  | h :: h' :: tail =>
    (n*h.1/(j+1), up (n*h'.2) j) :: omegaCells n (j+1) (h' :: tail)
  | _ => []

def point (n j : Nat) (h : Ticks) : Ticks := (n*h.1/j, up (n*h.2) j)

/-- Outward integration of 25(omega(v-1)-omega(v))/(v(5-v)).
    v(5-v) decreases over the entire integration interval. -/
def integrate (n j : Nat) : List Ticks → List Ticks → Int × Int
  | before :: bs, current :: cs =>
    let dl : Int := Int.ofNat before.1 - Int.ofNat current.2
    let du : Int := Int.ofNat before.2 - Int.ofNat current.1
    let dlft : Int := Int.ofNat (j*(5*n-j))
    let drgt : Int := Int.ofNat ((j+1)*(5*n-j-1))
    let lo := 25*(Int.ofNat n)*dl / (if dl < 0 then drgt else dlft)
    let hi := -(-(25*(Int.ofNat n)*du) / (if du < 0 then dlft else drgt))
    let rest := integrate n (j+1) bs cs
    (lo+rest.1, hi+rest.2)
  | _, _ => (0,0)

def derivativeTicks (n : Nat) : Int × Int :=
  let h := endpoints n
  let w4 := point n (4*n) h[3*n]!
  let w5 := point n (5*n) h[4*n]!
  let cells := omegaCells n n h
  let integral := integrate n (5*n/2) ((cells.drop (n/2)).take (3*n/2))
    ((cells.drop (3*n/2)).take (3*n/2))
  (5*((w4.1 : Int)-w5.2)-integral.2, 5*((w4.2 : Int)-w5.1)-integral.1)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 8000000 in
theorem derivative_enclosure : derivativeTicks 512 = (62439906, 271948340) := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 16000000 in
theorem refined_derivative_enclosure : derivativeTicks 1024 = (114817644, 219580337) := by
  decide +kernel

theorem positive_margin : (1/200 : Rat) < 62439906/10^10 := by decide +kernel

end Sub21400AlmostAllShort1Plus1.Buchstab
