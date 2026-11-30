import Std
import SubLuEffectiveGoldbach1Plus1.RectangleData

namespace SubLuEffectiveGoldbach1Plus1.Rectangles

/- Integer interval evaluation. Endpoints are multiples of 10^-21. The flag
rejects division by a nonpositive lower endpoint. Analytic identification
of the Taylor enclosure with the real exponential is in THEOREMS.md. -/
private abbrev grid : Int := 1000000000000000000000
structure I where
  low : Int
  high : Int
  valid : Bool := true
  deriving Repr

private def up (a b : Int) := -((-a)/b)
private def frac (a b : Int) : I := ⟨a*grid/b, up (a*grid) b, decide (0 < b)⟩
private def integer (a : Int) : I := ⟨a*grid,a*grid,true⟩
private def plus (a b : I) : I := ⟨a.low+b.low,a.high+b.high,a.valid && b.valid⟩
private def neg (a : I) : I := ⟨-a.high,-a.low,a.valid⟩
private def sub (a b : I) := plus a (neg b)

private def times (a b : I) : I :=
  let s := a.low*b.low
  let t := a.low*b.high
  let u := a.high*b.low
  let v := a.high*b.high
  ⟨min (min s t) (min u v)/grid, up (max (max s t) (max u v)) grid, a.valid && b.valid⟩

private def inv (a : I) : I :=
  ⟨grid*grid/a.high, up (grid*grid) a.low, a.valid && decide (0 < a.low)⟩
private def divI (a b : I) := times a (inv b)

local infixl:65 " +~ " => plus
local infixl:65 " -~ " => sub
local infixl:70 " *~ " => times
local infixl:70 " /~ " => divI

private def squarePowers (a : I) : Nat → List I
  | 0 => []
  | n+1 => a :: squarePowers (a *~ a) n

/-- Alternating Taylor bounds of degrees 3 and 2 at 10^-6.
Powers of this common unit cover all rational exponents in the tables. -/
private def unitExp : I :=
  let x := frac 1 1000000
  let high := integer 1 -~ x +~ x *~ x *~ frac 1 2
  let low := high -~ x *~ x *~ x *~ frac 1 6
  ⟨low.low,high.high,low.valid && high.valid⟩

private def fromBits : List I → Nat → I
  | [], n => { integer 1 with valid := (n == 0) }
  | power::rest, n =>
    if n == 0 then integer 1 else
    let tail := fromBits rest (n/2)
    if n%2 == 0 then tail else power *~ tail

private def decay (c v : Nat) := fromBits (squarePowers unitExp 25) (c*v)

private def bOne (v : Nat) : I :=
  let t := integer 1 -~ decay 660 v
  let x := frac v 1000
  t *~ t /~ (x *~ x +~ frac 1 4)

private def cOne (v : Nat) : I :=
  let e := decay 1320 v
  let x := frac v 1000
  (integer 1 -~ e) /~ (integer 6 *~ x) +~
    (frac 132 100 *~ x -~ integer 1 +~ e) /~ (integer 2 *~ x *~ x) +~ frac 1 1000000

private def bTwo (v : Nat) : I :=
  inv ((inv (decay 3246 v) +~ inv (decay 2826 v)) /~ frac 21 100 +~
       (inv (decay 1240 v) +~ inv (decay 1128 v)) /~ frac 7 125)

private def column (v : Nat) : Nat :=
  if v < 400 then 0 else if v < 440 then 1 else if v < 520 then 2 else
  if v < 600 then 3 else if v < 660 then 4 else if 7*v < 6000 then 5 else 6

private def rowBudget (lo hi other repeatZero cut : Nat) : I := Id.run do
  let s := min other repeatZero
  let col := column lo
  let ratio := decay 7750 cut *~ cOne cut /~ (bOne cut *~ bTwo cut)
  let surplus (v : Nat) := if v == cut then integer 0 else
    decay 7750 v *~ cOne v /~ bOne v -~ ratio *~ bTwo v
  let mut bins := integer 0
  let mut prev := surplus s
  let mut complete := decide (s ≤ cut ∧ cut % 10 = 0 ∧ 350 ≤ lo)
  for k in [s/10+1:cut/10+1] do
    let count := ((counts[k-74]?).getD #[])[col]?.getD 0
    complete := complete && decide (k ≥ 74 ∧ 0 < count)
    let next := surplus (10*k)
    bins := bins +~ integer count *~ (prev -~ next)
    prev := next
  let mult : Int := if hi != 0 && hi ≤ 440 then 1 else 2
  let correction := decay 7750 repeatZero *~ cOne lo /~ bOne repeatZero -~ surplus s -~
    (if hi == 0 then integer 0 else ratio *~ bTwo hi)
  let c := max correction.high (mult*correction.high)
  let bound := frac 1193 100 *~ ratio +~ integer mult *~ decay 7750 lo +~
    ⟨c,c,correction.valid⟩ +~ bins
  return { bound with valid := bound.valid && complete }

def rowPass : List Nat → Bool
  | [lo,hi,other,repeatZero,cut] =>
    let r := rowBudget lo hi other repeatZero cut
    r.valid && decide (500*r.high < 499*grid)
  | _ => false

private def smallFirst : Bool :=
  let total := frac 1196 100
  let far := total *~ decay 6750 1420 *~ cOne 1420 /~ (bOne 1420 *~ bTwo 1420)
  let k := frac 66 100
  let own := total *~ decay 6750 2190 *~ (k *~ frac 1 4 +~ k *~ k +~ frac 1 1000000)
             /~ (bOne 2190 *~ bTwo 2190)
  let start := frac 1193 100 +~ bTwo 0
  let chord := decay 7750 350 +~ frac 7 10
  far.valid && own.valid && start.valid && chord.valid &&
    decide (far.high < 2*grid ∧ own.high < 2*grid ∧ start.high < total.low ∧ 40*chord.high < 33*grid)

private def endpoints : Nat → List (List Nat) → Bool
  | prev, [] => prev == 0
  | prev, [lo,hi,_,_,_]::rest => lo == prev && (hi == 0 || lo < hi) && endpoints hi rest
  | _, _ => false

set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

theorem fixed_rectangle_certificate :
    cases.length = 23 ∧ endpoints 350 cases = true ∧ smallFirst = true ∧ cases.all rowPass = true := by
  decide +kernel

end SubLuEffectiveGoldbach1Plus1.Rectangles
