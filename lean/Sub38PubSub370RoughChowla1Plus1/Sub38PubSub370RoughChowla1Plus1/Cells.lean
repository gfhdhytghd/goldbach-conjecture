import Sub38PubSub370RoughChowla1Plus1.PinBoxes
import Sub38PubSub370RoughChowla1Plus1.Samples
import Sub38PubSub370RoughChowla1Plus1.Profiles

namespace Sub38PubSub370RoughChowla1Plus1.Cells

set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

/-- All exponent arguments, including both affine arms and the base, lie
    exactly on this lattice. The cell areas cancel in the outer measures. -/
def unit : Nat := 4000*2*3*78*64*49
def scale : Nat := 10^20
def perMille (x : Nat) := x*(unit/1000)
def tick (q : Nat) := q*(unit/2000)
def quarterTick (q : Nat) := q*(unit/4000)
def capTicks (p : Bool) (cap : Nat) := if p && cap == 0 then 27*(unit/49) else perMille cap

def level (p : Bool) (b : Nat) : Nat :=
  let rise := (unit+b)/2
  if p then min rise (min ((64*unit-103*b)/78) ((2*unit-b)/3))
  else min rise (min ((57*unit-96*b)/64) ((64*unit-68*b)/78))

def lowerIndex (d y : Nat) := min 3300 (max 2000 (1000*(d-y)/y))
def upperIndex (d y : Nat) := max 2000 ((1000*(d-y)+y-1)/y)

/-- Outward rectangle (7), scaled by 10^20 and rounded once at the end.
    Natural subtraction clips negative savings to zero. -/
def gain (j i ref t y loG : Nat) : Nat :=
  if ref > t then 0 else
  let a := tick (j+i)
  let x := ref-a
  let b := t-a
  let c := t-tick (j+i+2)
  let idx := upperIndex b y
  if c == 0 || y == 0 || idx > 3300 then 0 else
  let hiG := (Samples.get idx).2
  ((2*scale+loG)*unit*b*c - 2*scale*unit*x*c - hiG*unit*x*b) /
    (x*b*c*(j+1)*(i+1))

def rectangle (p : Bool) (cap j i : Nat) (opts : List (Nat × Nat)) : Nat :=
  if j ≤ i then 0 else
  let ref := max (capTicks p cap) (level p (tick (j+1)))
  let loG := (Samples.get (lowerIndex (ref-tick (j+i+2)) (tick (i+1)))).1
  let t := min (level p (tick (j+i))) (level p (tick (j+i+2)))
  let merged := if unit+3*tick (j+i+2) ≤ 3*t &&
      (if p then 27*unit ≤ 49*t else 249*unit ≤ 448*t)
    then gain j i ref t (tick i) loG else 0
  opts.foldl (fun best (a,d) =>
    max best (gain j i ref (perMille a) (min (tick i) (perMille d)) loG)) merged

/-- Only positive or zero explicit witnesses are used. The diagonal triangles
    are omitted in both implementations. -/
def smallBand (p : Bool) (q cap : Nat) : Nat :=
  let c := if p then 92 else 96
  let boxes := if p then pubBoxes else v1Boxes
  ((List.range ((q-c)/4+1)).map fun k =>
    let r := c+4*k
    let opts := ((boxes.find? (fun x => x.q == q && x.r == r)).map PinBox.choices).getD []
    ((List.range 8).map fun j =>
      ((List.range 8).map fun i => rectangle p cap (2*q+j) (2*r+i) opts).sum).sum).sum

def highCell (p : Bool) (cap j i : Nat) : Nat :=
  let ql := quarterTick j
  let qh := quarterTick (j+1)
  let rl := quarterTick i
  let rh := quarterTick (i+1)
  let ref := max (capTicks p cap) (level p ql)
  let t := min (level p rl) (level p rh)
  if ref ≥ t || 2*qh+rh > t || unit+3*rh > 3*t || t > ql+4*rl then 0
  else 2*(t-ref)*unit*scale/((ref-ql-rl)*(t-ql-rl)*(j+1)*(i+1))

def highSum (p : Bool) (cap : Nat) : Nat :=
  let first := if p then (4000*50+284-1)/284 else (4000*25+128-1)/128
  let last := if p then (4000*64)/337 else (4000*19)/96
  ((List.range (last-first)).map fun j =>
    let j := j+first
    ((List.range (j-640)).map fun i => highCell p cap j (640+i)).sum).sum

def seedSum (p : Bool) (cap : Nat) : Rat :=
  let seeds := if p then pubSeeds else v1Seeds
  let d : Rat := if p then 92/1000 else 96/1000
  ((List.range 156).map fun z =>
    let j : Nat := z+172
    let l : Rat := (j:Rat)/2000
    let h : Rat := ((j+1:Nat):Rat)/2000
    let t : Rat := (((seeds.find? (fun (q,_) => q == 4*(j/8))).get!.2:Nat):Rat)/1000
    let ref : Rat := (max (capTicks p cap) (level p (tick (j+1))):Nat)/ (unit:Rat)
    if t ≤ ref then 0 else
      let s := (25*(t-l)/min l d).ceil.toNat
      if s < 86 || s > 150 then 0 else
        let y := min h d
        (h-l)*(t-ref)*Samples.slopes[s-86]!/(h*y*y)).sum

def pastCredit : Rat :=
  let a : Rat := 19/96
  let h := a+1/100000
  let t := mixedLevel h
  let loss := (3*h-t)/a
  let ref := 2/(t-h)*loss/(1-loss)
  let sliver := 10*(3*h-t)/(2*(19/100))
  let saving := ((List.range 7).map fun j =>
    let l : Rat := ((190+j:Nat):Rat)/1000
    let r := l+1/1000
    let m := min (mixedLevel l) (mixedLevel r)
    let den := 153/256-a-l
    2*(m-mixedLevel a)*(r-l)/(den*den*r)).sum
  (saving-ref-sliver)*(h-a)/h

theorem beyond_checked : 3561343129849/50000000000000000000 ≤ pastCredit := by decide +kernel

theorem past_geometry : (List.range 7).all (fun j =>
    let l : Rat := ((190+j:Nat):Rat)/1000
    let r := l+1/1000
    let h : Rat := 19/96+1/100000
    let m := min (mixedLevel l) (mixedLevel r)
    decide (2*h ≤ m-r ∧ r ≤ (mixedLevel h-h)/2 ∧ mixedLevel (19/96) < m)) := by decide +kernel

end Sub38PubSub370RoughChowla1Plus1.Cells
