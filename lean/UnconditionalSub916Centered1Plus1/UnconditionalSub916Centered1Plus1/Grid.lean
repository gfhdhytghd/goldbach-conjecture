import Std
import UnconditionalSub916Centered1Plus1.Parameters

namespace UnconditionalSub916Centered1Plus1
namespace Grid

def unit : Nat := 1000000000000
def rootWidth : Nat := 32768

structure Box where
  lo : Nat
  hi : Nat
deriving Repr, DecidableEq

/-- Coordinates are measured in units 1/60000. A mask containing the residual
uses the exact identity that all limiting exponents sum to one. -/
def partialBox : List Box → Nat → Box
  | [], _ => ⟨0,0⟩
  | h::t, mask =>
    let b := partialBox t (mask/2)
    if mask % 2 == 1 then ⟨h.lo+b.lo,h.hi+b.hi⟩ else b

def groupBox (coords : List Box) (mask : Nat) : Box :=
  let size := 2^coords.length
  if mask < size then partialBox coords mask
  else
    let b := partialBox coords (2*size-1-mask)
    ⟨scale-b.hi,scale-b.lo⟩

def tau := scale-window

def balanced (b : Box) : Bool := tau < b.lo && b.hi < window

def small (r : Nat) : Bool :=
  r+2*scale < 4*window && 11*r+9*scale < 20*window && 11*r+37*scale < 72*window

def mixed (m n l : Box) : Bool :=
  tau < n.lo || (2*tau < 3*n.lo &&
    (4*m.hi+n.hi < 4*window || 5*m.hi+scale < 6*window ||
      12*m.hi+n.hi+4*l.hi < 12*window))

def narrow (m n l : Box) : Bool :=
  (m.hi+scale < n.lo+2*window && n.hi+scale < m.lo+2*window && small l.hi) ||
    ((tau < m.lo || tau < n.lo || (20*tau < 9*scale && 7*l.hi+12*tau < 7*scale)) &&
     mixed m n l && mixed n m l)

def ordinary (coords : List Box) (radix code : Nat) : Bool :=
  let full := 2^(coords.length+1)-1
  let f := code%radix
  let m := code/radix%radix
  let n := code/(radix*radix)
  0 < f && f < full && 0 < m && m < full && 0 < n && n < full &&
    (m &&& n) == 0 && m+n < full && balanced (groupBox coords f) &&
    narrow (groupBox coords m) (groupBox coords n) (groupBox coords (full-m-n))

def ceilDiv (n d : Nat) := (n+d-1)/d

def jutila (m n : Nat) : Bool :=
  6*max m tau + 3*max (2*n) tau + 4*tau < 6*scale

def correction (f : Box) (top j : Nat) : Bool :=
  let lo := j*top/4
  let hi := ceilDiv ((j+1)*top) 4
  f.hi+hi ≤ scale &&
    narrow f ⟨scale-(f.hi+hi), scale-(f.lo+lo)⟩ ⟨lo,hi⟩

/-- The four prime slabs belong to the subtraction in Buchstab's identity.
Only the other term has a free integer variable. -/
def micro (coords : List Box) (top payload : Nat) : Bool :=
  let full := 2^coords.length-1
  let f := payload%16
  let g := payload/16
  let b := partialBox coords f
  0 < f && f ≤ full && g < full && balanced b &&
    (if g == 0 then (partialBox coords full).hi < window else
      jutila (partialBox coords g).hi (partialBox coords (full-g)).hi) &&
    correction b top 0 && correction b top 1 &&
    correction b top 2 && correction b top 3

/-- The two estimates apply to the same arithmetic sift. They can use different
stopping times in their proofs. The distinguished factor is an explicit prime. -/
def steer (coords : List Box) (top payload : Nat) : Bool :=
  let full := 2^coords.length-1
  let f := payload%16
  let i := payload/16
  let r := (coords[i]?.getD ⟨scale,scale⟩).hi
  let g := (partialBox coords (full-2^i)).hi
  i < coords.length && f ≤ full && top+scale < 2*window &&
    (if f == 0 then (partialBox coords full).hi < window else balanced (partialBox coords f)) &&
    small r && 2*g+r < 2*window && jutila tau r

def witness (coords : List Box) (top tag : Nat) : Bool :=
  if tag < 4096 then ordinary coords 16 tag
  else if tag < 8192 then micro coords top (tag-4096)
  else if tag < 16384 then steer coords top (tag-8192)
  else false

def five (coords : List Box) (tag : Nat) : Bool :=
  16384 ≤ tag && coords.length == 4 && ordinary coords 32 (tag-16384)

inductive Cover where
  | outside
  | plain
  | direct (code : Nat)
  | expand (initial : Nat) (steps tail : List (Nat × Nat))
  | recover (steps : List (Nat × Nat))
  | fork (sw nw se ne : Cover)

abbrev Steps := List (Nat × Nat)

def outerBoxes (a b w : Nat) : List Box := [⟨a,a+w⟩,⟨b,b+w⟩]

-- Upper bound in thousandths on the rough portion u >= 2 of [c/bh,ch/b].
def omegaUpper (c ch b bh : Nat) : Nat :=
  if 4*ch ≤ 9*b then 544 else if 2*ch ≤ 5*b then 563
  else if 3*bh ≤ c then 566 else 568

def innerCost (expand : Bool) (a b w stop : Nat) : Nat → Steps → Option Nat
  | pos, [] => if pos == stop then some 0 else none
  | pos, (next,tag)::rest => do
    guard (pos < next && next ≤ stop)
    let xs := outerBoxes a b w ++ [⟨pos,next⟩]
    let area := unit*w*w*scale
    let c := scale-(a+b+2*w)
    let ch := scale-(a+b)
    let mut charge := 0
    guard (expand || next < c)
    if expand then
      if tag == 0 then guard (2*(a+b+2*w+next) < scale)
      else guard (witness xs z tag)
    else if 16384 ≤ tag then
      guard (0 < pos && next < c && five (xs ++ [⟨pos,(ch-pos+1)/2⟩]) tag)
      charge := ceilDiv (area*(next-pos)) (a*b*pos*(c-next))
    else if 1 < tag then guard (witness xs next tag)
    else
      guard (0 < pos && next < c)
      let one := if c ≤ 3*next then ceilDiv (area*(next-pos)) (a*b*pos*(c-next)) else 0
      let rough := if 3*pos ≤ ch then ceilDiv (omegaUpper (c-next) (ch-pos) pos next*area*(next-pos)) (1000*a*b*pos*next) else 0
      charge := max one rough
    return charge + (← innerCost expand a b w stop next rest)

def tailCost (a b w stop : Nat) : Nat → Steps → Option Nat
  | pos, [] => if pos == stop then some 0 else none
  | pos, (next,tag)::rest => do
    guard (z ≤ pos && pos < next && next ≤ stop)
    let mut charge := 0
    if tag == 0 then
      let smallRatio := a+b+2*w+4*next ≤ scale
      let num := if smallRatio then 4 else 1
      let den := if smallRatio then 7 else 1
      charge := ceilDiv (unit*w*w*scale*(next-pos)*(pos*next-z*z)*num)
        (2*a*b*z*z*pos*next*den)
    else guard (five (outerBoxes a b w ++ [⟨pos,next⟩,⟨z,next⟩]) tag)
    return charge + (← tailCost a b w stop next rest)

def emptyBox (a b w : Nat) : Bool :=
  scale ≤ 2*a || a+w ≤ b || scale ≤ a+2*b

def outsideCost (a b w : Nat) : Option Nat :=
  if emptyBox a b w then some 0 else none

def rawCap (a b w : Nat) : Nat :=
  let c := scale-(a+b+2*w)
  let ch := scale-(a+b)
  let area := unit*w*w*scale
  max (if c ≤ 2*(b+w) then ceilDiv area (a*b*c) else 0)
    (if 2*b ≤ ch then min (ceilDiv (omegaUpper c ch b (b+w)*area) (1000*a*b*b)) (ceilDiv (area*(ch-b)) (a*b*b*ch)) else 0)

def credit (a b w : Nat) : Nat → Steps → Nat
  | _, [] => 0
  | pos, (next,tag)::rest =>
    let c := scale-(a+b+2*w)
    let ch := scale-(a+b)
    let lo := max pos (b+w)
    let hi := min next (c/2)
    let numer := unit*w*w*scale*(hi-lo)
    let denom := (a+w)*(b+w)*lo*hi
    let head := if 1 < tag && tag < 16384 && lo < hi then
      max (numer/(2*denom)) (numer*lo/(denom*(ch-lo))) else 0
    head+credit a b w next rest

/-- Integrated area of the simplex half-plane on the outside rectangle.
The diagonal supplies a second upper bound. Subtractions are grouped before truncation. -/
def area4 (a b w : Nat) : Nat :=
  let span := min w (scale/2-a)
  let d := scale-(a+2*b)
  let cap := d^2+(d-(span+2*w))^2-((d-span)^2+(d-2*w)^2)
  min cap (if a == b then 2*w*w else 4*w*w)

def clip (a b w cap : Nat) := ceilDiv (cap*area4 a b w) (4*w*w)

def cost (a b w : Nat) : Cover → Option Nat
  | .outside => outsideCost a b w
  | .plain =>
    let c := scale-(a+b+2*w)
    if c == 0 || a == 0 || b == 0 then none else
    return clip a b w (rawCap a b w)
  | .direct code =>
    if witness (outerBoxes a b w) (b+w) code then some 0 else none
  | .expand initial steps tail => do
    guard (0 < a && 0 < b && 0 < z && (2*(a+b+2*w) < scale || a+w+3*(b+w) < scale))
    if initial == 0 then guard (2*(a+b+2*w) < scale)
    else guard (witness (outerBoxes a b w) z initial)
    let _ ← innerCost true a b w (b+w) z steps
    return clip a b w (← tailCost a b w (max z (min (b+w) (scale-(a+b+2*z)))) z tail)
  | .recover steps => do
    let c := scale-(a+b+2*w)
    guard (0 < a && 0 < b && 0 < c)
    let extra ← innerCost false a b w (max b ((scale-(a+b)+1)/2)) b steps
    return clip a b w (min (ceilDiv (unit*w*w*scale) (a*b*c) + extra) (rawCap a b w-credit a b w b steps))
  | .fork sw nw se ne => do
    guard (0 < w && w%2 == 0)
    let h := w/2
    let x ← cost a b h sw
    let y ← cost a (b+h) h nw
    let v ← cost (a+h) b h se
    let u ← cost (a+h) (b+h) h ne
    return x+y+v+u

structure Checked (a b w : Nat) where
  plan : Cover
  value : Nat
  checked : cost a b w plan = some value

def join {a b h : Nat} (pos : 0 < h) (sw : Checked a b h) (nw : Checked a (b+h) h)
    (se : Checked (a+h) b h) (ne : Checked (a+h) (b+h) h) : Checked a b (h+h) where
  plan := .fork sw.plan nw.plan se.plan ne.plan
  value := sw.value+nw.value+se.value+ne.value
  checked := by
    have half : (h+h)/2 = h := by omega
    have even : (h+h)%2 = 0 := by omega
    simp [cost, guard, half, even, show 0 < h+h by omega, sw.checked, nw.checked, se.checked, ne.checked]

end Grid
end UnconditionalSub916Centered1Plus1
