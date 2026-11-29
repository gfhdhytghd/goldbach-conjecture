import Std

namespace BuchstabCenteredShort1Plus1
namespace Grid

def scale : Nat := 60000
def z : Nat := 7990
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

def mixed (m n l : Box) : Bool :=
  13*scale < 30*n.lo || (13*scale < 45*n.lo &&
    (15*(4*m.hi+n.hi) < 34*scale || 25*m.hi < 12*scale ||
      5*(12*m.hi+n.hi+4*l.hi) < 34*scale))

def tests (f m n l : Box) : Bool :=
  (13*scale < 30*f.lo && 30*f.hi < 17*scale) &&
  ((15*m.hi < 2*scale+15*n.lo && 15*n.hi < 2*scale+15*m.lo && 33*l.hi < 7*scale) ||
    ((13*scale < 30*m.lo || 13*scale < 30*n.lo || 35*l.hi < 9*scale) &&
    mixed m n l && mixed n m l))

def boundaryMixed (m n l : Box) : Bool :=
  8667*scale ≤ 20000*n.lo || (2*8667*scale ≤ 3*20000*n.lo &&
    (20000*(4*m.hi+n.hi) ≤ 4*11333*scale || 5*20000*m.hi ≤ (6*11333-20000)*scale ||
     20000*(12*m.hi+n.hi+4*l.hi) ≤ 12*11333*scale))

/-- Weak tests at the exact limiting width. Every linear cutoff becomes strict
when the window exponent increases. -/
def boundaryTests (f m n l : Box) : Bool :=
  8667*scale ≤ 20000*f.lo && 20000*f.hi ≤ 11333*scale &&
  ((20000*m.hi ≤ (2*11333-20000)*scale+20000*n.lo &&
    20000*n.hi ≤ (2*11333-20000)*scale+20000*m.lo &&
    20000*l.hi ≤ (4*11333-40000)*scale &&
    11*20000*l.hi ≤ (20*11333-9*20000)*scale &&
    11*20000*l.hi ≤ (72*11333-37*20000)*scale) ||
    ((8667*scale ≤ 20000*m.lo || 8667*scale ≤ 20000*n.lo ||
      7*20000*l.hi ≤ (12*11333-5*20000)*scale) &&
      boundaryMixed m n l && boundaryMixed n m l))

def witness (coords : List Box) (code : Nat) : Bool :=
  let full := 2^(coords.length+1)-1
  let f := code%16
  let m := code/16%16
  let n := code/256
  0 < f && f < full && 0 < m && m < full && 0 < n && n < full &&
    (m &&& n) == 0 && m+n < full &&
    tests (groupBox coords f) (groupBox coords m) (groupBox coords n)
      (groupBox coords (full-m-n))
    && boundaryTests (groupBox coords f) (groupBox coords m) (groupBox coords n) (groupBox coords (full-m-n))

def ceilDiv (n d : Nat) := (n+d-1)/d

inductive Cover where
  | outside
  | plain
  | direct (code : Nat)
  | expand (steps : List (Nat × Nat))
  | recover (steps : List (Nat × Nat))
  | fork (sw nw se ne : Cover)

/-- The two kinds of inner partitions cover different r ranges. A zero tag
in a negative branch checks the Type I sieve reduction. In a positive branch
it charges the full upper box. Tag one charges the 4/7 Buchstab bound. -/
def innerCost (expand : Bool) (a b w : Nat) (stop : Nat) :
    Nat → List (Nat × Nat) → Option Nat
  | pos, [] => if pos == stop then some 0 else none
  | pos, (next,tag)::rest => do
    if !(pos < next && next ≤ stop) then none else
    let ab := [Box.mk a (a+w), Box.mk b (b+w), Box.mk pos next]
    let mut charge := 0
    if 1 < tag then
      guard (witness ab tag)
    else if expand then
      guard (tag == 0 && 2*(a+b+2*w+next) < scale)
    else
      guard (tag == 0 || 3*next+a+b+2*w ≤ scale)
      let num := if tag == 1 then 4 else 1
      let den := if tag == 1 then 7 else 1
      charge := ceilDiv (unit*w*w*scale*1025*(next-pos)*num) (1024*a*b*pos*next*den)
    let tail ← innerCost expand a b w stop next rest
    return charge+tail

def emptyBox (a b w : Nat) : Bool :=
  scale ≤ 2*a || a+w ≤ b || scale ≤ a+2*b

def outsideCost (a b w : Nat) : Option Nat :=
  if emptyBox a b w then some 0 else none

def cost (a b w : Nat) : Cover → Option Nat
  | .outside => outsideCost a b w
  | .plain =>
    let c := scale-(a+b+2*w)
    let ch := scale-(a+b)
    let area := unit*w*w*scale
    if c == 0 || a == 0 || b == 0 then none else
    return max (if c ≤ 2*(b+w) then ceilDiv area (a*b*c) else 0)
      (if 2*b ≤ ch then ceilDiv (4*area) (7*a*b*b) else 0)
  | .direct code =>
    if witness [⟨a,a+w⟩,⟨b,b+w⟩] code then some 0 else none
  | .expand steps => do
    guard (0 < a && 0 < b && 2*(a+b+2*w) < scale)
    let _ ← innerCost true a b w (b+w) z steps
    let area := unit*w*w*scale
    let u := max z (min (b+w) (scale-(a+b+2*z)))
    return ceilDiv (area*(u-z)^2) (2*a*b*u*z^2)
  | .recover steps => do
    let c := scale-(a+b+2*w)
    guard (0 < a && 0 < b && 0 < c)
    let extra ← innerCost false a b w ((scale-(a+b)+1)/2) b steps
    return ceilDiv (unit*w*w*scale) (a*b*c) + extra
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
end BuchstabCenteredShort1Plus1
