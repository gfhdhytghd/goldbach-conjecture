import Std
import GuthMaynardCentered1Plus1.FastProfiles
import GuthMaynardCentered1Plus1.OmegaData
import GuthMaynardCentered1Plus1.Parameters

namespace GuthMaynardCentered1Plus1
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

def classicalNarrow (m n l : Box) : Bool :=
  (m.hi+scale < n.lo+2*window && n.hi+scale < m.lo+2*window && small l.hi) ||
    ((tau < m.lo || tau < n.lo || (20*tau < 9*scale && 7*l.hi+12*tau < 7*scale)) &&
     mixed m n l && mixed n m l)

def basicNarrow (m n l : Box) : Bool :=
  classicalNarrow m n l || Levels.enough (Levels.three m.lo + Levels.three n.lo +
    Levels.three (scale-(m.hi+n.hi)))

def narrow (m n l : Box) : Bool :=
  (m.hi+scale < n.lo+2*window && n.hi+scale < m.lo+2*window && l.hi<gammaEnd) ||
    basicNarrow m n l

def fourLevels : List Box → Bool
  | [a,b,c] => Levels.enough (Levels.four a.lo+Levels.four b.lo+Levels.four c.lo+
      Levels.four (scale-(a.hi+b.hi+c.hi)))
  | _ => false

def ordinary (coords : List Box) (radix code : Nat) : Bool :=
  let full := 2^(coords.length+1)-1
  let f := code%radix
  let m := code/radix%radix
  let n := code/(radix*radix)
  0 < f && f < full && 0 < m && m < full && 0 < n && n < full &&
    (m &&& n) == 0 && m+n < full && balanced (groupBox coords f) &&
    (narrow (groupBox coords m) (groupBox coords n) (groupBox coords (full-m-n)) ||
      (radix==16 && m==2 && n==1 && fourLevels coords))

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
    r < gammaEnd && 2*g+r < 2*window && jutila tau r

def witness (coords : List Box) (top tag : Nat) : Bool :=
  if tag < 4096 then ordinary coords 16 tag
  else if tag < 8192 then micro coords top (tag-4096)
  else if tag < 16384 then steer coords top (tag-8192)
  else false

def five (coords : List Box) (tag : Nat) : Bool :=
  16384 ≤ tag && coords.length == 4 && ordinary coords 32 (tag-16384)

structure DeepBox where
  inner : List Box
  code : Nat
deriving Repr

inductive Cover where
  | outside
  | plain
  | direct (code : Nat)
  | expand (initial : Nat) (steps tail : List (Nat × Nat))
  | recover (steps : List (Nat × Nat))
  | boost (steps : Option (List (Nat × Nat))) (boxes : List DeepBox)
  | fork (sw nw se ne : Cover)

abbrev Steps := List (Nat × Nat)

def outerBoxes (a b w : Nat) : List Box := [⟨a,a+w⟩,⟨b,b+w⟩]

def emptyBox (a b w : Nat) : Bool :=
  scale ≤ 2*a || a+w ≤ b || scale ≤ a+2*b

def innerOK (expand : Bool) (a b w stop : Nat) : Nat → Steps → Bool
  | pos, [] => pos == stop
  | pos, (next,tag)::rest =>
    let xs := outerBoxes a b w ++ [⟨pos,next⟩]
    let ch := scale-(a+b)
    let c := ch-2*w
    pos<next && next≤stop && (expand || next<c) &&
    (if expand then (if tag==0 then 2*(a+b+2*w+next)<scale else witness xs z tag)
     else if 16384≤tag then five (xs++[⟨pos,(ch-pos+1)/2⟩]) tag
     else if 1<tag then witness xs next tag
     else tag==0 || 3*next≤c) && innerOK expand a b w stop next rest

def tailOK (a b w stop : Nat) : Nat → Steps → Bool
  | pos, [] => pos == stop
  | pos, (next,tag)::rest =>
    let xs := outerBoxes a b w ++ [⟨pos,next⟩]
    z≤pos && pos<next && next≤stop &&
      (if 262144≤tag then witness xs next (tag-262144)
       else tag==0 || five (xs++[⟨z,next⟩]) tag) && tailOK a b w stop next rest

def fineTail (area a b c ch l h : Nat) : Nat :=
  let v := min h ((ch-l+1)/2)
  if v≤z then 0 else
    let om := Buchstab.cap (c-(h+v)) v (ch-(l+z)) z 1
    let shape := ceilDiv (area*(h-l)*(h+l-2*z)*om) (2*a*b*l*l*z*1000000)
    let box := ceilDiv (area*(h-l)*(v-z)*om) (a*b*l*v*z*1000000)
    let smallRatio := 4*h≤c
    let num := if smallRatio then 4 else 1
    let den := if smallRatio then 7 else 1
    min (min shape box) (ceilDiv (area*(h-l)*(l*h-z*z)*num) (2*a*b*z*z*l*h*den))


def tailLoss (area a b w c ch : Nat) : Nat → Steps → Nat
  | _, [] => 0
  | pos, (next,tag)::rest =>
    let stop := min next (min (b+w) (ch-2*z))
    let charge := if tag==0 && pos<stop then fineTail area a b c ch pos stop else 0
    charge+tailLoss area a b w c ch next rest

def recoveryLoss (area a b w c ch : Nat) : Nat → Steps → Nat × Nat
  | _, [] => (0,0)
  | pos,(next,tag)::rest =>
    let tail := recoveryLoss area a b w c ch next rest
    let l := max pos b
    let h := min next ((ch+1)/2)
    if h≤l then tail
    else if 16384≤tag then (tail.1+ceilDiv (area*(h-l)) (a*b*l*(c-h)),tail.2)
    else if 1<tag then
      let left := max l (b+w)
      let right := min h (c/2)
      if left<right then
        let n := area*(right-left)
        let d := (a+w)*(b+w)*left*right
        let om := Buchstab.floorCap (c-right) right (ch-left) left 1
        (tail.1,tail.2+max (n*om/(1000000*d)) (n*left/(d*(ch-left))))
      else tail
    else
      let prime := if c≤3*h then ceilDiv (area*(h-l)) (a*b*l*(c-h)) else 0
      let rr := if 3*l≤ch then ceilDiv (Buchstab.cap (c-h) h (ch-l) l 2*area*(h-l))
                    (1000000*a*b*l*h) else 0
      (tail.1+max prime rr,tail.2)

def rawPrice (area a b w c ch : Nat) : Nat :=
  max (if c≤2*(b+w) then ceilDiv area (a*b*c) else 0)
    (if 2*b≤ch then min (ceilDiv (Buchstab.cap c (b+w) ch b 2*area) (1000000*a*b*b))
                        (ceilDiv (area*(ch-b)) (a*b*b*ch)) else 0)

/-- Integrated area of the simplex half-plane on the outside rectangle.
The diagonal supplies a second upper bound. Subtractions are grouped before truncation. -/
def area4 (a b w : Nat) : Nat :=
  let span := min w (scale/2-a)
  let d := scale-(a+2*b)
  let cap := d^2+(d-(span+2*w))^2-((d-span)^2+(d-2*w)^2)
  min cap (if a == b then 2*w*w else 4*w*w)

def clip (a b w cap : Nat) := ceilDiv (cap*area4 a b w) (4*w*w)

inductive Policy where
  | plain
  | expanded (slabs : Steps)
  | recovered (origin : Nat) (slabs : Steps)

def rect (p : Policy) (a b w : Nat) : Nat :=
  if emptyBox a b w then 0 else
    let area := unit*w*w*scale
    let ch := scale-(a+b)
    let c := ch-2*w
    let cap := match p with
      | .plain => rawPrice area a b w c ch
      | .expanded ss => tailLoss area a b w c ch z ss
      | .recovered origin ss =>
        let v := recoveryLoss area a b w c ch origin ss
        min (ceilDiv area (a*b*c)+v.1) (rawPrice area a b w c ch-v.2)
    clip a b w cap

def quadLayers (p : Policy) (a b w : Nat) : Nat → Nat
  | 0 => rect p a b w
  | n+1 =>
    let h := w/2
    quadLayers p a b h n + quadLayers p a (b+h) h n +
      quadLayers p (a+h) b h n + quadLayers p (a+h) (b+h) h n

def quadrature (p : Policy) (a b w : Nat) := quadLayers p a b w (w.log2-6)

def omitted (r : Box) : Nat → Steps → Bool
  | _,[] => false
  | pos,(h,k)::ss => if pos≤r.lo && r.hi≤h then k≤1 else omitted r h ss

def separated (a b : DeepBox) : Bool :=
  a.inner.length != b.inner.length ||
    (a.inner.zip b.inner).any fun (p,q) => p.hi≤q.lo || q.hi≤p.lo

def extraCredit (a b w : Nat) (ss : Option Steps) : List DeepBox → Option Nat
  | [] => some 0
  | h::rest => do
    let xs := outerBoxes a b w ++ h.inner
    let r ← h.inner.head?
    let last ← h.inner.getLast?
    guard (h.inner.length==2 || h.inner.length==3)
    guard (b+w≤r.lo && h.inner.all (fun g => g.lo<g.hi))
    guard ((h.inner.zip (h.inner.drop 1)).all (fun (u,v) => u.hi≤v.lo))
    guard ((xs.map Box.hi).sum+last.hi<scale)
    guard ((ss.map (omitted r b)).getD true)
    guard (ordinary xs 64 h.code && rest.all (separated h))
    let price := unit*scale*(xs.map (fun g => g.hi-g.lo)).prod /
      ((scale-(xs.map Box.lo).sum)*(xs.map Box.hi).prod)
    return price+(← extraCredit a b w ss rest)

def bisectSlabs : Nat → Steps → Steps
  | _, [] => []
  | pos, (stop,tag)::rest =>
    let mid := (pos+stop)/2
    let tail := (stop,tag)::bisectSlabs stop rest
    if pos<mid then (mid,tag)::tail else tail

/-- Keep the policy of the whole square. Its original lower b-coordinate
indexes every list of slabs, including those used on the upper children. -/
def recoveryQuadrature (fromPrice a b w : Nat) (steps : Steps) : Nat :=
  let original := rect (.recovered b steps) a b w
  if fromPrice≤original && 1<w && w%2==0 then
    min original (quadLayers (.recovered b (bisectSlabs b steps)) a b w 1)
  else original

def recoverPrice (a b w : Nat) (ss : Option Steps) : Option Nat := do
  guard (0<a && 0<b && a+b+2*w<scale)
  match ss with
  | none => return quadrature .plain a b w
  | some steps =>
    guard (innerOK false a b w (max b ((scale-(a+b)+1)/2)) b steps)
    return recoveryQuadrature recoveryThreshold a b w steps

def cost (a b w : Nat) : Cover → Option Nat
  | .outside => if emptyBox a b w then some 0 else none
  | .plain => recoverPrice a b w none
  | .direct code => if witness (outerBoxes a b w) (b+w) code then some 0 else none
  | .expand initial steps tail => do
    guard (0<a && 0<b && 0<z && (2*(a+b+2*w)<scale || a+w+3*(b+w)<scale))
    if initial==0 then guard (2*(a+b+2*w)<scale) else guard (witness (outerBoxes a b w) z initial)
    guard (innerOK true a b w (b+w) z steps)
    guard (tailOK a b w (max z (min (b+w) (scale-(a+b+2*z)))) z tail)
    return rect (.expanded tail) a b w
  | .recover steps => recoverPrice a b w (some steps)
  | .boost ss boxes => do
    guard (b+w≤a && 2*(a+w)<scale && a+w+2*(b+w)<scale)
    return (← recoverPrice a b w ss) - (← extraCredit a b w ss boxes)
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
end GuthMaynardCentered1Plus1
