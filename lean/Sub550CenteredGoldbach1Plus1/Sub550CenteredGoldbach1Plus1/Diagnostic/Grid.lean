import Sub550CenteredGoldbach1Plus1.Envelope
import Sub550CenteredGoldbach1Plus1.Diagnostic.Catalog
namespace AO2.Diagnostic
open AO2Sieve
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable def unit : Nat := 1000000000000
noncomputable def rootWidth : Nat := 32768

structure Box where
  lo : Nat
  hi : Nat
deriving Repr, DecidableEq

/-- Coordinates are measured in units 1/60000. A mask containing the residual
uses the exact identity that all limiting exponents sum to one. -/
noncomputable def partialBox : List Box → Nat → Box
  | [], _ => ⟨0,0⟩
  | h::t, mask =>
    let b := partialBox t (mask/2)
    if mask % 2 == 1 then ⟨h.lo+b.lo,h.hi+b.hi⟩ else b

noncomputable def groupBox (coords : List Box) (mask : Nat) : Box :=
  let size := 2^coords.length
  if mask < size then partialBox coords mask
  else
    let b := partialBox coords (2*size-1-mask)
    ⟨scale-b.hi,scale-b.lo⟩

noncomputable def tau := scale-window

noncomputable def balanced (b : Box) : Bool := tau < b.lo && b.hi < window

noncomputable def small (r : Nat) : Bool :=
  r+2*scale < 4*window && 11*r+9*scale < 20*window && 11*r+37*scale < 72*window

noncomputable def mixed (m n l : Box) : Bool :=
  tau < n.lo || (2*tau < 3*n.lo &&
    (4*m.hi+n.hi < 4*window || 5*m.hi+scale < 6*window ||
      12*m.hi+n.hi+4*l.hi < 12*window))

noncomputable def classicalNarrow (m n l : Box) : Bool :=
  (m.hi+scale < n.lo+2*window && n.hi+scale < m.lo+2*window && small l.hi) ||
    ((tau < m.lo || tau < n.lo || (20*tau < 9*scale && 7*l.hi+12*tau < 7*scale)) &&
     mixed m n l && mixed n m l)

noncomputable def insertKnot (k : Nat) : List Nat → List Nat
  | [] => [k]
  | x::xs => if k≤x then k::x::xs else x::insertKnot k xs

noncomputable def sortKnots (xs : List Nat) := xs.foldr insertKnot []

theorem insertKnot_perm (k : Nat) (xs : List Nat) : (insertKnot k xs).Perm (k::xs) := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x rest ih =>
    simp only [insertKnot]
    split
    · exact List.Perm.refl _
    · exact (List.Perm.cons x ih).trans (List.Perm.swap _ _ _)

theorem sortKnots_perm (xs : List Nat) : (sortKnots xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih => exact (insertKnot_perm x (sortKnots xs)).trans (List.Perm.cons x ih)

noncomputable def basicNarrow (m n l : Box) : Bool :=
  classicalNarrow m n l || nsOK (sortKnots [m.lo/60*60, n.lo/60*60, (scale-(m.hi+n.hi))/60*60])

noncomputable def wideLength (lo hi : Nat) : Bool :=
  26700≤tau+2 && tau+2≤27060 && 10800<lo && 3*hi+5*(tau+2)<3*scale

noncomputable def narrow (m n l : Box) : Bool :=
  (m.hi+scale < n.lo+2*window && n.hi+scale < m.lo+2*window && l.hi<gammaEnd) ||
    (wideLength (scale-(m.hi+n.hi)) l.hi && m.hi<n.lo+8400 && n.hi<m.lo+8400) ||
    basicNarrow m n l

noncomputable def multiLevels (xs : List Box) : Bool :=
  let residual := scale-(xs.map Box.hi).sum
  let knots := (xs.map (fun b => b.lo/240)) ++ [residual/240]
  (xs.length == 3 || xs.length == 4) && nmOK (sortKnots (knots.map (·*240)))

noncomputable def ordinary (coords : List Box) (radix code : Nat) : Bool :=
  let full := 2^(coords.length+1)-1
  let f := code%radix
  let m := code/radix%radix
  let n := code/(radix*radix)
  0 < f && f < full && 0 < m && m < full && 0 < n && n < full &&
    (m &&& n) == 0 && m+n < full && balanced (groupBox coords f) &&
    (narrow (groupBox coords m) (groupBox coords n) (groupBox coords (full-m-n)) ||
      (m==2 && n==1 && multiLevels coords))

noncomputable def ceilDiv (n d : Nat) := (n+d-1)/d

noncomputable def jutila (m n : Nat) : Bool :=
  6*max m tau + 3*max (2*n) tau + 4*tau < 6*scale

noncomputable def correction (f : Box) (top j : Nat) : Bool :=
  let lo := j*top/4
  let hi := ceilDiv ((j+1)*top) 4
  f.hi+hi ≤ scale &&
    narrow f ⟨scale-(f.hi+hi), scale-(f.lo+lo)⟩ ⟨lo,hi⟩

/-- The four prime slabs belong to the subtraction in Buchstab's identity.
Only the other term has a free integer variable. -/
noncomputable def micro (coords : List Box) (top payload : Nat) : Bool :=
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
noncomputable def steer (coords : List Box) (top payload : Nat) : Bool :=
  let full := 2^coords.length-1
  let f := payload%16
  let i := payload/16
  let box := coords[i]?.getD ⟨scale,scale⟩
  let r := box.hi
  let g := (partialBox coords (full-2^i)).hi
  i < coords.length && f ≤ full && jutila tau r &&
    (if f == 0 then top+scale < 2*window && (partialBox coords full).hi < window
     else balanced (partialBox coords f)) &&
    ((top+scale < 2*window && r<gammaEnd && 2*g+r<2*window) ||
      (wideLength box.lo r && top<8400 && 2*g+r<scale+8400))

/-- A hybrid certificate is either a partition into three nonempty masks
or the list of all length knots, including its rough residual. -/
noncomputable def hybrid (coords : List Box) (payload : Nat) (radix : Nat := 64) : Bool :=
  let full := 2^(coords.length+1)-1
  if payload == 0 then
    let lengths := (coords.map Box.lo) ++ [scale-(coords.map Box.hi).sum]
    hmOK (sortKnots (lengths.map fun m => m / 25 * 25))
  else
    let i := payload/radix
    let j := payload%radix
    0<i && 0<j && i+j<full && (i &&& j)==0 &&
      hsOK (sortKnots ([(groupBox coords i).lo,(groupBox coords j).lo,(groupBox coords (full-i-j)).lo].map fun m => m/25*25))

noncomputable def witness (coords : List Box) (top tag : Nat) : Bool :=
  if tag < 4096 then ordinary coords 16 tag
  else if tag < 8192 then micro coords top (tag-4096)
  else if 10000≤tag && tag<16384 then hybrid coords (tag-10000)
  else if tag < 16384 then steer coords top (tag-8192)
  else false

noncomputable def five (coords : List Box) (tag : Nat) : Bool :=
  coords.length == 4 && (if 175000≤tag then hybrid coords (tag-175000)
    else 16384 ≤ tag && ordinary coords 32 (tag-16384))

structure DeepBox where
  inner : List Box
  code : Nat
deriving Repr

inductive Cover where
  | outside
  | plain
  | direct (code : Nat)
  | expand (initial : Nat) (steps tail : List (Nat × Nat)) (boxes : List DeepBox) (fine : Bool) (rules : List Nat)
  | recover (steps : List (Nat × Nat)) (fine : Bool) (mask : Nat)
  | boost (steps : Option (List (Nat × Nat))) (boxes : List DeepBox) (fine : Bool) (mask : Nat)
  | fork (sw nw se ne : Cover)

abbrev Steps := List (Nat × Nat)

noncomputable def outerBoxes (a b w : Nat) : List Box := [⟨a,a+w⟩,⟨b,b+w⟩]

noncomputable def emptyBox (a b w : Nat) : Bool :=
  scale ≤ 2*a || a+w ≤ b || scale ≤ a+2*b

noncomputable def innerOK (expand : Bool) (a b w stop : Nat) : Nat → Steps → Bool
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

noncomputable def tailOK (a b w stop : Nat) : Nat → Steps → Bool
  | pos, [] => pos == stop
  | pos, (next,tag)::rest =>
    let xs := outerBoxes a b w ++ [⟨pos,next⟩]
    z≤pos && pos<next && next≤stop &&
      (if 262144≤tag then witness xs next (tag-262144)
       else tag==0 || five (xs++[⟨z,next⟩]) tag) && tailOK a b w stop next rest

noncomputable def splitTail (area a b c ch l h v : Nat) (j : Nat) :=
  let x := z+(v-z)*j/6
  let y := z+(v-z)*(j+1)/6
  if x<y then
    let om := Buchstab.cap (c-(h+y)) y (ch-(l+x)) x 1
    ceilDiv (area*(h-l)*(h+l)*(y-x)*om) (2*a*b*l*h*x*y*1000000)
  else 0

noncomputable def fineTail (rule area a b c ch l h : Nat) : Nat :=
  let v := min h ((ch-l+1)/2)
  if v≤z then 0 else
    let om := Buchstab.cap (c-(h+v)) v (ch-(l+z)) z 1
    match rule%4 with
    | 0 => if 4*h≤c then ceilDiv (area*(h-l)*(l*h-z*z)*4) (2*a*b*z*z*l*h*7)
           else ceilDiv (area*(h-l)*(l*h-z*z)) (2*a*b*z*z*l*h)
    | 1 => ceilDiv (area*(h-l)*(h+l-2*z)*om) (2*a*b*l*l*z*1000000)
    | 2 => ceilDiv (area*(h-l)*(v-z)*om) (a*b*l*v*z*1000000)
    | _ => ((List.range 6).map (splitTail area a b c ch l h v)).sum

noncomputable def tailLoss (area a b w c ch : Nat) : Nat → Steps → Nat → Nat
  | _, [], _ => 0
  | pos, (next,tag)::rest, rules =>
    let stop := min next (min (b+w) (ch-2*z))
    if tag==0 && pos<stop then
      fineTail (rules%4) area a b c ch pos stop + tailLoss area a b w c ch next rest (rules/4)
    else tailLoss area a b w c ch next rest rules

/-- Upper trapezoid for the convex density 1/(r*(c-r)). -/
noncomputable def terminalPrice (area a b c l h : Nat) :=
  let left := l*(c-l)
  let right := h*(c-h)
  ceilDiv (area*(h-l)*(left+right)) (2*a*b*left*right)

/-- Average of four corner values on an entire (unclipped) outer cell. -/
noncomputable def primeRectangle (area a b w ch : Nat) :=
  let u := a*b*ch
  let v := a*(b+w)*(ch-w)
  let y := (a+w)*b*(ch-w)
  let z' := (a+w)*(b+w)*(ch-2*w)
  ceilDiv (area*(v*y*z'+u*y*z'+u*v*z'+u*v*y)) (4*u*v*y*z')

noncomputable def recoveryLoss (area a b w c ch : Nat) : Nat → Steps → Nat × Nat
  | _, [] => (0,0)
  | pos,(next,tag)::rest =>
    let tail := recoveryLoss area a b w c ch next rest
    let l := max pos b
    let h := min next ((ch+1)/2)
    if h≤l then tail
    else if 16384≤tag then (tail.1+terminalPrice area a b c l h,tail.2)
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
      let prime := if ch≤3*l then terminalPrice area a b c l h
        else if c≤3*h then ceilDiv (area*(h-l)) (a*b*l*(c-h)) else 0
      let rr := if 3*l≤ch then ceilDiv (Buchstab.cap (c-h) h (ch-l) l 2*area*(h-l))
                    (1000000*a*b*l*h) else 0
      (tail.1+max prime rr,tail.2)

noncomputable def roughPrice (area a b w c ch : Nat) : Nat :=
  if 2*b≤ch then min (ceilDiv (Buchstab.cap c (b+w) ch b 2*area) (1000000*a*b*b))
                      (ceilDiv (area*(ch-b)) (a*b*b*ch)) else 0

noncomputable def rawPrice (area a b w c ch : Nat) : Nat :=
  max (if c≤2*(b+w) then ceilDiv area (a*b*c) else 0) (roughPrice area a b w c ch)

/-- Integrated area of the simplex half-plane on the outside rectangle.
The diagonal supplies a second upper bound. Subtractions are grouped before truncation. -/
noncomputable def area4 (a b w : Nat) : Nat :=
  let span := min w (scale/2-a)
  let d := scale-(a+2*b)
  let cap := d^2+(d-(span+2*w))^2-((d-span)^2+(d-2*w)^2)
  min cap (if a == b then 2*w*w else 4*w*w)

noncomputable def clip (a b w cap : Nat) := ceilDiv (cap*area4 a b w) (4*w*w)

inductive Policy where
  | plain
  | expanded (slabs : Steps) (rules : Nat)
  | recovered (origin : Nat) (slabs : Steps) (useRaw : Bool)

noncomputable def rect (p : Policy) (a b w : Nat) : Nat :=
  if emptyBox a b w then 0 else
    let area := unit*w*w*scale
    let ch := scale-(a+b)
    let c := ch-2*w
    let full := area4 a b w==4*w*w
    let avg := fun v => if full then ceilDiv (v*(2*a+w)*(2*b+w)) (4*(a+w)*(b+w)) else v
    let raw := if full && 2*(b+w)≤c then
        ceilDiv (roughPrice area a b w c ch*(2*a+w)*b) (2*(a+w)*(b+w))
      else if full && ch≤2*b then primeRectangle area a b w ch
      else avg (rawPrice area a b w c ch)
    let cap := match p with
      | .plain => raw
      | .expanded ss rules => avg (tailLoss area a b w c ch z ss rules)
      | .recovered origin ss useRaw =>
        let v := recoveryLoss area a b w c ch origin ss
        let prime := if full then primeRectangle area a b w ch else ceilDiv area (a*b*c)
        if useRaw then raw-v.2 else prime+avg v.1
    clip a b w cap

noncomputable def quadLayers (p : Policy) (a b w : Nat) : Nat → Nat
  | 0 => rect p a b w
  | n+1 =>
    let h := w/2
    quadLayers p a b h n + quadLayers p a (b+h) h n +
      quadLayers p (a+h) b h n + quadLayers p (a+h) (b+h) h n

noncomputable def quadrature (p : Policy) (a b w : Nat) := quadLayers p a b w (w.log2-6)

/-- Adjacent omitted slabs may contribute to the same interior box. -/
noncomputable def unpaid (expanded : Bool) (r : Box) : Nat → Steps → Bool
  | _,[] => true
  | pos,(h,k)::ss =>
    (h≤r.lo || r.hi≤pos || (if expanded then k==0 else k≤1)) && unpaid expanded r h ss

noncomputable def separated (a b : DeepBox) : Bool :=
  (a.inner.zip b.inner).any fun (p,q) => p.hi≤q.lo || q.hi≤p.lo

noncomputable def extraCredit (expanded : Bool) (a b w : Nat) (ss : Steps) : List DeepBox → Option Nat
  | [] => some 0
  | h::rest => do
    let xs := outerBoxes a b w ++ h.inner
    let r ← h.inner.head?
    let last ← h.inner.getLast?
    guard (0<h.inner.length && h.inner.length≤4 && h.inner.all (fun g => g.lo<g.hi))
    let chain ← if expanded then do
      let v ← h.inner[1]?
      guard (z≤v.lo && v.hi≤r.lo && r.hi≤b)
      pure (h.inner.drop 1)
      else do
        guard (b+w≤r.lo)
        pure h.inner
    guard ((chain.zip (chain.drop 1)).all (fun (u,v) => u.hi≤v.lo))
    let lower := scale-(xs.map Box.hi).sum
    let upper := scale-(xs.map Box.lo).sum
    guard ((xs.map Box.hi).sum+last.hi<scale)
    guard (unpaid expanded r (if expanded then z else b) ss)
    guard ((if 8388608≤h.code then hybrid xs (h.code-8388608) 128
      else ordinary xs (2^(xs.length+1)) h.code) && rest.all (separated h))
    let n := unit*scale*(xs.map (fun g => g.hi-g.lo)).prod
    let d := (xs.map Box.hi).prod
    let om := Buchstab.floorCap lower last.hi upper last.lo 1
    return max (n/(d*upper)) (n*om/(d*last.lo*1000000)) + (← extraCredit expanded a b w ss rest)

noncomputable def bisectSlabs : Nat → Steps → Steps
  | _, [] => []
  | pos, (stop,tag)::rest =>
    let mid := (pos+stop)/2
    let tail := (stop,tag)::bisectSlabs stop rest
    if pos<mid then (mid,tag)::tail else tail

/-- Keep the policy of the whole square. Its original lower b-coordinate
indexes every list of slabs, including those used on the upper children. -/
noncomputable def expansionQuadrature (fine : Bool) (a b w : Nat) (tail : Steps) (rules : List Nat) : Nat :=
  let paid := fun (ss : Steps) (x y width i : Nat) => rect (.expanded ss (rules[i]?.getD 0)) x y width
  if fine && 1<w && w%2==0 then
    let h := w/2
    let ss := bisectSlabs z tail
    paid ss a b h 0 + paid ss a (b+h) h 1 + paid ss (a+h) b h 2 + paid ss (a+h) (b+h) h 3
  else paid tail a b w 0

noncomputable def recoveryQuadrature (fine : Bool) (a b w : Nat) (steps : Steps) (mask : Nat) : Nat :=
  let paid := fun (ss : Steps) (x y width index : Nat) =>
    rect (.recovered b ss (mask/2^index%2==1)) x y width
  if fine && 1<w && w%2==0 then
    let h := w/2
    let ss := bisectSlabs b steps
    paid ss a b h 0 + paid ss a (b+h) h 1 + paid ss (a+h) b h 2 + paid ss (a+h) (b+h) h 3
  else paid steps a b w 0

noncomputable def recoverPrice (a b w : Nat) (ss : Option Steps) (fine : Bool := false) (mask : Nat := 0) : Option Nat := do
  guard (0<a && 0<b && a+b+2*w<scale)
  match ss with
  | none => return quadrature .plain a b w
  | some steps =>
    guard (innerOK false a b w (max b ((scale-(a+b)+1)/2)) b steps)
    return recoveryQuadrature fine a b w steps mask

noncomputable def cost (a b w : Nat) : Cover → Option Nat
  | .outside => if emptyBox a b w then some 0 else none
  | .plain => recoverPrice a b w none
  | .direct code => if witness (outerBoxes a b w) (b+w) code then some 0 else none
  | .expand initial steps tail boxes fine rules => do
    guard (0<a && 0<b && 0<z && (2*(a+b+2*w)<scale || a+w+3*(b+w)<scale))
    if initial==0 then guard (2*(a+b+2*w)<scale) else guard (witness (outerBoxes a b w) z initial)
    guard (innerOK true a b w (b+w) z steps)
    guard (tailOK a b w (max z (min (b+w) (scale-(a+b+2*z)))) z tail)
    let base := expansionQuadrature fine a b w tail rules
    if boxes.isEmpty then return base
    guard (b+w≤a && 2*(a+w)<scale && a+w+2*(b+w)<scale)
    return base - (← extraCredit true a b w tail boxes)
  | .recover steps fine mask => recoverPrice a b w (some steps) fine mask
  | .boost ss boxes fine mask => do
    guard (b+w≤a && 2*(a+w)<scale && a+w+2*(b+w)<scale)
    return (← recoverPrice a b w ss fine mask) - (← extraCredit false a b w (ss.getD []) boxes)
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

noncomputable def join {a b h : Nat} (pos : 0 < h) (sw : Checked a b h) (nw : Checked a (b+h) h)
    (se : Checked (a+h) b h) (ne : Checked (a+h) (b+h) h) : Checked a b (h+h) where
  plan := .fork sw.plan nw.plan se.plan ne.plan
  value := sw.value+nw.value+se.value+ne.value
  checked := by
    have half : (h+h)/2 = h := by omega
    have even : (h+h)%2 = 0 := by omega
    simp [cost, guard, half, even, show 0 < h+h by omega, sw.checked, nw.checked, se.checked, ne.checked]


noncomputable def firstLength (r : Nat) := (2*tau-(r+60))/2
noncomputable def gammaCheck (r : Nat) : Bool :=
  let start := firstLength r
  let count := ((scale-r)/2-start)/60+1
  (List.range count).all fun i =>
    let m := start+60*i
    basicNarrow ⟨m,m+60⟩ ⟨scale-(m+r+120),scale-(m+r)⟩ ⟨r,r+60⟩

theorem strip_checked : (List.range ((gammaEnd-gammaStart)/60)).all
    (fun i => gammaCheck (gammaStart+60*i))=true := rfl

theorem strict_parameters : small gammaStart=true ∧ z+scale<2*window ∧
    gammaStart<gammaEnd ∧ (gammaEnd-gammaStart)%60=0 ∧ 21*scale<40*window := by decide
end AO2.Diagnostic
