import Sub143PublishedShortGoldbach1Plus1.Envelope

namespace Sub143PublishedShortGoldbach1Plus1.Cert

structure Polygon where
  vs : List Vec
  bs : List Band
  obs : Option Obstruction
  ok : (convex vs && chartOK 3 vs bs && (obs.map (obstructs vs)).getD true) = true

structure Prism where
  box : Box
  bs : List Band
  ok : (box.x<box.X && box.y<box.Y && box.z<box.Z && chartOK 4 box.corners bs) = true

structure Stencil where
  bits : Nat
  mirror : Nat
deriving BEq

def emptyStencil : Stencil := ⟨0,0⟩

def bitRange (lo hi : Nat) := ((1 <<< (hi-lo))-1) <<< lo

structure Edge where
  dx : Int
  dy : Int
  offset : Int
deriving BEq, DecidableEq

def makeEdges (p : List Vec) (perm : Nat) : List Edge :=
  (edges (points perm p)).map fun (a,b) =>
    let dx := (b.1:Int)-a.1
    let dy := (b.2:Int)-a.2
    ⟨dx,dy,384*(dx*a.2-dy*a.1)⟩

structure Face (ps : Array Polygon) where
  chart : Nat
  perm : Nat
  es : List Edge
  valid : ∃ p, ps[chart]? = some p ∧ perm < 6 ∧ es = makeEdges p.vs perm

structure Span (ps : Array Polygon) where
  face : Face ps
  lo : Nat
  hi : Nat

/-- One extreme corner minimizes each affine edge test on the whole run. -/
def contained (es : List Edge) (i lo hi : Nat) : Bool :=
  !es.isEmpty && es.all fun e =>
    let x := if e.dy>0 then i+1 else i
    let y := if e.dx<0 then hi else lo
    decide (4096*(e.dx*y-e.dy*x)≥e.offset)

def checkSpans {ps : Array Polygon} (i : Nat) (spans : List (Span ps)) (row : Stencil) : Bool := Id.run do
  let mut bits := 0
  let mut mir := 0
  for s in spans do
    if !(s.lo<s.hi && s.hi≤384 && contained s.face.es i s.lo s.hi) then return false
    bits := bits ||| bitRange s.lo s.hi
    mir := mir ||| bitRange (384-s.hi) (384-s.lo)
  return bits==row.bits && mir==row.mirror

/-- Exact raster for a surviving polygon on a full mesh square, including
edge directions for negative slopes. Both divisions have positive denominator. -/
def faceMask (es : List Edge) (i : Nat) : Nat := Id.run do
  let mut lo : Int := 34
  let mut hi : Int := 384-i
  for e in es do
    let b := e.offset+4096*e.dy*(if e.dy>0 then i+1 else i)
    if e.dx>0 then lo := max lo (-((-b)/(4096*e.dx)))
    else if e.dx<0 then hi := min hi ((-b)/(4096*(-e.dx)))
    else if b>0 then return 0
    if hi≤lo then return 0
  return bitRange lo.toNat hi.toNat

structure Shadow where
  lo : Nat
  hi : Nat
  es : List Edge
deriving BEq, DecidableEq

def shadowFaces (ps : Array Polygon) : List Shadow := Id.run do
  let mut ret := []
  for p in ps do
    if p.obs.isNone then
      for perm in [:6] do
        let xs := (points perm p.vs).map Prod.fst
        ret := ⟨ceilDiv ((xs.min?.getD 4096)*384) 4096,
                ((xs.max?.getD 0)*384)/4096,makeEdges p.vs perm⟩ :: ret
  return ret

def shadowMask (fs : List Shadow) (i : Nat) := fs.foldl (fun acc f =>
  if f.lo≤i && i<f.hi then acc ||| faceMask f.es i else acc) 0

def watt (i j r2 m den : Nat) : Bool :=
  let f := 2*(m/9)*j+2*(m/3%3)*i+(m%3)*r2
  let e := 4*(j+i)+2*r2-f
  m<27 && max (2*(den-1)*384) (den*e)+max (2*(den-1)*384) (2*den*f+(den-1)*384)<4*den*384

def gridBox (b : Box) : Box :=
  ⟨ceilDiv (b.x*384) 4096,b.X*384/4096,ceilDiv (b.y*384) 4096,b.Y*384/4096,
   ceilDiv (b.z*384) 4096,b.Z*384/4096⟩

def prismRow (pr : List Box) (i : Nat) := pr.filter (fun b => b.x≤i && i<b.X)

/-- Four individual length groups. A certificate for the complementary
triple of any pair lifts by giving both members of the merged group its power. -/
def directMask (mi mj mk mk' : Stencil) (pr : List Box) (i j : Nat) : Nat :=
  let v := mi.mirror ||| mj.mirror
  let base := mi.bits ||| mj.bits ||| (mk.bits &&& mk'.bits) |||
              ((v &&& (v >>> 1) &&& (v >>> 2)) >>> (i+j))
  pr.foldl (fun a b => if b.y≤j && j<b.Y then a ||| bitRange b.z b.Z else a) base

/-- The masks counted here have fewer than 256 set bits. Parallel sums of
adjacent one-, two- and four-bit fields then give byte counts. A repunit
multiplication sums the bytes, with no carry into the selected byte. -/
def ones := (1 <<< 384)-1
def population (n : Nat) : Nat :=
  let a := n-((n >>> 1) &&& (ones/3))
  let b := (a &&& (ones/5))+((a >>> 2) &&& (ones/5))
  let c := (b+(b >>> 4)) &&& (ones/17)
  ((c*(ones/255)) >>> 376)%256

def missing (good low high : Nat) : Nat :=
  let active := bitRange low high
  population (active ^^^ (active &&& good))

def quantize (a b : Nat) := ceilDiv (quantum*a) b

def charge (i j mode good : Nat) : Option Nat := Id.run do
  let cu := 384-i-j
  let cl := cu-2
  if mode==0 then
    let (a,b) := omegaCap cl cu i (i+1)
    return some (quantize (384*a) (i*i*j*b))
  if mode==1 then
    let high := ceilDiv cu 2
    let m := missing good i high
    let (a,b) := omegaCap (cl-high) (cu-i) i high
    let p := i*j*(max i cl)
    let q := i*i*j*(i+m)*b
    return some (quantize (384*(q+m*a*p)) (p*q))
  let r2 := min (2*(i+1)) cu
  if !watt (i+1) (j+1) r2 (mode-2) 23 then return none
  let high := ceilDiv r2 2
  let n := missing good 34 high
  let (a,b) := omegaCap (cl-2*high) (cu-68) 34 (max 34 high)
  return some (quantize (384*n*n*a) (2*34*34*(34+n)*i*j*b))

structure Run where
  hi : Nat
  action : Nat -- 0 = direct, 1 = drop, 2 = reverse, 3+j = Watt j

def column (masks : Nat → Stencil) (pr : List Box) (i : Nat) (runs : List Run) : Option Nat := do
  let row := masks i
  let prisms := prismRow pr i
  let stop := min 192 (384-2*i)
  let mut lo := i
  let mut total := 0
  for run in runs do
    guard (lo<run.hi && run.hi≤stop)
    if run.action==0 then
      let target := bitRange lo run.hi
      guard ((row.bits &&& target)==target)
    else
      for j in [lo:run.hi] do
        let good := directMask row (masks j) (masks (i+j)) (masks (i+j+1)) prisms i j
        total := total+(← charge i j (run.action-1) good)
    lo := run.hi
  guard (lo==stop)
  return total

/-- Boxes retain an inward prime-triple density even with arbitrary recoveries
of composite cofactors. Jensen at the rectangle center supplies this lower sum. -/
def lowerColumn (shadow i : Nat) (runs : List (Nat × Nat)) : Option Nat := do
  let mut prev := i+1
  let mut total := 0
  for (lo,hi) in runs do
    guard (prev≤lo && lo<hi && hi≤min 192 (384-2*i-2) && (bitRange lo hi &&& shadow)==0)
    let r2 := min (2*(i+1)) (385-i-hi)
    for m in [:27] do guard (!watt (i+1) (lo+1) r2 m 24)
    total := total+8*384*(hi-lo)*quantum/((2*i+1)*(lo+hi)*(768-2*i-1-lo-hi))
    prev := hi
  return total

end Sub143PublishedShortGoldbach1Plus1.Cert
