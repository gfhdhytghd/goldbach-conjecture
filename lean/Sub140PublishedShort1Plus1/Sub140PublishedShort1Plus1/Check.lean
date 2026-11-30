import Sub140PublishedShort1Plus1.Polygons
import Sub140PublishedShort1Plus1.LedgerData

namespace Sub140PublishedShort1Plus1.Certificate

abbrev Point := Nat × Nat
abbrev Vec := Int × Int × Int

def dot (a b : Vec) := a.1*b.1+a.2.1*b.2.1+a.2.2*b.2.2
def cross (a b : Vec) : Vec :=
  (a.2.1*b.2.2-a.2.2*b.2.1, a.2.2*b.1-a.1*b.2.2, a.1*b.2.1-a.2.1*b.1)
def rowVec (code : Nat) : Vec := (code/4096, code/256%16, code/16%16)

def vertices : List Nat → List Point
  | a::b::rest => (a,b)::vertices rest
  | _ => []

def polyOf (row : List Nat) : List Point :=
  match row with
  | n::rest => vertices (rest.take (2*n))
  | [] => []

def edges (ps : List Point) : List (Point × Point) := ps.zip (ps.drop 1 ++ ps.take 1)

def side (a b p : Point) : Int :=
  ((b.1 : Int)-a.1)*((p.2 : Int)-a.2)-((b.2 : Int)-a.2)*((p.1 : Int)-a.1)

def inside (es : List (Point × Point)) (p : Point) : Bool :=
  es.all fun (a,b) => decide (0 ≤ side a b p)

def convex (ps : List Point) : Bool :=
  ps.length ≥ 3 && ps.all (fun (x,y) => 0<x && 0<y && x+y<4096) &&
    (edges ps).all fun (a,b) =>
      ps.all (fun p => decide (0 ≤ side a b p)) && ps.any (fun p => decide (0 < side a b p))

/-- Units for l and r are 1/45056. The returned integer is 2640*45056*H(l,r).
    The denominators 3h-1 and 4h for h=2,3,4 divide 2640. -/
def height (method : Nat) (l r : Int) : Int :=
  let t := r - 43008
  let diag := 2640*r
  match method with
  | 0 => 0
  | 1 => min diag (2640*(t+l))
  | 2 => min diag (880*(t+2*l))
  | 3 => min diag (min (1320*r+528*l) (1320*t+2112*l))
  | 4 => min diag (min (1056*(t+2*l)) (330*t+1320*l))
  | 5 => min diag (min (990*(t+2*l)) (220*t+1320*l))
  | 6 => min diag (min (960*(t+2*l)) (165*t+1320*l))
  | _ => 0

def checkBand (ps : List Point) (lo hi a b c : Nat) : Bool := Id.run do
  let A := rowVec a
  let B := rowVec b
  let C := rowVec c
  let D := dot A (cross B C)
  let one : Vec := (1,1,1)
  let sign : Int := if D<0 then -1 else 1
  let u := sign*dot one (cross B C)
  let v := sign*dot one (cross C A)
  let w := sign*dot one (cross A B)
  let den := sign*D
  let ma := a%16
  let mb := b%16
  let mc := c%16
  if !(lo<hi && hi≤512 && 0<den && 0≤u && 0≤v && 0≤w &&
      u*A.1+v*B.1+w*C.1 == den && u*A.2.1+v*B.2.1+w*C.2.1 == den &&
      u*A.2.2+v*B.2.2+w*C.2.2 == den && ma≤6 && mb≤6 && mc≤6) then return false
  if lo==0 && !((u==0 || ma≤2) && (v==0 || mb≤2) && (w==0 || mc≤2)) then return false
  return ps.all fun (x,y) =>
    let lengths : Vec := (x,y,4096-(x:Int)-y)
    let f (tick : Nat) :=
      let r := 84*(tick:Int)
      let val := u*height ma (11*dot A lengths) r + v*height mb (11*dot B lengths) r +
        w*height mc (11*dot C lengths) r
      if tick==0 then decide (0≤val) else decide (2640*r*den < val)
    f lo && f hi

def bands (ps : List Point) (lo : Nat) : List Nat → Bool
  | [] => lo==512
  | hi::a::b::c::xs => checkBand ps lo hi a b c && bands ps hi xs
  | _ => false

def checkProfile : List Nat → Bool
  | n::rest =>
    let ps := vertices (rest.take (2*n))
    ps.length==n && convex ps && bands ps 0 (rest.drop (2*n))
  | [] => false

def ceilDiv (a b : Nat) := (a+b-1)/b

/-- For c/q >= 1 the two envelopes are 1/u up to u=2, and 71/125 thereafter. -/
def omegaUpper (cl ql qu : Nat) : Nat × Nat :=
  let d := max ql cl
  if qu≥d then (1,1) else if 125*qu≤71*d then (71,125) else (qu,d)

def innerCell (c r t : Nat) : Nat :=
  let (a,b) := omegaUpper (c-r-t-16) t (t+8)
  ceilDiv (1000000000*64*4096*a) (r*t*t*b)

def innerBlock (c i : Nat) : Nat := Id.run do
  let r := 391+8*i
  let mut ans := 0
  for j in [:i+1] do
    let t := 391+8*j
    if r+2*t≥c+36 then break
    ans := ans+innerCell c r t
  return ans

def checkPrefix (c i prev : Nat) : List Nat → Bool
  | [] => i==82
  | h::rest => h==prev+innerBlock c i && checkPrefix c (i+1) h rest

def checkInner (c : Nat) : List Nat → Bool
  | 0::rest => checkPrefix c 0 0 rest
  | _ => false

def checkInners (i : Nat) : List (List Nat) → Bool
  | [] => true
  | h::rest => checkInner (32*i) h && checkInners (i+1) rest

abbrev Table := Array (Array Nat)
abbrev Polys := Array (List (Point × Point))

def polygonTable : Polys := (profiles.map fun p => edges (polyOf p)).toArray

structure Bounds where
  p : Nat
  pUpper : Nat
  c : Nat
  cUpper : Nat

def sheetBounds (x y stop s : Nat) : Bounds :=
  let zl := 4096-x-2-stop
  let zu := 4096-x-y
  if s==0 then ⟨y,stop,zl,zu⟩ else ⟨zl,zu,y,stop⟩

def watt (x mode : Nat) (bounds : Bounds) : Bool :=
  if mode==0 then true else if mode==1 then decide (2048≤bounds.p) else
  let k := mode-2
  let q := x+2
  let r := min (2*q) bounds.cUpper
  let f := 2*(k/9)*bounds.pUpper+2*(k/3%3)*q+(k%3)*r
  let e := 4*(bounds.pUpper+q)+2*r-f
  k<27 && max (42*4096) (22*e) + max (42*4096) (44*f+21*4096) < 88*4096

/-- Invalid lookups cost more than the entire available budget. -/
def charge (tab : Table) (x y mode s : Nat) : Nat :=
  if mode==1 then 0 else
  let b := sheetBounds x y (y+2) s
  if mode==0 then
    let (n,d) := omegaUpper b.c x (x+2)
    ceilDiv (1000000000*4*4096*n) (b.p*x*x*d)
  else
    let idx := ceilDiv (min (2*(x+2)) b.cUpper-782) 16
    let row := tab[b.c/32]?.getD #[]
    match row[idx]? with
    | some bound => ceilDiv (4*bound) (b.p*x)
    | none => 1000000001

def runCharge (tab : Table) (x y stop m n : Nat) : Nat := Id.run do
  let mut ans := 0
  for j in [:(stop-y)/2] do
    ans := ans+charge tab x (y+2*j) m 0+charge tab x (y+2*j) n 1
  return ans

def rectangle (ps : Polys) (k x y stop : Nat) : Bool :=
  match ps[k]? with
  | none => false
  | some es => inside es (x,y) && inside es (x,stop) &&
      inside es (x+2,y) && inside es (x+2,stop)

def strip (ps : Polys) (tab : Table) (x y : Nat) : List Nat → Option Nat
  | [] => if 4096≤x+2*y then some 0 else none
  | stop::code::rest => do
    guard (y<stop && (stop-y)%2==0 && x+2*(stop-2)<4096)
    let mut cost := 0
    if code≥1024 then
      guard (rectangle ps (code-1024) x y stop)
    else
      let a := code/32
      let b := code%32
      guard (watt x a (sheetBounds x y stop 0) && watt x b (sheetBounds x y stop 1))
      cost := runCharge tab x y stop a b
    return cost + (← strip ps tab x stop rest)
  | _ => none

def stripTotal (ps : Polys) (tab : Table) (x : Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | h::rest => do return (← strip ps tab x x h) + (← stripTotal ps tab (x+2) rest)

end Sub140PublishedShort1Plus1.Certificate
