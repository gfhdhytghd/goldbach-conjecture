import ThreeBinSub372RoughChowla1Plus1.Prefix
import ThreeBinSub372RoughChowla1Plus1.Budgets

namespace ThreeBinSub372RoughChowla1Plus1.AP3

def unit := 224000
def costUnit := 10^9
def massUnit := 10^10
def slopeUnit := 10^8
def tick (i : Nat) := 224*i
def theta (x : Nat) := min ((unit+x)/2) ((57*(unit/32)-3*x)/2)
def base := 124500

def fBoxLo (s : Rat) := (2+(gBox (s-1)).lo)/s
def fBoxHi (s : Rat) :=
  if s ≤ 5 then min (9/16) ((2*logTop ((s-2)/s)+(max 0 (s-4))^3/18)/s) else 9/16

def slopeRaw (lower : Bool) (j : Nat) : Nat :=
  let s : Rat := (j:Rat)/40
  if lower then
    if j<80 || 240<j then 0 else
    ((slopeUnit:Rat)*(fBoxLo (s-1)-fBoxHi s)/s).floor.toNat
  else if j==0 then 0 else if j≤120 then (2*(slopeUnit:Rat)/(s*s)).floor.toNat
  else if j≤200 then
    ((slopeUnit:Rat)*(fBoxLo s-2*logTop ((s-3)/(s-1))/(s-1))/s).floor.toNat
  else 0

/-- Each valuation occupies 40 bits. Kernel reduction uses natural shifts. -/
def digit (n j : Nat) := (n >>> (40*j)) % 1099511627776

def slopeBound (lo up : Nat) (lower : Bool) (j : Nat) :=
  let prev := if lower then up else lo
  let b := if 120<j then ((List.range 39).map fun i => digit prev (j-i-1)).sum/j else 0
  max (slopeRaw lower j) (if lower then b else min b (2*slopeUnit/9))

def reciprocalMass (a b : Nat) :=
  (((massUnit:Nat):Rat)*((List.range (4*(b-a))).map fun i => 1/((4*a+i+1:Nat):Rat)).sum).floor.toNat

structure Tables where
  lo : Nat
  up : Nat
  mass : Nat

def gain (tbl : Tables) (lower : Bool) (t B a A y Y : Nat) :=
  let l := if lower then max B (A+2*Y) else B
  if t≤l then 0
  else if !lower && t-a ≤ 3*y then 2*costUnit*unit*(t-l)/((l-a)*(t-a))
  else
    let slopes := if lower then tbl.lo else tbl.up
    let total := (([0,1,2,3]:List Nat).map fun i =>
      let left := l+(t-l)*i/4
      let right := l+(t-l)*(i+1)/4
      let j := (40*(right-a)+y-1)/y
      (right-left)*digit slopes j).sum
    costUnit*unit*total/(slopeUnit*Y^2)

-- Ticks of a frozen subset and the greatest two-bin demand of the other pins.
structure Frozen where
  l : Nat := 0
  h : Nat := 0
  spent : Nat := 0
  need : Nat := 0

def gather : List Cell → Nat → Frozen → Frozen
  | [],_,s => s
  | (l,h)::xs,m,s =>
    if m%2==1 then gather xs (m/2) {s with l:=s.l+l,h:=s.h+h}
    else gather xs (m/2) {s with spent:=s.spent+h,need:=max s.need (s.spent+2*h)}

def frozen (m : Nat) (xs : List Cell) :=
  let s := gather xs m {}
  let t := min (theta s.l) (theta s.h)
  if s.l>0 && s.h+max s.need (tick 334)≤t then t else 0

def cell (i w : Nat) : Cell := (tick i,tick (i+w))
def geomCell (i : Nat) : Cell := (4*(i/4),4*(i/4)+4)

structure Choice where
  level : Nat
  cut : Nat
  proofCode : Nat
  deriving Inhabited

def validOptions (xs : List Cell) (upper : Bool) (opts : List Choice) :=
  opts.all fun opt => certified opt.level xs opt.cut upper opt.proofCode

def bestLevel (opts : List Choice) (d : Nat) :=
  opts.foldl (fun z x => if d≤x.cut then max z (tick x.level) else z) 0

structure Triple where
  k : Nat
  mask : Nat
  cut : Nat
  fourthMasks : Nat

def unpackTriples (n width packed : Nat) : List Triple :=
  (List.range n).map fun i =>
    let code := (packed >>> (width*i)) % (1 <<< width)
    ⟨code%256,(code >>> 8)%8,(code >>> 11)%256,code >>> 19⟩

structure Pair where
  i : Nat
  cut : Nat
  level : Nat
  mask : Nat
  inner : List Triple

structure Outer where
  j : Nat
  cut : Nat
  seed : Nat
  pairs : List Pair

structure Credit where
  seed : Nat := 0
  double : Nat := 0
  triple : Nat := 0
  fourth : Nat := 0
  deriving DecidableEq, Inhabited, Repr

def Credit.add (a b : Credit) : Credit :=
  ⟨a.seed+b.seed,a.double+b.double,a.triple+b.triple,a.fourth+b.fourth⟩

def Credit.scale (a : Credit) (m den : Nat) : Credit :=
  ⟨a.seed*m/den,a.double*m/den,a.triple*m/den,a.fourth*m/den⟩

def Credit.total (a : Credit) := a.seed+a.double+a.triple+a.fourth

def strictIndices : List Nat → Bool
  | [] | [_] => true
  | a::b::xs => a<b && strictIndices (b::xs)

def fourthTerm (tbl : Tables) (j i k u B a A code : Nat) :=
  let mask := (code >>> (4*((u-36)/2)))%16
  if mask==0 then 0 else
  let t := frozen mask [cell (4*(j/4)) 4,cell (4*(i/4)) 4,cell (4*(k/4)) 4,cell u 2]
  let m := (digit tbl.mass (u/2))
  let d := 1+(decide (u=k)).toNat+(decide (u=i)).toNat+(decide (u=j)).toNat
  gain tbl false t B (a+tick u) (A+tick (u+2)) (tick u) (tick (u+2))*m/(massUnit*d)

def tripleCredit (tbl : Tables) (B bmin j i a A : Nat) (z : Triple) : Credit :=
  let k := z.k
  let s := tick k
  let S := tick (k+2)
  let t := frozen z.mask [cell j 2,cell i 2,cell k 2]
  let g := gain tbl true t B (a+s) (A+S) s S
  let extra := if z.cut==0 || z.cut>k || z.cut<36 || z.cut%2!=0 || bmin<A+3*S then 0 else
    let v := tick z.cut
    let add := ((List.range ((k-z.cut)/2+1)).map fun x =>
      fourthTerm tbl j i k (z.cut+2*x) B (a+s) (A+S) z.fourthMasks).sum
    gain tbl true t B (a+s) (A+S) v v + add - g
  let denom := massUnit*(1+(decide (i=k)).toNat+(decide (j=k)).toNat)
  (Credit.mk 0 0 g extra).scale (digit tbl.mass (k/2)) denom

def pairCredit (tbl : Tables) (opts : List Choice) (B bmin j : Nat) (z : Pair) : Credit :=
  let i := z.i
  let a := tick (j+i)
  let A := tick (j+i+4)
  let moving := z.cut==0
  let f := frozen z.mask [cell j 2,cell i 2]
  let bound := if moving then f else max f (bestLevel opts z.cut)
  if z.level>bound || (!moving && (z.cut>i || z.cut<60 || z.cut%2!=0)) then {} else
    let v := if moving then tick i else tick z.cut
    let V := if moving then tick (i+2) else v
    let direct := gain tbl false z.level B a A v V
    let init : Credit := ⟨0,direct,0,0⟩
    let inner := if moving || !(strictIndices (z.inner.map Triple.k)) then init else
      z.inner.foldl (fun c s => if z.cut≤s.k && s.k≤i && s.k%2==0 then
        c.add (tripleCredit tbl B bmin j i a A s) else c) init
    inner.scale (digit tbl.mass (i/2)) (massUnit*(1+(decide (i=j)).toNat))

def reference (cap j : Nat) := max cap (theta (min (max (tick j) (25*unit/128)) (tick (j+2))))

def outerCreditAt (tbl : Tables) (one : List Choice) (two : Array (List Choice)) (cap : Nat)
    (z : Outer) : Credit :=
  let j := z.j
  let q := tick j
  let Q := tick (j+2)
  let bmin := max base (min (theta q) (theta Q))
  let B := cap
  if j<60 || j>194 || j%2!=0 || z.cut<60 || z.cut>j || z.cut%2!=0 || bmin<3*Q ||
      !(strictIndices (z.pairs.map Pair.i)) then {} else
    let c := tick z.cut
    let seed := if tick z.seed ≤ bestLevel one z.cut then gain tbl true (tick z.seed) B q Q c c else 0
    let sum := z.pairs.foldl (fun sum r => if z.cut≤r.i && r.i≤j && r.i%2==0 then
      sum.add (pairCredit tbl (two[(r.i-60)/2]?.getD []) B bmin j r) else sum) (Credit.mk seed 0 0 0)
    sum.scale (digit tbl.mass (j/2)) massUnit

def outerCredit (tbl : Tables) (one : List Choice) (two : Array (List Choice)) (cap : Nat)
    (z : Outer) := outerCreditAt tbl one two (reference cap z.j) z

theorem same_reference {tbl : Tables} {one : List Choice} {two : Array (List Choice)}
    {cap other : Nat} {z : Outer} (h : reference cap z.j = reference other z.j) :
    outerCredit tbl one two cap z = outerCredit tbl one two other z := by simp only [outerCredit,h]

def swapCell (cap j i : Nat) :=
  let q := 56*j
  let Q := 56*(j+1)
  let r := 56*i
  let R := 56*(i+1)
  let B := max cap (theta q)
  let t := min (theta r) (theta R)
  if t≤B || t<tick 334+R || t<2*Q+R || t>q+4*r || 3*Q>theta Q then 0
  else (2*costUnit*unit*(t-B)/((B-q-r)*(t-q-r)))/((i+1)*(j+1))

def swapSum (cap : Nat) :=
  ((List.range 7).map fun x =>
    let j := 784+x
    ((List.range (j-640)).map fun i => swapCell cap j (640+i)).sum).sum

end ThreeBinSub372RoughChowla1Plus1.AP3
