import LiLiuSubspaceProjection1Plus1.Mangoldt

/-! An upper-cut presentation of the normalized squared HS integral.
`cells+1` is the number of bins. `precision` is independent of the mesh.
All sums here use the von Mangoldt base of the actual integer. -/
namespace Window.Quadrature
inductive Target | dyadic | semiprime deriving DecidableEq, Repr

def Target.modulus : Target → Nat | .dyadic => 32768 | .semiprime => 33646

theorem factorizations : 32768=2^15 ∧ 33646=2*16823 ∧ Nat.Prime 16823 :=
  ⟨rfl,rfl,prime_of_trial (by decide +kernel)⟩

structure Box where
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

def ceilQ (a b : Nat) := (a+b-1)/b
def unit (m : Nat) := 1000*(m+1)^2
private def add (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩
private def mul (s : Nat) (a b : Box) : Box :=
  ⟨a.lo*b.lo/s,ceilQ (a.hi*b.hi) s⟩
private def scale (k : Nat) (a : Box) : Box := ⟨k*a.lo,k*a.hi⟩
private def zero : Box := ⟨0,0⟩

/-- 2 atanh(a/b), 0 <= a/b <= 1/3. Each term is rounded down. -/
def smallLog (m a b : Nat) : Box :=
  let terms := m+4
  let s := unit m
  let low := ((List.range terms).map fun j =>
    2*s*a^(2*j+1)/((2*j+1)*b^(2*j+1))).sum
  ⟨low,low+terms+ceilQ (3*s) (3^(2*terms+1))⟩

def logBox (m n : Nat) : Box :=
  if n<2 then zero else
    let e := n.log2
    add (scale e (smallLog m 1 3)) (smallLog m (n-2^e) (n+2^e))

/-- sqrt(n*(d-n))/d. The same enclosure is used at atoms and mesh knots. -/
def shape (s n d : Nat) : Box :=
  let r := (s^2*n*(d-n)).sqrt
  ⟨r/d,ceilQ (r+1) d⟩

private def ofRat (s : Nat) (x : Rat) : Box :=
  let a := s*x.num.toNat
  ⟨a/x.den,ceilQ a x.den⟩

def densityBox (t : Target) (m : Nat) : Box :=
  let pMax := 100+m
  let primes := (List.range (pMax+1)).filter fun p => p>2 && trialPrime p
  let part := primes.foldl (fun a (p : Nat) => a*(1-1/((p:Rat)-1)^2)) (2:Rat)
  let localFactor : Rat := match t with | .dyadic => 1 | .semiprime => 16822/16821
  let upper := localFactor*part
  ⟨(ofRat (unit m) (upper*(1-1/((pMax:Rat)-1)))).lo,(ofRat (unit m) upper).hi⟩

def atom (N m n : Nat) : Box :=
  let p := mangoldtBase N n
  if p=0 then zero else
    let q := mangoldtBase N (N-n)
    if q=0 then zero else
      let s := unit m
      mul s (mul s (logBox m p) (logBox m q)) (shape s n N)

def atomBin (N k m i : Nat) : Box :=
  let first := ceilQ ((k+i)*N) (3*k)
  let stop := ceilQ ((k+i+1)*N) (3*k)
  ((List.range' first (stop-first)).map (atom N m)).foldl add zero

def modelBin (N k m i : Nat) (density : Box) : Box :=
  let s := unit m
  let a := shape s (k+i) (3*k)
  let b := shape s (k+i+1) (3*k)
  let high := if 2*(k+i)≤3*k && 3*k≤2*(k+i+1) then ceilQ s 2 else max a.hi b.hi
  ⟨N*(min a.lo b.lo)*density.lo/(3*k*s), ceilQ (N*high*density.hi) (3*k*s)⟩

/-- Upper bound for exp(-a) by the reciprocal of a positive Taylor sum. -/
private def negExpUpper (a : Rat) (n : Nat) : Rat :=
  let terms := (List.range n).foldl (fun (p : Rat × Rat) j =>
    let v := p.1*a/(j+1:Nat)
    (v,p.2+v)) (1,1)
  1/terms.2

def weightUpper (N k m i : Nat) : Nat :=
  let s := unit m
  let logX := (logBox m (N*(k+i))).lo - (logBox m (3*k)).hi
  let a : Rat := (2*logX:Nat)/((logBox m N).hi:Rat)
  let b : Rat := (logX:Rat)/(4*s:Nat)
  (ofRat s (negExpUpper a (m+8) + negExpUpper b (m+8))).hi

private def piUpper (m : Nat) : Rat :=
  4-4*((List.range m).map fun j => (1/(4*j+3:Nat):Rat)-1/(4*j+5:Nat)).sum

structure Grid where
  atoms : List Box
  model : List Box
  weights : List Nat
  deriving Repr, DecidableEq

def makeGrid (t : Target) (k m : Nat) : Grid :=
  let N := t.modulus
  let rows := List.range k
  let density := densityBox t m
  ⟨rows.map (atomBin N k m),rows.map (fun i => modelBin N k m i density),
   rows.map (weightUpper N k m)⟩

/-- Prefix sums at left endpoints, with the final right endpoint appended. -/
private def sums (xs : List Box) := xs.scanl add zero

private def diffBound (ac mc : List Box) (i j : Nat) :=
  let aL := (ac[j]?.getD zero).lo - (ac[i+1]?.getD zero).lo
  let mL := (mc[j]?.getD zero).lo - (mc[i+1]?.getD zero).lo
  let aU := (ac[j+1]?.getD zero).hi - (ac[i]?.getD zero).hi
  let mU := (mc[j+1]?.getD zero).hi - (mc[i]?.getD zero).hi
  max (aU-mL) (mU-aL)

/-- Always in units of 1/resultUnit. Rounding cost over k² cells tends to
zero as m tends to infinity independently of k. -/
def resultUnit (k m : Nat) := 10000*k^2*(m+1)

def gridUpper (t : Target) (k m : Nat) (grid : Grid) : Nat :=
  let N := t.modulus
  let ac := sums grid.atoms
  let mc := sums grid.model
  let p := piUpper m
  let d := (densityBox t m).lo
  let l := (logBox m N).lo
  let numerator := resultUnit k m * 4*p.num.toNat^2*(3*k)^4
  let denominator := N*p.den^2*d*l^3
  ((List.range k).map fun i =>
    ((List.range' i (k-i)).map fun j =>
      let gap := diffBound ac mc i j
      let wa := grid.weights[k-1-i]?.getD 0
      let wb := grid.weights[j]?.getD 0
      ceilQ (numerator*wa*wb*gap^2)
        (denominator*((2*k-i-1)*(k+j))^3)).sum).sum

def upper (t : Target) (cells precision : Nat) : Rat :=
  let k := cells+1
  (gridUpper t k precision (makeGrid t k precision):Rat)/(resultUnit k precision:Nat)

/-- Strict rational upper cut of ||T_win||_HS² / delta².
The cofinal Darboux formula and its analytic identification are proved in §3. -/
def HSSqLt (t : Target) (bound : Rat) := ∃ cells precision, upper t cells precision < bound

end Window.Quadrature

namespace Window.Quadrature

/-- Rational trace approximations for identifying the spectrum, including its
multiplicities. The cyclic integral has one full measure density per vertex. -/
private def powerEntry (k : Nat) (a : Nat→Nat→Rat) : Nat→Nat→Nat→Rat
  | 0,i,j => if i=j then 1 else 0
  | d+1,i,j => ((List.range k).map fun h => a i h * powerEntry k a d h j).sum

def traceApprox (t : Target) (r resolution : Nat) : Rat :=
  let k := resolution+1
  let m := k^2
  let N := t.modulus
  let s := unit m
  let grid := makeGrid t k m
  let ac := sums grid.atoms
  let mc := sums grid.model
  let gap (i j : Nat) : Rat :=
    if k-j≤i then
      let a := (ac[i]?.getD zero).lo - (ac[k-j]?.getD zero).lo
      let b := (mc[i]?.getD zero).lo - (mc[k-j]?.getD zero).lo
      ((a:Rat)-b)/(N*s:Nat)
    else 0
  let matrix (i j : Nat) : Rat :=
    let w : Rat := (grid.weights[j]?.getD 0:Nat)/(s:Rat)
    ((gap i j+gap j i)/2)*w*((3*k:Nat):Rat)^2 / ((k+j:Nat):Rat)^3
  let p := piUpper m
  let scale : Rat := (4*p^2*(N*s^4:Nat))/((densityBox t m).lo*(logBox m N).lo^3:Nat)
  scale^r * ((List.range k).map fun i => powerEntry k matrix (2*r) i i).sum

/-- Strict upper cut of a convergent rational sequence (no chosen real type). -/
def limitBelow (v : Nat→Rat) (a b : Nat) : Prop :=
  ∃ h : Rat, h<(a:Rat)/b ∧ ∃ j, ∀ n≥j, v n≤h

end Window.Quadrature
