import SubPolyGamma0PureRH1Plus1.ZeroBoxes

/-! Integer interval replay for the first Rouché disc. The analytic validity of
Euler--Maclaurin, the Cauchy bounds and the argument principle is given in the
manuscript. No real or complex zeta function is postulated in this library. -/
namespace AO5.Numerics

private def S : Int := 2^78

structure Box where
  lo : Int
  hi : Int
deriving Repr

namespace Box
def point (a : Int) : Box := ⟨a*S, a*S⟩
def frac (a b : Int) : Box := ⟨a*S/b, -((-a*S)/b)⟩
def add (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩
def neg (a : Box) : Box := ⟨-a.hi,-a.lo⟩
def sub (a b : Box) : Box := a.add b.neg
def divN (a : Box) (b : Nat) : Box := ⟨a.lo/(b:Int),-((-a.hi)/(b:Int))⟩
def mulI (a : Box) (b : Int) : Box := ⟨min (a.lo*b) (a.hi*b), max (a.lo*b) (a.hi*b)⟩
def mul (a b : Box) : Box :=
  let p := a.lo*b.lo
  let q := a.lo*b.hi
  let r := a.hi*b.lo
  let t := a.hi*b.hi
  ⟨min (min p q) (min r t)/S,-((-max (max p q) (max r t))/S)⟩
def invPos (a : Box) : Box := ⟨S*S/a.hi,-((-S*S)/a.lo)⟩
def expand (a : Box) (ticks : Int := 1) : Box := ⟨a.lo-ticks,a.hi+ticks⟩
def norm (a : Box) := max a.lo.natAbs a.hi.natAbs
def lower (a : Box) := max a.lo (-a.hi)

/-- Taylor polynomials at |x|≤1. Alternating and Lagrange remainders fit a tick. -/
def trig (a : Box) : Box × Box := Id.run do
  let sq := a.mul a
  let mut c := point 1
  let mut s := point 1
  for i in [:14] do
    let j := 14-i
    c := (point 1).sub ((sq.mul c).divN ((2*j-1)*(2*j)))
    s := (point 1).sub ((sq.mul s).divN ((2*j)*(2*j+1)))
  return (c.expand, (a.mul s).expand)

def atanSmall (r : Box) : Box := Id.run do
  let sq := r.mul r
  let mut h := point 0
  for i in [:21] do
    h := (frac 1 (2*(20-i)+1:Int)).sub (sq.mul h)
  return (r.mul h).expand

def pi : Box := ((atanSmall (frac 1 5)).mulI 16).sub ((atanSmall (frac 1 239)).mulI 4)

def cis (a : Box) : Box × Box :=
  let k := (a.lo+a.hi+pi.lo/2)/pi.lo
  let y := a.sub ((pi.divN 2).mulI k)
  if y.norm > S.natAbs then (⟨-S,S⟩,⟨-S,S⟩) else
    let (c,s) := trig y
    match k%4 with
    | 0 => (c,s)
    | 1 => (s.neg,c)
    | 2 => (c.neg,s.neg)
    | _ => (s,c.neg)

/-- 30 terms of 2 atanh(r), where 0 ≤ r ≤ 1/3. -/
def logPart (r : Box) : Box := Id.run do
  let sq := r.mul r
  let mut h := point 0
  for i in [:30] do
    h := (frac 1 (2*(29-i)+1:Int)).add (sq.mul h)
  return ((r.mul h).mulI 2).expand

def log2 := logPart (frac 1 3)
def logNat (n : Nat) : Box :=
  let k := n.log2
  let b : Nat := 2^k
  (log2.mulI k).add (logPart (frac ((n:Int)-b) (n+b)))

/-- Used on |x|<9. Five squarings follow evaluation at x/32. -/
def expBox (x : Box) : Box := Id.run do
  let y := x.divN 32
  let mut h := point 1
  for j in [:25] do
    h := (point 1).add ((y.mul h).divN (25-j))
  h := h.expand
  for _ in [:5] do h := h.mul h
  return h
end Box

structure Rect where
  re : Box
  im : Box

namespace Rect
def real (x : Box) : Rect := ⟨x,Box.point 0⟩
def add (a b : Rect) : Rect := ⟨a.re.add b.re, a.im.add b.im⟩
def sub (a b : Rect) : Rect := ⟨a.re.sub b.re, a.im.sub b.im⟩
def scale (a : Rect) (x : Box) : Rect := ⟨a.re.mul x,a.im.mul x⟩
def mul (a b : Rect) : Rect :=
  ⟨(a.re.mul b.re).sub (a.im.mul b.im), (a.im.mul b.re).add (a.re.mul b.im)⟩
def inverse (a : Rect) : Rect :=
  let d := (a.re.mul a.re).add (a.im.mul a.im)
  (⟨a.re,a.im.neg⟩ : Rect).scale d.invPos
end Rect

private def term (n : Nat) (s : Rect) : Rect :=
  let x := Box.logNat n
  let (c,si) := Box.cis (s.im.neg.mul x)
  (⟨c,si⟩ : Rect).scale (Box.expBox (s.re.neg.mul x))

private def bern : List (Int × Nat) :=
  [(1,6),(-1,30),(1,42),(-1,30),(5,66),(-691,2730),(7,6),(-3617,510),
   (43867,798),(-174611,330),(854513,138),(-236364091,2730)]

private def fac : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fac n

/-- Complex enclosure at the first disc centre and its companion secant point.
The fixed two-sided remainder is <10^(-13) on the declared domain. -/
def em (s : Rect) : Rect := Id.run do
  let mut out := Rect.real (Box.point 0)
  for i in [:63] do out := out.add (term (i+1) s)
  let mut tail := ((s.sub (Rect.real (Box.point 1))).inverse.scale (Box.point 64)).add
    (Rect.real (Box.frac 1 2))
  let mut rising := Rect.real (Box.point 1)
  for i in [:23] do
    rising := rising.mul ((s.add (Rect.real (Box.point i))).scale (Box.frac 1 64))
    if i%2 == 0 then
      let (num,den) := bern[i/2]!
      tail := tail.add (rising.scale (Box.frac num (den*fac (i+2))))
  let value := out.add ((term 64 s).mul tail)
  let err := (Box.frac 1 (10^13)).hi
  return ⟨value.re.expand err,value.im.expand err⟩

set_option exponentiation.threshold 512 in
theorem remainders :
    4*64*84^24*10^13 < 23*(6*64)^24 ∧ 3*2^78 < 61*3^61 ∧
    2^78 < 43*5^43 ∧ 2^78 < fac 29 ∧ 2*2^78 < 2^26*fac 26 := by decide +kernel

theorem log_pi_boxes :
    69314*S ≤ Box.log2.lo*100000 ∧ Box.log2.hi*100000 ≤ 69315*S ∧
    314159*S ≤ Box.pi.lo*100000 ∧ Box.pi.hi*100000 ≤ 314160*S := by decide +kernel

def discPass (t : Int) : Bool :=
  let atSigma := fun x => em ⟨x,Box.frac t (10^10)⟩
  let z := atSigma (Box.frac 1 2)
  let dz := (atSigma ((Box.frac 1 2).add (Box.frac 1 (10^6)))).sub z
  decide ((z.re.norm+z.im.norm)*10^9 < S.natAbs ∧
    max dz.re.lower dz.im.lower * (10^8) > 60*S)

section
set_option maxRecDepth 16000
set_option maxHeartbeats 6000000

/- Replay each independent analytic enclosure in a separate kernel reduction. -/
private theorem disc01 : discPass 141347251417 = true := by decide +kernel
private theorem disc02 : discPass 210220396388 = true := by decide +kernel
private theorem disc03 : discPass 250108575801 = true := by decide +kernel
private theorem disc04 : discPass 304248761259 = true := by decide +kernel
private theorem disc05 : discPass 329350615877 = true := by decide +kernel
private theorem disc06 : discPass 375861781588 = true := by decide +kernel
private theorem disc07 : discPass 409187190121 = true := by decide +kernel
private theorem disc08 : discPass 433270732809 = true := by decide +kernel
private theorem disc09 : discPass 480051508812 = true := by decide +kernel
private theorem disc10 : discPass 497738324777 = true := by decide +kernel

/-- A center enclosure and a secant bound for every simple-zero test. -/
theorem all_disc_values : ZeroBoxes.centers.all discPass = true := by
  simp [ZeroBoxes.centers, disc01, disc02, disc03, disc04, disc05,
    disc06, disc07, disc08, disc09, disc10]

def mesh : List (Nat × Nat) := [(32,35),(35,38),(38,44),(44,50),(50,56),
  (56,68),(68,80),(80,128)]

def positiveEdge (p : Nat × Nat) : Bool :=
  let s : Rect := ⟨⟨(Box.frac p.1 64).lo,(Box.frac p.2 64).hi⟩,Box.point 51⟩
  decide (0 < (em s).re.lo)

private theorem edge01 : positiveEdge (32,35) = true := by decide +kernel
private theorem edge02 : positiveEdge (35,38) = true := by decide +kernel
private theorem edge03 : positiveEdge (38,44) = true := by decide +kernel
private theorem edge04 : positiveEdge (44,50) = true := by decide +kernel
private theorem edge05 : positiveEdge (50,56) = true := by decide +kernel
private theorem edge06 : positiveEdge (56,68) = true := by decide +kernel
private theorem edge07 : positiveEdge (68,80) = true := by decide +kernel
private theorem edge08 : positiveEdge (80,128) = true := by decide +kernel

/-- Re zeta on the eight adjacent horizontal intervals at height 51. -/
theorem horizontal_edge : mesh.all positiveEdge = true := by
  simp [mesh, edge01, edge02, edge03, edge04, edge05, edge06, edge07, edge08]

end

/-- Approximate the Stirling main term with log(51/(2 pi)) =
log(8)+2 atanh((51-16 pi)/(51+16 pi)). -/
def thetaOverPi : Box :=
  let ratio := ((Box.point 51).sub (Box.pi.mulI 16)).mul
    ((Box.point 51).add (Box.pi.mulI 16)).invPos
  let logArg := (Box.log2.mulI 3).add (Box.logPart ratio)
  let theta := ((logArg.sub (Box.point 1)).mul (Box.frac 51 2)).sub (Box.pi.divN 8)
  (theta.expand (Box.frac 1 16).hi).mul Box.pi.invPos

theorem zero_count_rounding :
    9*S < thetaOverPi.lo + S/2 ∧ thetaOverPi.hi+3*S/2 < 11*S := by decide +kernel

/-- Analytic Taylor and secant remainders on a radius-1/4 disc, with |zeta|<1000. -/
theorem rouche_budget :
    let R : Rat := 1/4
    let h : Rat := 1/10^6
    let r : Rat := 1/10^7
    1/2 < 60/100-1000*h/(R*(R-h)) ∧ 1/10^9+1000*r^2/(R*(R-r)) < r/2 := by decide +kernel

end AO5.Numerics
