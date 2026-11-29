import Std

/-! Finite series and elementary enclosures used by the numerical certificate.
All computations are on arbitrary-precision rationals. The reference for the
limit/series identifications and the remainder proofs is SHARPENED_H1.md §7. -/
namespace ExceptionalSetGRH.Bounds

structure Box where
  lo : Rat
  hi : Rat

def sumN (n : Nat) (f : Nat → Rat) : Rat := ((List.range n).map f).sum

def atanPart (t : Rat) (n : Nat) : Rat :=
  sumN n fun j => (-1 : Rat)^j * t^(2*j+1) / (2*j+1 : Nat)

def piBox : Box :=
  ⟨16*atanPart (1/5) 8 - 4*atanPart (1/239) 3,
   16*atanPart (1/5) 9 - 4*atanPart (1/239) 2⟩

def logUnit (x : Rat) : Box :=
  let t := (x-1)/(x+1)
  let s := 2*sumN 12 fun j => t^(2*j+1)/(2*j+1 : Nat)
  ⟨s, s+2*t^25/(25*(1-t^2))⟩

def roundUp (x : Rat) (scale : Nat) : Rat := ((x*scale).ceil : Rat)/scale

def logBox (x : Rat) : Box :=
  let k := x.floor.toNat.log2
  let u := logUnit (x/(2:Rat)^k)
  let two := logUnit 2
  ⟨(((k*two.lo+u.lo)*10^10).floor : Rat)/10^10, roundUp (k*two.hi+u.hi) (10^10)⟩

def fact : Nat → Nat
  | 0 => 1
  | n+1 => (n+1)*fact n

def expUpper (x : Rat) : Rat :=
  (sumN 16 fun j => x^j/(fact j : Rat)) + x^16/(fact 16 : Rat)/(1-x/17)

def piLo : Rat := 314159/100000
def piHi : Rat := 314160/100000
def logLo : Rat := 4283/100
def logHi : Rat := 43

theorem transcendental_bounds :
    piLo < piBox.lo ∧ piBox.hi < piHi ∧
    logLo < 2*(logBox 2).lo + 18*(logBox 10).lo ∧
    2*(logBox 2).hi + 18*(logBox 10).hi < logHi ∧
    918/1000 < (logBox (2*piLo)).lo/2 ∧
    expUpper (11/15) < 9/4 ∧ expUpper (29/20) < 9/2 ∧
    expUpper 3 < 100 := by decide +kernel

end ExceptionalSetGRH.Bounds
