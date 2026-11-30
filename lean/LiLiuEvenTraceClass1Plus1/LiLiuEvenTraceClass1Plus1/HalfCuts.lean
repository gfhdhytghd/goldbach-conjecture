import LiLiuEvenTraceClass1Plus1.Certificates

namespace Window.Even.Cuts
open Quadrature

/-- Integer ticks for the arithmetic masses with and without the square-root shape. -/
private structure Mass where
  plain : Box
  shaped : Box

private def addBox (a b : Box) : Box := ⟨a.lo+b.lo, a.hi+b.hi⟩
private def addMass (a b : Mass) : Mass := ⟨addBox a.plain b.plain, addBox a.shaped b.shaped⟩
private def zero : Mass := ⟨⟨0,0⟩,⟨0,0⟩⟩

private def atomMass (n m j : Nat) : Mass :=
  let p := mangoldtBase n j
  if p = 0 then zero else
    let q := mangoldtBase n (n-j)
    if q = 0 then zero else
      let s := unit m
      let a := logBox m p
      let b := logBox m q
      let plain : Box := ⟨a.lo*b.lo/s,ceilQ (a.hi*b.hi) s⟩
      let w := shape s j n
      ⟨plain,⟨plain.lo*w.lo/s,ceilQ (plain.hi*w.hi) s⟩⟩

private def binMass (n k m i : Nat) : Mass :=
  let first := ceilQ ((3*k+i)*n) (6*k)
  let stop := ceilQ ((3*k+i+1)*n) (6*k)
  (List.range' first (stop-first)).foldl (fun acc j => addMass acc (atomMass n m j)) zero

structure Bounds where
  traceLo : Rat
  traceHi : Rat
  hsEvenSqHi : Rat
  deriving Repr, DecidableEq

/-- Independent half-grid. The weight of the diagonal trace is positive.
For the HS bound use the evaluation kernel of the constant derivative energy. -/
def bounds (target : Target) (k m : Nat) : Bounds := Id.run do
  let n := target.modulus
  let s := unit m
  let d := densityBox target m
  let dr : Rat := 1/(6*k:Nat)
  let densityL : Rat := (d.lo:Rat)/s
  let densityU : Rat := (d.hi:Rat)/s
  let mut atoms := zero
  let mut modelL : Rat := 0
  let mut modelU : Rat := 0
  let mut totals : Bounds := ⟨0,0,0⟩
  for i in List.range k do
    let next := addMass atoms (binMass n k m i)
    let left : Rat := (3*k+i:Nat)/(6*k:Nat)
    let right := left+dr
    let lowerShape := shape s (3*k+i+1) (6*k)
    let upperShape := shape s (3*k+i) (6*k)
    let nextL := modelL+dr*densityL*((lowerShape.lo:Rat)/s)
    let nextU := modelU+dr*densityU*((upperShape.hi:Rat)/s)
    let traceL := modelL-(next.shaped.hi:Rat)/(n*s:Nat)
    let traceU := nextU-(atoms.shaped.lo:Rat)/(n*s:Nat)
    let wL : Rat := 4*3*(1/5)/right^3
    let wU : Rat := 4*(22/7)*(277/1000)/left^3
    let tailL := dr*(i:Rat)*densityL-(next.plain.hi:Rat)/(n*s:Nat)
    let tailU := dr*(i+1:Nat)*densityU-(atoms.plain.lo:Rat)/(n*s:Nat)
    let tailAbs := max (-tailL) tailU
    let hs := (2*(22/7:Rat)*4*(277/1000))^2*dr*2*(2/3-left)*tailAbs^2
    totals := ⟨totals.traceLo + (((dr*min (wL*traceL) (wU*traceL)*1000000000).floor:Int):Rat)/1000000000,
               totals.traceHi + (((dr*max (wL*traceU) (wU*traceU)*1000000000).ceil:Int):Rat)/1000000000, totals.hsEvenSqHi+hs⟩
    atoms := next
    modelL := nextL
    modelU := nextU
  return totals

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem dyadic_signed_cut :
    let b := bounds .dyadic 192 2;
    (-(24/1000) < b.traceLo) ∧ (b.traceHi < -(11/1000)) ∧ b.hsEvenSqHi < (21/1000)^2 := by
  decide +kernel

theorem semiprime_signed_cut :
    let b := bounds .semiprime 192 2
    19/10000<b.traceLo ∧ b.traceHi<9/1000 ∧ b.hsEvenSqHi<(9/1000)^2 := by
  decide +kernel

def deltaSqUpper (t : Target) : Rat :=
  let m := 2
  let s := unit m
  ((densityBox t m).hi:Rat)/s * (((logBox m t.modulus).hi:Rat)/s)^3/t.modulus

theorem two_scales (t : Target) :
    deltaSqUpper t < 1/16 ∧ (13/10:Rat)<((densityBox t 2).lo:Rat)/unit 2 := by
  cases t <;> decide +kernel

end Window.Even.Cuts
