import LiLiuEvenTraceClass1Plus1.HalfCuts

namespace Window.Even.Cuts
open Quadrature

/-- Trial values on twelve equal segments, ordered from the Dirichlet end. -/
def heights : Target → Array Nat
  | .dyadic => #[0,2,4,5,5,7,10,14,15,18,30,68,100]
  | .semiprime => #[0,10,19,31,42,54,70,82,91,95,100,97,95]

/-- Lower cut for the signed positive top divided by the singular series.
The exact test is the polygonal interpolant of the integer heights. -/
def trialLower (t : Target) : Rat := Id.run do
  let n := t.modulus
  let s := unit 2
  let v := heights t
  let k := v.size-1
  let mut sq := 0
  let mut der := 0
  for j in List.range k do
    let a := v[j]?.getD 0
    let b := v[j+1]?.getD 0
    sq := sq+a*a+a*b+b*b
    der := der+(max a b-min a b)^2
  let mass : Rat := (sq:Rat)/(18*k:Nat)
  let energy := 5*((5/18:Rat)*(6*k*der:Nat)+(3/4)*mass)
  let mut penalty := 0
  let first := n/2+1
  for j in List.range' first (2*n/3+1-first) do
    let p := mangoldtBase n j
    if p>0 then
      let q := mangoldtBase n (n-j)
      if q>0 then
        let tick := 4*k*n-6*k*j
        let i := tick/n
        let r := tick%n
        let y := (n-r)*(v[i]?.getD 0)+r*(v[i+1]?.getD 0)
        penalty := penalty+(logBox 2 p).hi*(logBox 2 q).hi*y^2
  let densityL : Rat := ((densityBox t 2).lo:Rat)/s
  let disc : Rat := (penalty:Rat)/(n^3*s^2:Nat)
  return 6*(mass-disc/densityL)/energy

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem signed_trial_32768 : 1/2000<trialLower .dyadic := by decide +kernel
theorem signed_trial_33646 : 1/400<trialLower .semiprime := by decide +kernel

/-- Converts a lower Ritz cut and the independently computed square bound
to a ratio against the physical continuum ground eigenvalue. -/
theorem ratio_32768 (top ground S : Rat) (s : 13/10≤S)
    (lo : trialLower .dyadic*S≤top) (hi : top^2≤(bounds .dyadic 192 2).hsEvenSqHi)
    (g : (49/1000)*S≤ground ∧ ground≤(72/1000)*S) :
    ground/150<top ∧ 3*top<ground := by
  have r := signed_trial_32768
  have cap := dyadic_signed_cut.2.2
  have := Rat.mul_lt_mul_of_pos_right r (show 0<S by grind)
  have topHi : top<21/1000 := by
    apply Classical.byContradiction; intro bad
    have := Rat.mul_nonneg (show 0≤top-21/1000 by grind) (show 0≤top+21/1000 by grind)
    grind only
  grind only

theorem ratio_33646 (top ground S : Rat) (s : 13/10≤S)
    (lo : trialLower .semiprime*S≤top) (hi : top^2≤(bounds .semiprime 192 2).hsEvenSqHi)
    (g : (49/1000)*S≤ground ∧ ground≤(72/1000)*S) :
    ground/30<top ∧ 7*top<ground := by
  have r := signed_trial_33646
  have cap := semiprime_signed_cut.2.2
  have := Rat.mul_lt_mul_of_pos_right r (show 0<S by grind)
  have topHi : top<9/1000 := by
    apply Classical.byContradiction; intro bad
    have := Rat.mul_nonneg (show 0≤top-9/1000 by grind) (show 0≤top+9/1000 by grind)
    grind only
  grind only
end Window.Even.Cuts
