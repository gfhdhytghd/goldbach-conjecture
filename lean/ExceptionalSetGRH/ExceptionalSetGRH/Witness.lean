import ExceptionalSetGRH.RationalBounds

/-! Numerical witness. Every displayed endpoint is checked against its source
expression. Tables of integer roots are witnesses, checked by powering. -/
namespace ExceptionalSetGRH.Witness
open Bounds

def cutoff : Nat := 4000000000000000000
def rootY : Rat := 2000000000
def rho : Rat := 33/40
def alpha : Rat := 1600/1089
def a : Rat := 31/80
def b : Rat := (1+rho^2)/2-a
def r : Rat := 129/400
def x0 := a-r
def x1 := b+r
def c : Rat := (a+b)/2+9/200*(x1-x0)
def pivot : Rat := (a+b)/2-31/400*(x1-x0)
def sigma : Rat := 3/2
def h : Rat := 1/100
def width : Rat := 2/125
def hmin := h-1/rootY
def mass := b-a+2*r/3
def positiveCube (x : Rat) := (max 0 x)^3
def overlap : Rat :=
  let d := (1-rho^2)/2
  let l := b-a+r
  l-d-positiveCube (r-d)/(3*r^2) +
    (positiveCube (r-l+d)+positiveCube (r-l-d))/(6*r^2)

theorem geometry :
    alpha*rho^2 = 1 ∧ 1/128 ≤ x0 ∧ x0 < a ∧ a < c ∧ c < b ∧ b < x1 ∧
    x1 ≤ 1 ∧ 0 < pivot ∧ pivot < 1 ∧ 2*h*width < 1 ∧
    32^4 ≤ h*rootY-1 ∧ rootY^2 = (cutoff : Rat) ∧ 0 < hmin ∧
    a+b = (1+rho^2)/2 ∧ (1-rho^2)/2 ≤ b-a+r := by decide +kernel

/-- Signed truncated-power formula for the trapezoid convolved with itself.
On a parameter cell, choose the monotone endpoint separately for each sign. -/
private def splineBound (left right : Rat) (n : Nat) (lower : Bool) : Rat :=
  let knots : List (Rat × Rat) := [(x0,1),(a,-1),(b,-1),(x1,1)]
  (knots.flatMap fun (x,s) => knots.map fun (y,t) =>
    let endpoint := if decide (0 < s*t) == lower then left else right
    s*t*(max 0 (endpoint^2-x-y))^n).sum

private def ratioCell (j : Nat) : Bool := Id.run do
  let step := (rho-2/3)/8
  let left := (2/3:Rat)+j*step
  let right := left+step
  let derivLo := splineBound left right 2 true/(2*r^2)
  let heightHi := splineBound left right 3 false/(6*r^2)
  return decide (0 < derivLo ∧ 1/16 < 4*left*(1-right)*derivLo-heightHi)

theorem ratio_optimality_cells :
    (2/3:Rat)^2 ≤ x0+a ∧ 2/3 < rho ∧ rho < 12/13 ∧
    (List.range 8).all ratioCell = true := by decide +kernel

private def integrateTerm (lo hi coeff : Rat) (n : Int) : Rat :=
  if n = -1 then
    let box := logBox (hi/lo)
    coeff * (if 0 ≤ coeff then box.hi else box.lo)
  else coeff * (hi^(n+1) - lo^(n+1))/(n+1 : Int)

private def integrateSquare (lo hi a₀ a₁ a₂ : Rat) (shift : Int) : Rat :=
  let coeff := [a₀^2, 2*a₀*a₁, a₁^2+2*a₀*a₂, 2*a₁*a₂, a₂^2]
  (coeff.zipIdx.map fun (v,i) => integrateTerm lo hi v (i+shift)).sum

inductive Moment | mass | derivative | variance

private def piece (kind : Moment) (lo hi intercept slope : Rat) : Rat :=
  let left := hi ≤ c
  let shift : Int := if left then -2 else 2
  let factor : Rat := if left then c^2 else 1/c^2
  let s := if left then 1-sigma else sigma
  factor * match kind with
    | .mass => integrateSquare lo hi intercept slope 0 shift
    | .derivative => integrateSquare lo hi (s*intercept) ((s+1)*slope) 0 shift
    | .variance => integrateSquare lo hi (-pivot*intercept) (intercept-pivot*slope) slope shift

def moment (kind : Moment) : Rat :=
  piece kind x0 a (-x0/r) (1/r) + piece kind a c 1 0 +
  piece kind c b 1 0 + piece kind b x1 (x1/r) (-1/r)

def i0 : Rat := 1023589/2000000
def i1 : Rat := 4382957/2500000
def i2 : Rat := 105017/10000000
def deriv : Rat := 18508269/10000000
def phase : Rat := 9000423/10000000
def Q : Rat := 110953/80000
def Qcore : Rat := 58627/2500000
def conductor : Rat :=
  max 1 (max (Q*(1+max ((sigma+1)/deriv) (2*piHi*pivot/phase)))
             (Qcore+(sigma+1)*h+2*piHi*pivot*width))

theorem mellin_moments :
    moment .mass ≤ i0 ∧ moment .derivative ≤ i1 ∧ moment .variance ≤ i2 ∧
    0 < i0 ∧ 0 < deriv ∧ 0 < phase ∧ i1 ≤ i0*deriv^2 ∧
    4*piHi^2*i2 ≤ i0*phase^2 ∧ 0 < Q ∧ 0 < Qcore ∧
    (2*deriv*phase)^2 ≤ 3*Q^4 ∧ (deriv*h)^2+(phase*width)^2 ≤ Qcore^2 ∧
    Q ≤ deriv ∧ Q < phase*rootY := by decide +kernel

private def scale : Nat := 10000000

/-- (n, floor(scale * sqrt(n))) with explicit ordering for the zeta sums. -/
private def squares : List (Nat × Nat) :=
  [(1, 10000000),
   (2, 14142135),
   (3, 17320508),
   (4, 20000000),
   (5, 22360679),
   (6, 24494897),
   (7, 26457513),
   (8, 28284271),
   (9, 30000000),
   (10, 31622776),
   (11, 33166247),
   (12, 34641016),
   (13, 36055512),
   (14, 37416573),
   (15, 38729833),
   (16, 40000000),
   (17, 41231056)]

private def rootChecks (n k value : Nat) : Bool :=
  decide (value^k ≤ n*scale^k ∧ n*scale^k < (value+1)^k)

private def lowerRoot (n : Nat) : Rat := (n:Rat)/scale
private def upperRoot (n : Nat) : Rat := ((n+1:Nat):Rat)/scale

def J : Rat := 7588169/5000000

private def eulerUpper : Rat :=
  let head := squares.take 16
  let top := (head.map fun (n,v) => (logBox n).hi/(n*lowerRoot v)).sum +
    (2*(logBox 16).hi+4)/4
  let bottom := (head.map fun (n,v) => 1/(n*upperRoot v)).sum +
    2/upperRoot (squares.getLast! |>.2)
  top/bottom

theorem zeta_bound :
    squares.map Prod.fst = List.range' 1 17 ∧
    squares.all (fun (n,v) => rootChecks n 2 v) = true ∧
    eulerUpper ≤ J ∧
    1/sigma + 1/(sigma-1) + (logBox 19).hi/2 < logLo/4 ∧
    (2*sigma-1)/256 ≤ 3/256 := by decide +kernel

def intercept := 1/4+(J+3/256-918/1000+(logBox conductor).hi/2)/logLo
def delta := 1/(2*logLo)
def Ps : Rat := 1023589/1570795
def Pz : Rat := 2431936984344622262170223/9172044500000000000000000

theorem poisson_bound :
    Ps = 4*i0/piLo ∧ piHi*intercept^2+4*intercept*delta+4*delta^2 ≤ Pz ∧
    0 ≤ J+3/256-918/1000+(logBox conductor).hi/2 := by decide +kernel

/-- Prime, lower scaled fourth root, lower scaled sixteenth root. -/
private def smallPrimes : List (Nat × Nat × Nat) :=
  [(2, 11892071, 10442737),
   (3, 13160740, 10710754),
   (5, 14953487, 11058230),
   (7, 16265765, 11293241),
   (11, 18211602, 11616814),
   (13, 18988289, 11738739),
   (17, 20305431, 11937216),
   (19, 20877976, 12020488),
   (23, 21899387, 12164884),
   (29, 23205957, 12342407),
   (31, 23596110, 12393960),
   (37, 24663257, 12531775),
   (41, 25304395, 12612436),
   (43, 25607496, 12650036),
   (47, 26183304, 12720556),
   (53, 26981678, 12816435),
   (59, 27714880, 12902630),
   (61, 27946823, 12929541),
   (67, 28610055, 13005578),
   (71, 29027831, 13052798),
   (73, 29230127, 13075481),
   (79, 29813075, 13140191),
   (83, 30183494, 13180818),
   (89, 30714786, 13238441),
   (97, 31382889, 13309852),
   (101, 31701538, 13343510),
   (103, 31857325, 13359872),
   (107, 32162214, 13391723),
   (109, 32311463, 13407232),
   (113, 32603904, 13437466),
   (127, 33569968, 13535918)]

private def primeTrial (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range' 2 (n-2)).all fun d => n%d != 0

private def localMoment (row : Nat × Nat × Nat) : Rat :=
  let (p,a,b) := row
  let power := p/lowerRoot a
  let divides := (1+(power-1)/p)/lowerRoot b
  let coprime := if p=2 then 0 else 1+(power+1)/((p:Rat)*(p-2:Nat))
  roundUp (max divides coprime) 100000

def singularLower : Rat := 329/250
def momentUpper : Rat := 60

theorem euler_products :
    smallPrimes.map Prod.fst = (List.range 128).filter primeTrial ∧
    smallPrimes.all (fun (p,a,b) => rootChecks p 4 a && rootChecks p 16 b) = true ∧
    (9/4:Rat)*(smallPrimes.map localMoment).prod ≤ momentUpper ∧
    singularLower ≤ 2*(smallPrimes.tail.map (fun (p,_,_) =>
      (1:Rat)-1/((p:Rat)-1)^2)).prod*(1-1/252) ∧
    (4/3:Rat)^16 < 128 ∧ 3^4 < 127 ∧ 32^4 < 128^3 ∧
    (33/32:Rat)*(128/126) < 11/10 := by decide +kernel

theorem squarefree_mass_bounds :
    (6/5:Rat)^4 ≥ 2 ∧ (142/100:Rat)^2 ≥ 2 ∧
    (132/100:Rat)^4 ≥ 3 ∧ (174/100:Rat)^2 ≥ 3 ∧
    1+((6/5:Rat)+142/100)/2 ≤ 231/100 ∧
    1+((132/100:Rat)+174/100)/6 ≤ 152/100 ∧
    (231/100:Rat)*(152/100)*(9/2) < 16 ∧
    (5/2:Rat)^2 < 3*(29/20)^2 ∧
    (logBox 2).hi/2+(logBox 3).hi/6+5*((logBox 3).hi+1)/24 < 1 ∧
    (expUpper 3)*h < 1 := by decide +kernel

def tail : Rat := 1167/400000
def arc : Rat := 231/625000
def D : Rat := 4*logHi^2/rootY
def coreResidual : Rat := 1/1000000
def outerResidual := coreResidual + (38/(100*44721))*max (1/(piLo*width)) ((b-a+r)/h)
def U : Rat := 4898509/10000000
def Ucore : Rat := 636549/10000000
def M : Rat := 2827209/10000000
def g : Rat := 1412321/5000000
def segment : Rat := 8502741/10000000
def C0 : Rat := 4859/1000

theorem finite_errors :
    44721^2 ≤ (2000000000:Nat) ∧
    4/(logLo*(logBox 2).lo) < (38/100:Rat)^2 ∧
    (32+4*logHi^2)/(rootY*logLo) < coreResidual ∧
    logHi^2/(4*piLo*rootY) < coreResidual ∧
    logHi/(logBox 2).lo < 1000 ∧ 1000^6 ≤ cutoff ∧
    (let z : Rat := 15376457/10000000000000
     let hm : Rat := 3162277/10000000
     let hp : Rat := 1581139/5000000
     1 ≤ z^16*(cutoff:Rat)^5 ∧ hm^4 ≤ hmin ∧ h ≤ hp^4 ∧
     momentUpper*z ≤ tail*hm^3 ∧ 2*momentUpper*z*hp ≤ arc*piLo^2*width) :=
  by decide +kernel

def mainLower := singularLower*(overlap*(1-tail)-arc)
def hMultiplier := U^2*Ucore^2/(U^2-Ucore^2)

/-- Before rounding the supremum constants, (4) and the ratio of the two
quadratic polynomials in β give this sampling bound. -/
def rawSampling :=
  2/Bounds.piLo * (moment .mass + max (moment .derivative/deriv^2)
    (4*Bounds.piHi^2*moment .variance/phase^2))

def rawDensity :=
  let j := 1/4+(eulerUpper+3/256-918/1000+(Bounds.logBox conductor).hi/2)/Bounds.logLo
  Bounds.piHi*j^2+4*j*delta+4*delta^2

def outerPower := 4*(rawSampling*rawDensity)^4*(deriv*phase)^2
def corePower := (rawSampling*rawDensity)^2*((deriv*h)^2+(phase*width)^2)

def rawSingular := 2*(smallPrimes.tail.map (fun (p,_,_) =>
  (1:Rat)-1/((p:Rat)-1)^2)).prod*(1-1/252)
def rawMoment := (9/4:Rat)*(smallPrimes.map localMoment).prod
def rawTail := rawMoment*(15376457/10000000000000)/(3162277/10000000)^3
def rawArc := 2*rawMoment*(15376457/10000000000000)*(1581139/5000000)/(Bounds.piLo^2*width)

/-- Connect the analytic expressions (quadratures, elementary function
enclosures and Euler products) to the rounded budgets used by K1. -/
structure Calibration : Prop where
  sampling : 0 ≤ rawSampling ∧ rawSampling ≤ Ps
  density : 0 ≤ rawDensity ∧ rawDensity ≤ Pz
  outerPos : 0 ≤ Ps*Pz*Q
  corePos : 0 ≤ Ps*Pz*Qcore
  outer : outerPower ≤ 3*(Ps*Pz*Q)^4
  core : corePower ≤ (Ps*Pz*Qcore)^2
  product : singularLower ≤ rawSingular
  tail : rawTail ≤ Witness.tail
  arc : rawArc ≤ Witness.arc

theorem calibration : Calibration := by constructor <;> decide +kernel

/-- Rational inequalities used by the field-generic Bessel reduction. -/
structure Budgets : Prop where
  outerRoom : 0 ≤ U-outerResidual
  coreRoom : 0 ≤ Ucore-coreResidual
  outerSq : Ps*Pz*Q ≤ (U-outerResidual)^2
  coreSq : Ps*Pz*Qcore ≤ (Ucore-coreResidual)^2
  corePos : 0 < Ucore
  separate : Ucore < U
  coreResidualPos : 0 ≤ coreResidual
  outerResidualPos : 0 ≤ outerResidual
  multiplierPos : 0 ≤ hMultiplier
  multiplierEq : (U^2-Ucore^2)*hMultiplier = U^2*Ucore^2
  massBudget : U^2*(mass+coreResidual)+hMultiplier*(mass/2) ≤ U^2*M
  singularPos : 0 < singularLower
  overlapPos : 0 < overlap
  tailPos : 0 ≤ tail
  tailSmall : tail < 1
  lowerPos : 0 ≤ overlap*(1-tail)-arc
  gapPos : 0 < g
  gapBudget : g+D ≤ mainLower
  segmentBudget : U^2*M ≤ segment*g^2
  globalBudget : segment ≤ C0*(1-rho)
  ratioPos : 0 < rho
  ratioSmall : rho < 1
  coefficientPos : 0 < C0

theorem bessel_budgets : Budgets := by constructor <;> decide +kernel

end ExceptionalSetGRH.Witness
