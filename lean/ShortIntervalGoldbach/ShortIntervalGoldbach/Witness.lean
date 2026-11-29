import ShortIntervalGoldbach.Basic

namespace ShortIntervalGoldbach.Witness

def piLo : Rat := 157/50
def piHi : Rat := 22/7
def logLo (t : Rat) := 2*(t+t^3/3)
def logHi (t : Rat) := logLo t + 2*t^5/(5*(1-t^2))

def atanPoly (x : Rat) (n : Nat) : Rat :=
  ((List.range n).map (fun (j : Nat) => (-1:Rat)^j*x^(2*j+1)/(2*j+1))).sum

theorem elementary_endpoints :
    piLo ≤ 16*atanPoly (1/5) 4-4*atanPoly (1/239) 1 ∧
    16*atanPoly (1/5) 3-4*atanPoly (1/239) 2 ≤ piHi ∧
    69/100 ≤ logLo (1/3) ∧ logHi (1/3) ≤ 1387/2000 ∧
    42 ≤ 56*logLo (1/3)+18*logLo (1/9) ∧
    56*logHi (1/3)+18*logHi (1/9) ≤ 43 ∧
    (2:Nat)^61 ≤ 4000000000000000000 ∧ 4000000000000000000 ≤ (2:Nat)^62 ∧
    (62:Rat)*(1387/2000) ≤ 43 ∧ (14:Rat)*(7/10) ≤ 10 := by decide +kernel

def rampMoment (j : Nat) : Rat := (1-1/(2:Rat)^(j+1))/(j+1)
def halfMoment (j : Nat) : Rat :=
  1/((2:Rat)^(j+1)*(j+1)) + 4*(rampMoment j-2*rampMoment (j+1)+rampMoment (j+2))
def envelope (j : Nat) : Rat :=
  2*halfMoment j + (23/18)*halfMoment (j+1) + halfMoment (j+2)/16

def I0 := envelope 0
def I2 := envelope 2
def I1 : Rat := (9/256)*I0+2+(32/5)*((9/8:Rat)^5-(17/16:Rat)^5)
def b1 : Rat := 1737/1000
def b2 : Rat := 2671/1000
def Q : Rat := 2315/1000
def Qc : Rat := 653/1000
def c : Rat := 27/100
def u : Rat := 17/100
def delta : Rat := 17/100
def cmin : Rat := c-2/42^3
def Pz : Rat := piHi/4+2/84+4/84^2
def K : Rat := 4*I0*Pz/piLo
def ec : Rat := 1/1000000
def eo : Rat := ec+(3/42^2)*max (1/(8*piLo*u)) (3/(2*c))
def outer : Rat := 1985/1000
def core : Rat := 1049/1000
def massS : Rat := 151/100
def massM : Rat := 4/3
def ell : Rat := 1+1/(8*42)
def pc : Rat := outer^2*core^2/(outer^2-core^2)
def energyCap : Rat := outer^2*massS+pc*massM

theorem quadrature_and_lattice :
    2*halfMoment 0 = 4/3 ∧ I0 = 28217/17280 ∧ I1 = 242039/49152 ∧ I2 = 2377/8064 ∧
    I1 ≤ I0*b1^2 ∧ (2*piHi)^2*I2 ≤ I0*b2^2 ∧
    4*b1^2*b2^2 ≤ 3*Q^4 ∧ (b1*c)^2+(b2*u)^2 ≤ Qc^2 ∧
    Qc ≤ Q ∧ Q ≤ 2*b1 ∧ Q < b2*42^3/2 ∧ 2*c*u ≤ 1 ∧
    0 < cmin ∧ 10000 ≤ c*42^3/2-1 := by decide +kernel

theorem poisson_calibration :
    (7/5:Rat)^2 < 2 ∧ ((7/10)/(2*(7/5))+(2*(7/10)+4)/(7/5))/(1+7/5:Rat) ≤ 7/4 ∧
    (Q+5/8)/2000000000 + 4*piHi*Q/(b2*42^3) ≤ 1/4096 ∧
    (8/3:Rat)+7/4 ≤ 7*(69/100) ∧ ell/(2*(69/100)) ≤ 1 ∧
    (5:Rat)*43/2000000000 ≤ ec ∧ 0 ≤ eo ∧ eo < outer ∧ ec < core ∧
    K*Q ≤ (outer-eo)^2 ∧ K*Qc ≤ (core-ec)^2 ∧
    K*b1 ≤ 9 ∧ ell*(3/2+8/42^2) ≤ massS := by decide +kernel

def smallPrimes : List Nat :=
  (List.range 32).filter fun p =>
    decide (2 ≤ p) && (List.range' 2 (p-2)).all (fun d => p % d != 0)

def singularLower : Rat :=
  2*((smallPrimes.filter (· > 2)).map (fun (p : Nat) => 1-1/((p:Rat)-1)^2)).prod*(1-1/60)
def meanUpper : Rat :=
  (smallPrimes.map (fun (p : Nat) => 1+1/((p:Rat)*(p-1:Rat)))).prod/(1-1/60)

def arc : Rat := c/(2*piLo^2*u)
def D : Rat := 3/50
def gap : Rat := 199/200
def divMass : Rat := 21/20
def good : Rat := 807/100
def bad : Rat := 273/100
def weightTail : Rat := 1/delta
def weightEnergy : Rat := 1/gap^2

theorem euler_calibration :
    smallPrimes = [2,3,5,7,11,13,17,19,23,29,31] ∧
    (653/500:Rat) ≤ singularLower ∧ meanUpper ≤ 2 ∧
    (3:Rat) ≤ 5*(69/100) ∧ (8:Rat) ≤ 5*(1+69/100) ∧
    (81/16:Rat) ≤ 5*(2*69/100) ∧ (7/10:Rat) ≤ 2*(69/100) ∧
    1+2/42+8/(42:Rat)^4 ≤ divMass ∧
    (1250:Nat)^3 ≤ 2000000000 ∧ (17/16:Rat)^2 ≥ 9/8 ∧ (21/20:Rat)^3 ≥ 9/8 ∧
    17/16+(21/20)*ell*43/((69/100)*1250) ≤ 6/5 ∧ 2*(6/5)*ell^2/42 ≤ D := by decide +kernel

/-- The numerical implications used by the real-field assembly. -/
structure Budget : Prop where
  outside : K*Q ≤ (outer-eo)^2
  inside : K*Qc ≤ (core-ec)^2
  outerRoom : 0 ≤ outer-eo
  coreRoom : 0 ≤ core-ec
  outerResidual : 0 ≤ eo
  coreResidual : 0 ≤ ec
  sep : 0 ≤ outer^2-core^2
  strictSep : 1/100 ≤ outer^2-core^2
  splitEq : (outer^2-core^2)*pc = outer^2*core^2
  multiplier : 0 ≤ pc
  gapBudget : gap+D+arc+delta ≤ singularLower
  positiveMain : 1 ≤ singularLower-delta
  gapPos : 0 ≤ gap
  tailPos : 0 ≤ weightTail
  energyPos : 0 ≤ weightEnergy
  tailUnit : 1 ≤ weightTail*delta
  energyUnit : 1 ≤ weightEnergy*gap^2
  goodBudget : weightEnergy*energyCap ≤ good
  badBudget : weightTail*5*divMass ≤ bad*42*cmin

theorem budget : Budget := by constructor <;> decide +kernel

theorem final_calibration :
    (9/4)*(good+bad) = 243/10 ∧ (9/4)*good ≤ 19 ∧
    (9/8)*divMass*weightTail*(107/100) ≤ 8 ∧
    4*(43:Nat)^3 ≤ 2000000000 ∧ 4*(43:Nat)^6 ≤ 13*2000000000 ∧
    13*(243/10:Rat)/42^2 ≤ 9/50 ∧ 4*(243/10:Rat) = 486/5 := by decide +kernel

end ShortIntervalGoldbach.Witness
