import Std

namespace SubUnitAndKPPExplicitGRH1Plus1
namespace Budget

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Taylor sum and geometric bound on the next terms, for nonnegative x < n+2. -/
def expStage (x : Rat) : Nat → Rat × Rat
  | 0 => (1, 1)
  | n+1 =>
    let (t,s) := expStage x n
    let next := t*x/(n+1 : Nat)
    (next,s+next)

def expPair (x : Rat) (n : Nat) : Rat × Rat :=
  let (t,s) := expStage x n
  (s, s+t*x/(n+1 : Nat)/(1-x/(n+2 : Nat)))

def atanTerm (x : Rat) (k : Nat) : Rat := x^(2*k+1)/(2*k+1 : Nat)

def atanPaired (x : Rat) : Nat → Rat
  | 0 => 0
  | m+1 => atanPaired x m + (atanTerm x (2*m) - atanTerm x (2*m+1))

def atanPair (x : Rat) : Rat × Rat := (atanPaired x 4, atanPaired x 4 + atanTerm x 8)

def piLo : Rat := 314159/100000
def piHi : Rat := 314160/100000
def Y₀ : Nat := 2000000000000000000

theorem elementary :
    piLo ≤ 16*(atanPair (1/5)).1-4*(atanPair (1/239)).2 ∧
    16*(atanPair (1/5)).2-4*(atanPair (1/239)).1 ≤ piHi ∧
    2718/1000 < (expPair 1 9).1 ∧ (expPair 1 9).2 < 2719/1000 ∧
    (2719:Nat)^42 < Y₀*1000^42 ∧ (2718:Nat)^43 > 2*Y₀*1000^43 ∧
    (expPair (69/100) 9).2 < 2 ∧ 2 < (expPair (7/10) 9).1 ∧
    (expPair 3 12).2 < 32 ∧ (5/4)*(expPair (3/16) 10).2 < 8/5 ∧
    (7/4)*(expPair (3/16) 10).2 < 9/4 ∧ (expPair (21/16) 12).2 < 4 := by
  decide +kernel

/-- Keeping extra composite factors could only lower the positive product. -/
def smallDivisors : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43]

def keep (p : Nat) : Bool := smallDivisors.all (fun d => d == p || p % d != 0)

def productStep (n p : Nat) : Nat :=
  if keep p then
    let den := (p-1)^2
    n*(den-1)/den
  else n

def fixedProduct : Nat :=
  (List.range 1023).foldl (fun n j => productStep n (2*j+3)) 20000000000

theorem twinProduct : fixedProduct = 13203987106 := by decide +kernel

theorem twinTail :
    (13203987106:Rat)/10000000000 * (1-1/4092) > 33/25 ∧
    (3700:Nat)^2 ≤ 1400000000/100-1 ∧ (37000:Nat)^4 ≤ Y₀ ∧
    (1400000000:Nat)^2 ≤ Y₀ := by decide +kernel

def core : Rat := 19/250
def outer : Rat := 2/5
def gap : Rat := 3819/10000
def moment : Rat := 523/1000
def singleBlockConstant : Rat := 17/20
def globalConstant : Rat := 2/3
def shortConstant : Rat := 60000000000000

theorem gammaGeometry :
    1 ≤ 2*(5/7:Rat)^2 ∧ (1 - 2*(1-5/7)/((6/7)*piHi^2))^2 ≤ (7/8:Rat) ∧
    (1+4/piLo^2)/(5/7) ≤ 2 ∧
    (4*piHi*(7/8))^2 ≤ 3*(252/100:Rat)^4 ∧
    (1/100:Rat)^2+((7/8)*2*piHi*(2/125))^2 ≤ (89/1000:Rat)^2 ∧
    (252/100:Rat)/(7/8) ≤ 288/100 ∧
    (288/100:Rat)*(9/2)/(2*piLo) ≤ (expPair (3/4) 12).1 ∧
    8*((2:Rat)-5/7)^2 ≤ 16 := by decide +kernel

theorem amplitudes :
    16/(37000*42:Rat)+20*43/1400000000 ≤ 2/100000 ∧
    8*(1/2+(1/42:Rat))/((69/100)*42) ≤ (2/5:Rat)^2 ∧
    1/(2*piLo*(2/125)) ≤ 100 ∧
    (6/7:Rat)^2*(252/100)*(1/2+3/(4*42))^2/piLo ≤
      (outer-2/100000-(2/5)*100/37000)^2 ∧
    (6/7:Rat)^2*(89/1000)*(1/2+3/(4*42))^2/piLo ≤ (core-2/100000)^2 ∧
    0 < outer-2/100000-(2/5:Rat)*100/37000 ∧ 2/100000 < core ∧
    6/(10^9:Rat)+(10+2*43)/10^18 ≤ 1/1000 := by decide +kernel

theorem mainTerm :
    (29/100:Rat)*(expPair (37/80) 15).2 ≤ 37/80 ∧
    (29/100:Rat)*(expPair (37/20) 18).2 ≤ 37/20 ∧
    (8/5:Rat)*(1/100)/(2*piLo^2*(2/125)) ≤ (29/100)*(2/5) ∧
    (4:Rat)*(1+3/2) ≤ 10 ∧
    (4:Rat)*(3/2)*44^2/1400000000 ≤ 1/100000 ∧
    gap+1/100000 ≤ (29/100:Rat)*(33/25-10/3700)-1/(2*piLo^2*(2/125)*37000)
    := by decide +kernel

theorem globalBudget :
    (501/1000:Rat)+(9/16)*core^2/(outer^2-core^2) ≤ moment ∧
    (34/25:Rat)^2 ≤ 37/20 ∧
    outer^2*moment ≤ gap^2*(34/25)*singleBlockConstant/2 ∧ singleBlockConstant < 1
    := by decide +kernel

theorem compactArc :
    3*33+64 ≤ 164 ∧ 4*164+12*51+16*3 ≤ 2000 ∧
    64*24*6*33 ≤ 552^2 ∧ 2*(20000/32:Rat)^2 ≤ 884^2 ∧
    2*10^2 ≤ 20^2 ∧ (552+884+20)^2 ≤ 3000000 ∧
    6*3000000+8 ≤ 20000000 ∧ 4*(9/4:Rat)/piLo^2 ≤ 1 := by decide +kernel

theorem shortBudget :
    (9/100:Rat)+1/100000+1/256 ≤ (1/4)*(2/5) ∧
    12*8*20000000*64*(3/2:Rat)^3 ≤ shortConstant*(9/100)^2 ∧
    1025 ≤ shortConstant := by decide +kernel

theorem contourBudgets :
    (4+(5/2:Rat)*(7/10))/(2+7/5) ≤ 7/4 ∧ piHi*(8/3)^2 < 36 ∧
    (3/5:Rat) ≤ (3/2)/(9/4+1/4) ∧ (2+7/4+6/8:Rat) ≤ 9/2 ∧
    (2+(11+7)/2+7/4:Rat) ≤ 13 ∧ 2 ≤ piLo ∧
    (1/15:Rat) ≤ 2*(1-5/7)/((6/7)*piHi^2) ∧
    4*(252/100:Rat)+288/100 ≤ 14 ∧ 14 ≤ (expPair 3 12).1 ∧
    1+(288/100:Rat) ≤ 41/10 ∧ 41/10 ≤ (expPair 2 12).1 ∧
    1/(69/100:Rat)+1/42 ≤ 2 ∧ 32*piHi ≤ 16^2 ∧ 252/100 ≤ (expPair 1 9).1
    := by decide +kernel

theorem remainingScalarBudgets :
    (1001/2000:Rat) ≤ 501/1000 ∧ (44/(69/100):Rat) ≤ 1000 ∧
    2 ≤ (3/2:Rat)^2 ∧ 1000^6 ≤ Y₀ ∧ 39 ≤ (expPair 1 12).1^4 ∧
    2*piHi < 8 ∧ 16 < (expPair 3 12).1 ∧ 32 < (expPair 4 12).1 ∧
    2*4 < 32 ∧ (132001/100000:Rat) < (13203987106/10000000000)*(1-1/4092) ∧
    (33/25:Rat) < 132001/100000 ∧ (2000000000:Rat) ≤ shortConstant
    := by decide +kernel

end Budget
end SubUnitAndKPPExplicitGRH1Plus1
