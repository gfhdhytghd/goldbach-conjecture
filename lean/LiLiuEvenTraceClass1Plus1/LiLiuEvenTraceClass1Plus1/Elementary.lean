import Std

namespace Window.Even.Elementary

/-- Positive Taylor prefix, including the term of degree n. -/
def expTerms (x : Rat) (n : Nat) : Rat × Rat :=
  (List.range n).foldl (fun v j =>
    let term := v.1*x/(j+1:Nat)
    (term,v.2+term)) (1,1)

def atanPrefix (q terms : Nat) : Rat :=
  ((List.range terms).map fun j => (-1:Rat)^j / ((2*j+1:Nat)*(q:Rat)^(2*j+1))).sum

def piHigh : Rat := 3141592654/1000000000
def weightHigh : Rat := 276621284/1000000000

/-- Alternating Machin bounds, two root upper bounds by powering, and positive
exponential series give the analytic scalar inputs from the manuscript. -/
theorem elementary_cuts :
    314/100 < 16*atanPrefix 5 12-4*atanPrefix 239 5 ∧
    16*atanPrefix 5 13-4*atanPrefix 239 4 < piHigh ∧
    let fifth : Rat := 1245730940/1000000000
    let fourth : Rat := 1316074013/1000000000
    3<fifth^5 ∧ 3<fourth^4 ∧
    fifth/(expTerms 2 24).2+fourth/(expTerms (5/2) 24).2<weightHigh ∧
    (expTerms 2 16).2+2*(expTerms 2 16).1*2/17<739/100 ∧
    2*33646<3*13^4 ∧ (1/5:Rat)<1/8+1/13 := by decide +kernel

theorem majorant_cuts :
    2*piHigh*(7/16)*weightHigh*(215+1/3) < 16374/100 ∧
    2*piHigh*weightHigh/(23508308449/1000000000+3/4)<717/10000 ∧
    2*piHigh*weightHigh/((9*(314/100))^2/4+3/4)<87/10000 ∧
    35/1000 < (2*(314/100:Rat))/((739/100)*(23508308450/1000000000+3/4)) :=
  by decide +kernel

end Window.Even.Elementary
