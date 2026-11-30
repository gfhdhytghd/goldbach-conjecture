prelude
import Init.Grind
import Init.Grind.Ordered.Rat
import Init.GrindInstances.Ring.Rat
import Init.GrindInstances.Ring.Nat
import Init.GrindInstances.Ring.Int

namespace Sub17150PowerSavingShort1Plus1

def shortBoundary : Rat := 247/1325
def thetaBoundary : Rat := (17/30) * shortBoundary

/-- Eliminate the length term of the complementary mean. -/
theorem peel {F R f m t e : Rat} (bad : 1-e ≤ R+2*F)
    (small : 2*f+2*e < m)
    (mean : R+2*(F-f) ≤ t+e ∨ R+2*(F-f) ≤ 1-m+e) :
    1-t-2*e ≤ 2*f := by grind

/-- The same length term in the complementary reflection bound. -/
theorem reflection {F R f m t e : Rat} (bad : 1-e ≤ R+2*F)
    (small : 2*f+2*e < m)
    (lv : R ≤ 1-m-2*(F-f)+e ∨ R ≤ t+1-m-6*(F-f)+e) :
    4*F-6*f ≤ t-m+2*e := by grind

theorem smallestPairGM {F R f m t e : Rat} (bad : 1-e ≤ R+2*F)
    (small : 2*f+2*e < m) (short : 1/3 ≤ m) (height : 4/5 ≤ t)
    (gm : R ≤ 1-m-2*(F-f)+e ∨ R ≤ (8/5)*(1-m)-4*(F-f)+e ∨
       R ≤ t+(2/5)*(1-m)-4*(F-f)+e) :
    R+4*(F-f) ≤ t+(2/5)*(1-m)+e := by grind

theorem heightThree {F t e : Rat} (lower : 3*(1-t-2*e) ≤ 2*F)
    (upper : 6*F ≤ 3*t-1+6*e) : 5/6-2*e ≤ t := by grind

theorem heightFour {F t e : Rat} (lower : 4*(1-t-2*e) ≤ 2*F)
    (upper : 10*F ≤ 4*t-1+8*e) : 7/8-2*e ≤ t := by grind

theorem heightFive {F t e : Rat} (lower : 5*(1-t-2*e) ≤ 2*F)
    (upper : 14*F ≤ 5*t-1+10*e) : 9/10-2*e ≤ t := by grind

theorem fiveProjection {t h e : Rat} (he : 0 ≤ e) (ht : 9/10-2*e ≤ t)
    (split : h+t/2-e ≤ 1-2*(h-e)) : h ≤ 11/60+2*e := by grind

/-- p is the mass of whichever pair fails the length split in a quadruple. -/
theorem fourProjection {F f p t h e : Rat} (he : 0 ≤ e)
    (pair : p ≤ 2*t-8*F+6*f+4*e) (comp : f ≤ F-(1-t-2*e))
    (allPeel : 2*(1-t-2*e) ≤ F) (large : h+t/2-e ≤ p)
    (size : p ≤ 1-2*(h-e)) : h ≤ 13/70+2*e := by grind

/-- The largest singleton fits the split unless the window is already short. -/
theorem tripleLengths {R F f m t h e : Rat}
    (bad : 1-e ≤ R+2*F) (he : 0 ≤ e) (_floorT : 1-h ≤ t)
    (size : m ≤ 1-2*(h-e)) (fourth : R+4*f ≤ t+e)
    (gm : R+4*(F-f) ≤ t+(2/5)*(1-m)+e)
    (split : h+t/2-e ≤ m ∨ h+t/2-e ≤ 1-m) :
    h ≤ 5/28+2*e ∨ (m ≤ 1-h-t/2+e ∧ 2*m ≤ t+2*e) := by grind

/-- The three active rows of the dual certificate. F is the sum of the levels. -/
theorem tripleProjection {h t F R f m e : Rat}
    (he : 0 ≤ e) (bad : 1-e ≤ R+2*F) (long : 1/3 ≤ m)
    (varSum : 3*h-12*e ≤ 2*F) (varLargest : h-4*e ≤ 2*F-4*f)
    (gm : R+4*(F-f) ≤ t+(2/5)*(1-m)+e)
    (localSum : 2*F ≤ 1/2-3*(h+t-1)+(3*13/84)*(1-h)+3*e) :
    h ≤ shortBoundary+4*e := by unfold shortBoundary; grind

theorem tripleVariance {h t F R f e : Rat} (bad : 1-e ≤ R+2*F)
    (variance : R+(h+t-1)+4*f ≤ t+3*e) : h-4*e ≤ 2*F-4*f := by grind

theorem sumLocal {m n l f g k t h e : Rat} (total : m+n+l=1)
    (a : 2*f ≤ m/2-(h+t-1)+(13/84)*(1-h)+e)
    (b : 2*g ≤ n/2-(h+t-1)+(13/84)*(1-h)+e)
    (c : 2*k ≤ l/2-(h+t-1)+(13/84)*(1-h)+e) :
    2*(f+g+k) ≤ 1/2-3*(h+t-1)+(3*13/84)*(1-h)+3*e := by grind

theorem activeContact :
    let h := shortBoundary
    let t := h+11/15
    let m : Rat := 1/3
    let f := h/2
    let R := 1-6*f
    let B := h+t-1
    R+6*f=1 ∧ R+B+4*f=t ∧ R+8*f=t+(2/5)*(2*m) ∧
      2*f=m/2-B+(13/84)*(t-B) ∧
      R+4*f ≤ t ∧ R+12*f ≤ 2*t ∧ f ≤ (13/84)*t ∧
      R+6*f ≤ t/2+2*m ∧ R+4*f ≤ (2/3)*(R-B+t) ∧
      h+t/2 ≤ 2*m ∧ 1-h ≤ t ∧ t < 1 := by decide +kernel

theorem separation :
    (5/28 : Rat) < shortBoundary ∧ (13/70 : Rat) < shortBoundary ∧
    (11/60 : Rat) < shortBoundary ∧ shortBoundary < 10/51 ∧
    thetaBoundary = 4199/39750 ∧ thetaBoundary < 1/9 := by decide +kernel

end Sub17150PowerSavingShort1Plus1
