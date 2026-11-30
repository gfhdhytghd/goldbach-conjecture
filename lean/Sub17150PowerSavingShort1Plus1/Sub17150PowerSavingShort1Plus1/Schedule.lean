prelude
import Sub17150PowerSavingShort1Plus1.Envelope

namespace Sub17150PowerSavingShort1Plus1

def conductor (a : Rat) := if 1/5000000 ≤ a/400 then 1/5000000 else a/400
def rate (a : Rat) := conductor a/160

theorem schedule {a : Rat} (ha : 0 < a) (cap : a ≤ 1/128) :
    let w := conductor a
    let y : Rat := 17/30+a
    let b := thetaBoundary+a
    let l := w/40
    let g := l/4
    0 < w ∧ 400*w ≤ a ∧ w ≤ 1/5000000 ∧
    shortBoundary*y + 10000*l < b ∧ 5*b < y ∧
    y-b+10*l < 47/100 ∧ 2*y-(12/5)*(y-b+10*l) > 1/40 ∧
    4*l+g < w/9 ∧ 4*l+g < (1/250000)/80 ∧
    g=rate a ∧ l/2-g=g := by
  dsimp [conductor, rate, thetaBoundary, shortBoundary]
  split <;> (repeat' apply And.intro) <;> grind

theorem orient {a m n : Rat} (sum : m+n=1) (order : n ≤ m)
    (top : m ≤ 17/30) :
    a ≤ 17/30+a-m ∧ 1/15+a ≤ 17/30+a-n := by grind

theorem derivativeTwelve :
    (12*(1/16 : Rat)-3/5)/132 > 1/20000 ∧ (1/16 : Rat)/132 > 1/20000 ∧
    2*(1/16 : Rat)/(12*132) > 1/20000 := by decide +kernel

/-- Two independent zero detectors. All entries are exponents in X. -/
def detectorFits (eta v w u z c : Rat) : Prop :=
  4*(1/5000000) + (445/100)*(47/100)*eta < c ∧
  z*(1-v) > u+2*w+c ∧ u*(1-2*v) > 2*w+c
instance (eta v w u z c : Rat) : Decidable (detectorFits eta v w u z c) := by
  unfold detectorFits; infer_instance

theorem detectorMargins :
    detectorFits (1/10000) (1/10) (1/20000) (9/10000) (17/10000) (1/4500) ∧
    detectorFits (64/10000) (1/10) (1/2000) (26/1000) (1/20) (14/1000) ∧
    (64/10000 : Rat)^2 > 1/25000 ∧
    (201/100 : Rat)*(434/1000)/(1-6/250000) < 7/8 ∧
    (1/8 : Rat)*(1-7/8) > 14/1000 ∧
    (1/250000 : Rat)*(1-(201/100)*(434/1000))-2/5000000 > 1/20000000 :=
  by decide +kernel

theorem constantRate {a : Rat} (ha : 1/12500 ≤ a) :
    rate a = 1/800000000 := by unfold rate conductor; split <;> grind

theorem boundaryProjection (b : Rat) :
    (∃ y : Rat, 17/30 < y ∧ shortBoundary*y < b) ↔ thetaBoundary < b := by
  unfold shortBoundary thetaBoundary
  simp only [shortBoundary]
  constructor
  · rintro ⟨y, hy, hb⟩; grind
  · intro hb
    exact ⟨17/30+(b-(17/30)*(247/1325)), by grind, by grind⟩

theorem benchmarks :
    ([1/9, 23/200, 7/60, 3/25, 1/8, 1/6, 1/5, 1/4, 1/3, 1/2] : List Rat).all
      (fun t => decide (thetaBoundary+1/256 ≤ t)) := by decide +kernel

theorem wideBalance {a w : Rat} (ha : a ≤ 1/128) (hw : 0 < w) (budget : 400*w ≤ a) :
    let y := 17/30+a
    let top := y-w/2
    let low := 1-top
    17/30 ≤ top ∧ low ≤ 13/30 ∧ 2/15 ≤ top-low ∧
    top-low < low ∧ 1 < 3*low ∧ 1/3 < low ∧ top < 23/40 := by
  dsimp; repeat' apply And.intro
  all_goals grind

theorem orientedShift {y w m n : Rat} (sum : m+n=1) (order : n ≤ m)
    (top : m ≤ y-w/2) : w/2 ≤ y-m ∧ y-1/2 ≤ y-n := by grind

end Sub17150PowerSavingShort1Plus1
