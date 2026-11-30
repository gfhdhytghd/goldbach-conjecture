import SubFourFifthsEffective1Plus1.Rectangle
import SubFourFifthsEffective1Plus1.PrimePairs

namespace SubFourFifthsEffective1Plus1.Clusters
open Intervals Rectangle
local infixl:65 " +~ " => plus
local infixl:65 " -~ " => sub
local infixl:70 " *~ " => times
local infixl:70 " /~ " => quot

abbrev damping : Rat := 19/4
def entry (early : Bool) : Row :=
  if early then ⟨1/10,79/50,0,79/50,1,5/8,9/5⟩
  else ⟨3/10,119/100,7/10,351/500,2,5/8,9/5⟩

def tail (a l : Rat) (bounded : Bool) :=
  clippedSq (1/3) damping (1/10) (6/25) (9/50) a l bounded false

def localCount (a : Rat) : Box :=
  let x : Rat := 3/2
  let b : Rat := 5/2
  let d := (transform ((b-a)/x) -~ point (16*x/90)) /~ transform (-a/x)
  let count := inv (d *~ d -~ point eps)
  { count with ok := count.ok && decide (0 < d.lo ∧ eps < d.lo^2 ∧ 4*a/5 ≤ x) }

def checks (early : Bool) : Bool :=
  let r := entry early
  let h := headAt (1/3) damping r
  let t := tail r.first r.cut false
  let small := tail r.first (5/2) true
  let n := localCount r.first
  let floor := n *~ decay (damping*r.cut)
  let left := point (1/10) -~ floor
  h.ok && t.ok && small.ok && left.ok && decide (
    h.hi < 5/8 ∧ 0 ≤ t.lo ∧ t.hi < (9/5)^2 ∧
    0 < left.lo ∧ 0 ≤ small.lo ∧ small.hi < left.lo^2)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem both_unrestricted_rows (early : Bool) : checks early = true := by cases early <;> decide +kernel

theorem small_first :
    let t := clippedSq (1/3) damping (1/12) (1/4) (1/6) 0 1 false true
    t.ok ∧ t.hi < 25^2 ∧ (27/25 : Rat)*(damping-8/3) > 2 ∧
    (decay (damping/10)).ok ∧ (decay (damping/10)).hi+25/100 < 19/20 := by decide +kernel

private theorem majorize {ι : Type} (xs : List ι) (h t : ι → Rat) (cap : Rat)
    (pos : ∀ i ∈ xs, 0 ≤ h i ∧ 0 ≤ t i ∧ t i ≤ cap) :
    0 ≤ total xs h ∧ total xs (fun i => (h i+t i)^2) ≤
      (total xs h)^2+cap*(2*total xs h+total xs t) := by
  induction xs with
  | nil => simp [total]; grind only
  | cons x xs ih =>
    obtain ⟨nonneg,tail⟩ := ih (fun i hi => pos i (by simp [hi]))
    obtain ⟨hx,tx,le⟩ := pos x (by simp)
    have cross := Rat.mul_nonneg hx nonneg
    have ht := Rat.mul_nonneg hx (show 0 ≤ cap-t x by grind only)
    have tt := Rat.mul_nonneg tx (show 0 ≤ cap-t x by grind only)
    simp only [total,List.map_cons,List.sum_cons] at *
    grind only

theorem grouped_square {ι : Type} (xs : List ι) (h t : ι → Rat)
    (pos : ∀ i ∈ xs, 0 ≤ h i ∧ 0 ≤ t i ∧ t i ≤ 1/10)
    (hcap : total xs h ≤ 5/8) (tcap : total xs t ≤ 9/5) :
    total xs (fun i => (h i+t i)^2) < 7/10 := by
  obtain ⟨hl,sum⟩ := majorize xs h t (1/10) pos
  have upper := Rat.mul_nonneg (a := 5/8-total xs h) (b := 5/8+total xs h) (by grind only) (by grind only)
  grind only

end SubFourFifthsEffective1Plus1.Clusters
