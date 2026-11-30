import Sub47RoughChowlaGoldbach1Plus1.Dispersion

namespace Sub47RoughChowlaGoldbach1Plus1

def betaNode (j : Nat) : Rat := 3/25 + (j:Rat)/3200

def sieveArg (s : Rat) := max 0 ((s-2)/s)

def logLow (s : Rat) :=
  let v := sieveArg s
  2*(v+v^3/3+v^5/5)

def logHigh (s : Rat) :=
  let v := sieveArg s
  logLow s + 2*v^7/(7*(1-v*v))

def cellUnits (t : Rat) (j : Nat) : Int :=
  let l := betaNode j
  let h := betaNode (j+1)
  let sm := mixedLevel h/h-1
  let sb := t/l-1
  let gain := max 0 (2*logLow sm/sm-2*logHigh sb/sb)
  (10^9*((h-l)*gain/(h*h))).floor

def savingUnits (t : Rat) : Nat → Int
  | 0 => 0
  | j+1 => savingUnits t j + cellUnits t j

/-- Closed cells use the right endpoint for the new lower coefficient and
    the left endpoint for the baseline. A nonpositive gain can be dropped. -/
theorem cell_area_bound {t b new base : Rat} {j : Nat}
    (inside : betaNode j ≤ b ∧ b ≤ betaNode (j+1))
    (hm : let s := mixedLevel (betaNode (j+1))/betaNode (j+1)-1
          2*logLow s/s ≤ new)
    (hb : let s := t/betaNode j-1
          base ≤ 2*logHigh s/s) :
    ((cellUnits t j : Int) : Rat)/10^9 ≤
       (betaNode (j+1)-betaNode j)*max 0 (new-base)/(b*b) := by
  let l := betaNode j
  let h := betaNode (j+1)
  let sm := mixedLevel h/h-1
  let sb := t/l-1
  let g := max 0 (2*logLow sm/sm-2*logHigh sb/sb)
  have round := Rat.floor_le (10^9*((h-l)*g/(h*h)))
  change ((cellUnits t j:Int):Rat) ≤ _ at round
  have le : g ≤ max 0 (new-base) := by
    change 2*logLow sm/sm ≤ new at hm
    change base ≤ 2*logHigh sb/sb at hb
    unfold g
    grind
  have width : h-l = 1/3200 := by simp [l,h,betaNode,Rat.natCast_add]; grind
  have lj : 0 < l := by
    have : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    dsimp [l,betaNode]; grind
  change l ≤ b ∧ b ≤ h at inside
  have bp : 0 < b := by grind
  have hp : 0 < h := by grind
  have bs := Rat.mul_pos bp bp
  have hs := Rat.mul_pos hp hp
  have e₁ := Rat.div_mul_cancel (a := (h-l)*g) (Rat.ne_of_gt hs)
  have e₂ := Rat.div_mul_cancel (a := (h-l)*max 0 (new-base)) (Rat.ne_of_gt bs)
  have gpos : 0 ≤ g := by unfold g; grind
  have wpos : 0 ≤ h-l := by grind
  have part : 0 ≤ (h-l)*g/(h*h) :=
    Rat.mul_nonneg (Rat.mul_nonneg wpos gpos) (Rat.le_of_lt (Rat.inv_pos.mpr hs))
  have bb : b*b ≤ h*h := by
    have a := Rat.mul_le_mul_of_nonneg_left inside.2 (Rat.le_of_lt bp)
    have c := Rat.mul_le_mul_of_nonneg_right inside.2 (Rat.le_of_lt hp)
    grind
  have prod := Rat.mul_le_mul_of_nonneg_left bb part
  have gl := Rat.mul_le_mul_of_nonneg_left le wpos
  have final : (h-l)*g/(h*h) ≤ (h-l)*max 0 (new-base)/(b*b) := by
    apply Rat.le_of_mul_le_mul_right (c := b*b) _ bs
    grind
  have rounded : ((cellUnits t j:Int):Rat)/10^9 ≤ (h-l)*g/(h*h) := by
    apply Rat.le_of_mul_le_mul_right (c := 10^9) _ (by decide +kernel)
    rw [Rat.div_mul_cancel (by decide +kernel)]
    grind
  exact Rat.le_trans rounded final

def bases : List (Rat × Rat) :=
  [(249/448,34471/10000), (57/100,34353/10000), (29/50,427/125),
   (117/200,2126/625), (59/100,8459/2500), (74/125,4219/1250)]

def starCharge : Rat := 81/1000000

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem six_darboux_budgets :
    bases.map (fun r => savingUnits r.1 256) =
      [151678664,73831982,32638887,17548810,6599538,3461319] ∧
    bases.all (fun r => decide ((2/r.1)*(1+starCharge)-(savingUnits r.1 256:Rat)/10^9 ≤ r.2)) := by
  decide +kernel

end Sub47RoughChowlaGoldbach1Plus1
