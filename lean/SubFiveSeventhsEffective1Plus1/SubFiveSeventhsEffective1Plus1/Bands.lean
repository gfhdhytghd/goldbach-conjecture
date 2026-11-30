import SubFiveSeventhsEffective1Plus1.RectangleData

namespace SubFiveSeventhsEffective1Plus1.Rectangle
open Detectors

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem cert0 : c0.check = true := by decide +kernel
theorem cert1 : c1.check = true := by decide +kernel
theorem cert2 : c2.check = true := by decide +kernel
theorem cert3 : c3.check = true := by decide +kernel
theorem cert4 : c4.check = true := by decide +kernel
theorem cert5 : c5.check = true := by decide +kernel
theorem cert6 : c6.check = true := by decide +kernel
theorem cert7 : c7.check = true := by decide +kernel
theorem cert8 : c8.check = true := by decide +kernel
theorem cert9 : c9.check = true := by decide +kernel
theorem cert10 : c10.check = true := by decide +kernel
theorem cert11 : c11.check = true := by decide +kernel
theorem cert12 : c12.check = true := by decide +kernel
theorem cert13 : c13.check = true := by decide +kernel
theorem cert14 : c14.check = true := by decide +kernel
theorem cert15 : c15.check = true := by decide +kernel
theorem cert16 : c16.check = true := by decide +kernel
theorem cert17 : c17.check = true := by decide +kernel
theorem cert18 : c18.check = true := by decide +kernel
theorem cert19 : c19.check = true := by decide +kernel
theorem cert20 : c20.check = true := by decide +kernel

inductive Band where | row0 | row1 | row2 | row3 | row4 | row5 | row6 | row7 | row8 | row9 | row10 | row11 | row12 | row13 | row14 | row15 | row16 deriving DecidableEq
structure Row where
  lo : Nat
  hi : Nat
  plans : List Case
  ppm : Nat

def row : Band → Row
  | .row0 => ⟨10, 30, [c0], 964367⟩
  | .row1 => ⟨30, 100, [c1], 845612⟩
  | .row2 => ⟨100, 160, [c2], 774388⟩
  | .row3 => ⟨160, 300, [c3], 592026⟩
  | .row4 => ⟨300, 350, [c4], 753865⟩
  | .row5 => ⟨350, 400, [c5], 707153⟩
  | .row6 => ⟨400, 440, [c6], 890993⟩
  | .row7 => ⟨440, 450, [c7, c8], 936870⟩
  | .row8 => ⟨450, 460, [c9, c10], 931309⟩
  | .row9 => ⟨460, 480, [c11, c12], 926064⟩
  | .row10 => ⟨480, 500, [c13, c14], 792929⟩
  | .row11 => ⟨500, 520, [c15], 911450⟩
  | .row12 => ⟨520, 540, [c16], 894074⟩
  | .row13 => ⟨540, 600, [c17], 880232⟩
  | .row14 => ⟨600, 640, [c18], 949000⟩
  | .row15 => ⟨640, 680, [c19], 944818⟩
  | .row16 => ⟨680, 0, [c20], 926556⟩

def active (b : Band) (x : Rat) := ((row b).lo : Rat)/1000≤x ∧
  ((row b).hi=0 ∨ x<((row b).hi : Rat)/1000)

def sameSpec (s : Spec) (a base first : Nat) (g : Bool) (t n : Nat) :=
  decide (s.physical=a ∧ s.base=base ∧ s.first=first ∧ s.group=g ∧ s.threshold=t ∧ s.slots=n)

def matched (r : Row) (c : Case) : Bool := Id.run do
  let floor := if c.split then c.threshold else r.lo
  let p := c.globalP.spec
  unless sameSpec c.localP.spec floor floor 0 true 0 0 do return false
  if c.split then
    return decide (r.lo<r.hi ∧ r.hi<c.threshold ∧ 1≤c.maxSlots ∧ c.maxSlots≤3 ∧
      c.early.length=c.maxSlots) && sameSpec p floor r.lo r.hi false 0 0 &&
      c.early.zipIdx.all (fun (v,j) => sameSpec v.spec r.lo r.lo 0 true c.threshold (j+1))
  return c.early.isEmpty && sameSpec p r.lo r.lo 0 false c.threshold c.maxSlots

def rules (r : Row) : List (Nat × Nat × Bool) :=
  if r.hi=0 then [(702,2,false)]
  else if r.hi≤100 then [(3080,1,true)]
  else if r.hi≤300 then [(1580,1,true)]
  else if r.hi≤400 then [(1290,1,true)]
  else if r.hi≤440 then [(1180,1,true)]
  else if r.hi≤500 then [(1350,3,true),(1075,1,true)]
  else if r.hi≤600 then [(969,2,true)]
  else if r.hi≤640 then [(850,2,false)]
  else [(740,2,false)]

theorem rows_valid (b : Band) :
    (row b).plans.all (matched (row b)) = true ∧
    (row b).plans.map (fun c => (c.threshold,c.maxSlots,c.split)) = rules (row b) ∧
    (row b).plans.all (fun c => decide (c.budget ≤ ((row b).ppm : Rat)/1000000)) = true ∧
    (row b).ppm≤964367 := by
  cases b <;> decide +kernel

theorem profiles_checked (b : Band) : (row b).plans.all Case.check = true := by
  cases b <;> simp only [row,List.all_cons,List.all_nil,cert0,cert1,cert2,cert3,cert4,cert5,cert6,cert7,cert8,cert9,cert10,cert11,cert12,cert13,cert14,cert15,cert16,cert17,cert18,cert19,cert20,Bool.and_true]

theorem coverage {x : Rat} (h : (1/100 : Rat)≤x) : ∃ b, active b x := by
  by_cases h0 : x < 30/1000
  · exact ⟨.row0,by change 10/1000 ≤ x ∧ (_ ∨ x < 30/1000); exact ⟨by grind only,Or.inr h0⟩⟩
  by_cases h1 : x < 100/1000
  · exact ⟨.row1,by change 30/1000 ≤ x ∧ (_ ∨ x < 100/1000); exact ⟨by grind only,Or.inr h1⟩⟩
  by_cases h2 : x < 160/1000
  · exact ⟨.row2,by change 100/1000 ≤ x ∧ (_ ∨ x < 160/1000); exact ⟨by grind only,Or.inr h2⟩⟩
  by_cases h3 : x < 300/1000
  · exact ⟨.row3,by change 160/1000 ≤ x ∧ (_ ∨ x < 300/1000); exact ⟨by grind only,Or.inr h3⟩⟩
  by_cases h4 : x < 350/1000
  · exact ⟨.row4,by change 300/1000 ≤ x ∧ (_ ∨ x < 350/1000); exact ⟨by grind only,Or.inr h4⟩⟩
  by_cases h5 : x < 400/1000
  · exact ⟨.row5,by change 350/1000 ≤ x ∧ (_ ∨ x < 400/1000); exact ⟨by grind only,Or.inr h5⟩⟩
  by_cases h6 : x < 440/1000
  · exact ⟨.row6,by change 400/1000 ≤ x ∧ (_ ∨ x < 440/1000); exact ⟨by grind only,Or.inr h6⟩⟩
  by_cases h7 : x < 450/1000
  · exact ⟨.row7,by change 440/1000 ≤ x ∧ (_ ∨ x < 450/1000); exact ⟨by grind only,Or.inr h7⟩⟩
  by_cases h8 : x < 460/1000
  · exact ⟨.row8,by change 450/1000 ≤ x ∧ (_ ∨ x < 460/1000); exact ⟨by grind only,Or.inr h8⟩⟩
  by_cases h9 : x < 480/1000
  · exact ⟨.row9,by change 460/1000 ≤ x ∧ (_ ∨ x < 480/1000); exact ⟨by grind only,Or.inr h9⟩⟩
  by_cases h10 : x < 500/1000
  · exact ⟨.row10,by change 480/1000 ≤ x ∧ (_ ∨ x < 500/1000); exact ⟨by grind only,Or.inr h10⟩⟩
  by_cases h11 : x < 520/1000
  · exact ⟨.row11,by change 500/1000 ≤ x ∧ (_ ∨ x < 520/1000); exact ⟨by grind only,Or.inr h11⟩⟩
  by_cases h12 : x < 540/1000
  · exact ⟨.row12,by change 520/1000 ≤ x ∧ (_ ∨ x < 540/1000); exact ⟨by grind only,Or.inr h12⟩⟩
  by_cases h13 : x < 600/1000
  · exact ⟨.row13,by change 540/1000 ≤ x ∧ (_ ∨ x < 600/1000); exact ⟨by grind only,Or.inr h13⟩⟩
  by_cases h14 : x < 640/1000
  · exact ⟨.row14,by change 600/1000 ≤ x ∧ (_ ∨ x < 640/1000); exact ⟨by grind only,Or.inr h14⟩⟩
  by_cases h15 : x < 680/1000
  · exact ⟨.row15,by change 640/1000 ≤ x ∧ (_ ∨ x < 680/1000); exact ⟨by grind only,Or.inr h15⟩⟩
  exact ⟨.row16,by change 680/1000 ≤ x ∧ (0=0 ∨ _); exact ⟨by grind only,Or.inl rfl⟩⟩

end SubFiveSeventhsEffective1Plus1.Rectangle
