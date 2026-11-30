import Sub723EffectiveGoldbach1Plus1.RectangleData

namespace Sub723EffectiveGoldbach1Plus1.Rectangle
open Detectors
inductive Band where | r0 | r1 | r2 | r3 | r4 | r5 | r6 | r7 | r8 | r9 | r10 | r11 | r12 | r13 | r14 | r15 | r16 | r17 deriving DecidableEq
inductive Plan where | all (i : Idx) | split (high one many : Idx)
structure Row where
  lo : Nat
  hi : Nat
  plan : Plan

def row : Band → Row
  | .r0 => ⟨10, 25, .all .p0⟩
  | .r1 => ⟨25, 50, .all .p1⟩
  | .r2 => ⟨50, 100, .all .p2⟩
  | .r3 => ⟨100, 150, .all .p3⟩
  | .r4 => ⟨150, 200, .all .p4⟩
  | .r5 => ⟨200, 250, .all .p5⟩
  | .r6 => ⟨250, 300, .all .p6⟩
  | .r7 => ⟨300, 350, .split .p7 .p8 .p8⟩
  | .r8 => ⟨350, 400, .all .p9⟩
  | .r9 => ⟨400, 440, .split .p10 .p11 .p11⟩
  | .r10 => ⟨440, 460, .split .p12 .p13 .p14⟩
  | .r11 => ⟨460, 500, .split .p15 .p16 .p17⟩
  | .r12 => ⟨500, 540, .split .p18 .p19 .p20⟩
  | .r13 => ⟨540, 600, .split .p21 .p22 .p23⟩
  | .r14 => ⟨600, 620, .split .p24 .p25 .p26⟩
  | .r15 => ⟨620, 640, .split .p27 .p28 .p29⟩
  | .r16 => ⟨640, 680, .all .p30⟩
  | .r17 => ⟨680, 0, .all .p31⟩

def active (b : Band) (x : Rat) := milli (row b).lo ≤ x ∧
  ((row b).hi = 0 ∨ x ≤ milli (row b).hi)

theorem coverage {x : Rat} (first : 1/100 ≤ x) : ∃ b, active b x := by
  by_cases h0 : x ≤ 25/1000
  · exact ⟨.r0, by change 10/1000 ≤ x ∧ (_ ∨ x ≤ 25/1000); exact ⟨by grind only, Or.inr h0⟩⟩
  by_cases h1 : x ≤ 50/1000
  · exact ⟨.r1, by change 25/1000 ≤ x ∧ (_ ∨ x ≤ 50/1000); exact ⟨by grind only, Or.inr h1⟩⟩
  by_cases h2 : x ≤ 100/1000
  · exact ⟨.r2, by change 50/1000 ≤ x ∧ (_ ∨ x ≤ 100/1000); exact ⟨by grind only, Or.inr h2⟩⟩
  by_cases h3 : x ≤ 150/1000
  · exact ⟨.r3, by change 100/1000 ≤ x ∧ (_ ∨ x ≤ 150/1000); exact ⟨by grind only, Or.inr h3⟩⟩
  by_cases h4 : x ≤ 200/1000
  · exact ⟨.r4, by change 150/1000 ≤ x ∧ (_ ∨ x ≤ 200/1000); exact ⟨by grind only, Or.inr h4⟩⟩
  by_cases h5 : x ≤ 250/1000
  · exact ⟨.r5, by change 200/1000 ≤ x ∧ (_ ∨ x ≤ 250/1000); exact ⟨by grind only, Or.inr h5⟩⟩
  by_cases h6 : x ≤ 300/1000
  · exact ⟨.r6, by change 250/1000 ≤ x ∧ (_ ∨ x ≤ 300/1000); exact ⟨by grind only, Or.inr h6⟩⟩
  by_cases h7 : x ≤ 350/1000
  · exact ⟨.r7, by change 300/1000 ≤ x ∧ (_ ∨ x ≤ 350/1000); exact ⟨by grind only, Or.inr h7⟩⟩
  by_cases h8 : x ≤ 400/1000
  · exact ⟨.r8, by change 350/1000 ≤ x ∧ (_ ∨ x ≤ 400/1000); exact ⟨by grind only, Or.inr h8⟩⟩
  by_cases h9 : x ≤ 440/1000
  · exact ⟨.r9, by change 400/1000 ≤ x ∧ (_ ∨ x ≤ 440/1000); exact ⟨by grind only, Or.inr h9⟩⟩
  by_cases h10 : x ≤ 460/1000
  · exact ⟨.r10, by change 440/1000 ≤ x ∧ (_ ∨ x ≤ 460/1000); exact ⟨by grind only, Or.inr h10⟩⟩
  by_cases h11 : x ≤ 500/1000
  · exact ⟨.r11, by change 460/1000 ≤ x ∧ (_ ∨ x ≤ 500/1000); exact ⟨by grind only, Or.inr h11⟩⟩
  by_cases h12 : x ≤ 540/1000
  · exact ⟨.r12, by change 500/1000 ≤ x ∧ (_ ∨ x ≤ 540/1000); exact ⟨by grind only, Or.inr h12⟩⟩
  by_cases h13 : x ≤ 600/1000
  · exact ⟨.r13, by change 540/1000 ≤ x ∧ (_ ∨ x ≤ 600/1000); exact ⟨by grind only, Or.inr h13⟩⟩
  by_cases h14 : x ≤ 620/1000
  · exact ⟨.r14, by change 600/1000 ≤ x ∧ (_ ∨ x ≤ 620/1000); exact ⟨by grind only, Or.inr h14⟩⟩
  by_cases h15 : x ≤ 640/1000
  · exact ⟨.r15, by change 620/1000 ≤ x ∧ (_ ∨ x ≤ 640/1000); exact ⟨by grind only, Or.inr h15⟩⟩
  by_cases h16 : x ≤ 680/1000
  · exact ⟨.r16, by change 640/1000 ≤ x ∧ (_ ∨ x ≤ 680/1000); exact ⟨by grind only, Or.inr h16⟩⟩
  exact ⟨.r17,by change 680/1000 ≤ x ∧ (0=0 ∨ _); exact ⟨by grind only,Or.inl rfl⟩⟩

end Sub723EffectiveGoldbach1Plus1.Rectangle
