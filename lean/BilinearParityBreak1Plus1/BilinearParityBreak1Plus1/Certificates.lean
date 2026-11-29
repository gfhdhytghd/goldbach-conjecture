import BilinearParityBreak1Plus1.Joint

namespace BilinearParityBreak1Plus1.Certificates

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

def delta5_3 : Partition → Rat
  | [1, 1, 4, 4] => 15/128
  | [1, 1, 8] => -15/128
  | [1, 4, 5] => -15/32
  | [1, 9] => 15/32
  | [2, 2, 2, 2, 2] => 7/192
  | [2, 2, 2, 4] => -5/96
  | [2, 2, 6] => -5/24
  | [2, 4, 4] => -5/32
  | [2, 8] => 35/64
  | [4, 6] => 115/192
  | [5, 5] => 15/64
  | [10] => -1
  | _ => 0

def price5_3 (_ : Partition) : Rat := 0

theorem minimum5_3 : (grid 10 5 3 3).Minimum (0) := by
  apply minimum_of_slackness _ delta5_3 price5_3
  all_goals decide +kernel

def delta6_3 : Partition → Rat
  | [2, 2, 2, 2, 2] => -1/384
  | [2, 2, 2, 4] => 5/192
  | [2, 2, 6] => -5/96
  | [2, 4, 4] => -5/128
  | [2, 8] => 5/64
  | [4, 6] => 5/96
  | [10] => -1/16
  | _ => 0

def price6_3 : Partition → Rat
  | [] => 1
  | [1] => -1
  | [1, 1] => 1
  | [2] => -1
  | [2, 2] => -2
  | [4] => -4
  | [1, 4] => 2
  | [5] => -1/2
  | [1, 5] => 5/2
  | [2, 4] => 4
  | [6] => 3
  | _ => 0

theorem minimum6_3 : (grid 10 6 3 3).Minimum (15/16) := by
  apply minimum_of_slackness _ delta6_3 price6_3
  all_goals decide +kernel

def delta5_5 : Partition → Rat
  | [1, 3, 3, 3] => -5/81
  | [1, 3, 6] => 5/27
  | [1, 9] => -10/81
  | [2, 2, 2, 2, 2] => 7/192
  | [2, 2, 2, 4] => -5/96
  | [2, 2, 6] => -5/24
  | [2, 4, 4] => -5/32
  | [2, 8] => 35/64
  | [3, 3, 4] => -5/36
  | [3, 7] => 5/18
  | [4, 6] => 145/288
  | [10] => -233/288
  | _ => 0

def price5_5 : Partition → Rat
  | [] => 1
  | [1] => -1
  | [1, 1] => 1
  | [2] => -1
  | [1, 1, 1] => -1
  | [1, 2] => 1
  | [3] => -1
  | [1, 1, 1, 1] => 1
  | [1, 1, 2] => -1
  | [1, 3] => 1
  | [2, 2] => 2/5
  | [4] => -1
  | _ => 0

theorem minimum5_5 : (grid 10 5 5 5).Minimum (55/288) := by
  apply minimum_of_slackness _ delta5_5 price5_5
  all_goals decide +kernel

def delta6_5 : Partition → Rat
  | [1, 3, 3, 3] => 5/108
  | [1, 3, 6] => -5/36
  | [1, 9] => 5/54
  | [2, 2, 2, 2, 2] => -1/384
  | [2, 2, 2, 4] => 5/192
  | [2, 2, 6] => -5/96
  | [2, 4, 4] => -5/128
  | [2, 8] => 5/64
  | [3, 3, 4] => -5/36
  | [3, 7] => 5/18
  | [4, 6] => 55/288
  | [10] => -49/144
  | _ => 0

def price6_5 : Partition → Rat
  | [] => 1
  | [1] => -1
  | [1, 1] => 1
  | [2] => -1
  | [1, 1, 1] => -1
  | [1, 2] => 1
  | [3] => -1
  | [1, 1, 1, 1] => -2
  | [1, 1, 2] => -4
  | [1, 3] => -2
  | [2, 2] => -2
  | [4] => -4
  | [2, 4] => 4
  | [3, 3] => 3
  | [6] => 3
  | _ => 0

theorem minimum6_5 : (grid 10 6 5 5).Minimum (95/144) := by
  apply minimum_of_slackness _ delta6_5 price6_5
  all_goals decide +kernel

theorem four_sevenths_shifted_zero :
    (shapeLP 10 (4/7) (29/100) (31/100)).Minimum 0 := by
  unfold shapeLP
  rw [(by decide +kernel : ((4/7 : Rat)*(10 : Nat)).floor.toNat = 5),
      (by decide +kernel : ((29/100 : Rat)*(10 : Nat)).ceil.toNat = 3),
      (by decide +kernel : ((31/100 : Rat)*(10 : Nat)).floor.toNat = 3)]
  exact minimum5_3

theorem two_thirds_shifted_positive :
    (shapeLP 10 (2/3) (29/100) (31/100)).Minimum (15/16) := by
  unfold shapeLP
  rw [(by decide +kernel : ((2/3 : Rat)*(10 : Nat)).floor.toNat = 6),
      (by decide +kernel : ((29/100 : Rat)*(10 : Nat)).ceil.toNat = 3),
      (by decide +kernel : ((31/100 : Rat)*(10 : Nat)).floor.toNat = 3)]
  exact minimum6_3

theorem four_sevenths_anchored_positive :
    (shapeLP 10 (4/7) (49/100) (1/2)).Minimum (55/288) := by
  unfold shapeLP
  rw [(by decide +kernel : ((4/7 : Rat)*(10 : Nat)).floor.toNat = 5),
      (by decide +kernel : ((49/100 : Rat)*(10 : Nat)).ceil.toNat = 5),
      (by decide +kernel : ((1/2 : Rat)*(10 : Nat)).floor.toNat = 5)]
  exact minimum5_5

theorem two_thirds_anchored_positive :
    (shapeLP 10 (2/3) (49/100) (1/2)).Minimum (95/144) := by
  unfold shapeLP
  rw [(by decide +kernel : ((2/3 : Rat)*(10 : Nat)).floor.toNat = 6),
      (by decide +kernel : ((49/100 : Rat)*(10 : Nat)).ceil.toNat = 5),
      (by decide +kernel : ((1/2 : Rat)*(10 : Nat)).floor.toNat = 5)]
  exact minimum6_5

def surplus : Partition → Rat
  | [2, 2, 2, 2, 2] => 6
  | [2, 2, 2, 4] => 1
  | [4, 6] => 1
  | [5, 5] => 1
  | _ => 0

def upperPrice : Partition → Rat
  | [] => 1
  | [1] => -1
  | [1, 1] => 1
  | [2] => -1
  | [2, 2] => 1
  | _ => 0

def direction : Partition → Rat
  | [1, 1, 4, 4] => -1/10
  | [1, 1, 8] => 1/10
  | [1, 4, 5] => 2/5
  | [1, 9] => -2/5
  | [2, 2, 2, 2, 2] => -1/384
  | [2, 2, 2, 4] => -5/96
  | [2, 2, 6] => 35/192
  | [2, 4, 4] => 43/320
  | [2, 8] => -211/640
  | [4, 6] => -5/12
  | [5, 5] => -1/5
  | [10] => 219/320
  | _ => 0

abbrev P := grid 10 5 3 3

theorem joint_minimum :
    (∃ X, P.JointFeasible X ∧ P.form P.cost P.cost X = 54439/102400) ∧
    (∀ X, P.JointFeasible X → 54439/102400 ≤ P.form P.cost P.cost X) := by
  have base : P.dot P.cost P.ref = 1 := by decide +kernel
  constructor
  · refine ⟨_,P.joint_witness (d := direction) ⟨?_,?_⟩ ?_,?_⟩
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · rw [P.form_sub, P.form_tensor, P.form_tensor, base]
      decide +kernel
  · intro X hx
    have h := P.joint_lower surplus upperPrice hx (by decide +kernel) (by decide +kernel)
    rw [base, (by decide +kernel : P.dot surplus P.ref = 219/320)] at h
    rw [(by decide +kernel : (1:Rat)*1-219/320*(219/320) = 54439/102400)] at h
    exact h

end BilinearParityBreak1Plus1.Certificates
