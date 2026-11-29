import BilinearParityBreak1Plus1.Certificates

/-! Extremal cells for the complete sign diagram on the ten-step partition grid. -/
namespace BilinearParityBreak1Plus1.GridPhase

open Certificates

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private def delta5_1 : Partition → Rat
  | [2, 2, 2, 2, 2] => 9/320
  | [2, 2, 2, 4] => -5/96
  | [2, 2, 3, 3] => 1/12
  | [2, 2, 6] => -5/24
  | [2, 3, 5] => -1/3
  | [2, 4, 4] => -317/2880
  | [2, 8] => 1021/1440
  | [3, 3, 4] => -5/36
  | [3, 7] => 4/9
  | [4, 6] => 37/90
  | [5, 5] => 1/6
  | [10] => -1
  | _ => 0

private def price5_1 (_ : Partition) : Rat := 0

theorem minimum5_1 : (grid 10 5 1 1).Minimum (0) := by
  apply minimum_of_slackness _ delta5_1 price5_1
  all_goals decide +kernel

private def delta5_2 : Partition → Rat
  | [1, 3, 3, 3] => -5/81
  | [1, 3, 6] => 5/27
  | [1, 9] => -10/81
  | [3, 3, 4] => -5/36
  | [3, 7] => 5/18
  | [4, 6] => 5/36
  | [10] => -5/18
  | _ => 0

private def price5_2 : Partition → Rat
  | [] => 1
  | [1] => -1
  | [3] => -1
  | [1, 3] => 1
  | [4] => -1
  | [1, 4] => 3/2
  | [5] => -1/2
  | _ => 0

theorem minimum5_2 : (grid 10 5 2 2).Minimum (13/18) := by
  apply minimum_of_slackness _ delta5_2 price5_2
  all_goals decide +kernel

private def delta5_4 (_ : Partition) : Rat := 0

private def price5_4 : Partition → Rat
  | [] => 1
  | [1] => -1
  | [2] => -1
  | [3] => -1
  | [5] => -1/2
  | [1, 1] => 1
  | [1, 2] => 1
  | [2, 3] => 3/2
  | [1, 1, 1] => -1
  | _ => 0

theorem minimum5_4 : (grid 10 5 4 4).Minimum (1) := by
  apply minimum_of_slackness _ delta5_4 price5_4
  all_goals decide +kernel

private def delta6_1 : Partition → Rat
  | [2, 2, 2, 2, 2] => -1/384
  | [2, 2, 2, 4] => 5/192
  | [2, 2, 3, 3] => 1/12
  | [2, 2, 6] => -13/96
  | [2, 3, 5] => -1/3
  | [2, 4, 4] => -5/128
  | [2, 8] => 79/192
  | [3, 3, 4] => -1/12
  | [3, 7] => 1/3
  | [4, 6] => 13/96
  | [5, 5] => 1/6
  | [10] => -9/16
  | _ => 0

private def price6_1 : Partition → Rat
  | [] => 1
  | [2] => -1
  | [3] => -1
  | [2, 2] => -2
  | [4] => -4
  | [5] => -1/2
  | [2, 4] => 4
  | [3, 3] => 5
  | [6] => 3
  | _ => 0

theorem minimum6_1 : (grid 10 6 1 1).Minimum (7/16) := by
  apply minimum_of_slackness _ delta6_1 price6_1
  all_goals decide +kernel

/-- The signed parity perturbation on the grid with no Type II index. -/
private def parity (p : Partition) : Rat := (-1 : Rat)^p.length * reference 10 p

/-- Check large rational dot products in small groups to bound kernel memory. -/
private theorem forall_split {xs : List α} {P : α → Prop} (n : Nat)
    (head : ∀ x ∈ xs.take n, P x) (tail : ∀ x ∈ xs.drop n, P x) : ∀ x ∈ xs, P x := by
  intro x hx
  rw [← List.take_append_drop n xs] at hx
  exact (List.mem_append.mp hx).elim (head x) (tail x)

private theorem parity_kernel : (grid 10 8 1 0).Kernel parity := by
  constructor
  · iterate 11
      refine forall_split 6 ?_ ?_
      · decide +kernel
    decide +kernel
  · decide +kernel

theorem empty8_zero : (grid 10 8 1 0).Minimum 0 := by
  apply minimum_of_slackness _ parity (fun _ => 0)
  · decide +kernel
  · intro i hi
    exact (residual_eq _ _ i).trans (parity_kernel.1 i hi)
  · exact parity_kernel.2
  · simp only [FiniteLP.price, Rat.zero_mul, sum_zero]
    decide +kernel
  · decide +kernel

/-- At cutoff nine the missing full-subset term has weight zero. -/
private def lastPrice (e : Partition) : Rat := (-1 : Rat)^e.length * (1 - (e.sum : Rat)/10)

theorem empty9_one : (grid 10 9 1 0).Minimum 1 := by
  apply minimum_of_slackness _ (fun _ => 0) lastPrice
  · decide +kernel
  · intro i _
    simp [residual, sum_zero]
  · intro _ _ _; rfl
  · iterate 6
      refine forall_split 6 ?_ ?_
      · decide +kernel
    decide +kernel
  · decide +kernel

private def upper1 : Partition → Rat
  | [] => 1
  | [2] => -1
  | [3] => -1/2
  | [2,2] => 1
  | [2,3] => 1
  | [5] => -1/2
  | _ => 0

private def surplus1 : Partition → Rat
  | [2,2,2,2,2] => 6
  | [2,2,2,4] => 1
  | [2,2,3,3] => 3
  | [3,7] => 1/2
  | [4,6] => 1
  | _ => 0

theorem joint5_1_positive : (grid 10 5 1 1).JointPositive := by
  let P₁ := grid 10 5 1 1
  refine ⟨26815/200704, by decide +kernel, fun X hx => ?_⟩
  have bound := P₁.joint_lower surplus1 upper1 hx (by decide +kernel) (by decide +kernel)
  exact (by decide +kernel : (26815/200704 : Rat) =
    P₁.dot P₁.cost P₁.ref * P₁.dot P₁.cost P₁.ref -
    P₁.dot surplus1 P₁.ref * P₁.dot surplus1 P₁.ref).symm ▸ bound

theorem empty8_joint_zero :
    ∃ X, (grid 10 8 1 0).JointFeasible X ∧
      (grid 10 8 1 0).form (primeCost 10) (primeCost 10) X = 0 := by
  let P₀ := grid 10 8 1 0
  refine ⟨_, P₀.joint_witness parity_kernel ?_, ?_⟩
  · decide +kernel
  · change P₀.form P₀.cost P₀.cost _ = 0
    rw [P₀.form_sub, P₀.form_tensor, P₀.form_tensor]
    decide +kernel

/-- A grid-point hit at level five suffices at 2, 4 and 5.
At level six every individual grid point suffices. -/
def detects1D (T lo hi : Nat) : Prop :=
  9 ≤ T ∨ (6 ≤ T ∧ lo ≤ hi) ∨ (lo ≤ 2 ∧ 2 ≤ hi) ∨
    (lo ≤ 4 ∧ 4 ≤ hi) ∨ (lo ≤ 5 ∧ 5 ≤ hi)

private theorem point_of_minimum {T U s lo hi : Nat} {v : Rat}
    (m : (grid 10 T s s).Minimum v) (pos : 0 < v)
    (lev : T ≤ U) (hit : lo ≤ s ∧ s ≤ hi) : (grid 10 U lo hi).Positive :=
  grid_positive_mono lev (by intros; omega) ((FiniteLP.positive_iff_of_minimum _ m).2 pos)

theorem positive_iff {T lo hi : Nat} (level : 5 ≤ T ∧ T ≤ 9)
    (left : 1 ≤ lo) (right : hi ≤ 5) :
    (grid 10 T lo hi).Positive ↔ detects1D T lo hi := by
  unfold detects1D
  constructor
  · intro hp
    apply Classical.byContradiction
    intro outside
    have lt : T ≤ 8 := by omega
    by_cases empty : hi < lo
    · have bad : (grid 10 8 1 0).Positive := grid_positive_mono lt (by intros; omega) hp
      exact (by decide : ¬ (0:Rat) < 0) ((FiniteLP.positive_iff_of_minimum _ empty8_zero).1 bad)
    · have atFive : T = 5 := by omega
      subst T
      have cells : (lo = 1 ∧ hi = 1) ∨ (lo = 3 ∧ hi = 3) := by omega
      rcases cells with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (by decide : ¬ (0:Rat) < 0) ((FiniteLP.positive_iff_of_minimum _ minimum5_1).1 hp)
      · exact (by decide : ¬ (0:Rat) < 0) ((FiniteLP.positive_iff_of_minimum _ minimum5_3).1 hp)
  · rintro (nine | ⟨six, nonempty⟩ | two | four | five)
    · exact grid_positive_mono nine (by intros; omega)
        ((FiniteLP.positive_iff_of_minimum _ empty9_one).2 (by decide +kernel))
    · have cases : lo = 1 ∨ lo = 2 ∨ lo = 3 ∨ lo = 4 ∨ lo = 5 := by omega
      rcases cases with rfl | rfl | rfl | rfl | rfl
      · exact point_of_minimum minimum6_1 (by decide +kernel) six (by omega)
      · exact point_of_minimum minimum5_2 (by decide +kernel) level.1 (by omega)
      · exact point_of_minimum minimum6_3 (by decide +kernel) six (by omega)
      · exact point_of_minimum minimum5_4 (by decide +kernel) level.1 (by omega)
      · exact point_of_minimum minimum5_5 (by decide +kernel) level.1 (by omega)
    · exact point_of_minimum minimum5_2 (by decide +kernel) level.1 two
    · exact point_of_minimum minimum5_4 (by decide +kernel) level.1 four
    · exact point_of_minimum minimum5_5 (by decide +kernel) level.1 five

private theorem joint_of_positive {T lo hi : Nat} (hp : (grid 10 T lo hi).Positive) :
    (grid 10 T lo hi).JointPositive := by
  let P' := grid 10 T lo hi
  obtain ⟨v, pos, lower⟩ := hp
  refine ⟨v, pos, fun X hx => ?_⟩
  have bound := P'.joint_lower_of_one_dimensional hx
    (by exact (by decide +kernel : ∀ p ∈ partitions 10, 0 < reference 10 p))
    (by exact (by decide +kernel : ∀ p ∈ partitions 10, 0 ≤ primeCost 10 p)) lower
  have base : P'.dot P'.cost P'.ref = 1 := by
    exact (by decide +kernel : sumOn (partitions 10) (fun p => primeCost 10 p * reference 10 p) = 1)
  rwa [base, Rat.mul_one] at bound

theorem joint_positive_iff {T lo hi : Nat} (level : 5 ≤ T ∧ T ≤ 9)
    (left : 1 ≤ lo) (right : hi ≤ 5) :
    (grid 10 T lo hi).JointPositive ↔ 9 ≤ T ∨ lo ≤ hi := by
  constructor
  · intro hp
    apply Classical.byContradiction
    intro outside
    have bad : (grid 10 8 1 0).JointPositive :=
      grid_joint_positive_mono (by omega) (by intros; omega) hp
    obtain ⟨X, hx, obj⟩ := empty8_joint_zero
    obtain ⟨v, hv, lower⟩ := bad
    have h := lower X hx
    change v ≤ (grid 10 8 1 0).form (primeCost 10) (primeCost 10) X at h
    grind
  · intro inside
    by_cases one : detects1D T lo hi
    · exact joint_of_positive ((positive_iff level left right).2 one)
    · unfold detects1D at one
      have ht : T = 5 := by omega
      have cells : (lo = 1 ∧ hi = 1) ∨ (lo = 3 ∧ hi = 3) := by omega
      subst T
      rcases cells with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact joint5_1_positive
      · exact ⟨54439/102400, by decide +kernel, joint_minimum.2⟩

/-- Both sign predicates at arbitrary rational exponents, with inclusive grid rounding. -/
theorem shape_phase {γ a b : Rat} (level : 1/2 ≤ γ ∧ γ < 1)
    (left : 0 < a) (right : b ≤ 1/2) :
    let T := (γ*10).floor.toNat
    let lo := (a*10).ceil.toNat
    let hi := (b*10).floor.toNat
    ((shapeLP 10 γ a b).Positive ↔ detects1D T lo hi) ∧
    ((shapeLP 10 γ a b).JointPositive ↔ 9 ≤ T ∨ lo ≤ hi) := by
  have h₁ : (5:Int) ≤ (γ*10).floor := Rat.le_floor_iff.mpr (by grind)
  have h₂ : (γ*10).floor < (10:Int) := Rat.floor_lt_iff.mpr (by grind)
  have h₃ : (0:Int) < (a*10).ceil := Rat.lt_ceil_iff.mpr (by grind)
  have h₄ : (b*10).floor < (6:Int) := Rat.floor_lt_iff.mpr (by grind)
  have cuts : 5 ≤ (γ*10).floor.toNat ∧ (γ*10).floor.toNat ≤ 9 := by omega
  have lo : 1 ≤ (a*10).ceil.toNat := by omega
  have hi : (b*10).floor.toNat ≤ 5 := by omega
  exact ⟨positive_iff cuts lo hi, joint_positive_iff cuts lo hi⟩

end BilinearParityBreak1Plus1.GridPhase
