import Std
import Init.Grind.Ordered.Field

namespace ConductorWeightedEffective1Plus1
open Lean.Grind

/-- α is the lower end of the conductor box. The factor d/g contributes
at least α−θ to its logarithmic weight, including when α < θ. -/
theorem dyadic_weight {α θ b v A : Rat} (hv : 0 ≤ v) (hA : 0 ≤ A)
    (cap : A*v ≤ 1/2) (hb : 0 ≤ b) (difference : α-θ ≤ b) :
    A*(1+α)*v - b/2 ≤ A*(1+θ)*v := by
  have pos := Rat.mul_nonneg hA hv
  have first := Rat.mul_le_mul_of_nonneg_right difference pos
  have second := Rat.mul_le_mul_of_nonneg_right cap hb
  grind only

/-- The other cofactor r/g pays for using the actual common modulus [r,d]. -/
theorem repulsion_cofactor {a k u : Rat} (ha : 0 ≤ a) (cap : k*u ≤ 1/2) :
    k*(1+a)*u - a/2 ≤ k*u := by
  have := Rat.mul_le_mul_of_nonneg_right cap ha
  grind only

/-- Two inequalities suffice on an entire strip. A is the target power
of the Page loss; K is the numerator of the Jutila repulsion loss. -/
def SplitAt (B c K A u : Rat) : Prop :=
  0 < u ∧ u < 1/6 ∧ A < (B-c)*u ∧ K < (B-c)*(1-6*u)

/-- A rational interior point exists exactly on this open half line. -/
theorem split_iff {B c K A : Rat} (kpos : 0 < K) (apos : 0 < A) :
    (∃ u, SplitAt B c K A u) ↔ c + K + 6*A < B := by
  constructor
  · rintro ⟨u,_,_,middle,low⟩; grind only
  · intro h
    let t : Rat := (6*A + B-c-K)/(12*(B-c))
    have pos : 0 < 12*(B-c) := by grind only
    have eqn : t*(12*(B-c)) = 6*A + B-c-K := Rat.div_mul_cancel (Rat.ne_of_gt pos)
    refine ⟨t,(Rat.mul_pos_iff_of_pos_right pos).mp ?_, (Rat.mul_lt_mul_right pos).mp ?_, ?_, ?_⟩
    all_goals grind only

/-- Shrinking the exceptional-linear cut towards its strict lower limit
also leaves enough cofactor decay for every f < 1. Use an effective
interior rational with u < 1/10, equivalent to 2u/(1−6u) < 1/2. -/
theorem exceptional_split {B f : Rat} (hf : 0 < f) (hf1 : f < 1)
    (hB : 4 + 5*f < B) : ∃ u, SplitAt B (2*(1+f)) 2 (f/2) u ∧ u < 1/10 := by
  obtain ⟨t,ht⟩ := (split_iff (B := B) (c := 2*(1+f)) (K := 2) (A := f/2)
    (by decide) (by grind)).mpr (by grind only)
  have gap : 0 < B-2*(1+f) := by grind only
  let low := (f/2)/(B-2*(1+f))
  have eqn : low*(B-2*(1+f)) = f/2 := Rat.div_mul_cancel (Rat.ne_of_gt gap)
  obtain ⟨ht0, ht6, htm, htl⟩ := ht
  have hlow : low < t := (Rat.mul_lt_mul_right gap).mp (by grind only)
  have hcap : low < 1/10 := (Rat.mul_lt_mul_right gap).mp (by grind only)
  let u := (low + (if t ≤ 1/10 then t else 1/10))/2
  have hu : low < u ∧ u < t ∧ u < 1/10 := by
    dsimp [u]; by_cases e : t ≤ 1/10
    · rw [ite_eq_left e]; grind only
    · rw [ite_eq_right e]; grind only
  have lower := (Rat.mul_lt_mul_right gap).mpr hu.1
  have upper := (Rat.mul_lt_mul_right gap).mpr hu.2.1
  have hlowpos := (Rat.mul_pos_iff_of_pos_right gap).mp (show 0 < low*(B-2*(1+f)) by grind only)
  exact ⟨u,by unfold SplitAt; grind only,hu.2.2⟩

theorem all_strips_feasible {B f : Rat} (hf : 0 < f) (hf1 : f < 1)
    (lin : 4+5*f < B) (quad : 5+5*f/2 < B) :
    (∃ u, SplitAt B 2 (2*(1+f)) (f/2) u) ∧
    (∃ u, SplitAt B (2*(1+f)) 2 (f/2) u ∧ u < 1/10) ∧
    (∃ u, SplitAt B 4 (1+f) (f/4) u) := by
  refine ⟨(split_iff (by grind) (by grind)).mpr (by grind only),
    exceptional_split hf hf1 lin, (split_iff (by grind) (by grind)).mpr (by grind only)⟩

/-- Both cost branches enter. At f = 1/2 the strict limiting B is 13/2. -/
theorem optimal_saving {a B f : Rat} (hf : 0 ≤ f) (lin : 4+5*f < B)
    (left : a*B ≤ f) (right : a*B ≤ 1-f) : a < 1/13 := by
  apply Classical.byContradiction
  intro ng
  have ha : (1/13 : Rat) ≤ a := by grind
  have h := Rat.mul_le_mul_of_nonneg_right ha (show 0 ≤ B by grind)
  grind only

/-- Cross-multiplied monotonicity of f/(A+b*f) on the left half and
(1-f)/(A+b*f) on the right half for positive affine denominators. -/
theorem affine_saving_on_halves {A b x y : Rat} (hA : 0 ≤ A) (hend : 0 ≤ A+b) (hxy : x ≤ y) :
    x*(A+b*y) ≤ y*(A+b*x) ∧ (1-y)*(A+b*x) ≤ (1-x)*(A+b*y) := by
  have diff : 0 ≤ y-x := by grind only
  have first := Rat.mul_nonneg diff hA
  have second := Rat.mul_nonneg diff hend
  grind only

/-- Every positive saving below the supremum has an interior width at f = 1/2. -/
theorem balanced_width {a : Rat} (hlt : a < 1/13) :
    ∃ B : Rat, 4+5*(1/2) < B ∧ 5+5*(1/2)/2 < B ∧ a*B < 1/2 := by
  have margin := Rat.mul_pos (show 0 < 1-13*a by grind only) (show 0 < 1-a by grind only)
  refine ⟨13/2+(1-13*a)/2, ?_⟩
  grind only

theorem requested_budget_suffices {B f : Rat} (hf : 0 ≤ f)
    (lin : 4+11*f/2 < B) : 4+5*f < B := by grind only

theorem requested_schedule_ceiling {a B f : Rat} (hf : 0 ≤ f) (lin : 4+11*f/2 < B)
    (left : a*B ≤ f) (right : a*B ≤ 1-f) : a < 2/27 := by
  apply Classical.byContradiction
  intro ng
  have ha : (2/27 : Rat) ≤ a := by grind
  have h := Rat.mul_le_mul_of_nonneg_right ha (show 0 ≤ B by grind)
  grind only

/-- Cross-multiplied strict padded conditions, in the order used by the proof. -/
def PaddedStrip (B c z u k power page : Rat) :=
  0 < u ∧ u < 1/6 ∧ (2+1/10000)*z < k*(1-6*u) ∧
  c+power*k < B ∧ page < (B-c)*u

instance (B c z u k power page : Rat) : Decidable (PaddedStrip B c z u k power page) := by
  unfold PaddedStrip; infer_instance

theorem concrete_strips :
    PaddedStrip (131/20) (201/100) (3/2+1/10000) (1/18) (451/100) (1001/1000) (1/4) ∧
    PaddedStrip (131/20) (301/100) (1+1/10000) (1/14) (351/100) (1001/1000) (1/4) ∧
    PaddedStrip (131/20) (401/100) (3/2+1/10000) (1/18) (451/100) (501/1000) (1/8) ∧
    PaddedStrip (131/20) (401/100) (2+1/10000) (1/18) (601/100) (1/4) 0 := by decide +kernel

theorem concrete_margins :
    ((2+1/10000 : Rat)*(1+3/10000) < 201/100) ∧
    ((2+1/10000 : Rat)*(3/2+3/10000) < 301/100) ∧
    ((2+1/10000 : Rat)*(2+3/10000) < 401/100) ∧
    ((2+1/10000 : Rat)/5 < 1/2) ∧
    ((1001/1000 : Rat)*(351/100)/14 < 1/2) ∧
    (3*(2+3/10000 : Rat)/(1+1/5) < 501/100) ∧
    (((131/20 : Rat)-501/100)/5 > 1/4) ∧
    ((131/20 : Rat)/2-(2+3/10000) > 1/4) ∧
    (8*(10/131 : Rat) < 1) := by decide +kernel

theorem exponent_comparisons :
    (1-1/(2*(13/2) : Rat) = 12/13) ∧ (1-1/(2*(27/4) : Rat) = 25/27) ∧
    (1-1/(2*(131/20) : Rat) = 121/131) ∧ ((12/13 : Rat) < 121/131) ∧
    ((121/131 : Rat) < 924/1000) ∧ ((924/1000 : Rat) < 25/27) ∧
    ((25/27 : Rat) < 926/1000) ∧ ((926/1000 : Rat) < 16/17) := by decide +kernel

/-- Arithmetic obligations for a hypothetical slope-two hybrid estimate through
1/5, with near-one density available through v. Here f = 1/2. -/
def HybridBudget (B v : Rat) : Prop :=
  1/5 ≤ v ∧ v < 1/2 ∧ 0 < B-5 ∧ 0 < B-4-3/2 ∧
  1/4 < (B-3)/5 ∧ 1/8 < (B-4)/5 ∧
  2*v < 3/4 ∧ 3*v/(1+v) < 3/4 ∧ 2*(1/5 : Rat) < 3/4 ∧
  1/4 < B*v-3*v/(1+v) ∧ 1/4 < B*v-(9/2)*v/(1+v) ∧
  1/8 < B*v-6*v/(1+v) ∧ 6/(1+v)^2 < B ∧ 1/4 < B/2-2

instance (B v : Rat) : Decidable (HybridBudget B v) := by unfold HybridBudget; infer_instance

theorem conditional_budget_arithmetic :
    HybridBudget 6 (1/5) ∧ HybridBudget (277/50) (11/50) ∧
    (1-1/(2*6 : Rat) = 11/12) ∧ (1-1/(2*(277/50) : Rat) = 252/277) ∧
    ((252/277 : Rat) < 91/100) := by decide +kernel

end ConductorWeightedEffective1Plus1
