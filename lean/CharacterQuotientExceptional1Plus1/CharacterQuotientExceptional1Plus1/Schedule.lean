import CharacterQuotientExceptional1Plus1.JointTransfer

namespace CharacterQuotientExceptional1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- Data on one dyadic block. All Fourier/zero estimates enter as hypotheses. -/
structure ArcBlock (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] (k d s C D : Nat) where
  bad : Nat → Bool
  weight : Nat → R
  main : Nat → R
  regular : Nat → R
  minor : Nat → R
  height : R
  positive : 0 < height
  support : ∀ m, weight m ≠ 0 → Prime m ∨ ProperPrimePower m
  split : ∀ n ∈ block (2^k), convolution n weight = main n + regular n + minor n
  gap : ∀ n ∈ block (2^k), 4 ≤ n → n%2 = 0 → bad n = false →
    height ≤ main n - powerMass n weight
  discard : (block (2^k)).countP bad * (scale d k)^s ≤ D*2^k
  energy : (2*(total (block (2^k)) (fun n => regular n ^ 2) +
    total (block (2^k)) (fun n => minor n ^ 2))) * (((scale d k)^s : Nat) : R)
      ≤ ((C*2^k : Nat) : R)*height^2

theorem joint_all_cutoffs {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {d s C D start : Nat} (hs : s < d)
    (data : ∀ k, start ≤ k → ArcBlock R k d s C D) {Y : Nat} (hY : 4 ≤ Y) :
    (E Y)^d ≤ (d*(C+D+(2^start)^s)*2^d*2^(d-s))^d * Y^(d-s) := by
  apply from_eventual_blocks hs _ hY
  intro k hk
  let a := data k hk
  exact joint_goldbach_transfer _ a.bad a.weight a.main a.regular a.minor a.positive
    a.support a.split a.gap a.discard a.energy

/-- Conditions used in the small-conductor Jutila estimate, with explicit room
for padding the conductor-height boxes and for the effective Page bound. -/
def smallGapBudget (B c u k f : Rat) : Prop :=
  0 < u ∧ u < 1/6 ∧ 4 < c ∧ 2*(1+f) < k*(1-6*u) ∧
  k < B-c ∧ f/2 < (B-c)*u ∧ 3*f/2 < 1

instance (B c u k f : Rat) : Decidable (smallGapBudget B c u k f) := by
  unfold smallGapBudget
  infer_instance

theorem concrete_density_budgets :
    smallGapBudget (60/7) (401/100) (1/18) (453/100) (1/2) ∧
    smallGapBudget (5000/431) (401/100) (1/18) (453/100) (1/2) := by decide +kernel

theorem box_padding_certificates :
    ((2+1/10000 : Rat)*(2+1/10000+2/10000) < 401/100) ∧
    ((2+1/10000 : Rat)*(3/2+1/200)/(1-6/18) < 453/100) ∧
    ((2+1/10000 : Rat)*(2+1/200)/(1-6/18) < 61/10) ∧
    ((60/7-501/100 : Rat)/5 > 1/4) := by decide +kernel

/-- Existence of an interior splitting point after sending padding to zero. -/
theorem cutoff_feasible {B f : Rat} (hf : 0 < f) (h : 6+5*f < B) :
    ∃ u : Rat, 0 < u ∧ u < 1/6 ∧ f/2 < (B-4)*u ∧
      2*(1+f) < (B-4)*(1-6*u) := by
  let u : Rat := (B-6+f)/(12*(B-4))
  have pos : 0 < (12*(B-4) : Rat) := by grind
  have eqn : u*(12*(B-4)) = B-6+f := by
    exact Rat.div_mul_cancel (show 12*(B-4) ≠ 0 from Rat.ne_of_gt pos)
  refine ⟨u, (Rat.mul_pos_iff_of_pos_right pos).mp ?_, (Rat.mul_lt_mul_right pos).mp ?_, ?_, ?_⟩
  all_goals grind only

theorem cutoff_necessary {B f u : Rat} (a : f/2 < (B-4)*u)
    (b : 2*(1+f) < (B-4)*(1-6*u)) : 6+5*f < B := by grind

theorem rational_schedules :
    (1 - (431/5000 : Rat)/2 = 9569/10000) ∧
    ((9569/10000 : Rat) < 957/1000) ∧
    (1 - (7/60 : Rat)/2 = 113/120) ∧
    ((113/120 : Rat) < 471/500) ∧
    (1 - (2/17 : Rat)/2 = 16/17) ∧
    ((7/10 : Rat) < 18/25) ∧ ((18/25 : Rat) < 19/24) ∧
    (1 - (1/(10/3) : Rat) = 7/10) ∧ (1 - (1/(25/7) : Rat) = 18/25) := by decide +kernel

/-- Optimization of the two-branch saving within this budget. -/
theorem schedule_ceiling {B f a : Rat} (hf : 0 ≤ f) (hB : 6+5*f < B)
    (large : a*B ≤ f) (small : a*B ≤ 1-f) : a < 1/17 := by
  apply Classical.byContradiction
  intro ng
  have h : (1/17 : Rat) ≤ a := by grind
  have pos : 0 < B := by grind
  have hk := Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt pos)
  grind

theorem li_printed_margin :
    ((372/1000 : Rat)*(835/1000)*(1+2/100000)^2 < 311/1000) ∧
    ((1/100 : Rat) < 6601/10000 - (20797/10000)*(311/1000) - 1/1000000000) := by
  decide +kernel

section
set_option exponentiation.threshold 1100
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
    [OrderedRing R] {C D start Y : Nat}

/-- Specializations retain both analytic energy hypotheses through ArcBlock. -/
theorem effective_957_transfer (h : ∀ k, start ≤ k → ArcBlock R k 1000 43 C D) (y : 4 ≤ Y) :
    (E Y)^1000 ≤ (1000*(C+D+(2^start)^43)*2^1000*2^957)^1000 * Y^957 :=
  joint_all_cutoffs (by decide) h y

theorem effective_942_transfer (h : ∀ k, start ≤ k → ArcBlock R k 500 29 C D) (y : 4 ≤ Y) :
    (E Y)^500 ≤ (500*(C+D+(2^start)^29)*2^500*2^471)^500 * Y^471 :=
  joint_all_cutoffs (by decide) h y

theorem seven_tenths_transfer (h : ∀ k, start ≤ k → ArcBlock R k 10 3 C D) (y : 4 ≤ Y) :
    (E Y)^10 ≤ (10*(C+D+(2^start)^3)*2^10*2^7)^10 * Y^7 :=
  joint_all_cutoffs (by decide) h y

end
end CharacterQuotientExceptional1Plus1
