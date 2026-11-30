import Std
import Init.Grind.Ordered.Field

namespace Sub325SignedMellinShort1Plus1

/-- Exponents of T and of the positive Fourier kernel's integral in t. -/
def height (y k : Rat) := 1-y+k
def curvature (y k : Rat) := max 0 (k+y-1)
def flatExcess (y k : Rat) := (1+k)/2-y
def fiveMoment (y k : Rat) := flatExcess y k + height y k/8

theorem fixed_mode_criterion (y k : Rat) :
    fiveMoment y k = (5+5*k-9*y)/8 ∧
    (fiveMoment y k < 0 ↔ k < (9*y-5)/5) := by
  unfold fiveMoment flatExcess height
  grind

theorem four_mode_criterion (y k : Rat) :
    flatExcess y k < 0 ↔ k < 2*y-1 := by unfold flatExcess; grind

/-- r is the reciprocal of the long-slot Hölder exponent (1, 3/4, or 1/2).
The dyadic sweep includes its transverse width and the change of measure. -/
def sweepExcess (y k r : Rat) :=
  flatExcess y k + curvature y k/2 + (5-4*r)*height y k/8

theorem sweep_dominates_fixed {y k r : Rat} (hr : r ≤ 1) (ht : 0 ≤ height y k) :
    fiveMoment y k ≤ sweepExcess y k r := by
  have mul := Rat.mul_nonneg (show 0 ≤ 1-r by grind) ht
  have cur : 0 ≤ curvature y k := by simp [curvature, Rat.max_def]; split <;> grind
  unfold fiveMoment sweepExcess
  grind

theorem sweep_three_costs (y k : Rat) :
    sweepExcess y k 1 = fiveMoment y k+curvature y k/2 ∧
    sweepExcess y k (3/4) = flatExcess y k+curvature y k/2+height y k/4 ∧
    sweepExcess y k (1/2) = flatExcess y k+curvature y k/2+3*height y k/8 := by
  unfold sweepExcess fiveMoment
  grind

theorem window_mass (y k : Rat) :
    let width := max (1-y) k
    let amplitude := y-1/2-curvature y k/2
    amplitude+width = 1/2+curvature y k/2 ∧
    (width-1 < k-y ↔ 0 < k ∧ y < 1) := by
  dsimp
  unfold curvature
  simp only [Rat.max_def]
  split <;> split <;> grind

theorem honest_witness {y : Rat} (_lo : 7/12 ≤ y) (hi : y ≤ 3/5) :
    curvature y (1/4)=0 ∧ 1/40 ≤ flatExcess y (1/4) ∧
    17/160 ≤ fiveMoment y (1/4) ∧ 2/5 < height y (1/4) := by
  unfold curvature fiveMoment flatExcess height
  simp only [Rat.max_def]
  split <;> grind

theorem lower_edge_fifth : (9*(7/12 : Rat)-5)/5=1/20 := by decide +kernel

/-- After reflecting one or two coordinates of exponent 1/5. The logarithm
of the coherent Gram contribution is measured relative to Y². -/
def reflectedFloor (y k : Rat) (d : Nat) : Rat :=
  3/5-y + (d : Rat)*(height y k-2/5)

theorem b_process_scales (y k : Rat) :
    let t := height y k
    let amp := y-4/5-k/2
    let inner := 2/5+k+4/5-y
    -- Two factors of the number of outer tuples, two reflected amplitudes,
    -- and inner^2/T for the same-bin pairs (all in exponent coordinates).
    2*(t-1/5+1/5)+2*(amp+1/5-t/2)+2*inner-t-2*y = reflectedFloor y k 1 ∧
    2*(2*t-2/5)+2*(amp+2/5-t)+2*inner-t-2*y = reflectedFloor y k 2 := by
  dsimp [reflectedFloor,height]
  grind

theorem signed_witness {y : Rat} (hi : y ≤ 3/5) :
    1/4 ≤ reflectedFloor y (1/4) 1 ∧ 1/2 ≤ reflectedFloor y (1/4) 2 := by
  unfold reflectedFloor height
  grind

/-- Favorable scalar tests on the five-equal box at offset 1/4. The flat
condition even grants a time mean of constant order. The final two tests
refer to the post-reflection absolute Gram estimate. -/
def scalarBranches (y : Rat) : Prop :=
  4/5 < y ∨ 3/5 < y ∨ 3/5 < (3*y-1)/2 ∨
  fiveMoment y (1/4) < 0 ∨ flatExcess y (1/4) < 0 ∨
  reflectedFloor y (1/4) 1 < 0 ∨ reflectedFloor y (1/4) 2 < 0

theorem absolute_schedule_projection (b : Rat) :
    (∃ y : Rat, 17/30 < y ∧ y/5 < b ∧ scalarBranches y) ↔ 3/25 < b := by
  constructor
  · rintro ⟨y, _, short, branch⟩
    unfold scalarBranches fiveMoment flatExcess reflectedFloor height at branch
    grind
  · intro positive
    let y := 3/5 + (b - 3/25)
    exact ⟨y,by dsimp [y]; grind,by dsimp [y]; grind,
      Or.inr (Or.inl (by dsimp [y]; grind))⟩

theorem cross_bin_necessary {inside between cap : Rat} (total : inside+between ≤ cap) :
    between ≤ -(inside-cap) := by grind

/-- In the transformed one-coordinate phase the logarithmic and reciprocal
parts have the same derivative equation used in the analytic calculation. -/
theorem stationary_equation {x C c d : Rat} (nonzero : x ≠ 0)
    (eq : d*x^2 = c*x+C) : C/x^2+c/x = d := by grind

theorem signed_bin_example : (1+1+(-1)+(-1) : Int)^2 = 0 ∧
    (1+1 : Int)^2 + ((-1)+(-1))^2 = 8 := by decide +kernel

theorem bin_pair_count (bins : List Nat) :
    bins.sum^2 ≤ bins.length * (bins.map (·^2)).sum := by
  have main (xs : List Nat) (n : Nat) :
      2*n*xs.sum ≤ xs.length*n^2+(xs.map (·^2)).sum := by
    induction xs with
    | nil => simp
    | cons m ms ih =>
      have sq : 2*n*m ≤ n^2+m^2 := by
        rcases Nat.le_total n m with h | h
        · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
          grind
        · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
          grind
      simp only [List.sum_cons,List.length_cons,List.map_cons]
      grind
  induction bins with
  | nil => simp
  | cons n xs ih =>
    have cross := main xs n
    simp only [List.sum_cons,List.length_cons,List.map_cons]
    grind


/-- Two unequal slopes share the exact dual frequency. Both first-derivative
equations are bracketed at B and B+1. No floating-point phase evaluation. -/
theorem common_dual_pair :
    let B : Rat := 4096
    let X := B^5
    let G : Rat := 32768
    let r := 536870913/B^2
    let s := 536870881/((B-1)*(B+1))
    let d : Rat := 536870905
    536870881*B^2-536870913*((B-1)*(B+1))=1 ∧ r < s ∧
    X*r/B^3-G/B=d ∧ d ≤ X*s/B^3-G/B ∧
    X*s/(B*(B+1)^2)-G/(B+1) < d ∧
    X*s/(B+1)^3-G/(B+1) < d ∧ 8*(X/B^2+G/r)*(s-r)<1/100 := by
  decide +kernel

end Sub325SignedMellinShort1Plus1
