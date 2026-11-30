import Std
import Init.Grind.Ordered.Field

namespace Sub325FactoredDualShort1Plus1

open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Absolute scales at q=1. A is the size of a leading stationary coefficient.
The two expressions are the diagonal and the raw pair scale. -/
theorem stationary_charges {M U V Y G A H : K} (prod : U*V=M)
    (height : H*Y=G*M) (amplitude : A^2*M^2*G=Y^2)
    (mpos : 0 < M) (gpos : 0 < G) (ypos : 0 < Y) :
    A^2*V^2*(U*H)=Y*V ∧ A^2*V^2*(U*H)^2=M^2*G := by
  have nzm : M ≠ 0 := by grind
  have nzy : Y ≠ 0 := by grind
  have nzg : G ≠ 0 := by grind
  have h₁ : H=G*M/Y := by grind
  have h₂ : A^2=Y^2/(M^2*G) := by grind
  rw [h₁,h₂,← prod] at *
  grind

theorem coherent_bin_charge {M G B Y X E : K} (gpos : 0 < G) (ypos : 0 ≤ Y)
    (resolution : B*Y=X*G) (pairs : M^2*G ≤ E*B) : M^2*Y ≤ E*X := by
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right pairs ypos
  have lp : M^2*G*Y=M^2*Y*G := by grind
  have rp : E*B*Y=E*X*G := by grind
  rw [lp,rp] at scaled
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_lt_mul_of_pos_right (show E*X < M^2*Y by grind) gpos
  exact (Std.not_le_of_gt this) scaled

/-- Cauchy's finite occupancy inequality. Entries are nonnegative integer
multiplicities. Equality is allowed and empty bins are included. -/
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

/-- Logarithmic exponents, normalized by the target Y². A single term of
the derivative test supplies no savings unless its phase magnitude grows. -/
theorem factored_exponents (m v k y δ : K) :
    let u := m-v
    let h := k+m-y
    let amp := y-m-k/2
    (2*amp+2*v+(u+h)-2*y = v-y) ∧
    (2*amp+2*v+2*(u+h)-δ-2*y = 2*m+k-2*y-δ) ∧
    (1-v+(h-u)-δ = 1-y+k-δ) := by dsimp only; grind

/-- Positive near-diagonal and off-diagonal margins can coexist in the
two scalar tests precisely when y > 2m-1, with unrestricted real split. -/
theorem split_feasibility (m y k : K) :
    (∃ δ : K, 2*m+k-2*y < δ ∧ δ < 1-y+k) ↔ 2*m-1 < y := by
  constructor
  · rintro ⟨δ,_,_⟩; grind
  · intro _
    exact ⟨(2*m+k-2*y+1-y+k)/2,by grind,by grind⟩

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem coherent_charge (m y k : K) :
    2*m+k-2*y-(1-y+k)=2*m-1-y := by grind

/-- The same lower bound applies for every assignment of U and V in this box. -/
theorem quintuple_no_split {y k : K} (range : y ≤ 3/5) :
    ¬ ∃ δ : K, 2*(4/5)+k-2*y < δ ∧ δ < 1-y+k := by
  intro attempt
  have := (split_feasibility (4/5) y k).mp attempt
  grind

theorem equality_witness :
    (2*(4/5)+(1/8)-2*(17/30) : Rat)=71/120 ∧
    (1-17/30+1/8 : Rat)=67/120 ∧ (71/120-67/120 : Rat)=1/30 ∧
    (2*(4/5)+(1/8)-2*(3/5) : Rat)=21/40 ∧ (1-3/5+1/8 : Rat)=21/40 := by
  decide +kernel

theorem joint_necessary_boundary {b y k : K} (short : y/5 < b)
    (split : ∃ δ : K, 2*(4/5)+k-2*y < δ ∧ δ < 1-y+k) :
    3/25 < b := by
  have := (split_feasibility (4/5) y k).mp split
  grind

/-- Exact projection of the two split conditions and the strict short scale.
Feasibility of these scalars alone supplies no estimate for the signed sum. -/
theorem joint_scalar_threshold (b k : K) :
    (∃ y : K, 17/30 < y ∧ y/5 < b ∧
      ∃ δ : K, 2*(4/5)+k-2*y < δ ∧ δ < 1-y+k) ↔ 3/25 < b := by
  constructor
  · rintro ⟨y,_,short,split⟩
    exact joint_necessary_boundary short split
  · intro above
    let y := 3/5+(b-3/25)
    refine ⟨y,by dsimp [y]; grind,by dsimp [y]; grind,?_⟩
    exact (split_feasibility (4/5) y k).mpr (by dsimp [y]; grind)

end Sub325FactoredDualShort1Plus1
