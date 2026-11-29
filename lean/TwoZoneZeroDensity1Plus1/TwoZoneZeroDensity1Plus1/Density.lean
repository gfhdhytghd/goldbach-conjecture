import TwoZoneZeroDensity1Plus1.Basic

namespace TwoZoneZeroDensity1Plus1
open Std Lean.Grind

def leftCurve (σ : Rat) : Rat := 3 / (2-σ)
def rightCurve (σ : Rat) : Rat := 3 / (3*σ-1)
def classicalCurve (σ : Rat) : Rat :=
  if σ ≤ 3/4 then leftCurve σ else rightCurve σ

theorem left_cross {σ : Rat} (h : σ ≤ 3/4) : 5*3 ≤ 12*(2-σ) := by grind

theorem right_cross {σ : Rat} (h : 3/4 ≤ σ) : 5*3 ≤ 12*(3*σ-1) := by grind

theorem four_fifths_counterexample :
    ¬ (5*3 : Rat) ≤ 12*(2-4/5) ∧ leftCurve (4/5) = 5/2 ∧
    rightCurve (4/5) = 15/7  := by grind [leftCurve, rightCurve]

private theorem div_le {d a b : Rat} (hd : 0 < d) (h : a ≤ b*d) : a/d ≤ b := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hd).mp
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hd)]
  simpa only [Semiring.mul_one] using h

theorem piecewise_supremum :
    (∀ σ : Rat, 1/2 ≤ σ → σ ≤ 1 → classicalCurve σ ≤ 12/5) ∧
    classicalCurve (3/4) = 12/5 ∧ rightCurve (3/4) = 12/5 := by
  refine ⟨?_, by grind [classicalCurve, leftCurve], by grind [rightCurve]⟩
  intro σ _ _
  unfold classicalCurve leftCurve rightCurve
  split <;> apply div_le <;> grind

theorem weighted_supremum :
    (∀ σ : Rat, 1/2 ≤ σ → σ ≤ 1 → (1-σ)*classicalCurve σ ≤ 1) ∧
    (1-(1/2 : Rat))*classicalCurve (1/2) = 1 := by
  refine ⟨?_, by grind [classicalCurve, leftCurve]⟩
  intro σ lo hi
  unfold classicalCurve leftCurve rightCurve
  split
  · have den : 0 < 2-σ := by grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right den).mp
    simp only [Field.div_eq_mul_inv]
    rw [Semiring.mul_assoc, Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt den)]
    grind
  · have den : 0 < 3*σ-1 := by grind
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right den).mp
    simp only [Field.div_eq_mul_inv]
    rw [Semiring.mul_assoc, Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt den)]
    grind

/-- Exponents of d, q, |v|X; z bounds the additive frequency, not a sharp zero cutoff. -/
theorem conductor_height {d q w v z : Rat} (induced : d ≤ q) (den : q ≤ w)
    (arc : q+z ≤ v) : d+z ≤ v ∧ 2*d+z ≤ w+v := by grind

/-- A floor for the retained height changes the density-box exponent even at d = q = P. -/
theorem padded_height {d w v s : Rat} (den : d ≤ w) :
    2*d + max (v-d) s ≤ max (w+v) (2*w+s) := by grind

theorem frequency_envelope {d q P V F : Rat} (d0 : 0 ≤ d) (f0 : 0 ≤ F) (dq : d ≤ q)
    (qP : q ≤ P) (arc : q*F ≤ V) : d*F ≤ V ∧ d^2*F ≤ P*V := by
  have freq := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right dq f0) arc
  have nz := Std.le_trans (OrderedRing.mul_nonneg d0 f0) freq
  have h1 := OrderedRing.mul_le_mul_of_nonneg_left freq d0
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans dq qP) nz
  grind only

/-- Comparison of the two terms in Chen-Gupta-Li Theorem 1.2 at one modulus.
Here d and t are log q and log T in the same units. -/
theorem fixed_modulus_height (d t : Rat) :
    (7/3)*d+2*t ≤ (30/13)*(d+t) ↔ d ≤ 12*t := by grind

def minorSaving (w v : Rat) := min (min w v) (2/5)

theorem projected_optimum {w v m η : Rat}
    (h : (12/5)*max (2*w) (w+v) ≤ 1) (hm : m ≤ minorSaving w v) :
    m ≤ 5/24 ∧ min η (m-η) ≤ 5/48 := by
  unfold minorSaving at hm
  grind

theorem balance (m η : Rat) : min η (m-η) ≤ m/2 ∧ min (m/2) (m-m/2) = m/2 := by grind

theorem limiting_exponents :
    (12/5 : Rat)*(2*(5/24)) = 1 ∧ minorSaving (5/24) (5/24) = 5/24 ∧
    1-(5/24)/2 = (43/48 : Rat) ∧ 1-5/24 = (19/24 : Rat) ∧
    (22/25 : Rat) < 43/48 ∧ (43/48 : Rat) < 9/10 ∧ (19/24 : Rat) < 879/1000 := by grind [minorSaving]

theorem literal_left_supremum :
    (∀ σ : Rat, 1/2 ≤ σ → σ ≤ 4/5 → leftCurve σ ≤ 5/2) ∧ leftCurve (4/5) = 5/2 := by
  refine ⟨?_, by grind [leftCurve]⟩
  intro σ _ _
  unfold leftCurve
  apply div_le <;> grind

theorem middle_and_near_weight (σ : Rat) :
    (4/5 ≤ σ → σ ≤ 9/10 → 1/5 ≤ 2*(1-σ) ∧ 2*(1-σ) ≤ 2/5) ∧
    (9/10 < σ → σ ≤ 1 → 0 ≤ 2*(1-σ) ∧ 2*(1-σ) < 1/5) ∧
    rightCurve (5/6) = 2 := by grind [rightCurve]

/-- A test mass at u log P = 1: exp(-1/w) > 3^(-5) > 2^(-8) at both widths. -/
theorem single_mass_size :
    (1/(5/24) : Rat) < 5 ∧ (1/(41/200) : Rat) < 5 ∧
    (1/2^24 : Rat) < 1/2^8 ∧ (1/2^8 : Rat) < 1/3^5 := by grind

end TwoZoneZeroDensity1Plus1
