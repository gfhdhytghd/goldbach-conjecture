import UnconditionalSub916Centered1Plus1.Certificate
import Init.Grind.Ordered.Field

namespace UnconditionalSub916Centered1Plus1.Grid

/-- Clearing the denominator of each positive charge gives an outward rounding. -/
theorem ceilDiv_outward (numer denom : Nat) (pos : 0 < denom) :
    numer ≤ denom * ceilDiv numer denom := by
  have reconstruct := Nat.mod_add_div (numer+denom-1) denom
  have remainder := Nat.mod_lt (numer+denom-1) pos
  unfold ceilDiv
  omega

/-- Upper Darboux rectangle for the inverse-square density on one fine interval. -/
theorem inverse_square_step {a b : Rat} (pos : 0 < a) (ordered : a ≤ b)
    (fine : 1024*(b-a) ≤ a) :
    1024*((b-a)*a⁻¹*a⁻¹) ≤ 1025*(a⁻¹-b⁻¹) := by
  have bp : 0 < b := by grind
  have ca := Rat.mul_inv_cancel a (Rat.ne_of_gt pos)
  have cb := Rat.mul_inv_cancel b (Rat.ne_of_gt bp)
  have slope : 1024*b ≤ 1025*a := by grind
  have mul := Rat.mul_le_mul_of_nonneg_right slope (show 0 ≤ b-a by grind)
  apply Rat.le_of_mul_le_mul_right (c := a*a*b) _ (Rat.mul_pos (Rat.mul_pos pos pos) bp)
  calc
    _ = (1024*b)*(b-a) := by grind
    _ ≤ (1025*a)*(b-a) := mul
    _ = _ := by grind

/-- A partition carries its actual sum of upper rectangles in the third index. -/
inductive InverseSquareMesh : Rat → Rat → Rat → Prop where
  | stop (a : Rat) : InverseSquareMesh a a 0
  | step {a b last rest : Rat} (pos : 0 < a) (ordered : a ≤ b)
      (fine : 1024*(b-a) ≤ a) (tail : InverseSquareMesh b last rest) :
      InverseSquareMesh a last ((b-a)*a⁻¹*a⁻¹+rest)

theorem inverse_square_upper {a b cost : Rat} (mesh : InverseSquareMesh a b cost) :
    1024*cost ≤ 1025*(a⁻¹-b⁻¹) := by
  induction mesh with
  | stop => grind
  | step pos ordered fine _ ih =>
    have head := inverse_square_step pos ordered fine
    grind

theorem uniform_mesh_exists (a step : Rat) (count : Nat) (pos : 0 < a)
    (nonnegative : 0 ≤ step) (fine : 1024*step ≤ a) :
    ∃ upper, InverseSquareMesh a (a+(count : Rat)*step) upper := by
  induction count generalizing a with
  | zero =>
    exact ⟨0, by simpa [Rat.add_zero] using InverseSquareMesh.stop a⟩
  | succ n ih =>
    obtain ⟨tail, ht⟩ := ih (a+step) (by grind) (by grind)
    have h := InverseSquareMesh.step pos (show a ≤ a+step by grind)
      (show 1024*(a+step-a) ≤ a by grind) ht
    have endpoint : a+((n+1 : Nat) : Rat)*step = a+step+(n : Rat)*step := by
      simp only [Rat.natCast_add, Rat.natCast_ofNat]
      grind
    rw [endpoint]
    exact ⟨_,h⟩

/-- Pointwise numerator comparison after integrating the inner variable on an
expanded cell. The upper antiderivative is (r-d)^2/(2*r*d^2). -/
theorem expanded_tail_numerator {r d : Rat} (ordered : d ≤ r) :
    2*d*(r-d) ≤ r*r-d*d := by
  have nn : 0 ≤ r-d := by grind
  have square := Rat.mul_nonneg nn nn
  grind

def densityBudget : Rat := 1 - (Certificate.grid.value : Rat) / (unit : Rat)

theorem exact_density_budget :
    densityBudget = (4443815023 / 1000000000000 : Rat) ∧ (0 : Rat) < densityBudget := by
  unfold densityBudget
  rw [Certificate.grid_value]
  decide +kernel

/-- The prime-subresidual bound uses the ratio r/(c-r), which grows in r. -/
theorem prime_ratio_upper {r u c : Rat} (le : r ≤ u) (cp : 0 ≤ c) :
    r*(c-u) ≤ u*(c-r) := by
  have h := Rat.mul_le_mul_of_nonneg_right le cp
  grind

theorem primitive_difference {z l u : Rat} :
    l*(u-z)^2-u*(l-z)^2 = (u-l)*(u*l-z^2) := by grind

/-- Rational atanh-series majorant. The analytic logarithm remainder is bounded
by the geometric tail shown in the manuscript for 0 ≤ y ≤ 1/3. -/
def logUpper (x : Rat) : Rat :=
  let y := (x-1)/(x+1)
  ((List.range 8).map (fun j => 2*y^(2*j+1)/(2*j+1:Nat))).sum +
    2*y^17/(17*(1-y^2))

theorem buchstab_rational_caps :
    logUpper (125/71) < 71/125 ∧ logUpper (3/2)<2/3 ∧
    (1+logUpper (5/4))/(9/4)<544/1000 ∧ (1+logUpper (3/2))/(5/2)<563/1000 ∧
    1+logUpper 2 < 3*(71/125) ∧ (1+logUpper 2+71/125)/4 < 566/1000 := by
  decide +kernel

end UnconditionalSub916Centered1Plus1.Grid
