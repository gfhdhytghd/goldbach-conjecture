import Std
import Init.Grind.Ordered.Field

namespace SubFiveSeventhsEffective1Plus1.Overlap

def spaced (d x : Rat) : List Rat → Prop
  | [] => True
  | y::ys => x+d≤y ∧ spaced d y ys

/-- The ordered lifts of distinct folded centers occupy an interval of length L. -/
theorem packed {d x hi : Rat} (xs : List Rat) (hx : x≤hi)
    (range : ∀ y ∈ xs, y≤hi) (order : spaced d x xs) :
    (xs.length : Rat)*d ≤ hi-x := by
  induction xs generalizing x with
  | nil => simp; grind only
  | cons y ys ih =>
    obtain ⟨step,tail⟩ := order
    have h := ih (x := y) (range y (by simp)) (fun z hz => range z (by simp [hz])) tail
    simp only [List.length_cons,Rat.natCast_add]
    grind only

/-- The numerator fiber size is k. Spacing k²/(4D²) and image length
2rQ/(YD) give this upper bound for its normalized projection weight. -/
theorem weight {k r Y Q D n : Rat} (kp : 0<k) (rp : 0<r) (yp : 0<Y)
    (dp : 0<D) (span : (n-1)*k^2/(4*D^2) ≤ 2*r*Q/(Y*D)) :
    k*n/r ≤ k/r+8*Q*D/(Y*k) := by
  have d2 := Rat.mul_pos dp dp
  have dd : 0<4*D^2 := by grind only
  have yd := Rat.mul_pos yp dp
  have yk := Rat.mul_pos yp kp
  have m := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right span (Std.le_of_lt dd)) (Std.le_of_lt yd)
  have a := Rat.div_mul_cancel (a := (n-1)*k^2) (show 4*D^2 ≠ 0 by grind only)
  have b := Rat.div_mul_cancel (a := 2*r*Q) (show Y*D ≠ 0 by grind only)
  have l := Rat.div_mul_cancel (a := k*n) (show r≠0 by grind only)
  have m1 := Rat.div_mul_cancel (a := k) (show r≠0 by grind only)
  have m2 := Rat.div_mul_cancel (a := 8*Q*D) (show Y*k≠0 by grind only)
  have swap (x y z : Rat) : x*y*z=x*z*y := by grind only
  rw [a,swap (2*r*Q/(Y*D)) (4*D^2) (Y*D),b] at m
  have short : (n-1)*k^2*Y ≤ 8*r*Q*D := by
    apply Rat.le_of_mul_le_mul_right _ dp
    grind only
  apply Rat.le_of_mul_le_mul_right _ rp
  rw [Rat.add_mul,l,m1]
  apply Rat.le_of_mul_le_mul_right _ yk
  rw [Rat.add_mul,swap (8*Q*D/(Y*k)) r (Y*k),m2]
  grind only

/-- Exponent arithmetic for the MPR/sparse Parseval bound, including a
common-support extremizer of these two norm constraints. -/
theorem common_support (w g : Rat) :
    (w-1)+2*(1-w/2)=1 ∧
    (w-1)+2*(1-w/2-g/2)=1-g ∧
    (w-1)+2*(1-w/2)+2*(1-w/2-g/2)-2*(1-g)=1-w+g := by
  grind only

theorem inherited_endpoint_tests :
    (9/25 : Rat)+2*(1-(12/5)*(9/25))/5 < 5/12 ∧
    (5/12 : Rat)-3*(7/25)/2 = -1/300 ∧
    (1 : Rat)-2/7-1/4+1/3 = 67/84 ∧ (19/24 : Rat)<67/84 := by decide +kernel

end SubFiveSeventhsEffective1Plus1.Overlap
