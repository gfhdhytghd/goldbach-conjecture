import SubFiveSeventhsEffective1Plus1.Rectangle
import SubFiveSeventhsEffective1Plus1.Gram

namespace SubFiveSeventhsEffective1Plus1.Orbit
open Rectangle

/-- The orthogonality condition after averaging over the additive shifts. -/
theorem congruence_filter {d m : Nat} {n n' : Int} (unit : Nat.Coprime d m) :
    ((m : Int)*n) % d = ((m : Int)*n') % d ↔ n % d = n' % d := by
  simp only [Int.emod_eq_emod_iff_emod_sub_eq_zero, ← Int.dvd_iff_emod_eq_zero,
    ← Int.mul_sub, Int.ofNat_dvd_left, Int.natAbs_mul, Int.natAbs_natCast]
  exact ⟨unit.dvd_of_dvd_mul_left, fun h => Nat.dvd_mul_left_of_dvd h m⟩

/-- Once the fiber size is bounded, weighted Cauchy transfers the *mean*
plain-factor square to the sparse mass. The mask may vary inside a fiber. -/
theorem projected_energy (xs : List Atom) {d K P : Rat} (hp : 0<d)
    (h : ∀ i∈xs, dominated i) (size : sumBy xs Atom.globalPrice ≤ d*K)
    (mass : sumBy xs Atom.localPrice ≤ d*P) :
    (sumBy xs Atom.mass/d)^2 ≤ K*P := by
  have a := weighted_cauchy xs h
  have pg := sum_nonnegative xs _ (fun i hi => (h i hi).2.1)
  have pl := sum_nonnegative xs _ (fun i hi => (h i hi).2.2.1)
  have m := Rat.mul_le_mul_of_nonneg_right size pl
  have n := Rat.mul_le_mul_of_nonneg_left mass (Std.le_trans pg size)
  have dq := Rat.div_mul_cancel (a := sumBy xs Atom.mass) (show d≠0 by grind only)
  have dp := Rat.mul_pos hp hp
  apply Rat.le_of_mul_le_mul_right _ dp
  have sq := congrArg (fun v : Rat => v^2) dq
  calc
    _ = (sumBy xs Atom.mass/d*d)^2 := by grind only
    _ = (sumBy xs Atom.mass)^2 := sq
    _ ≤ d*K*(d*P) := Std.le_trans a (Std.le_trans m n)
    _ = K*P*(d*d) := by grind only

/-- Normalized terms in the bilinear geometric-progression bound. -/
theorem bilinear_bill {m n d q : Rat} (hm : 0<m) (hn : 0<n) (hd : 0<d) (hq : 0<q) :
    (m+(n/d/q+1)*(m+q))/(m*n) =
    1/(d*q)+1/(d*m)+2/n+q/(m*n) := by
  have cm := Rat.mul_inv_cancel m (show m≠0 by grind only)
  have cn := Rat.mul_inv_cancel n (show n≠0 by grind only)
  have cd := Rat.mul_inv_cancel d (show d≠0 by grind only)
  have cq := Rat.mul_inv_cancel q (show q≠0 by grind only)
  simp only [Rat.div_def, Rat.inv_mul_rev]
  grind only

end SubFiveSeventhsEffective1Plus1.Orbit
