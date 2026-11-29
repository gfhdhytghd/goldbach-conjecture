import RigidityAndVariational.MaynardTaoCeiling

/-! Scalar extension of the rational Gram certificate. This gives the same
bounds for real coefficient vectors without a density or spectral assumption. -/
namespace TrackL.Ritz
open Lean.Grind Std Data

private def gapEntry (i j : Nat) :=
  (scale : Rat) * (inner * massEntry i j - energyEntry i j)

private def gapRow (k i : Nat) := if k < 90 then coeff k i + subdiag k * coeff (k+1) i else coeff k i

private theorem gap_diag (v : Vec) :
    form 91 gapEntry v = form 91 (gram 91 pivot gapRow gapRow) v := by
  change form 91 (fun i j => (scale : Rat)*(inner*massEntry i j-energyEntry i j)) v = _
  rw [form_scale,form_sub,form_scale]
  change (scale : Rat)*(inner*mass v-energy v) = _
  rw [ldl_congruence,gram_form]
  change _ = (sum 90 fun k => pivot k * lin 91 (gapRow k) v * lin 91 (gapRow k) v) +
    pivot 90 * lin 91 (gapRow 90) v * lin 91 (gapRow 90) v
  have h (k : Nat) (hk : k < 90) :
      lin 91 (gapRow k) v = coords v k + subdiag k * coords v (k+1) := by
    simp only [lin,gapRow,hk,ite_true,coords,Rat.add_mul,sum_add]
    rw [← sum_scale]
    apply congrArg (fun z : Rat => (sum 91 fun i => coeff k i * v i) + z)
    exact sum_congr fun i _ => Rat.mul_assoc ..
  have last : lin 91 (gapRow 90) v = coords v 90 := rfl
  rw [last]
  apply (show ∀ a b c d : Rat, a=c → b=d → a+b=c+d by intro a b c d h h'; rw [h,h'])
  · apply sum_congr
    intro i hi
    rw [h i hi]; grind
  · grind

private def bil (n : Nat) (A : Mat) (v w : Vec) :=
  sum n fun i => sum n fun j => A i j * v i * w j

private def deltaVec (k i : Nat) : Rat := if i = k then 1 else 0

private theorem eval_pair {n i j : Nat} (A : Mat) (hi : i<n) (hj : j<n) :
    bil n A (deltaVec i) (deltaVec j) = A i j := by
  apply Eq.trans _ ((sum_single n i (A i j)).trans (ite_eq_left hi))
  apply sum_congr
  intro s _
  by_cases he : s=i
  · subst s
    simp only [deltaVec,ite_true,Rat.mul_one]
    apply Eq.trans _ ((sum_single n j (A i j)).trans (ite_eq_left hj))
    exact sum_congr fun k _ => by by_cases h : k=j <;> simp [h]
  · simp [deltaVec,he]

private theorem polar (n) (A : Mat) (v w : Vec) :
    form n A (fun i => v i + w i) = form n A v + bil n A v w + bil n A w v + form n A w := by
  have h (a s t u z : Rat) : a*(s+t)*(u+z) = a*s*u+a*s*z+a*t*u+a*t*z := by grind
  simp only [form,bil,h,sum_add]

private theorem gap_symm (i j) : gapEntry i j = gapEntry j i := by
  simp [gapEntry,massEntry,energyEntry,massMoment,marginalMoment,Nat.add_comm,
    Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm,Nat.mul_assoc]

private theorem gram_symm (i j) :
    gram 91 pivot gapRow gapRow i j = gram 91 pivot gapRow gapRow j i :=
  sum_congr fun _ _ => by grind

/-- Recover entries from the quadratic-form identity on delta vectors and their sums. -/
private theorem gap_entries {i j} (hi : i < 91) (hj : j < 91) :
    gapEntry i j = gram 91 pivot gapRow gapRow i j := by
  have H := gap_diag (fun k => deltaVec i k + deltaVec j k)
  rw [polar, polar, eval_pair _ hi hj, eval_pair _ hj hi, eval_pair _ hi hj,
    eval_pair _ hj hi, gap_diag (deltaVec i), gap_diag (deltaVec j),gap_symm j i,gram_symm j i] at H
  exact (show ∀ a b s t : Rat, a+s+s+b=a+t+t+b → s=t by intro a b s t h; grind) _ _ _ _ H

section Extension
open Field.NormNum
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast Ring.intCast

private theorem lift_sum (n) (f : Nat → Rat) :
    (ofRat (sum n f) : K) = sum n (fun i => ofRat (f i)) := by
  induction n with
  | zero => exact (ofNat_eq 0).symm
  | succ n ih => simp only [sum,ofRat_add,ih]

private theorem lift_pos {r : Rat} (h : 0 < r) : 0 < (ofRat r : K) := by
  have hn := (Rat.lt_iff 0 r).mp h
  simp only [Rat.zero_num,Rat.zero_den,Int.zero_mul,Int.natCast_one,Int.mul_one] at hn
  unfold ofRat
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos (OrderedRing.pos_intCast_of_pos _ hn)
    (Field.IsOrdered.inv_pos_iff.mpr (OrderedRing.pos_natCast_of_pos _ (Nat.pos_of_ne_zero r.den_nz)))

private theorem lift_le {r s : Rat} (h : r ≤ s) : (ofRat r : K) ≤ ofRat s := by
  rcases Rat.le_iff_lt_or_eq.mp h with h | h
  · have hp := lift_pos (K := K) ((Rat.lt_iff_sub_pos _ _).mp h)
    rw [ofRat_sub,OrderedAdd.sub_pos_iff] at hp
    exact Std.le_of_lt hp
  · rw [h]; exact Std.le_refl _

def scalarForm (A : Mat) (v : Nat → K) := form 91 (fun i j => ofRat (A i j)) v

private theorem lift_form (A : Mat) (v : Vec) :
    (ofRat (form 91 A v) : K) = scalarForm A (fun i => ofRat (v i)) := by
  simp only [form,scalarForm,lift_sum,ofRat_mul]

private theorem lifted_gap (v : Nat → K) :
    scalarForm energyEntry v ≤ ofRat inner * scalarForm massEntry v := by
  let D : Nat → Nat → K := fun i j => ofRat (gapEntry i j)
  let L : Nat → Nat → K := fun i j => ofRat (gapRow i j)
  let p : Nat → K := fun i => ofRat (pivot i)
  have eq (i j) (hi : i < 91) (hj : j < 91) : D i j = gram 91 p L L i j := by
    simp only [D,gap_entries hi hj,gram,lift_sum,ofRat_mul,p,L]
  have positive (n : Nat) (f : Nat → K) (hf : ∀ i<n, 0 ≤ f i) : 0 ≤ sum n f := by
    induction n with
    | zero => exact Std.le_refl _
    | succ k ih =>
      change 0 ≤ sum k f + f k
      simpa only [Semiring.add_zero] using OrderedAdd.add_le_add (ih (fun i hi => hf i (by omega))) (hf k (by omega))
  have nn : 0 ≤ form 91 D v := by
    rw [form_congr v (fun i hi j hj => eq i j hi hj),gram_form]
    apply positive
    intro i hi
    have hx := @OrderedRing.sq_nonneg K _ _ _ _ _ _ (lin 91 (L i) v)
    have hp := lift_pos (K := K) (diagonal_certificate ⟨i,hi⟩).2.1
    have hh := OrderedRing.mul_nonneg (Std.le_of_lt hp) hx
    change 0 ≤ ofRat (pivot i) * lin 91 (L i) v * lin 91 (L i) v
    rw [Semiring.pow_succ,Semiring.pow_one] at hh
    simpa only [Semiring.mul_assoc] using hh
  simp only [D,gapEntry,ofRat_mul,ofRat_sub,form_scale,form_sub] at nn
  have hp := lift_pos (K := K) (by decide +kernel : 0 < (scale : Rat))
  apply OrderedAdd.sub_nonneg_iff.mp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left hp).mp
  rw [Semiring.mul_zero]
  exact nn

/-- Uniform bound on all real (or other ordered-field) coefficient vectors,
and a rational witness attaining at least the lower endpoint in that field. -/
theorem degree12_ordered_field_bracket (K : Type) [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] :
    (∃ v : Nat → K, 0 < scalarForm massEntry v ∧
      ofRat lower ≤ scalarForm energyEntry v / scalarForm massEntry v) ∧
    (∀ v : Nat → K, 0 < scalarForm massEntry v →
      scalarForm energyEntry v / scalarForm massEntry v ≤ ofRat inner) ∧
    (ofRat inner : K) < ofRat upper := by
  constructor
  · refine ⟨fun i => ofRat (testVector i),?_,?_⟩
    · rw [← lift_form]
      exact lift_pos lower_test_vector.1
    · rw [← lift_form,← lift_form,← ofRat_div]
      exact lift_le lower_test_vector.2
  constructor
  · intro v hv
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hv).mp
    rw [Field.div_eq_mul_inv,Semiring.mul_assoc,Field.inv_mul_cancel (Preorder.ne_of_gt hv),Semiring.mul_one]
    exact lifted_gap v
  · have h := lift_pos (K := K) ((Rat.lt_iff_sub_pos _ _).mp strict_margin.2)
    simpa only [ofRat_sub,OrderedAdd.sub_pos_iff] using h

end Extension
end TrackL.Ritz
