import RigidityAndVariational.RitzBasisChecks

namespace TrackL.Ritz
open Data

private theorem val_ones {k} (hk : k < 91) : zval ones k = 1 := by
  exact (show ∀ i : Fin 91, zval ones i = 1 by decide +kernel) ⟨k,hk⟩

private theorem analysis_lookup (k j : Nat) (hj : j < 91) : zval (analysisRow k) j = coeff k j := by
  have h : j < features.size := hj
  simp [zval,analysisRow,coeff,feature,List.getD_eq_getElem?_getD,Array.getD,
    h]

private theorem synthesis_lookup (i j : Nat) (hj : j < 91) :
    zval (synthesisRow i) j = basisCoefficient i j := by
  have h : j < basis.size := hj
  simp [zval,synthesisRow,basisCoefficient,basisPoly,List.getD_eq_getElem?_getD,Array.getD,
    h]

theorem inverse_entries {i j : Nat} (hi : i < 91) (hj : j < 91) :
    (sum 91 (fun k => basisCoefficient i k * coeff k j) = if i=j then (basisScale : Rat) else 0) ∧
    (sum 91 (fun k => coeff i k * basisCoefficient k j) = if i=j then (basisScale : Rat) else 0) := by
  have h := basis_inverse_certificate i hi j hj
  simp only [inverseOK,Bool.and_eq_true,beq_iff_eq] at h
  have cast (v : Int) (hv : v = if i=j then (basisScale : Int) else 0) :
      (v : Rat) = if i=j then (basisScale : Rat) else 0 := by
    rw [hv]; split <;> rfl
  constructor
  · have eq := (weightedDot_spec ones (synthesisRow i) (feature j)).symm.trans (cast _ h.1)
    apply Eq.trans _ eq
    apply sum_congr
    intro k hk
    rw [val_ones hk,synthesis_lookup i k hk,Rat.one_mul]
    rfl
  · have eq := (weightedDot_spec ones (analysisRow i) (basisPoly j)).symm.trans (cast _ h.2)
    apply Eq.trans _ eq
    apply sum_congr
    intro k hk
    rw [val_ones hk,analysis_lookup i k hk,Rat.one_mul]
    rfl

def synth (x : Vec) (i : Nat) := lin 91 (basisCoefficient i) x / (basisScale : Rat)

private theorem delta_lin (v : Vec) {i} (hi : i < 91) :
    lin 91 (fun j => if i=j then (basisScale : Rat) else 0) v = (basisScale : Rat)*v i := by
  apply Eq.trans _ ((sum_single 91 i ((basisScale : Rat)*v i)).trans (ite_eq_left hi))
  apply sum_congr
  intro j _
  by_cases h : i=j <;> simp [h,eq_comm]

theorem reconstruct (v : Vec) {i} (hi : i < 91) : synth (coords v) i = v i := by
  unfold synth coords
  rw [lin_comp]
  have h : lin 91 (fun j => sum 91 fun k => basisCoefficient i k * coeff k j) v =
      lin 91 (fun j => if i=j then (basisScale : Rat) else 0) v :=
    sum_congr fun j hj => by simp only [(inverse_entries hi hj).1]
  rw [h,delta_lin v hi,Rat.mul_comm,Rat.mul_div_cancel (by decide +kernel)]

theorem analyze_synth (x : Vec) {k} (hk : k < 91) : coords (synth x) k = x k := by
  have linv : coords (synth x) k =
      (lin 91 (coeff k) (fun i => lin 91 (basisCoefficient i) x)) / (basisScale : Rat) := by
    change (sum 91 fun i => coeff k i * (lin 91 (basisCoefficient i) x / (basisScale : Rat))) =
      (sum 91 fun i => coeff k i * lin 91 (basisCoefficient i) x) / (basisScale : Rat)
    simp only [Rat.div_def]
    rw [← sum_scale_right]
    exact sum_congr fun _ _ => (Rat.mul_assoc ..).symm
  rw [linv,lin_comp]
  have h : lin 91 (fun j => sum 91 fun i => coeff k i * basisCoefficient i j) x =
      lin 91 (fun j => if k=j then (basisScale : Rat) else 0) x :=
    sum_congr fun j hj => by simp only [(inverse_entries hk hj).2]
  rw [h,delta_lin x hk,Rat.mul_comm,Rat.mul_div_cancel (by decide +kernel)]

end TrackL.Ritz
