import SubQuarterLowLevelGamma01Plus1.Endpoint
import SubQuarterLowLevelGamma01Plus1.Input.Foundation.VaughanIdentity

namespace AM5.Comb
open Std Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

def harmonic : Nat → Rat
  | 0 => 0
  | k+1 => harmonic k + 1 / ((k+1:Nat):Rat)

def primitive (m K : Nat) : Rat :=
  divisorSum m fun d t => (moebius t : Rat)*harmonic (K/d)

private theorem add_divisors (m : Nat) (f g : Nat → Nat → Rat) :
    divisorSum m (fun d t => f d t + g d t) = divisorSum m f + divisorSum m g := by
  unfold divisorSum
  rw [← sum_add]
  apply sum_congr
  intro d _
  split <;> grind only

private theorem cast_divisors (m : Nat) (f : Nat → Nat → Int) :
    ((divisorSum m f : Int) : Rat) = divisorSum m (fun d t => (f d t : Rat)) := by
  unfold divisorSum
  rw [cast_sum]
  apply sum_congr
  intro d _
  split <;> simp

private theorem scale_divisors (m : Nat) (c : Rat) (f : Nat → Nat → Rat) :
    divisorSum m f * c = divisorSum m (fun d t => f d t * c) := by
  unfold divisorSum
  rw [← sum_scale_right]
  apply sum_congr
  intro d _
  split <;> grind only

/-- Difference at one integer, including prime powers and the modulus one. -/
theorem primitive_step {m : Nat} (hm : 0 < m) (K : Nat) :
    primitive m (K+1) = primitive m K + (ramInt m (K+1:Nat) : Rat) / (K+1:Nat) := by
  unfold primitive ramInt
  rw [cast_divisors,Field.div_eq_mul_inv,scale_divisors,← add_divisors]
  apply divisor_congr hm
  intro d t hd _ _
  by_cases h : d ∣ K+1
  · have hi : (d:Int) ∣ (K+1:Nat) := by exact_mod_cast h
    have mult := Nat.mul_div_cancel' h
    have hk : 0 < (K+1)/d := Nat.div_pos (Nat.le_of_dvd (by omega) h) hd
    have a : (d:Rat)*(((K+1)/d:Nat):Rat) = ((K+1:Nat):Rat) := by exact_mod_cast mult
    have b : (((K+1)/d:Nat):Rat) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hk)
    have c : ((K+1:Nat):Rat) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero K)
    have ib := Field.mul_inv_cancel b
    have ic := Field.mul_inv_cancel c
    have step := Nat.succ_div_of_dvd h
    rw [ite_eq_left hi,step,harmonic]
    simp only [Ring.intCast_mul,Ring.intCast_natCast]
    rw [← step]
    grind only
  · have hi : ¬ (d:Int) ∣ (K+1:Nat) := by exact_mod_cast h
    rw [ite_eq_right hi,Nat.succ_div_of_not_dvd h]
    grind only

theorem harmonic_ramanujan {m : Nat} (hm : 0 < m) (K : Nat) :
    sum K (fun j => (ramInt m (j+1:Nat) : Rat) / (j+1:Nat)) = primitive m K := by
  induction K with
  | zero =>
    unfold primitive divisorSum
    simp [sum,harmonic,sum_zero] <;> grind only
  | succ k ih => rw [sum,ih,primitive_step hm]

variable {R : Type} [CommRing R]

/-- In the finite part of the integrated comb, C denotes the common
logarithmic constant. The remaining divisor derivative is von Mangoldt. -/
theorem finite_part (L : AdditiveLog R) {m : Nat} (hm : 0 < m) (C : R) :
    divisorSum m (fun d t => muR t * (C-L.L d)) =
      (if m = 1 then C else 0) - vonMangoldt L.L m := by
  have logid : conv muR L.L m = vonMangoldt L.L m := by
    calc
      _ = conv muR (conv (fun _ => 1) (vonMangoldt L.L)) m := by
        apply conv_congr hm
        intro d t _ ht _
        rw [vonMangoldt_mul_one L ht]
      _ = conv (conv muR (fun _ => 1)) (vonMangoldt L.L) m := (conv_assoc _ _ _ hm).symm
      _ = conv unitSeq (vonMangoldt L.L) m := by
        apply conv_congr hm
        intro d t hd _ _
        rw [moebius_mul_one_cast hd]
      _ = _ := unit_conv _ hm
  rw [divisor_flip hm,← logid]
  have total := moebius_mul_one_cast (R := R) hm
  unfold conv divisorSum at total ⊢
  simp only [Semiring.mul_one] at total
  have constpart : (if m = 1 then C else 0) =
      (sum (m+1) fun i => if 0 < i ∧ i ∣ m then muR i else 0)*C := by
    rw [total]
    unfold unitSeq
    split <;> grind only
  rw [constpart,← sum_scale_right,← sum_sub]
  apply sum_congr
  intro i _
  split <;> grind only

theorem squarefree_composite_volume (L : AdditiveLog R) {m : Nat}
    (hm : 1 < m) (sf : Squarefree m) (composite : ¬ TrackQ.Prime m) (C : R) :
    divisorSum m (fun d t => muR t * (C-L.L d)) = 0 := by
  have off : ¬ IsPrimePower m := by
    rintro ⟨p,k,hp,h⟩
    cases k with
    | zero => exact composite (by simpa [h] using hp)
    | succ j =>
      apply sf p hp
      rw [h,Nat.pow_succ,Nat.pow_succ]
      exact ⟨p^j,by grind only⟩
  rw [finite_part L (by omega),ite_eq_right (by omega),vonMangoldt_off_powers _ off]
  grind only

end AM5.Comb
