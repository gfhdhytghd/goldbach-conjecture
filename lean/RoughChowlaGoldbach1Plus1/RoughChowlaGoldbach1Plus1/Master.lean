import RoughChowlaGoldbach1Plus1.Counts
import RoughChowlaGoldbach1Plus1.Liouville

namespace RoughChowlaGoldbach1Plus1

/-- The actual signed rough indicator. -/
noncomputable def signedR (N z : Nat) (i : Fin (N+1)) : Rat := liouville i.val * r N z i

theorem signed_partition {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) (i : Fin (N+1)) :
    signedR N z i = -a N z i + b N z i := by
  classical
  by_cases hw : Window N z i.val
  · have dich := rough_dichotomy hz hN hw.1 (by have := i.isLt; omega)
    by_cases hp : Prime i.val
    · have hs : ¬Semiprime z i.val := fun h => semiprime_not_prime h hp
      simp [signedR,a,b,r,indicator,hw,dich,hp,hs,sign_of_Omega_one (bigOmega_prime hp),
        Rat.add_zero, Rat.mul_one]
    · by_cases hs : Semiprime z i.val
      · simp [signedR,a,b,r,indicator,hw,dich,hp,hs,sign_of_Omega_two (bigOmega_semiprime hs),
          Rat.zero_add, Rat.mul_one]
      · simp [signedR,a,b,r,indicator,hw,dich,hp,hs,Rat.mul_zero,Rat.zero_add]
  · simp [signedR,a,b,r,indicator,hw,Rat.mul_zero,Rat.zero_add]

private theorem total_neg {n : Nat} (f : Fin n → Rat) : total (fun i => -f i) = -total f := by
  have h := total_add f (fun i => -f i)
  simp only [Rat.add_neg_cancel, total_zero] at h
  grind

private theorem conv_neg_left {N : Nat} (f g : Fin (N+1) → Rat) :
    conv (fun i => -f i) g = -conv f g := by simp [conv,Rat.neg_mul,total_neg]

private theorem conv_neg_right {N : Nat} (f g : Fin (N+1) → Rat) :
    conv f (fun i => -g i) = -conv f g := by simp [conv,Rat.mul_neg,total_neg]

/-- AB4.1. The first equation clears the half-sum denominator. -/
theorem master_identities {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) :
    let A := a N z; let B := b N z; let R := r N z; let S := signedR N z
    2*(conv A A + conv B B) = conv R R + conv S S ∧
    conv A A - conv B B = conv A R - conv R B ∧
    4*conv A A = 2*(conv A R - conv R B) + conv R R + conv S S := by
  dsimp only
  rw [funext (rough_indicator_partition hz hN), funext (signed_partition hz hN)]
  simp only [conv_add_left,conv_add_right,conv_neg_left,conv_neg_right,conv_comm (b N z) (a N z)]
  grind

theorem mixed_identity {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) :
    conv (r N z) (r N z) - conv (signedR N z) (signedR N z) = 4*conv (a N z) (b N z) := by
  rw [funext (rough_indicator_partition hz hN), funext (signed_partition hz hN)]
  simp only [conv_add_left,conv_add_right,conv_neg_left,conv_neg_right,conv_comm (b N z) (a N z)]
  grind

theorem prime_rough_nonneg (N z : Nat) : 0 ≤ conv (a N z) (r N z) :=
  total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)

theorem signed_bounds {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) :
    let rr := conv (r N z) (r N z); let ss := conv (signedR N z) (signedR N z);
    -rr ≤ ss ∧ ss ≤ rr := by
  have h₁ := (master_identities hz hN).1
  have h₂ := mixed_identity hz hN
  have aa : 0 ≤ conv (a N z) (a N z) :=
    total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)
  have ab : 0 ≤ conv (a N z) (b N z) :=
    total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)
  have bb : 0 ≤ conv (b N z) (b N z) :=
    total_nonneg fun _ => Rat.mul_nonneg (indicator_nonneg _) (indicator_nonneg _)
  grind

noncomputable def rho (N z : Nat) : Rat := conv (signedR N z) (signedR N z) / conv (r N z) (r N z)

theorem rho_bounds {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) (hr : 0 < conv (r N z) (r N z)) :
    -1 ≤ rho N z ∧ rho N z ≤ 1 := by
  obtain ⟨hl,hu⟩ := signed_bounds hz hN
  let ss := conv (signedR N z) (signedR N z)
  let rr := conv (r N z) (r N z)
  change -1 ≤ ss/rr ∧ ss/rr ≤ 1
  change -rr ≤ ss at hl
  change ss ≤ rr at hu
  constructor
  · apply Classical.byContradiction
    intro h
    have := (Rat.div_lt_iff hr).mp (show ss/rr < -1 by grind)
    grind
  · apply Classical.byContradiction
    intro h
    have := (Rat.lt_div_iff hr).mp (show 1 < ss/rr by grind)
    grind

end RoughChowlaGoldbach1Plus1
