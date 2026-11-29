import RoughChowlaGoldbach1Plus1.Master
import RoughChowlaGoldbach1Plus1.Threshold

namespace RoughChowlaGoldbach1Plus1

noncomputable def agreement (N z : Nat) : Rat :=
  conv (r N z) (r N z) + conv (signedR N z) (signedR N z)

theorem positivity_iff {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3) :
    0 < conv (a N z) (a N z) ↔
    2*(conv (r N z) (b N z) - conv (a N z) (r N z)) < agreement N z := by
  have := (master_identities hz hN).2.2
  unfold agreement
  grind

/-- The exact measured product count suffices. This finite theorem needs no sieve input. -/
theorem agreement_above_twice_switched {N z : Nat} (hz : 2 ≤ z) (hN : N < z^3)
    (room : 2*conv (r N z) (b N z) < agreement N z) : Goldbach N := by
  have := prime_rough_nonneg N z
  exact true_primes_of_positive ((positivity_iff hz hN).2 (by grind))

/-- Sieve lower and upper bounds have absolute units, including their errors. -/
theorem sieve_count_lower {N z : Nat} {lower upper : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (hl : lower ≤ conv (a N z) (r N z)) (hu : conv (r N z) (b N z) ≤ upper) :
    (agreement N z - 2*(upper-lower))/4 ≤ conv (a N z) (a N z) := by
  have := (master_identities hz hN).2.2
  unfold agreement
  grind

/-- No lower sieve input. The manuscript supplies the asymptotic product upper bound. -/
theorem bv_count_lower {N z : Nat} {I W e : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (hu : conv (r N z) (b N z) ≤ 4*I*W+e) :
    (agreement N z - 8*I*W - 2*e)/4 ≤ conv (a N z) (a N z) := by
  have := sieve_count_lower hz hN (prime_rough_nonneg N z) hu
  grind

theorem bv_positivity_at {N z : Nat} {I W e : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (hu : conv (r N z) (b N z) ≤ 4*I*W+e) (room : 8*I*W+2*e < agreement N z) :
    Goldbach N := by
  have := bv_count_lower hz hN hu
  exact true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))

/-- GEH supplies the one-sided discrepancy; rr and rho are the actual counts. -/
theorem ratio_count_lower {N z : Nat} {δ c W e : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (hδ : 0 ≤ δ) (hr : 0 < conv (r N z) (r N z)) (mass : c*W ≤ conv (r N z) (r N z))
    (correlation : -1+δ ≤ rho N z)
    (gap : -e ≤ conv (a N z) (r N z) - conv (r N z) (b N z)) :
    (δ*c*W-2*e)/4 ≤ conv (a N z) (a N z) := by
  have hr0 := Rat.le_of_lt hr
  have h₁ := Rat.mul_le_mul_of_nonneg_right correlation hr0
  have h₂ := Rat.mul_le_mul_of_nonneg_left mass hδ
  unfold rho at h₁
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hr)] at h₁
  have := (master_identities hz hN).2.2
  grind

theorem ratio_positivity_at {N z : Nat} {δ c W e : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (hδ : 0 ≤ δ) (hr : 0 < conv (r N z) (r N z)) (mass : c*W ≤ conv (r N z) (r N z))
    (corr : -1+δ ≤ rho N z) (gap : -e ≤ conv (a N z) (r N z) - conv (r N z) (b N z))
    (room : 2*e < δ*c*W) : Goldbach N := by
  have := ratio_count_lower hz hN hδ hr mass corr gap
  exact true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))

def StrongGoldbach : Prop := ∀ N : Nat, 4 ≤ N → N % 2 = 0 → Goldbach N

/-- The two ranges meet at the first even not already covered. -/
theorem finite_overlap {B start : Nat}
    (small : ∀ N, 4 ≤ N → N % 2 = 0 → N ≤ B → Goldbach N)
    (evenB : B % 2 = 0) (overlap : start ≤ B+2)
    (tail : ∀ N, start ≤ N → N % 2 = 0 → Goldbach N) : StrongGoldbach := by
  intro N h4 he
  by_cases h : N ≤ B
  · exact small N h4 he h
  · exact tail N (by omega) he

/-- Actual finite correlations, together with the checked prefix, imply two true primes
    for every even target. The tail certificate retains its strict integer margin. -/
theorem measured_tail_implies_strong_goldbach {B start : Nat}
    (small : ∀ N, 4 ≤ N → N % 2 = 0 → N ≤ B → Goldbach N)
    (evenB : B % 2 = 0) (overlap : start ≤ B+2)
    (tail : ∀ N, start ≤ N → N % 2 = 0 →
      ∃ z, 2 ≤ z ∧ N < z^3 ∧ 2*conv (r N z) (b N z) < agreement N z) : StrongGoldbach := by
  apply finite_overlap small evenB overlap
  intro N hs he
  obtain ⟨z,hz,hN,room⟩ := tail N hs he
  exact agreement_above_twice_switched hz hN room

/-- A bridge for the whole conjecture with a finite check and an overlapping tail. -/
theorem bv_rough_chowla_implies_strong_goldbach {B start : Nat}
    (small : ∀ N, 4 ≤ N → N % 2 = 0 → N ≤ B → Goldbach N)
    (evenB : B % 2 = 0) (overlap : start ≤ B+2)
    (tail : ∀ N, start ≤ N → N % 2 = 0 →
      ∃ z I W e, 2 ≤ z ∧ N < z^3 ∧ conv (r N z) (b N z) ≤ 4*I*W+e ∧
        8*I*W+2*e < agreement N z) : StrongGoldbach := by
  apply finite_overlap small evenB overlap
  intro N hs he
  obtain ⟨_,_,_,_,hz,hN,hu,room⟩ := tail N hs he
  exact bv_positivity_at hz hN hu room

end RoughChowlaGoldbach1Plus1
