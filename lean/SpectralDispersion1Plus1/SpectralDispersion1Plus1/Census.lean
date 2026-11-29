import SpectralDispersion1Plus1.Stripping

namespace Dispersion
open Std Lean.Grind TrackQ
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R]

/-- Integer cardinality (weight 1). The finite indicator is decidable classically. -/
theorem proper_integer_count (N : Nat) :
    (sum (N+1) (fun a => @ite Int (ProperPower a) (Classical.propDecidable _) 1 0)) =
      sum N.sqrt (fun i => if TruePrime (i+1) then
        sum N (fun j => if (i+1)^(j+2) ≤ N then (1:Int) else 0) else 0) := by
  rw [← proper_census N (fun _ => (1:Int))]
  apply sum_congr
  intro a _
  by_cases h : ProperPower a
  · obtain ⟨p,j,hp,rfl⟩ := h
    rw [ite_eq_left (show ProperPower (p^(j+2)) from ⟨p,j,hp,rfl⟩),
      ite_eq_right (proper_not_prime hp j),vonMangoldt_prime_power _ hp]
  · rw [ite_eq_right h]
    split
    next => rfl
    next hh => exact (vonMangoldt_off_powers _ (fun e => h (proper_iff.mpr ⟨e,hh⟩))).symm

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem badMass_is_proper_mass (l : PrimeLog R) (w : Nat → R) (N : Nat) :
    badMass l w N = sum (N+1) (fun a =>
      @ite R (ProperPower a ∨ ProperPower (N-a)) (Classical.propDecidable _) (term l w a (N-a)) 0) := by
  classical
  apply sum_congr
  intro a _
  by_cases h : ProperPower a ∨ ProperPower (N-a)
  · have hn : ¬ (TruePrime a ∧ TruePrime (N-a)) := by
      intro hh
      rcases h with h | h
      · exact (proper_iff.mp h).2 hh.1
      · exact (proper_iff.mp h).2 hh.2
    rw [ite_eq_right hn,ite_eq_left h]
  · rw [ite_eq_right h]
    split
    next => rfl
    next hn =>
      by_cases pa : PrimePower a
      · have ha : TruePrime a := Classical.byContradiction fun hh => h (.inl (proper_iff.mpr ⟨pa,hh⟩))
        have pb : ¬ PrimePower (N-a) := fun b => h (.inr (proper_iff.mpr ⟨b,fun hh => hn ⟨ha,hh⟩⟩))
        unfold term
        rw [vonMangoldt_off_powers _ pb]; grind
      · unfold term
        rw [vonMangoldt_off_powers _ pa]; grind

theorem stripCap_le_real_sqrt (l : PrimeLog R) (W rho : R) (N : Nat)
    (hr : 0 ≤ rho) (sq : rho^2 = (N:R)) :
    stripCap l W N ≤ 2*W^2*rho*(l.L N)^2 := by
  have hs := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (Nat.sqrt_le N)
  rw [Semiring.natCast_mul] at hs
  have hr' : (N.sqrt:R) ≤ rho := by
    apply Classical.byContradiction
    intro h
    have h1 : 0 < (N.sqrt:R)-rho := by grind
    have h2 : 0 < (N.sqrt:R)+rho := by grind
    have := OrderedRing.mul_pos h1 h2
    grind
  have hn := OrderedRing.sq_nonneg (a := W)
  have lc := OrderedRing.sq_nonneg (a := l.L N)
  have scale := OrderedRing.mul_nonneg (by grind : (0:R) ≤ 2*W^2) lc
  have hh := OrderedRing.mul_le_mul_of_nonneg_right hr' scale
  unfold stripCap at *; grind

theorem real_sqrt_stripping (l : PrimeLog R) (w : Nat → R) (W rho : R) (N : Nat)
    (hN : 0 < N) (hw : ∀ a ≤ N, 0 ≤ w a ∧ w a ≤ W) (hr : 0 ≤ rho) (sq : rho^2 = (N:R)) :
    badMass l w N ≤ 2*W^2*rho*(l.L N)^2 :=
  Std.le_trans (badMass_bound l w W hN hw) (stripCap_le_real_sqrt l W rho N hr sq)

theorem vonMangoldt_to_true_primes_real_sqrt (l : PrimeLog R) (w : Nat → R) (W rho : R)
    {N : Nat} (hN : 6 ≤ N) (he : 2 ∣ N) (hw : ∀ a ≤ N, 0 ≤ w a ∧ w a ≤ W)
    (hr : 0 ≤ rho) (sq : rho^2 = (N:R)) (hm : 2*W^2*rho*(l.L N)^2 < representation l w N) :
    ∃ p q, TruePrime p ∧ TruePrime q ∧ p % 2 = 1 ∧ q % 2 = 1 ∧ N = p+q :=
  vonMangoldt_to_true_primes_1plus1 l w W hN he hw
    (Std.lt_of_le_of_lt (stripCap_le_real_sqrt l W rho N hr sq) hm)

end Dispersion
