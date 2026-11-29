import SiegelZeroGoldbach1Plus1.Congruences

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

private theorem small_prime_misses_star (c : Conductor) {p : Nat} (hp : Prime p) (small : p ≤ 3) :
    ¬p ∣ c.star := by
  have aux (xs : List Nat) (h : ∀ q ∈ xs, Prime q ∧ 5 ≤ q) : ¬p ∣ xs.prod := by
    induction xs with
    | nil => simp [show p ≠ 1 by have := hp.1; omega]
    | cons q xs ih =>
      intro hd
      rcases prime_dvd_product hp hd with divides | divides
      · obtain ⟨hq,big⟩ := h q (by simp)
        have := hq.divisors divides
        have := hp.1
        omega
      · exact ih (fun a ha => h a (by simp [ha])) divides
  exact aux _ (fun q h => ⟨c.prime q h,c.large q h⟩)

private theorem even_cancelling_residue (c : Conductor) (ram : ¬(c.two = .one ∧ c.hasThree = false)) :
    ∃ a, 2 ∣ a ∧ a ≤ c.modulus ∧ cancellationLocus c .even a := by
  have h2 := small_prime_misses_star c (p := 2) (by decide) (by decide)
  have h3 := small_prime_misses_star c (p := 3) (by decide) (by decide)
  cases t : c.two <;> cases b : c.hasThree
  case one.false => exact (ram ⟨t,b⟩).elim
  case' one.true => refine ⟨2*c.star, by omega, ?_, Nat.dvd_mul_left .., ?_⟩
  case' four.false => refine ⟨2*c.star, by omega, ?_, Nat.dvd_mul_left .., ?_⟩
  case' four.true => refine ⟨6*c.star, by omega, ?_, Nat.dvd_mul_left .., ?_⟩
  case' eight.false => refine ⟨4*c.star, by omega, ?_, Nat.dvd_mul_left .., ?_⟩
  case' eight.true => refine ⟨12*c.star, by omega, ?_, Nat.dvd_mul_left .., ?_⟩
  all_goals
    simp [Conductor.modulus, TwoPart.modulus, t, b, smallPhase, twoPhase, Phase.flip] <;>
      (repeat' split) <;> first | rfl | omega

private theorem locus_period {c : Conductor} {s : Parity} {n k : Nat} (hk : c.modulus ∣ k) :
    cancellationLocus c s (k+n) ↔ cancellationLocus c s n := by
  have hs : c.star ∣ k := Nat.dvd_trans (Nat.dvd_mul_left ..) hk
  have ht : c.two.modulus ∣ k :=
    Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_right ..) (Nat.dvd_mul_right ..)) hk
  have h3 : c.hasThree = true → 3 ∣ k := by
    intro yes
    simp only [Conductor.modulus, yes, ↓reduceIte] at hk
    exact Nat.dvd_trans (Nat.dvd_trans (Nat.dvd_mul_left ..) (Nat.dvd_mul_right ..)) hk
  have e3 : (c.hasThree = true ∧ ¬3 ∣ k+n) ↔ (c.hasThree = true ∧ ¬3 ∣ n) := by
    by_cases yes : c.hasThree = true
    · simp [yes, Nat.dvd_add_right (h3 yes)]
    · simp [yes]
  have twoEq : twoPhase c.two (k+n) = twoPhase c.two n := by
    cases t : c.two
    · rfl
    · have dvd : 4 ∣ k := by simpa [t, TwoPart.modulus] using ht
      simp [twoPhase, Nat.dvd_add_right dvd]
    · have dvd : 8 ∣ k := by simpa [t, TwoPart.modulus] using ht
      have four : 4 ∣ k := Nat.dvd_trans (by decide : 4 ∣ 8) dvd
      simp [twoPhase, Nat.dvd_add_right dvd, Nat.dvd_add_right four]
  simp only [cancellationLocus, Nat.dvd_add_right hs, smallPhase, twoEq, e3]

set_option exponentiation.threshold 320 in
/-- A cancelling residue has an explicit translate inside the power window. -/
theorem even_cancellation_in_window (c : Conductor) (hq : 2 ≤ c.modulus)
    (ram : ¬(c.two = .one ∧ c.hasThree = false)) :
    ∃ n, InWindow c 200 300 n ∧ cancellationLocus c .even n := by
  obtain ⟨a,even,short,bad⟩ := even_cancelling_residue c ram
  let q := c.modulus
  have pos : 0 < q := by dsimp [q]; omega
  have big : 4 ≤ q^200 := Nat.le_trans (by decide : 4 ≤ 2^200) (Nat.pow_le_pow_left hq 200)
  have larger : 3 ≤ q^100 := Nat.le_trans (by decide : 3 ≤ 2^100) (Nat.pow_le_pow_left hq 100)
  have aq : a ≤ q^200 := Nat.le_trans short (by simpa using Nat.pow_le_pow_right pos (by decide : 1 ≤ 200))
  have cap := Nat.mul_le_mul_right (q^200) larger
  rw [← Nat.pow_add] at cap
  change 3*q^200 ≤ q^300 at cap
  have period : q ∣ 2*q^200 := Nat.dvd_mul_left_of_dvd
    (by simpa using Nat.pow_dvd_pow q (by decide : 1 ≤ 200)) 2
  refine ⟨2*q^200+a, ⟨by omega,by omega,?_,?_⟩, (locus_period period).mpr bad⟩
  · change q^200 ≤ 2*q^200+a
    omega
  · change 2*q^200+a ≤ q^300
    omega

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Exact conductor criterion for a uniform main-term margin on every even target. -/
theorem even_whole_window_iff (c : Conductor) (hq : 2 ≤ c.modulus) :
    (∀ n, InWindow c 200 300 n → (2/3:R) ≤ 1 + signedRatio R c .even n) ↔
      c.two = .one ∧ c.hasThree = false := by
  constructor
  · intro allGood
    apply Classical.byContradiction
    intro ram
    obtain ⟨n,hn,bad⟩ := even_cancellation_in_window c hq ram
    exact ((signed_classification c .even n).2.mp (allGood n hn)) bad
  · rintro ⟨t,b⟩ n _
    apply (signed_classification c .even n).2.mpr
    simp [cancellationLocus, smallPhase, t, b, twoPhase]

end SiegelZeroGoldbach1Plus1
