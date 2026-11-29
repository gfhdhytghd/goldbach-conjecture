import GaussKloostermanDuality.CyclotomicPhase

/-! Ramanujan sums for every primitive phase, with a concrete realization at every modulus. -/
namespace TrackQ
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [CommRing R] {q : Nat}

theorem kluyver_ramanujan_eq (E : AdditivePhase q R) (k : Int) :
    ramanujan E k = ((sum (Int.gcd q k + 1) fun d =>
      if 0 < d ∧ d ∣ Int.gcd q k then (d : Int) * moebius (q/d) else 0 : Int) : R) := by
  rw [kluyver_integer]
  apply congrArg (Int.cast (R := R))
  unfold ramInt divisorSum
  have hg : Int.gcd q k ≤ q := Nat.gcd_le_left _ E.positive
  have hh : ∀ d : Nat, d ∣ Int.gcd q k ↔ d ∣ q ∧ (d : Int) ∣ k :=
    fun d => by rw [Int.dvd_gcd_iff, Int.natCast_dvd_natCast]
  rw [sum_extend (m := Int.gcd q k + 1) _ (by omega)]
  · apply sum_congr
    intro d _
    simp only [hh]
    split <;> split <;> simp_all <;> grind
  · intro d hd _
    have hg' : 0 < Int.gcd q k := Nat.gcd_pos_of_pos_left _ E.positive
    have hn : ¬ (d ∣ q ∧ (d : Int) ∣ k) := fun h => by
      have := Nat.le_of_dvd hg' ((hh d).mpr h); omega
    split <;> simp_all

theorem ramanujan_one (E : AdditivePhase q R) : ramanujan E 1 = muR q := by
  rw [kluyver_ramanujan_eq]
  simp [Int.gcd_one, sum, muR]

theorem ramanujan_zero (E : AdditivePhase q R) : ramanujan E 0 = (phi q : R) := by
  simp only [ramanujan, Int.mul_zero, E.zero, phi, cast_sum]
  apply sum_congr
  intro a _
  split <;> simp [Ring.intCast_one, Ring.intCast_zero]

theorem ramanujan_mul_coprime {R : Type} [CommRing R] {m n}
    (E : AdditivePhase (m*n) R) (A : AdditivePhase m R) (B : AdditivePhase n R)
    (hc : m.Coprime n) (k : Int) : ramanujan E k = ramanujan A k * ramanujan B k := by
  simp only [kluyver_integer, ramInt_mul A.positive B.positive hc, Ring.intCast_mul]

def singularSum (q : Nat) (N : Int) : Rat :=
  divisorSum q fun b d => if UnitAt b N then (b : Rat) * (moebius d : Rat) / (phi b : Rat) else 0

private theorem singular_mul {m n} (hm : 0 < m) (hn : 0 < n) (hc : m.Coprime n) (N : Int) :
    singularSum (m*n) N = singularSum m N * singularSum n N := by
  apply multiplicative_divisor_sum _ _ hm hn hc
  intro a b c e ha hb hc' he hab hce
  rw [phi_mul ha hb hab, moebius_multiplicative hc' he hce]
  simp only [unitAt_product, Rat.intCast_mul, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
  split <;> split <;> split <;> grind

private theorem prime_unit_iff {p} (hp : Prime p) (N : Int) : UnitAt p N ↔ ¬ (p : Int) ∣ N := by
  change N.natAbs.Coprime p ↔ _
  rw [← Int.natAbs_dvd_natAbs, Nat.coprime_comm]
  constructor
  · intro h hd
    have := h.eq_one_of_dvd hd
    have := hp.1
    omega
  · intro h
    exact (hp.divisors (Nat.gcd_dvd_left ..)).resolve_right
      (fun he => h (he ▸ Nat.gcd_dvd_right ..))

private theorem singular_prime {p} (hp : Prime p) (N : Int) :
    singularSum p N = -1 + (if (p : Int) ∣ N then 0 else (p : Rat)/(p-1)) := by
  simp only [singularSum, divisor_prime hp, moebius_prime hp, moebius_one, phi_one, phi_prime hp,
    prime_unit_iff hp, Rat.intCast_sub, Rat.intCast_natCast, Rat.intCast_one]
  have h : UnitAt 1 N := by simp [UnitAt]
  simp [h]
  split <;> grind

/-- Track F, line 70, as a rational equality before summing over the modulus. -/
theorem trackF_singular_divisor_identity {q} (hq : 0 < q) (hs : Squarefree q) (N : Int) :
    (moebius q : Rat)/(phi q : Rat) * singularSum q N =
      (moebius q : Rat)^2 * (ramInt q N : Rat) / (phi q : Rat)^2 := by
  apply squarefree_induction (P := fun n =>
    (moebius n : Rat)/(phi n : Rat) * singularSum n N =
      (moebius n : Rat)^2 * (ramInt n N : Rat) / (phi n : Rat)^2) _ _ hq hs
  · have h : UnitAt 1 N := by simp [UnitAt]
    simp [singularSum,divisorSum,sum,h,phi_one,ramInt_one,moebius_one] <;> decide +kernel
  · intro p n hp hn hc ih
    have hb := hp.1
    have hp' : 0 < p := by omega
    have localEq : (moebius p : Rat)/(phi p : Rat) * singularSum p N =
        (moebius p : Rat)^2 * (ramInt p N : Rat) / (phi p : Rat)^2 := by
      rw [singular_prime hp, moebius_prime hp, phi_prime hp, ramInt_prime hp]
      have hnz : (p : Rat) - 1 ≠ 0 := by
        intro he
        have hc' : (p : Rat) = ((1 : Nat) : Rat) := by grind
        have := Rat.natCast_inj.mp hc'
        omega
      have hi := Rat.mul_inv_cancel _ hnz
      split <;> simp [Rat.div_def, Rat.inv_mul_rev, Rat.pow_succ, Rat.intCast_sub, Rat.intCast_natCast] <;> grind
    rw [moebius_multiplicative hp' hn hc, phi_mul hp' hn hc, singular_mul hp' hn hc, ramInt_mul hp' hn hc]
    simp only [Rat.intCast_mul, Rat.div_def, Rat.pow_succ, Rat.pow_zero, Rat.inv_mul_rev] at *
    grind

end TrackQ
