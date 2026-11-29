import TransferenceThreshold1Plus1.Majorant

namespace TransferenceThreshold1Plus1

/-- At least 2, with no proper positive divisor other than 1. -/
def TruePrime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (TruePrime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

def ProperPrimePower (n : Nat) : Prop := ∃ p j : Nat, TruePrime p ∧ n = p^(j+2)

theorem proper_power_not_true_prime {n} (hp : ProperPrimePower n) : ¬ TruePrime n := by
  obtain ⟨p,j,hp,rfl⟩ := hp
  intro h
  have small : p < p^(j+2) := by
    simpa using (Nat.pow_lt_pow_right hp.1 (show 1 < j+2 by omega))
  have div : p ∣ p^(j+2) := by rw [Nat.pow_succ]; exact Nat.dvd_mul_left ..
  have one : p = 1 := h.2 ⟨p,small⟩ div
  have := hp.1
  omega

def primePart (f : Nat → Rat) (n : Nat) : Rat := if TruePrime n then f n else 0

/-- A pair with two proper powers is charged only once. -/
noncomputable def powerLoss (N : Nat) (f : Nat → Rat) : Rat := by
  classical
  exact sumTo (N-1) fun n =>
    if ProperPrimePower n ∨ ProperPrimePower (N-n) then f n * f (N-n) else 0

theorem strip_prime_powers (N : Nat) (f : Nat → Rat)
    (hs : ∀ n, 0 < n → n < N → f n ≠ 0 → TruePrime n ∨ ProperPrimePower n) :
    conv N f f = conv N (primePart f) (primePart f) + powerLoss N f := by
  classical
  unfold conv powerLoss
  rw [← sumTo_add]
  apply sumTo_congr
  intro n hn hN
  by_cases ha : ProperPrimePower n
  · simp [ha, primePart, proper_power_not_true_prime ha, Rat.zero_mul, Rat.zero_add]
  by_cases hb : ProperPrimePower (N-n)
  · simp [hb, primePart, proper_power_not_true_prime hb, Rat.mul_zero, Rat.zero_add]
  have left : ¬ TruePrime n → f n = 0 := by
    intro h; exact Classical.byContradiction fun h' => (hs n hn (by omega) h').elim h ha
  have right : ¬ TruePrime (N-n) → f (N-n) = 0 := by
    intro h; exact Classical.byContradiction fun h' => (hs (N-n) (by omega) (by omega) h').elim h hb
  by_cases pa : TruePrime n <;> by_cases pb : TruePrime (N-n) <;>
    simp [primePart, Rat.mul_zero, Rat.zero_mul, Rat.add_zero, *]

theorem prime_pair_of_positive (N : Nat) (f : Nat → Rat)
    (h : 0 < conv N (primePart f) (primePart f)) :
    ∃ p q, TruePrime p ∧ TruePrime q ∧ N = p+q := by
  apply Classical.byContradiction
  intro no
  have hz : conv N (primePart f) (primePart f) = 0 := by
    unfold conv
    rw [sumTo_congr (g := fun _ => (0 : Rat)), sumTo_const]
    · grind
    · intro n _ hn
      by_cases hp : TruePrime n
      · have hq : ¬TruePrime (N-n) := fun hq => no ⟨n,N-n,hp,hq,by omega⟩
        simp [primePart, hq, Rat.mul_zero]
      · simp [primePart, hp, Rat.zero_mul]
  rw [hz] at h
  exact Std.lt_irrefl h

/-- Apply this directly to a prime-supported weight; its proper-power loss is zero. -/
theorem prime_supported_transference (N : Nat) (f ν : Nat → Rat) (M₀ η ε : Rat)
    (hs : ∀ n, 0 < n → n < N → f n ≠ 0 → TruePrime n)
    (h : ∀ n, 0 < n → n < N → f n ≤ ν n) (hM : 0 < M₀) (hgap : ε < 2*η)
    (hmix : (1/2+η)*M₀ ≤ conv N f ν) (hauto : conv N ν ν ≤ (1+ε)*M₀) :
    ∃ p q, TruePrime p ∧ TruePrime q ∧ N = p+q := by
  have eqw (n) (hn : 0 < n) (hN : n < N) : primePart f n = f n := by
    by_cases hp : TruePrime n
    · simp [primePart, hp]
    · have hz := Classical.byContradiction (fun h' => hp (hs n hn hN h'))
      simp [primePart, hp, hz]
  apply prime_pair_of_positive N f
  have same : conv N (primePart f) (primePart f) = conv N f f :=
    sumTo_congr (fun n hn hN => by rw [eqw n hn (by omega), eqw (N-n) (by omega) (by omega)])
  have ⟨lower,pos⟩ := super_half_transference_1plus1 N f ν M₀ η ε h hM hgap hmix hauto
  rw [same]; grind

/-- All analytic hypotheses are explicit fields, indexed by the individual target. -/
structure Certificate (N : Nat) where
  weight : Nat → Rat
  majorant : Nat → Rat
  scale : Rat
  eta : Rat
  error : Rat
  supported : ∀ n, 0 < n → n < N → weight n ≠ 0 → TruePrime n ∨ ProperPrimePower n
  dominated : ∀ n, 0 < n → n < N → 0 ≤ weight n ∧ weight n ≤ majorant n
  scale_pos : 0 < scale
  gap : error < 2*eta
  mixed : (1/2+eta)*scale ≤ conv N weight majorant
  auto : conv N majorant majorant ≤ (1+error)*scale
  stripped : powerLoss N weight < (2*eta-error)*scale

theorem certificate_prime_pair {N} (c : Certificate N) :
    ∃ p q, TruePrime p ∧ TruePrime q ∧ N = p+q := by
  apply prime_pair_of_positive N c.weight
  have e := strip_prime_powers N c.weight c.supported
  have h := (super_half_transference_1plus1 N c.weight c.majorant c.scale c.eta c.error
    (fun n hn hN => (c.dominated n hn hN).2) c.scale_pos c.gap c.mixed c.auto).1
  have l := c.stripped
  grind

theorem transference_above_half_implies_strong_goldbach_1plus1
    (cert : ∀ N, 4 ≤ N → N%2 = 0 → Nonempty (Certificate N)) :
    ∀ N, 4 ≤ N → N%2 = 0 → ∃ p q, TruePrime p ∧ TruePrime q ∧ N = p+q := by
  intro N hN hEven
  obtain ⟨c⟩ := cert N hN hEven
  exact certificate_prime_pair c

theorem prime_midpoint {m} (hp : TruePrime m) :
    ∃ p q, TruePrime p ∧ TruePrime q ∧ 2*m = p+q := ⟨m,m,hp,hp,by omega⟩

end TransferenceThreshold1Plus1
