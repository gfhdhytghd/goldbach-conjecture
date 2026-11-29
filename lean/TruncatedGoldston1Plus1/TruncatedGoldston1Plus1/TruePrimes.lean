import TruncatedGoldston1Plus1.Basic

namespace TruncatedGoldston1Plus1
open Std Lean.Grind
attribute [local instance] Ring.intCast

/-- Positive primes in the usual divisibility sense. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

theorem Prime.divisors {p d : Nat} (hp : Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  have := Nat.le_of_dvd (by have := hp.1; omega : 0 < p) hd
  by_cases h : d < p
  · exact .inl (hp.2 ⟨d,h⟩ hd)
  · exact .inr (by omega)

def BaseFor (p n : Nat) : Prop := Prime p ∧ ∃ k : Nat, n = p^(k+1)
def ProperPower (n : Nat) : Prop := ∃ p j : Nat, Prime p ∧ n = p^(j+2)

private theorem base_unique {n p q : Nat} (hp : BaseFor p n) (hq : BaseFor q n) : p = q := by
  obtain ⟨hp,i,hi⟩ := hp
  obtain ⟨hq,j,hj⟩ := hq
  by_cases h : p = q
  · exact h
  · have cp : Nat.Coprime p q := by
      rcases hp.divisors (Nat.gcd_dvd_left p q) with hu | he
      · exact hu
      · have hd := Nat.gcd_dvd_right p q
        rw [he] at hd
        rcases hq.divisors hd with hu | he
        · have := hp.1; omega
        · contradiction
    have hd : p ∣ q^(j+1) := by rw [← hj, hi, Nat.pow_succ]; exact Nat.dvd_mul_left ..
    have := (cp.pow_right (j+1)).eq_one_of_dvd hd
    have := hp.1
    omega

theorem properPower_not_prime {n : Nat} (h : ProperPower n) : ¬ Prime n := by
  obtain ⟨p,j,hp,rfl⟩ := h
  intro hn
  have e : BaseFor (p^(j+2)) (p^(j+2)) := ⟨hn, 0, by simp⟩
  have he := base_unique (show BaseFor p (p^(j+2)) from ⟨hp, j+1, rfl⟩) e
  have hg := (Nat.pow_right_inj hp.1).mp (show p^1 = p^(j+2) by simpa using he)
  omega

variable {K : Type u} [CommRing K]

/-- The unique prime base carries L(p), independently of the exponent. -/
noncomputable def mangoldt (L : Nat → K) (n : Nat) : K := by
  classical
  exact if h : ∃ p, BaseFor p n then L h.choose else 0

theorem mangoldt_at_power (L : Nat → K) {p n} (h : BaseFor p n) : mangoldt L n = L p := by
  classical
  have e : ∃ q, BaseFor q n := ⟨p,h⟩
  simp only [mangoldt, dite_eq_left e, base_unique e.choose_spec h]

theorem mangoldt_at_prime (L : Nat → K) {p} (hp : Prime p) : mangoldt L p = L p :=
  mangoldt_at_power L ⟨hp,0,by simp⟩

theorem mangoldt_off_powers (L : Nat → K) {n} (hp : ¬Prime n) (hq : ¬ProperPower n) :
    mangoldt L n = 0 := by
  classical
  have h : ¬∃ p, BaseFor p n := by
    rintro ⟨p,hp',k,rfl⟩
    cases k with
    | zero => exact hp (by simpa using hp')
    | succ j => exact hq ⟨p,j,hp',rfl⟩
  simp only [mangoldt, dite_eq_right h]

def primeWeight (L : Nat → K) (n : Nat) : K := if Prime n then L n else 0

/-- Each ordered pair with at least one strict prime power is charged once. -/
noncomputable def powerMass (N : Nat) (L : Nat → K) : K := by
  classical
  exact sumTo (N-1) fun n => if ProperPower n ∨ ProperPower (N-n) then
    mangoldt L n * mangoldt L (N-n) else 0

theorem exact_power_stripping (N : Nat) (L : Nat → K) :
    conv N (mangoldt L) (mangoldt L) = conv N (primeWeight L) (primeWeight L) + powerMass N L := by
  classical
  unfold conv powerMass
  rw [← sumTo_add]
  apply sumTo_congr
  intro n _ _
  by_cases ha : ProperPower n
  · simp [ha, primeWeight, properPower_not_prime ha, Semiring.zero_mul, AddCommMonoid.zero_add]
  by_cases hb : ProperPower (N-n)
  · simp [hb, primeWeight, properPower_not_prime hb, Semiring.mul_zero, AddCommMonoid.zero_add]
  by_cases pa : Prime n <;> by_cases pb : Prime (N-n)
  all_goals simp [ha, hb, pa, pb, primeWeight, mangoldt_at_prime, mangoldt_off_powers,
    Semiring.zero_mul, Semiring.mul_zero, Semiring.add_zero]

/-- The Möbius function via its ordinary divisor recurrence. -/
def moebius (n : Nat) : Int :=
  if n = 1 then 1 else -sumTo (n-1) fun d => if _h : d < n then
    if d ∣ n then moebius d else 0 else 0
termination_by n

theorem moebius_divisor_sum {n : Nat} (hn : 0 < n) :
    sumTo n (fun d => if d ∣ n then moebius d else 0) = if n = 1 then 1 else 0 := by
  cases n with
  | zero => omega
  | succ m =>
    by_cases h : m+1 = 1
    · have hm : m = 0 := by omega
      subst m
      simp [sumTo, moebius.eq_def 1]
    · rw [sumTo, ite_eq_left (Nat.dvd_refl _), moebius.eq_def (m+1)]
      simp only [h, ite_false, Nat.add_sub_cancel]
      have e : sumTo m (fun d => if _ : d < m+1 then
          if d ∣ m+1 then moebius d else 0 else 0) =
          sumTo m (fun d => if d ∣ m+1 then moebius d else 0) :=
        sumTo_congr (fun d _ hd => by simp [show d < m+1 by omega])
      rw [e]; omega

/-- M = floor R; logR is the logarithm of the real cutoff, including between integers. -/
def truncatedMangoldt (M : Nat) (logR : K) (L : Nat → K) (n : Nat) : K :=
  sumTo M fun d => if d ∣ n then (moebius d : K) * (logR - L d) else 0

section Ordered
variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem term_le_sumTo {m i} (hi : 0 < i) (hm : i ≤ m) {f : Nat → K}
    (hn : ∀ j, 0 < j → j ≤ m → 0 ≤ f j) : f i ≤ sumTo m f := by
  induction m with
  | zero => omega
  | succ m ih =>
    have tail := sumTo_nonneg (fun j hp hj => hn j hp (by omega : j ≤ m+1)) (m := m)
    have last := hn (m+1) (by omega) (by omega)
    simp only [sumTo]
    by_cases he : i = m+1
    · rw [he]; grind
    · have := ih (by omega) (fun j hp hj => hn j hp (by omega))
      grind

omit [IsLinearOrder K] [OrderedRing K] in
private theorem primes_of_positive (N : Nat) (L : Nat → K)
    (h : 0 < conv N (primeWeight L) (primeWeight L)) :
    ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ N = p₁ + p₂ := by
  apply Classical.byContradiction
  intro no
  have hz : conv N (primeWeight L) (primeWeight L) = 0 := by
    apply Eq.trans _ (sumTo_zero (N-1))
    apply sumTo_congr
    intro n _ hn
    by_cases hp : Prime n
    · have hq : ¬Prime (N-n) := fun hq => no ⟨n,N-n,hp,hq,by omega⟩
      simp [primeWeight,hq,Semiring.mul_zero]
    · simp [primeWeight,hp,Semiring.zero_mul]
  rw [hz] at h
  exact Std.lt_irrefl h

/-- Qualitative iff with the *exact* threshold (strict inequality). -/
theorem exact_residual_iff (N : Nat) (L g : Nat → K) (hL : ∀ p, Prime p → 0 < L p) :
    (powerMass N L - (2 * conv N (mangoldt L) g - conv N g g) < residual N (mangoldt L) g) ↔
    ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ N = p₁ + p₂ := by
  have idn := truncated_decomposition_identity N (mangoldt L) g
  have strip := exact_power_stripping N L
  constructor
  · intro h
    exact primes_of_positive N L (by grind)
  · rintro ⟨p,q,hp,hq,pair⟩
    have pp := hp.1
    have qp := hq.1
    have hθ (a : Nat) : 0 ≤ primeWeight L a := by
      unfold primeWeight
      split
      next h => exact Std.le_of_lt (hL a h)
      next => exact Std.le_refl _
    have one := term_le_sumTo (m := N-1) (i := p) (by omega) (by omega)
      (f := fun n => primeWeight L n * primeWeight L (N-n))
      (fun n _ _ => OrderedRing.mul_nonneg (hθ n) (hθ (N-n)))
    change primeWeight L p * primeWeight L (N-p) ≤ conv N (primeWeight L) (primeWeight L) at one
    rw [show N-p = q by omega] at one
    simp only [primeWeight, hp, hq, ite_true] at one
    have := OrderedRing.mul_pos (hL p hp) (hL q hq)
    grind

/-- Analytic errors are inputs. The comparison pays for the actual proper powers. -/
theorem goldston_residual_implies_strong_goldbach_1plus1 (N : Nat) (L g : Nat → K)
    (S η err : K)
    (hmain : S - err ≤ 2 * conv N (mangoldt L) g - conv N g g)
    (hres : -(1-η)*S ≤ residual N (mangoldt L) g)
    (hroom : powerMass N L + err < η*S) :
    ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ N = p₁ + p₂ := by
  have := truncated_decomposition_identity N (mangoldt L) g
  have := exact_power_stripping N L
  exact primes_of_positive N L (by grind)

/-- Finite form of the sub-two certificate. u and v are one-sided error budgets;
    loss is the fraction of the positive surplus consumed by all three errors. -/
theorem sub_two_majorant_implies_strong_goldbach_1plus1 (N R₀ : Nat) (L w : Nat → K)
    (S k u v loss : K) (hS : 0 < S) (hk : 0 < k) (hk₂ : k < 2)
    (hw : ∀ n, 0 < n → n < N → R₀ ≤ n → n ≤ N-R₀ → primeWeight L n ≤ w n)
    (hmix : k*S-u ≤ conv N (primeWeight L) w)
    (hsq : conv N w w ≤ k^2*S+v)
    (herr : 2*u + v + endpointError N R₀ (primeWeight L) w ≤ loss*(k*(2-k)*S))
    (hloss : loss < 1) :
    ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ N = p₁ + p₂ := by
  have bound := majorant_lower_bound_1plus1 N R₀ (primeWeight L) w hw
  have pos := OrderedRing.mul_pos hk (show 0 < 2-k by grind)
  have := OrderedRing.mul_lt_mul_of_pos_right hloss (OrderedRing.mul_pos pos hS)
  exact primes_of_positive N L (by grind)

end Ordered
end TruncatedGoldston1Plus1
