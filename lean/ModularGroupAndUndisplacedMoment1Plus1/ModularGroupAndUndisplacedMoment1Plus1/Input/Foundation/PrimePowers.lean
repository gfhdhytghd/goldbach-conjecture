prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Dirichlet

namespace TrackQ
open Lean.Grind TrackQ.Dirichlet

/-- Divisor definition of primality; the finite quantifier is executable. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1
instance (p) : Decidable (Prime p) := inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

theorem Prime.divisors {p d} (hp : Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  have := Nat.le_of_dvd (by have := hp.1; omega : 0 < p) hd
  by_cases h : d < p
  · exact .inl (hp.2 ⟨d,h⟩ hd)
  · exact .inr (by omega)

theorem Prime.coprime {p q} (hp : Prime p) (hq : Prime q) (hne : p ≠ q) : p.Coprime q := by
  rcases hp.divisors (Nat.gcd_dvd_left p q) with h | h
  · exact h
  · have hdiv := Nat.gcd_dvd_right p q
    rw [h] at hdiv
    rcases hq.divisors hdiv with h₁ | h₂
    · have := hp.1; omega
    · contradiction

theorem exists_prime_factor {n} (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n,hp,Nat.dvd_refl _⟩
    · have h : ∃ d : Fin n, d.val ∣ n ∧ d.val ≠ 1 := by
        apply Classical.byContradiction
        intro hh
        apply hp
        refine ⟨hn, fun d hd => ?_⟩
        by_cases h₁ : d.val = 1
        · exact h₁
        · exact False.elim (hh ⟨d,hd,h₁⟩)
      obtain ⟨d,hd,h₁⟩ := h
      have h₀ : d.val ≠ 0 := by intro he; rw [he, Nat.zero_dvd] at hd; omega
      obtain ⟨p,hp',hd'⟩ := ih d d.isLt (by omega)
      exact ⟨p,hp',Nat.dvd_trans hd' hd⟩

theorem prime_induction {P : Nat → Prop} (one : P 1)
    (step : ∀ p n, Prime p → 0 < n → P n → P (p*n)) {n} (hn : 0 < n) : P n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n = 1
    · simpa [h] using one
    obtain ⟨p,hp,hd⟩ := exists_prime_factor (by omega : 2 ≤ n)
    have hp' := hp.1
    have hn' := Nat.div_pos (Nat.le_of_dvd hn hd) (by omega : 0 < p)
    simpa only [Nat.mul_div_cancel' hd] using
      step p (n/p) hp hn' (ih _ (Nat.div_lt_self hn (by omega)) hn')

theorem power_bounds {p} (hp : Prime p) (k : Nat) :
    p ≤ p^(k+1) ∧ k+1 < p^(k+1) := by
  have hp' := hp.1
  induction k with
  | zero => simp; omega
  | succ k ih =>
    have ha := Nat.mul_le_mul_left (p^(k+1)) hp'
    rw [Nat.pow_succ p (k+1)]
    omega

def IsPrimePower (n : Nat) : Prop := ∃ p k : Nat, Prime p ∧ n = p^(k+1)

variable {R : Type} [CommRing R]

/-- A single prime contributes weight w p at each of its positive powers. -/
private def atPowers (K : Nat) (w : Nat → R) (p n : Nat) : R :=
  sum K fun k => if p^(k+1) = n then w p else 0

private def atDividingPowers (K : Nat) (w : Nat → R) (p n : Nat) : R :=
  sum K fun k => if p^(k+1) ∣ n then w p else 0

private def primeSum (B : Nat) (f : Nat → R) :=
  sum (B+1) fun p => if Prime p then f p else 0

def vonMangoldt (L : Nat → R) (n : Nat) : R := primeSum n fun p => atPowers n L p n

/-- Sum of the prime weights with multiplicities, over the prime powers dividing n. -/
def factorWeight (w : Nat → R) (n : Nat) : R := primeSum n fun p => atDividingPowers n w p n

private theorem prime_congr {B} {f g : Nat → R} (h : ∀ p, p ≤ B → Prime p → f p = g p) :
    primeSum B f = primeSum B g := by
  apply sum_congr
  intro p hp
  split <;> simp_all [h p (by omega)]

private theorem sum_vanish {n} (f : Nat → R) (h : ∀ i < n, f i = 0) : sum n f = 0 :=
  (sum_congr h).trans (sum_zero _)

private theorem padded {n B K : Nat} (_hn : 0 < n) (hb : n ≤ B) (hk : n ≤ K)
    (P : Nat → Prop) [DecidablePred P] (small : ∀ x, P x → x ≤ n) (w : Nat → R) :
    primeSum B (fun p => sum K fun k => if P (p^(k+1)) then w p else 0) =
    primeSum n (fun p => sum n fun k => if P (p^(k+1)) then w p else 0) := by
  unfold primeSum
  rw [sum_extend (m := n+1) (n := B+1) _ (by omega)]
  · apply sum_congr
    intro p _
    split <;> rename_i hp
    · apply sum_extend _ hk
      intro k hk' _
      have := (power_bounds hp k).2
      have hh : ¬ P (p^(k+1)) := fun h => by have := small _ h; omega
      simp [hh]
    · rfl
  · intro p hp _
    split <;> rename_i hprime
    · apply sum_vanish
      intro k _
      have := (power_bounds hprime k).1
      have hh : ¬ P (p^(k+1)) := fun h => by have := small _ h; omega
      simp [hh]
    · rfl

private theorem pad_at {n B K} (hn : 0 < n) (hb : n ≤ B) (hk : n ≤ K) (w : Nat → R) :
    primeSum B (fun p => atPowers K w p n) = vonMangoldt w n :=
  padded hn hb hk (· = n) (by grind) w

private theorem pad_div {n B K} (hn : 0 < n) (hb : n ≤ B) (hk : n ≤ K) (w : Nat → R) :
    primeSum B (fun p => atDividingPowers K w p n) = factorWeight w n :=
  padded hn hb hk (· ∣ n) (fun _ => Nat.le_of_dvd hn) w

theorem vonMangoldt_one (w : Nat → R) : vonMangoldt w 1 = 0 := by
  apply sum_vanish
  intro p hp
  have h : ¬ Prime p := fun h => by have := h.1; omega
  simp [h]

theorem factorWeight_one (w : Nat → R) : factorWeight w 1 = 0 := by
  apply sum_vanish
  intro p hp
  have h : ¬ Prime p := fun h => by have := h.1; omega
  simp [h]

theorem vonMangoldt_off_powers (w : Nat → R) {n} (hn : ¬ IsPrimePower n) :
    vonMangoldt w n = 0 := by
  apply sum_vanish
  intro p _
  split <;> rename_i hp
  · apply sum_vanish
    intro k _
    have hh : p^(k+1) ≠ n := fun e => hn ⟨p,k,hp,e.symm⟩
    simp [hh]
  · rfl

private theorem root_exp_unique {p q i j : Nat} (hp : Prime p) (hq : Prime q)
    (h : p^(i+1) = q^(j+1)) : p = q ∧ i = j := by
  have he : p = q := by
    by_cases hne : p = q
    · exact hne
    · have cp := (hp.coprime hq hne).pow_right (j+1)
      have hd : p ∣ q^(j+1) := by rw [← h, Nat.pow_succ]; exact Nat.dvd_mul_left ..
      have := cp.eq_one_of_dvd hd
      have := hp.1
      omega
  subst q
  exact ⟨rfl, by have := (Nat.pow_right_inj hp.1).mp h; omega⟩

theorem vonMangoldt_prime_power (w : Nat → R) {p} (hp : Prime p) (k : Nat) :
    vonMangoldt w (p^(k+1)) = w p := by
  let n := p^(k+1)
  have hb := power_bounds hp k
  have H := sum_single (n+1) p (w p)
  rw [ite_eq_left (by dsimp [n]; omega)] at H
  apply Eq.trans _ H
  apply sum_congr
  intro q _
  by_cases he : q = p
  · subst q
    simp only [hp, ite_true, atPowers]
    have H' := sum_single n k (w p)
    rw [ite_eq_left (by dsimp [n]; omega)] at H'
    apply Eq.trans _ H'
    apply sum_congr
    intro j _
    by_cases h : j = k
    · simp [h]
    · have hh : p^(j+1) ≠ n := fun eq => h (root_exp_unique hp hp eq).2
      simp [h,hh,n] at *
  · simp only [he, ite_false]
    split <;> rename_i hq
    · apply sum_vanish
      intro j _
      have hh : q^(j+1) ≠ n := fun eq => he (root_exp_unique hq hp eq).1
      simp [n] at hh
      simp [hh]
    · rfl

private theorem sum_shift (B) (f : Nat → R) :
    sum (B+1) f = f 0 + sum B (fun k => f (k+1)) := by
  induction B with
  | zero => simp only [sum]; grind
  | succ b ih =>
    change sum (b+1) f + f (b+1) = f 0 + (sum b _ + f (b+1))
    rw [ih]; grind

private theorem dividing_prime_step (w : Nat → R) {p q} (hp : Prime p) (hq : Prime q)
    (n K : Nat) (hn : 0 < n) (hk : n ≤ K) :
    atDividingPowers (K+1) w q (p*n) =
      atDividingPowers (K+1) w q n + (if q=p then w p else 0) := by
  by_cases he : q = p
  · subst q
    have hp' : 0 < p := by have := hp.1; omega
    unfold atDividingPowers
    rw [sum_shift]
    simp only [Nat.zero_add, Nat.pow_one, Nat.dvd_mul_right, ite_true]
    have htail := sum_congr (n := K) (f := fun k => if p^(k+1+1) ∣ p*n then w p else 0)
      (g := fun k => if p^(k+1) ∣ n then w p else 0) (fun k _ => by
        simp only [Nat.pow_succ p (k+1), Nat.mul_comm _ p, Nat.mul_dvd_mul_iff_left hp'])
    have hx : ¬ p^(K+1) ∣ n := fun hd => by
      have := Nat.le_of_dvd hn hd; have := (power_bounds hp K).2; omega
    rw [htail]
    simp only [sum]
    simp [hx]; grind
  · simp only [he, ite_false, Semiring.add_zero]
    apply sum_congr
    intro k _
    have cp := (hq.coprime hp he).pow_left (k+1)
    have hh : q^(k+1) ∣ p*n ↔ q^(k+1) ∣ n :=
      ⟨cp.dvd_of_dvd_mul_left, fun hd => Nat.dvd_trans hd (Nat.dvd_mul_left ..)⟩
    simp [hh]

theorem factorWeight_prime_mul (w : Nat → R) {p n} (hp : Prime p) (hn : 0 < n) :
    factorWeight w (p*n) = w p + factorWeight w n := by
  have hp' : 0 < p := by have := hp.1; omega
  have hpn := Nat.mul_pos hp' hn
  have hnle : n ≤ p*n := Nat.le_mul_of_pos_left _ hp'
  have hple : p ≤ p*n := Nat.le_mul_of_pos_right _ hn
  let B := p*n
  rw [← pad_div hpn (Nat.le_refl B) (Nat.le_succ B),
      ← pad_div hn hnle (Nat.le_trans hnle (Nat.le_succ B))]
  unfold primeSum
  have H := sum_add (B+1) (fun q => if Prime q then atDividingPowers (B+1) w q n else 0)
    (fun q => if q=p then w p else 0)
  rw [sum_single, ite_eq_left (by dsimp [B]; omega)] at H
  apply Eq.trans _ (H.trans (Semiring.add_comm ..))
  apply sum_congr
  intro q _
  by_cases hq : Prime q
  · simp [hq, dividing_prime_step w hp hq n B hn hnle]
  · have he : q ≠ p := fun e => hq (e ▸ hp)
    simp [hq,he]; grind

theorem factorWeight_mul (w : Nat → R) {m n} (hm : 0 < m) (hn : 0 < n) :
    factorWeight w (m*n) = factorWeight w m + factorWeight w n := by
  apply prime_induction (P := fun m => factorWeight w (m*n) = factorWeight w m + factorWeight w n) _ _ hm
  · simp [factorWeight_one]; grind
  · intro p m hp hm ih
    rw [Nat.mul_assoc, factorWeight_prime_mul w hp (Nat.mul_pos hm hn),
        factorWeight_prime_mul w hp hm, ih]; grind

theorem divisor_vonMangoldt (w : Nat → R) {n} (hn : 0 < n) :
    conv (fun _ => 1) (vonMangoldt w) n = factorWeight w n := by
  rw [conv_comm _ _ hn]
  unfold conv divisorSum
  apply Eq.trans (b := sum (n+1) (fun d => sum (n+1) fun p => sum n fun k =>
    if Prime p ∧ p^(k+1) = d ∧ d ∣ n then w p else 0))
  · apply sum_congr
    intro d hd
    by_cases h : 0 < d ∧ d ∣ n
    · rw [ite_eq_left h]
      simp only [Semiring.mul_one]
      rw [← pad_at h.1 (by omega : d ≤ n) (by omega : d ≤ n) w]
      apply sum_congr
      intro p _
      by_cases hp : Prime p
      · simp only [hp, ite_true, true_and, h.2, and_true, atPowers]
      · simp [hp, sum_zero]
    · rw [ite_eq_right h]
      symm
      apply sum_vanish
      intro p _
      apply sum_vanish
      intro k _
      have hf : ¬ (Prime p ∧ p^(k+1) = d ∧ d ∣ n) := by
        rintro ⟨hp,he,hd'⟩
        have := (power_bounds hp k).2
        exact h ⟨by omega,hd'⟩
      simp [hf]
  · rw [sum_swap]
    apply sum_congr
    intro p _
    rw [sum_swap]
    by_cases hp : Prime p
    · simp only [hp, true_and, ite_true, atDividingPowers]
      apply sum_congr
      intro k _
      by_cases hdiv : p^(k+1) ∣ n
      · have hsmall := Nat.le_of_dvd hn hdiv
        rw [ite_eq_left hdiv]
        apply Eq.trans _ ((sum_single (n+1) (p^(k+1)) (w p)).trans (ite_eq_left (by omega)))
        apply sum_congr
        intro d _
        by_cases he : d = p^(k+1) <;> simp_all [eq_comm]
      · rw [ite_eq_right hdiv]
        apply sum_vanish
        intro d _
        by_cases he : d = p^(k+1) <;> simp_all [eq_comm]
    · simp [hp, sum_zero]

end TrackQ

/-- Divisor definition of primality for this standalone standard-library package. -/
def Nat.Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace AQ5
open TrackQ

theorem prime_iff (p : Nat) : Nat.Prime p ↔ TrackQ.Prime p := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    rcases h d.val hd with unit | eqn
    · exact unit
    · have := d.isLt
      omega
  · intro h
    exact ⟨h.1, fun _ => h.divisors⟩

end AQ5
