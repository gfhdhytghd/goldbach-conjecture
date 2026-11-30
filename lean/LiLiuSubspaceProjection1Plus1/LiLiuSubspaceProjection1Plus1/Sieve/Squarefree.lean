import LiLiuSubspaceProjection1Plus1.Sieve.Basic

namespace Window.Sieve
open Mask

/-- Exactly the hypothesis that an ordered list enumerates a finite prime set. -/
def DistinctPrimes (s : List Site) : Prop := (s.map Site.prime).Nodup

def primeProduct : List Site → Nat
  | [] => 1
  | p :: s => p.prime * primeProduct s

theorem value_pos (d : Mask s) : 0 < d.value := by
  induction d with
  | nil => decide
  | @bit p _ b d ih =>
    have hp : 0 < p.prime := by have := p.isPrime.1; omega
    cases b <;> first | exact ih | exact Nat.mul_pos hp ih

theorem value_dvd_product (d : Mask s) : d.value ∣ primeProduct s := by
  induction d with
  | nil => exact Nat.dvd_refl _
  | @bit p _ b d ih =>
    cases b
    · exact Nat.dvd_mul_left_of_dvd ih p.prime
    · exact Nat.mul_dvd_mul_left _ ih

theorem Prime.coprime_of_not_dvd {p k : Nat} (hp : Prime p) (hn : ¬p ∣ k) : Nat.Coprime p k := by
  apply Nat.gcd_eq_one_iff.mpr
  intro c hcp hck
  have hle := Nat.le_of_dvd (by have := hp.1; omega : 0 < p) hcp
  have hne : c ≠ p := fun e => hn (e ▸ hck)
  exact hp.2 ⟨c, by omega⟩ hcp

/-- A prime outside the list is coprime to its entire product. -/
theorem prime_coprime_product {p : Nat} (hp : Prime p) (s : List Site)
    (absent : p ∉ s.map Site.prime) : Nat.Coprime p (primeProduct s) := by
  induction s with
  | nil => exact Nat.coprime_one_right p
  | cons q s ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    apply Nat.Coprime.mul_right _ (ih absent.2)
    apply hp.coprime_of_not_dvd
    intro hd
    have hle := Nat.le_of_dvd (by have := q.isPrime.1; omega : 0 < q.prime) hd
    have hone := q.isPrime.2 ⟨p, by have := absent.1; omega⟩ hd
    have := hp.1
    change p=1 at hone
    omega

def divisorFlags : (s : List Site) → Nat → Mask s
  | [], _ => .nil
  | p :: s, k => .bit (decide (p.prime ∣ k)) (divisorFlags s k)

private theorem flags_mul_coprime (s : List Site) (a k : Nat) (ha : Nat.Coprime a (primeProduct s)) :
    divisorFlags s (a*k) = divisorFlags s k := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    have hc := (Nat.coprime_mul_iff_right.mp ha)
    have hd : p.prime ∣ a*k ↔ p.prime ∣ k :=
      ⟨hc.1.symm.dvd_of_dvd_mul_left, fun h => Nat.dvd_mul_left_of_dvd h a⟩
    simp only [divisorFlags, hd, ih hc.2]

/-- Divisibility flags recover every mask over a finite prime set. -/
theorem flags_of_value (d : Mask s) (hs : DistinctPrimes s) : divisorFlags s d.value = d := by
  induction d with
  | nil => rfl
  | @bit p s b d ih =>
    have htail := List.nodup_cons.mp hs
    have hc := prime_coprime_product p.isPrime s htail.1
    have hd := Nat.Coprime.coprime_dvd_right (value_dvd_product d) hc
    have hnd : ¬p.prime ∣ d.value := fun h => by
      have := hd.eq_one_of_dvd h
      have := p.isPrime.1
      omega
    cases b
    · simp [value, divisorFlags, hnd, ih htail.2]
    · simp [value, divisorFlags, Nat.dvd_mul_right, flags_mul_coprime _ _ _ hc, ih htail.2]

/-- Conversely every divisor of P occurs: the selected product is gcd(k,P). -/
theorem value_of_flags (s : List Site) (hs : DistinctPrimes s) (k : Nat) :
    (divisorFlags s k).value = Nat.gcd k (primeProduct s) := by
  induction s with
  | nil => simp [divisorFlags,value,primeProduct]
  | cons p s ih =>
    have htail := List.nodup_cons.mp hs
    have hc := prime_coprime_product p.isPrime s htail.1
    simp only [primeProduct, hc.gcd_mul, divisorFlags, value, ih htail.2]
    by_cases hd : p.prime ∣ k
    · simp [hd, Nat.gcd_eq_right hd]
    · simp [hd, (p.isPrime.coprime_of_not_dvd hd).symm.gcd_eq_one]

theorem divisor_bijection (s) (hs : DistinctPrimes s) (k : Nat) :
    k ∣ primeProduct s ↔ ∃ d : Mask s, d.value = k ∧ ∀ e : Mask s, e.value = k → e = d := by
  constructor
  · intro hk
    exact ⟨divisorFlags s k, (value_of_flags s hs k).trans (Nat.gcd_eq_left hk),
      fun e he => by rw [← he]; exact (flags_of_value e hs).symm⟩
  · rintro ⟨d, rfl, _⟩
    exact value_dvd_product d

private theorem flags_gcd (s : List Site) (x y : Nat) :
    divisorFlags s (Nat.gcd x y) = meet (divisorFlags s x) (divisorFlags s y) := by
  induction s with
  | nil => rfl
  | cons p s ih => simp [divisorFlags, meet, Nat.dvd_gcd_iff, ih]

theorem value_meet (d e : Mask s) (hs : DistinctPrimes s) :
    (meet d e).value = Nat.gcd d.value e.value := by
  have hd := Nat.dvd_trans (Nat.gcd_dvd_left d.value e.value) (value_dvd_product d)
  have hmask := flags_gcd s d.value e.value
  rw [flags_of_value d hs, flags_of_value e hs] at hmask
  rw [← hmask, value_of_flags s hs, Nat.gcd_eq_left hd]

private theorem meet_join_product (d e : Mask s) :
    (meet d e).value * (join d e).value = d.value * e.value := by
  induction d with
  | nil => cases e; rfl
  | bit a d ih =>
    cases e with | bit b e =>
      have htail := ih e
      cases a <;> cases b <;> simp [meet, join, value] <;> grind

theorem value_join (d e : Mask s) (hs : DistinctPrimes s) :
    (join d e).value = Nat.lcm d.value e.value := by
  apply Nat.mul_left_cancel (n := (meet d e).value) (value_pos _)
  rw [meet_join_product, value_meet d e hs, Nat.gcd_mul_lcm]

/-- Incidence in the cube is actual divisibility, including at an arbitrary integer k. -/
theorem incidence_flags (d : Mask s) (hs : DistinctPrimes s) (k : Nat) :
    inc d (divisorFlags s k) = if d.value ∣ k then 1 else 0 := by
  induction d with
  | nil => simp [inc, divisorFlags, value]
  | @bit p s b d ih =>
    have htail := List.nodup_cons.mp hs
    have hc := Nat.Coprime.coprime_dvd_right (value_dvd_product d)
      (prime_coprime_product p.isPrime s htail.1)
    have hprod : p.prime*d.value ∣ k ↔ p.prime ∣ k ∧ d.value ∣ k :=
      ⟨fun h => ⟨Nat.dvd_trans (Nat.dvd_mul_right ..) h, Nat.dvd_trans (Nat.dvd_mul_left ..) h⟩,
       fun h => hc.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    cases b <;> by_cases hp : p.prime ∣ k <;> simp [inc, divisorFlags, value, hp, hprod, ih htail.2]

end Window.Sieve
