import Std

namespace BuchstabSwitching1Plus1

/-- Ordinary primality, formulated with a bounded search over proper divisors. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

theorem Prime.divisors {p d : Nat} (hp : Prime p) (hd : d ∣ p) : d = 1 ∨ d = p := by
  have := Nat.le_of_dvd (by have := hp.1; omega : 0 < p) hd
  by_cases h : d < p
  · exact .inl (hp.2 ⟨d,h⟩ hd)
  · exact .inr (by omega)

private theorem split_composite {n : Nat} (hn : 2 ≤ n) (hc : ¬Prime n) :
    ∃ d e, 2 ≤ d ∧ 2 ≤ e ∧ d < n ∧ n = d * e := by
  have h : ¬∀ d : Fin n, d.val ∣ n → d.val = 1 := fun t => hc ⟨hn,t⟩
  obtain ⟨d, hd⟩ := Classical.not_forall.mp h
  have hdiv : d.val ∣ n := Classical.byContradiction (fun t => hd (fun h' => (t h').elim))
  obtain ⟨e,he⟩ := hdiv
  have hd1 : d.val ≠ 1 := fun h' => hd (fun _ => h')
  have hd0 : d.val ≠ 0 := by intro h'; simp [h'] at he; omega
  have he2 : 2 ≤ e := by
    cases e with
    | zero => simp at he; omega
    | succ e =>
      cases e with
      | zero => simp at he; have := d.isLt; omega
      | succ e => omega
  exact ⟨d.val,e,by omega,he2,d.isLt,he⟩

theorem exists_prime_divisor {n : Nat} (hn : 2 ≤ n) : ∃ p, Prime p ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : Prime n
    · exact ⟨n,hp,Nat.dvd_refl _⟩
    · obtain ⟨d,e,hd,_,hlt,rfl⟩ := split_composite hn hp
      obtain ⟨p,pp,pd⟩ := ih d hlt hd
      exact ⟨p,pp,Nat.dvd_mul_right_of_dvd pd e⟩

private theorem prime_dvd_product {p d e : Nat} (hp : Prime p) (h : p ∣ d * e) :
    p ∣ d ∨ p ∣ e := by
  rcases hp.divisors (Nat.gcd_dvd_left p d) with h1 | h2
  · exact .inr (Nat.Coprime.dvd_of_dvd_mul_left (show Nat.Coprime p d from h1) h)
  · exact .inl (h2 ▸ Nat.gcd_dvd_right p d)

/-- A strict sifting threshold: a divisor equal to z is permitted. -/
def Rough (z m : Nat) : Prop := ∀ p : Fin z, Prime p.val → ¬ p.val ∣ m

instance (z m : Nat) : Decidable (Rough z m) :=
  inferInstanceAs (Decidable (∀ p : Fin z, Prime p.val → ¬ p.val ∣ m))

def Semiprime (z m : Nat) : Prop :=
  ∃ p q : Nat, Prime p ∧ Prime q ∧ z ≤ p ∧ p ≤ q ∧ m = p*q

private theorem rough_of_prime {z p} (hp : Prime p) (hz : z ≤ p) : Rough z p := by
  intro d hd hdvd
  have hd2 := hd.1
  have hlt := d.isLt
  rcases hp.divisors hdvd with he | he <;> omega

private theorem rough_of_semiprime {z m} (h : Semiprime z m) : Rough z m := by
  obtain ⟨p,q,hp,hq,hz,hle,rfl⟩ := h
  intro d hd hdvd
  rcases prime_dvd_product hd hdvd with h | h
  · exact rough_of_prime hp hz d hd h
  · exact rough_of_prime hq (Nat.le_trans hz hle) d hd h

theorem semiprime_not_prime {z m} (h : Semiprime z m) : ¬ Prime m := by
  obtain ⟨p,q,hp,hq,_,_,rfl⟩ := h
  intro hc
  have hp2 := hp.1
  have hq2 := hq.1
  have lt : p*1 < p*q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  simp only [Nat.mul_one] at lt
  rcases hc.divisors (Nat.dvd_mul_right p q) with he | he <;> omega

private theorem rough_factor {z n d} (hr : Rough z n) (hd : d ∣ n) : Rough z d :=
  fun p hp hpd => hr p hp (Nat.dvd_trans hpd hd)

private theorem lower_of_rough {z d} (hd : 2 ≤ d) (hr : Rough z d) : z ≤ d := by
  obtain ⟨p,pp,pd⟩ := exists_prime_divisor hd
  have := Nat.le_of_dvd (by omega : 0 < d) pd
  by_cases h : p < z
  · exact (hr ⟨p,h⟩ pp pd).elim
  · omega

theorem prime_iff_rough_below_square {z m} (hz : 2 ≤ z) (hm : z ≤ m) (hs : m < z*z) :
    Prime m ↔ Rough z m := by
  refine ⟨fun p => rough_of_prime p hm, ?_⟩
  intro hr
  apply Classical.byContradiction
  intro hc
  obtain ⟨d,e,hd,he,_,rfl⟩ := split_composite (by omega) hc
  have a := lower_of_rough hd (rough_factor hr (Nat.dvd_mul_right d e))
  have b := lower_of_rough he (rough_factor hr (Nat.dvd_mul_left e d))
  exact (Nat.not_le_of_lt hs) (Nat.mul_le_mul a b)

theorem prime_iff_rough_in_factor_window {N z q} (hz : 2 ≤ z) (hN : N < z^3)
    (hlo : z ≤ q) (hhi : q ≤ N/z) : Prime q ↔ Rough z q := by
  have lt : N/z < z*z := (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa [Nat.pow_succ] using hN)
  exact prime_iff_rough_below_square hz hlo (by omega)

/-- AA4.1, in the larger range z ≤ m ≤ N < z³. -/
theorem rough_dichotomy {N z m} (hz : 2 ≤ z) (hN : N < z^3) (hlo : z ≤ m) (hhi : m ≤ N) :
    Rough z m ↔ Prime m ∨ Semiprime z m := by
  refine ⟨?_, fun h => h.elim (fun p => rough_of_prime p hlo) rough_of_semiprime⟩
  intro hr
  by_cases hp : Prime m
  · exact .inl hp
  · obtain ⟨d,e,hd,he,_,rfl⟩ := split_composite (by omega) hp
    have rd := rough_factor hr (Nat.dvd_mul_right d e)
    have re := rough_factor hr (Nat.dvd_mul_left e d)
    have zd := lower_of_rough hd rd
    have ze := lower_of_rough he re
    have wd : d ≤ N/z := (Nat.le_div_iff_mul_le (by omega)).2
      (Nat.le_trans (Nat.mul_le_mul_left d ze) hhi)
    have we : e ≤ N/z := (Nat.le_div_iff_mul_le (by omega)).2 (by
      rw [Nat.mul_comm]; exact Nat.le_trans (Nat.mul_le_mul_right e zd) hhi)
    have pd := (prime_iff_rough_in_factor_window hz hN zd wd).2 rd
    have pe := (prime_iff_rough_in_factor_window hz hN ze we).2 re
    rcases Nat.le_total d e with h | h
    · exact .inr ⟨d,e,pd,pe,zd,h,rfl⟩
    · exact .inr ⟨e,d,pe,pd,ze,h,Nat.mul_comm ..⟩

/-- The switched indicator can be computed with rough factors alone. -/
theorem semiprime_iff_two_rough_factors {N z m : Nat} (hz : 2 ≤ z)
    (hN : N < z^3) (hm : m ≤ N) :
    Semiprime z m ↔ ∃ p q : Nat, z ≤ p ∧ p ≤ q ∧ Rough z p ∧ Rough z q ∧ m = p*q := by
  constructor
  · rintro ⟨p,q,pp,pq,zp,pqle,rfl⟩
    exact ⟨p,q,zp,pqle,rough_of_prime pp zp,rough_of_prime pq (Nat.le_trans zp pqle),rfl⟩
  · rintro ⟨p,q,zp,pqle,rp,rq,rfl⟩
    have zq := Nat.le_trans zp pqle
    have pl : p ≤ N/z := (Nat.le_div_iff_mul_le (by omega)).2
      (Nat.le_trans (Nat.mul_le_mul_left p zq) hm)
    have ql : q ≤ N/z := (Nat.le_div_iff_mul_le (by omega)).2 (by
      rw [Nat.mul_comm]; exact Nat.le_trans (Nat.mul_le_mul_right q zp) hm)
    exact ⟨p,q,(prime_iff_rough_in_factor_window hz hN zp pl).2 rp,
      (prime_iff_rough_in_factor_window hz hN zq ql).2 rq,zp,pqle,rfl⟩

theorem sorted_factors_unique {p q u v : Nat} (hp : Prime p)
    (hu : Prime u) (hv : Prime v) (hpq : p ≤ q) (huv : u ≤ v)
    (he : p*q = u*v) : p = u ∧ q = v := by
  have dvd : p ∣ u*v := he ▸ Nat.dvd_mul_right p q
  have hp2 := hp.1
  have hu2 := hu.1
  rcases prime_dvd_product hp dvd with d | d
  · rcases hu.divisors d with e | rfl
    · omega
    · exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) he⟩
  · rcases hv.divisors d with e | rfl
    · omega
    · rw [Nat.mul_comm u p] at he
      have e := Nat.eq_of_mul_eq_mul_left (by omega : 0 < p) he
      omega

end BuchstabSwitching1Plus1
