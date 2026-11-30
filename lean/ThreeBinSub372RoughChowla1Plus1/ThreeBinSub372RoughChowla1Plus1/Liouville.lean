import ThreeBinSub372RoughChowla1Plus1.Factorization

namespace ThreeBinSub372RoughChowla1Plus1

private noncomputable def factor (n : Nat) (hn : 2 ≤ n) : Nat :=
  Classical.choose (exists_prime_divisor hn)

private theorem factor_spec {n : Nat} (hn : 2 ≤ n) : Prime (factor n hn) ∧ factor n hn ∣ n :=
  Classical.choose_spec (exists_prime_divisor hn)

private theorem quotient_lt {n : Nat} (hn : 2 ≤ n) : n / factor n hn < n :=
  Nat.div_lt_self (by omega) (factor_spec hn).1.1

/-- Number of prime factors counted with multiplicity. Use zero at 0 by convention. -/
noncomputable def bigOmega (n : Nat) : Nat :=
  if hn : 2 ≤ n then bigOmega (n / factor n hn) + 1 else 0
termination_by n
decreasing_by exact quotient_lt hn

theorem bigOmega_one : bigOmega 1 = 0 := by rw [bigOmega]; decide

theorem bigOmega_prime {p : Nat} (hp : Prime p) : bigOmega p = 1 := by
  obtain ⟨hf,hd⟩ := factor_spec hp.1
  have he : factor p hp.1 = p := (hp.divisors hd).resolve_left (by have := hf.1; omega)
  rw [bigOmega, dite_eq_left hp.1, he, Nat.div_self (by have := hp.1; omega), bigOmega_one]

/-- Removing any prime, including a repeated one, decreases Ω by exactly one. -/
theorem bigOmega_mul_prime {p : Nat} (hp : Prime p) (m : Nat) (hm : 0 < m) :
    bigOmega (p * m) = bigOmega m + 1 := by
  induction m using Nat.strongRecOn generalizing p with
  | ind m ih =>
    have hp2 := hp.1
    have hpm : 2 ≤ p*m := Nat.le_trans hp2 (by simpa using Nat.mul_le_mul_left p hm)
    let d := factor (p*m) hpm
    have hd : Prime d := (factor_spec hpm).1
    have hd2 := hd.1
    have hdvd : d ∣ p*m := (factor_spec hpm).2
    rw [bigOmega, dite_eq_left hpm]
    change bigOmega (p*m/d) + 1 = _
    rcases prime_dvd_product hd hdvd with h | h
    · have e : d = p := (hp.divisors h).resolve_left (by omega)
      rw [e, Nat.mul_div_cancel_left _ (by omega)]
    · obtain ⟨k,hk⟩ := h
      have hkpos : 0 < k := by cases k <;> simp_all
      have hklt : k < m := by
        calc k = 1*k := by simp
             _ < d*k := Nat.mul_lt_mul_of_pos_right (by omega) hkpos
             _ = m := hk.symm
      have hpk := ih k hklt hp hkpos
      have divEq : p*m/d = p*k := by
        conv => lhs; rw [hk, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (by omega : 0 < d)]
      have hdk : bigOmega m = bigOmega k + 1 := by
        rw [hk]
        exact ih k hklt hd hkpos
      rw [divEq, hpk, hdk]

/-- Liouville on positive integers, extended by the Ω convention at zero. -/
noncomputable def liouville (n : Nat) : Rat := (-1 : Rat) ^ bigOmega n

theorem bigOmega_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    bigOmega (m*n) = bigOmega m + bigOmega n := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases h : m = 1
    · simp [h,bigOmega_one]
    · obtain ⟨d,hd,k,hk⟩ := exists_prime_divisor (by omega : 2 ≤ m)
      have hkpos : 0 < k := by cases k <;> simp_all
      have hklt : k < m := by
        calc k = 1*k := by simp
             _ < d*k := Nat.mul_lt_mul_of_pos_right (by have := hd.1; omega) hkpos
             _ = m := hk.symm
      rw [hk,Nat.mul_assoc,bigOmega_mul_prime hd _ (Nat.mul_pos hkpos hn),
        bigOmega_mul_prime hd _ hkpos, ih k hklt hkpos]
      omega

theorem liouville_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    liouville (m*n) = liouville m * liouville n := by
  simp only [liouville,bigOmega_mul hm hn, Lean.Grind.Semiring.pow_add]

theorem bigOmega_semiprime {z m : Nat} (h : Semiprime z m) : bigOmega m = 2 := by
  obtain ⟨p,q,hp,hq,_,_,rfl⟩ := h
  rw [bigOmega_mul_prime hp q (by have := hq.1; omega), bigOmega_prime hq]

theorem sign_of_Omega_one {m : Nat} (h : bigOmega m = 1) : liouville m = -1 := by
  simp [liouville,h]

theorem sign_of_Omega_two {m : Nat} (h : bigOmega m = 2) : liouville m = 1 := by
  rw [liouville,h]
  decide

end ThreeBinSub372RoughChowla1Plus1
