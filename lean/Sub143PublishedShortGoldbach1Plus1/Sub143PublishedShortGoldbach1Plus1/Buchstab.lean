import Sub143PublishedShortGoldbach1Plus1.Primes

namespace Sub143PublishedShortGoldbach1Plus1

def Rough (z n : Nat) : Prop := ∀ p : Fin z, p.val.Prime → ¬ p.val ∣ n
instance (z n : Nat) : Decidable (Rough z n) :=
  inferInstanceAs (Decidable (∀ p : Fin z, p.val.Prime → ¬ p.val ∣ n))

def sift (z n : Nat) := if Rough z n then 1 else 0

theorem rough_succ (z n : Nat) :
    Rough (z+1) n ↔ Rough z n ∧ ¬(z.Prime ∧ z ∣ n) := by
  constructor
  · intro h
    exact ⟨fun p hp => h ⟨p, by have := p.isLt; omega⟩ hp,
      fun ⟨hp, hd⟩ => h ⟨z, by omega⟩ hp hd⟩
  · rintro ⟨h, hz⟩ p hp hd
    by_cases he : p.val = z
    · exact hz ⟨he ▸ hp, he ▸ hd⟩
    · have hlt := p.isLt
      exact h ⟨p, by omega⟩ hp hd

theorem rough_quotient {p n : Nat} (hp : p.Prime) (hn : p ∣ n) :
    Rough p n ↔ Rough p (n/p) := by
  obtain ⟨m, rfl⟩ := hn
  have hpos : 0 < p := Nat.lt_of_lt_of_le (by decide : 0 < 2) hp.1
  rw [Nat.mul_div_cancel_left m hpos]
  constructor
  · intro h q hq hqm
    exact h q hq (Nat.dvd_mul_left_of_dvd hqm _)
  · intro h q hq hqp
    rcases prime_dvd_mul hq hqp with hqp | hqm
    · exact hp.2 q hq.1 hqp
    · exact h q hq hqm

def term (p n v : Nat) := if p.Prime ∧ p ∣ n then v else 0

theorem sift_step (p n : Nat) :
    sift p n = sift (p+1) n + term p n (sift p (n/p)) := by
  by_cases h : p.Prime ∧ p ∣ n
  · simp [sift, term, rough_succ, h, rough_quotient h.1 h.2]
  · simp [sift, term, rough_succ, h]

/-- Sum over z ≤ p < z+k. -/
def strip (z : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => strip z f k + f (z+k)

def loss (z n k : Nat) := strip z (fun p => term p n (sift p (n/p))) k
def debit (z n k : Nat) := strip z (fun p => term p n (sift z (n/p))) k
def pairCredit (z n k : Nat) := strip z (fun p => term p n (loss z (n/p) (p-z))) k

theorem buchstab (z n k : Nat) : sift z n = sift (z+k) n + loss z n k := by
  induction k with
  | zero => simp [loss, strip]
  | succ k ih =>
    have h := sift_step (z+k) n
    simp only [loss, strip, Nat.add_succ, Nat.add_zero] at *
    omega

theorem second_branch (z n k : Nat) :
    debit z n k = loss z n k + pairCredit z n k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := buchstab z (n/(z+k)) k
    simp only [debit, loss, pairCredit, strip, Nat.add_sub_cancel_left] at *
    by_cases hp : (z+k).Prime ∧ z+k ∣ n <;> simp [term, hp] at * <;> omega

theorem two_step (z n k : Nat) :
    sift (z+k) n + debit z n k = sift z n + pairCredit z n k := by
  have := buchstab z n k
  have := second_branch z n k
  omega

theorem detection {n Z : Nat} (hn : 2 ≤ n) (hZ : Z ≤ n) (hsq : n < Z * Z) :
    Rough Z n ↔ n.Prime := by
  constructor
  · intro hr
    refine ⟨hn, ?_⟩
    intro d hd hdn
    obtain ⟨m, hm⟩ := hdn
    have hdlt := d.isLt
    have hm2 : 2 ≤ m := by
      cases m with
      | zero => simp_all
      | succ m => cases m with
        | zero => simp_all
        | succ m => omega
    have small : d.val < Z ∨ m < Z := by
      by_cases h : d.val < Z
      · exact Or.inl h
      · right
        apply Nat.lt_of_not_ge
        intro hmZ
        have := Nat.mul_le_mul (Nat.le_of_not_gt h) hmZ
        omega
    rcases small with h | h
    · obtain ⟨p, hp, hpd⟩ := prime_factor hd
      have hle := Nat.le_of_dvd (by omega : 0 < d.val) hpd
      exact hr ⟨p, by omega⟩ hp (Nat.dvd_trans hpd ⟨m, hm⟩)
    · obtain ⟨p, hp, hpm⟩ := prime_factor hm2
      have hle := Nat.le_of_dvd (by omega : 0 < m) hpm
      exact hr ⟨p, by omega⟩ hp (Nat.dvd_trans hpm ⟨d, hm.trans (Nat.mul_comm _ _)⟩)
  · intro hp p hprime
    exact hp.2 ⟨p, Nat.lt_of_lt_of_le p.isLt hZ⟩ hprime.1

/-- Any sound selection from the positive branch gives a signed prime minorant. -/
theorem prime_minorant {z k n c : Nat} (hn : 2 ≤ n) (hZ : z+k ≤ n)
    (hsq : n < (z+k)*(z+k)) (hc : c ≤ pairCredit z n k) :
    (sift z n : Int) - debit z n k + c ≤ (if n.Prime then (1 : Int) else 0) := by
  have h := two_step z n k
  have he : Rough (z+k) n ↔ n.Prime := detection hn hZ hsq
  by_cases hp : n.Prime <;> simp [sift, he, hp] at h ⊢ <;> omega

end Sub143PublishedShortGoldbach1Plus1
