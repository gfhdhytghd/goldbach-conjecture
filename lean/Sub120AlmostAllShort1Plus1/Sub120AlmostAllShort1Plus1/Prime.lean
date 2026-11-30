import Std

namespace Nat

/-- Ordinary primality expressed with the finite set of all proper divisors. -/
def Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1

instance (p : Nat) : Decidable (Prime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d : Fin p, d.val ∣ p → d.val = 1))

theorem prime_iff_divisors {p : Nat} :
    p.Prime ↔ 2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p := by
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    have := Nat.le_of_dvd (by omega : 0 < p) hd
    by_cases lt : d < p
    · exact .inl (h ⟨d,lt⟩ hd)
    · exact .inr (by omega)
  · rintro ⟨hp,h⟩
    refine ⟨hp,fun d hd => ?_⟩
    rcases h d hd with one | eq
    · exact one
    · have := d.isLt
      omega

end Nat

namespace Sub120AlmostAllShort1Plus1

private theorem composite_divisor {n : Nat} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    ∃ d, 2 ≤ d ∧ d < n ∧ d ∣ n := by
  have hnall : ¬ ∀ d : Fin n, d.val ∣ n → d.val = 1 := fun h => hc ⟨hn,h⟩
  obtain ⟨d, hd⟩ := Classical.not_forall.mp hnall
  have hdiv : d.val ∣ n := Classical.byContradiction fun h => hd fun v => (h v).elim
  have h0 : d.val ≠ 0 := by intro e; simp [e] at hdiv; omega
  have h1 : d.val ≠ 1 := fun e => hd fun _ => e
  exact ⟨d,by omega,d.isLt,hdiv⟩

theorem has_prime_divisor {n : Nat} (h : 2 ≤ n) : ∃ p, p.Prime ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨n,hp,Nat.dvd_refl _⟩
    · obtain ⟨d,d2,dn,div⟩ := composite_divisor h hp
      obtain ⟨p,pp,pd⟩ := ih d dn d2
      exact ⟨p,pp,Nat.dvd_trans pd div⟩

theorem composite_prime_divisor {n : Nat} (hn : 2 ≤ n) (hc : ¬ n.Prime) :
    ∃ p, p.Prime ∧ p < n ∧ p ∣ n := by
  obtain ⟨d,h2,dn,hd⟩ := composite_divisor hn hc
  obtain ⟨p,hp,hpd⟩ := has_prime_divisor h2
  have := Nat.le_of_dvd (by omega : 0 < d) hpd
  exact ⟨p,hp,by omega,Nat.dvd_trans hpd hd⟩

end Sub120AlmostAllShort1Plus1
