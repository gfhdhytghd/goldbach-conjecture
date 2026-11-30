import Init

/-- Trial division by every proper divisor, including composite divisors. -/
def Nat.Prime (n : Nat) : Prop :=
  2 ≤ n ∧ ∀ d : Fin n, 2 ≤ d.val → ¬ d.val ∣ n

instance (n : Nat) : Decidable (Nat.Prime n) :=
  inferInstanceAs (Decidable (2 ≤ n ∧ ∀ d : Fin n, 2 ≤ d.val → ¬ d.val ∣ n))

namespace Sub143PublishedShortGoldbach1Plus1

theorem prime_iff (n : Nat) :
    n.Prime ↔ 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    intro d hd
    have hp : 0 < n := by omega
    have hle := Nat.le_of_dvd hp hd
    have hnz : d ≠ 0 := by rintro rfl; simp_all
    apply Classical.byContradiction
    intro hf
    have h1 : d ≠ 1 := fun h1 => hf (Or.inl h1)
    have h2 : d ≠ n := fun h2 => hf (Or.inr h2)
    have hmin : 2 ≤ d := by omega
    exact (h ⟨d, by omega⟩ hmin) hd
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hdiv => ?_⟩
    have := h d hdiv
    have := d.isLt
    omega

theorem prime_factor {n : Nat} (hn : 2 ≤ n) : ∃ p, p.Prime ∧ p ∣ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hp : n.Prime
    · exact ⟨n, hp, Nat.dvd_refl _⟩
    · have hbad : ¬ ∀ d : Fin n, 2 ≤ d.val → ¬ d.val ∣ n := fun h => hp ⟨hn, h⟩
      simp only [Classical.not_forall, Decidable.not_not] at hbad
      obtain ⟨d, hd, hdn⟩ := hbad
      obtain ⟨p, hprime, hpd⟩ := ih d d.isLt hd
      exact ⟨p, hprime, Nat.dvd_trans hpd hdn⟩

theorem prime_dvd_mul {p a b : Nat} (hp : p.Prime) (h : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  rcases ((prime_iff p).mp hp).2 _ (Nat.gcd_dvd_left p a) with hg | hg
  · right
    have h' := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
    simpa [hg] using h'
  · left
    exact hg ▸ Nat.gcd_dvd_right p a

def goldbach (n : Nat) : Prop :=
  n % 2 = 0 ∧ ∃ p q, p.Prime ∧ q.Prime ∧ p + q = n

end Sub143PublishedShortGoldbach1Plus1
