import Sub38PubSub370RoughChowla1Plus1.Parity

/-- Std has no Nat.Prime definition. Use the usual divisor characterization. -/
def Nat.Prime (p : Nat) : Prop := 2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace Sub38PubSub370RoughChowla1Plus1

theorem ordinary_prime {p : Nat} : Prime p ↔ Nat.Prime p := by
  constructor
  · intro h
    exact ⟨h.1, fun _ => h.divisors⟩
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun d hd => (h d hd).resolve_right (Nat.ne_of_lt d.isLt)⟩

theorem goldbach_of_margin {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3)
    {U : Rat} (upper : conv (r N z) (b N z) ≤ U) (measured : 4*U < score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  have h := cubic_identity (N := N) hz hc
  obtain ⟨p,q,hp,hq,e⟩ := true_primes_of_positive (N := N) (z := z) (by grind)
  exact ⟨p,q,ordinary_prime.mp hp,ordinary_prime.mp hq,e.symm⟩

theorem goldbach_all_orders {N z : Nat} (hz : 2 ≤ z)
    (measured : 4*conv (r N z) (be N z)+8*conv (r N z) (bo N z) < score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  have := all_order_lower (N := N) hz
  obtain ⟨p,q,hp,hq,e⟩ := true_primes_of_positive (N := N) (z := z) (by grind)
  exact ⟨p,q,ordinary_prime.mp hp,ordinary_prime.mp hq,e.symm⟩

end Sub38PubSub370RoughChowla1Plus1
