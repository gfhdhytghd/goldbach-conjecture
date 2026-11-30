import ThreeBinSub372RoughChowla1Plus1.Parity

namespace ThreeBinSub372RoughChowla1Plus1

theorem goldbach_of_margin {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3)
    {U : Rat} (upper : conv (r N z) (b N z) ≤ U) (measured : 4*U < score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  have h := cubic_identity (N := N) hz hc
  exact true_primes_of_positive (N := N) (z := z) (by grind)

theorem goldbach_all_orders {N z : Nat} (hz : 2 ≤ z)
    (measured : 4*conv (r N z) (be N z)+8*conv (r N z) (bo N z) < score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  have := all_order_lower (N := N) hz
  exact true_primes_of_positive (N := N) (z := z) (by grind)

end ThreeBinSub372RoughChowla1Plus1
