import Sub143PublishedShortGoldbach1Plus1.Bounds
import Sub143PublishedShortGoldbach1Plus1.Quadrature

namespace Sub143PublishedShortGoldbach1Plus1.Cert

theorem log_two_knots :
    knots[768]? = some (564382000,564383065) ∧
    3*(564382000/1000000000:Rat)-1 = 346573/500000 ∧
    3*(564383065/1000000000:Rat)-1 = 138629839/200000000 := by decide +kernel

/-- Clearing the positive denominator in the ordered integral after applying
the trapezoid bound to log(1+h/v) gives the rational quadratic charge. -/
theorem triangle_debit {v h logarithm : Rat}
    (trapezoid : 2*v*(v+h)*logarithm ≤ h*(2*v+h)) :
    2*v*(v+h)*logarithm-2*v*h ≤ h*h := by grind

theorem outward_rounding (a d : Nat) (hd : 0<d) :
    a≤ceilDiv a d*d ∧ a/d*d≤a := by
  have hm := Nat.mod_lt (a+d-1) hd
  have he := Nat.mod_add_div (a+d-1) d
  rw [Nat.mul_comm d] at he
  exact ⟨by unfold ceilDiv; omega, Nat.div_mul_le_self a d⟩

end Sub143PublishedShortGoldbach1Plus1.Cert
