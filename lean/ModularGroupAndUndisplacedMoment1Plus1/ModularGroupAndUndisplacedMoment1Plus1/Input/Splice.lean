prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.FiniteSum

namespace AH1.Ledger
open Lean.Grind TrackQ
variable {R : Type} [CommRing R]

/-- Left and right additive samples may carry different tests. -/
theorem asymmetric_splice (ψ l r m n i k f : R) (left : l = i + k + f) :
    l*r - m*n =
      ψ*((l-m)*(r-n) + n*(l-m) + m*(r-n)) +
      (1-ψ)*((i+k)*r + (f-m)*r + m*(r-n)) := by
  grind

theorem mixed_splice (ψ left right : R) :
    ψ*(left+right) + (1-ψ)*right = right + ψ*left := by grind

/-- The weight can carry a unit-numerator sum, a kernel sample or a signed quadrature. -/
theorem finite_asymmetric_splice (n : Nat) (w ψ l r m b i k f : Nat → R)
    (left : ∀ q < n, l q = i q + k q + f q) :
    sum n (fun q => w q*(l q*r q-m q*b q)) =
      sum n (fun q => w q*ψ q*((l q-m q)*(r q-b q))) +
      sum n (fun q => w q*(m q*(r q-b q))) +
      sum n (fun q => w q*ψ q*(b q*(l q-m q))) +
      sum n (fun q => w q*(1-ψ q)*((i q+k q)*r q+(f q-m q)*r q)) := by
  simp only [← sum_add]
  apply sum_congr
  intro q hq
  have := left q hq
  grind

theorem finite_two_mixed (n : Nat) (w ψ z : Nat → R) :
    sum n (fun q => w q*(2*ψ q*z q)) + sum n (fun q => w q*((1-ψ q)*z q)) =
      sum n (fun q => w q*z q) + sum n (fun q => w q*ψ q*z q) := by
  simp only [← sum_add]
  apply sum_congr
  intro q _
  grind

theorem equal_endpoint_mixed (n : Nat) (w ψ s m : Nat → R) :
    sum n (fun q => w q*(2*ψ q*(m q*(s q-m q)))) +
    sum n (fun q => w q*((1-ψ q)*(m q*(s q-m q)))) =
    sum n (fun q => w q*(m q*(s q-m q))) +
    sum n (fun q => w q*ψ q*(m q*(s q-m q))) :=
  finite_two_mixed n w ψ (fun q => m q*(s q-m q))

end AH1.Ledger
