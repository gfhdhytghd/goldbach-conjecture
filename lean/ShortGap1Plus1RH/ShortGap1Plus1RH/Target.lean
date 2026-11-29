import ShortGap1Plus1RH.Moments

namespace ShortGap1Plus1RH

/-- A rational approximation to ψ(n), counting each prime power once.
    primeLog m p tends to log(p). The exponent range includes 1. -/
def psiApprox (m n : Nat) : Rat :=
  sumQ (List.range (n+1)) fun p =>
    if IsPrime p then
      sumQ (List.range n.log2) fun j => if p^(j+1) ≤ n then primeLog m p else 0
    else 0

/-- The standard von Koch arithmetic criterion for RH. This definition makes
    no reference to intervals, Goldbach, second moments, or zero-density bounds. -/
def VonKochRH : Prop :=
  ∃ K : Nat, ∀ n : Nat, 2 ≤ n → ∃ M : Nat, ∀ m : Nat, M ≤ m →
    (psiApprox m n - n)^2 ≤ (K : Rat)^2*n*((n.log2+1 : Nat) : Rat)^4

/-- The exact end-to-end proposition. It is a goal, not a proved declaration.
    The equivalence of the arithmetic criterion to the usual RH is in THEOREMS §9. -/
def RHShortIntervalGoal : Prop :=
  VonKochRH → VerifiedThrough limit → ∀ x : RealPoint, 2 ≤ x.floor →
    ∃ g, Goldbach g ∧ x.upper g ∧ WithinSharpWidth x g

end ShortGap1Plus1RH
