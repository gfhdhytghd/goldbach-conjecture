prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Levels
import ModularGroupAndUndisplacedMoment1Plus1.Input.Ledger

namespace AH1
open Std Lean.Grind TrackQ Dispersion Ledger
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [IsCharP R 0]

/-- The effective cost covers all eleven signed common rows in the physical ledger. -/
structure PhysicalInput {N : Nat} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N)
    (cost : R) : Prop where
  norm : normal d.profile N ≠ 0
  weights : ∀ a ≤ N, 0 ≤ d.w a ∧ d.w a ≤ d.W
  matching : Matching l d
  commonBound : -cost ≤ (common l C d).total

/-- For a corner test, residual = low + corner. For the cancelled-tail test,
residual = low. The local identity specifies the exact omitted sum. -/
theorem pair_of_signed_split {N : Nat} {l : PrimeLog R} {C : TwinProduct R} {d : Target R N}
    {cost residual omitted allowance κ : R}
    (hn : 6 ≤ N) (even : 2 ∣ N) (input : PhysicalInput l C d cost)
    (partition : highFast d + narrowRidge d = omitted + residual)
    (bound : -allowance ≤ omitted) (ridge : -(1-κ)*mainTerm C d ≤ residual)
    (surplus : stripCap l d.W N + cost + allowance < κ*mainTerm C d) : ∃ p₁ p₂, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁+p₂=N := by
  have ledger := physical_ledger l C d input.norm input.matching
  have commonBound := input.commonBound
  obtain ⟨p,q,hp,hq,eqn⟩ := vonMangoldt_to_true_primes_1plus1 l d.w d.W hn even
    input.weights (by grind only : stripCap l d.W N < representation l d.w N)
  exact ⟨p,q,hp,hq,eqn⟩

end AH1
