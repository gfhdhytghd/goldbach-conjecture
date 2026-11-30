prelude
import ModularGroupAndUndisplacedMoment1Plus1.Centered
import ModularGroupAndUndisplacedMoment1Plus1.Projection

namespace AQ5
open Std Lean.Grind TrackQ Dispersion AH1 AH1.Ledger AH4 AI2 AO5
attribute [local instance] Semiring.natCast Ring.intCast

/-- The b=3 dyadic version of exp(A sqrt(log N) (log log N)^3).
The real and integer log widths are comparable by absolute constants. -/
def cutoff (A N : Nat) : Nat :=
  let k := N.log2.log2
  2^(A*(2^(k/2)*(k+1)^3))

theorem cutoff_gt_one {A : Nat} (hA : 0<A) (N : Nat) : 1 < cutoff A N := by
  unfold cutoff
  have pos : 0 < A*(2^(N.log2.log2/2)*(N.log2.log2+1)^3) := Nat.mul_pos hA (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _)))
  exact Nat.one_lt_pow (by omega) (by decide)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [IsCharP R 0]

/-- The separate margins are pointwise and use the actual singleton trace
and truncated physical mean at the same level. The prices can share a target budget. -/
theorem two_tier_prime_pair {N B : Nat} (big : 6≤N) (he : 2∣N) (hB : 1<B)
    {l : PrimeLog R} {C : TwinProduct R} {x : Target R N}
    (a : Matched x) (rows : List (MeanPacket R)) {cost oc ic ξ oneAllowance : R}
    (physical : PhysicalInput l C x cost)
    (support : ∀ p ∈ rows, p.m^16 ≤ N^5 → 1 < p.l)
    (outerPrice : a.prefixCost ≤ oc)
    (high : -ic ≤ centered N a.inner rows (fun e => 1-low B e))
    (reserve : stripCap l x.W N+cost+(oc+ic) < ξ*mainTerm C x)
    (singleton : -oneAllowance ≤ centered N a.inner rows (fun e => if e=1 then 1 else 0))
    (rest : -(1-ξ)*mainTerm C x+oneAllowance ≤
      centered N a.inner rows (fun e => if 2≤e ∧ e<B then 1 else 0)) :
    ∃ p₁ p₂ : Nat, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁+p₂=N := by
  apply pair_of_centered (low B) a rows big he physical support outerPrice high reserve
  rw [level_one hB]
  grind only

theorem two_tier_all_large (A start : Nat) (hA : 0<A) (l : PrimeLog R) (C : TwinProduct R)
    (x : (N : Nat) → Target R N) (a : (N : Nat) → Matched (x N))
    (rows : Nat → List (MeanPacket R)) (cost oc ic charge : Nat → R) (ξ : R)
    (physical : ∀ N ≥ start, 2∣N → PhysicalInput l C (x N) (cost N))
    (support : ∀ N ≥ start, 2∣N → ∀ p∈rows N, p.m^16 ≤ N^5 → 1<p.l)
    (outerPrice : ∀ N ≥ start, 2∣N → (a N).prefixCost ≤ oc N)
    (high : ∀ N ≥ start, 2∣N → -ic N ≤ centered N (a N).inner (rows N) (fun e => 1-low (cutoff A N) e))
    (reserve : ∀ N ≥ start, 2∣N → stripCap l (x N).W N+cost N+(oc N+ic N) < ξ*mainTerm C (x N))
    (singleton : ∀ N ≥ start, 2∣N → -charge N ≤ centered N (a N).inner (rows N)
      (fun e => if e=1 then 1 else 0))
    (rest : ∀ N ≥ start, 2∣N → -(1-ξ)*mainTerm C (x N)+charge N ≤ centered N (a N).inner
      (rows N) (fun e => if 2≤e ∧ e<cutoff A N then 1 else 0)) :
    ∃ threshold, ∀ N ≥ threshold, 2∣N →
      ∃ p₁ p₂ : Nat, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁+p₂=N := by
  refine ⟨max 6 start,fun N h he => ?_⟩
  have hs : start≤N := by omega
  exact two_tier_prime_pair (by omega) he (cutoff_gt_one hA N) (a N) (rows N)
    (physical N hs he) (support N hs he) (outerPrice N hs he) (high N hs he)
    (reserve N hs he) (singleton N hs he) (rest N hs he)

end AQ5
