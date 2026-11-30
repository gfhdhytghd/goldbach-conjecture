import SqrtLogGamma0UncondMoment1Plus1.Energy

namespace AP5
open Std Lean.Grind TrackQ Dispersion AH1 AH1.Ledger AH4 AI2 AO5
attribute [local instance] Semiring.natCast Ring.intCast

/-- Squared high-price ratio, including an arbitrary logarithmic power
and fixed constant. The argument works for every log-log power b. -/
theorem log_reserve (a c b d K : Nat) (margin : 2*c < a) :
    ∃ start, ∀ n ≥ start, 2^K*n.log2^d*(2^(c*Scale.weight b n))^2 ≤ Scale.cutoff a b n := by
  obtain ⟨start,h⟩ := Scale.beats_polylog 1 b d K (by decide)
  refine ⟨start,fun n hn => ?_⟩
  have left := Nat.mul_le_mul_right ((2^(c*Scale.weight b n))^2) (h n hn)
  apply Nat.le_trans left
  unfold Scale.cutoff
  simp only [Nat.one_mul, ← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have step := Nat.mul_le_mul_right (Scale.weight b n) (show 2*c+1 ≤ a by omega)
  grind only

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [IsCharP R 0]

/-- Actual true-level selectors and physical stripping on all large even
targets at the dyadic square-root-logarithmic cutoff. The archimedean
estimates supply the signed bounds and the strict reserve. -/
theorem prime_pairs (A b start : Nat) (l : PrimeLog R) (C : TwinProduct R)
    (x : (N : Nat) → Target R N) (a : (N : Nat) → Matched (x N))
    (rows : Nat → List (MeanPacket R)) (cost oc ic : Nat → R) (ξ : R)
    (physical : ∀ N ≥ start, 2 ∣ N → PhysicalInput l C (x N) (cost N))
    (support : ∀ N ≥ start, 2 ∣ N → ∀ p ∈ rows N, p.m^16 ≤ N^5 → 1 < p.l)
    (outer : ∀ N ≥ start, 2 ∣ N → (a N).prefixCost ≤ oc N)
    (high : ∀ N ≥ start, 2 ∣ N → -ic N ≤ centered N (a N).inner (rows N)
      (fun e => 1-low (Scale.cutoff A b N) e))
    (reserve : ∀ N ≥ start, 2 ∣ N →
      stripCap l (x N).W N + cost N + (oc N+ic N) < ξ*mainTerm C (x N))
    (margin : ∀ N ≥ start, 2 ∣ N → -(1-ξ)*mainTerm C (x N) ≤
      centered N (a N).inner (rows N) (low (Scale.cutoff A b N))) :
    ∃ threshold, ∀ N ≥ threshold, 2 ∣ N →
      ∃ p₁ p₂ : Nat, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ p₁+p₂=N := by
  refine ⟨max 6 start,fun N hn he => ?_⟩
  have hs : start ≤ N := by omega
  exact pair_of_centered (low (Scale.cutoff A b N)) (a N) (rows N) (by omega) he
    (physical N hs he) (support N hs he) (outer N hs he) (high N hs he)
    (reserve N hs he) (margin N hs he)

end AP5
