import SiegelZeroGoldbach1Plus1.LocalFactors
import SiegelZeroGoldbach1Plus1.Pointwise

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def TwoPart.phi : TwoPart → Nat
  | .one => 1 | .four => 2 | .eight => 4

/-- Written solely in terms of divisibility, a parity bit and a residue modulo two. -/
def cancellationCongruences (c : Conductor) (s : Parity) (n : Nat) : Prop :=
  c.star ∣ n ∧ c.two.phi ∣ n ∧
    ((if s = .odd then 1 else 0) + (if c.hasThree = true ∧ ¬3 ∣ n then 1 else 0) +
      n/c.two.phi) % 2 = 1

theorem cancellation_iff_congruences (c : Conductor) (s : Parity) (n : Nat) (he : n%2 = 0) :
    cancellationLocus c s n ↔ cancellationCongruences c s n := by
  unfold cancellationLocus cancellationCongruences
  apply and_congr_right
  intro _
  cases s <;> cases ht : c.two <;> by_cases h3 : c.hasThree = true ∧ ¬3 ∣ n <;>
    by_cases h4 : 4 ∣ n <;> by_cases h8 : 8 ∣ n <;>
    simp [smallPhase, h3, ht, twoPhase, TwoPart.phi, h4, h8, Phase.flip] <;> omega


variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem complete_signed_series (c : Conductor) (s : Parity) (n : Nat) (he : n%2 = 0) :
    (1 + ramanujanProduct R c s n = 0 ↔ cancellationCongruences c s n) ∧
    ((2/3:R) ≤ 1 + ramanujanProduct R c s n ↔ ¬cancellationCongruences c s n) := by
  rw [ramanujan_product_eq_ratio c s n he, ← cancellation_iff_congruences c s n he]
  exact signed_classification c s n

theorem prime_pair_outside_congruences {c : Conductor} {s : Parity} {w : PrimeLogWeight R}
    {S epsilon : Nat → R} (hq : 2 ≤ c.modulus)
    (approx : HeathBrownSiegelApproximation c s 200 300 w S epsilon)
    (accurate : ∀ n, InWindow c 200 300 n → epsilon n ≤ 1/6) (n : Nat)
    (window : InWindow c 200 300 n) (safe : ¬ cancellationCongruences c s n) :
    ∃ p q, Prime p ∧ Prime q ∧ n = p + q :=
  goldbach_in_siegel_window hq approx accurate n window
    (fun bad => safe ((cancellation_iff_congruences c s n window.2.1).mp bad))

end SiegelZeroGoldbach1Plus1
