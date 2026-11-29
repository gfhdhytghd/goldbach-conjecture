import Init.Grind.Ordered.Field
import Std

namespace AB1
open Std Lean.Grind

def vaughanExponent (delta0 : Rat) := 1/4 - delta0/2
def highExponent (delta gamma sigma : Rat) := 1 - delta/2 + 3*gamma/2 + 3*sigma
def lowExponent (delta0 gamma sigma : Rat) := 1 - vaughanExponent delta0/2 + 2*gamma + 3*sigma

theorem balanced_split (delta0 gamma sigma : Rat) :
    highExponent (vaughanExponent delta0-gamma) gamma sigma = lowExponent delta0 gamma sigma := by
  unfold highExponent lowExponent
  grind

theorem fixed_width_optimal (delta0 gamma sigma alternative : Rat) :
    max (highExponent (vaughanExponent delta0-gamma) gamma sigma) (lowExponent delta0 gamma sigma) ≤
      max (highExponent alternative gamma sigma) (lowExponent delta0 gamma sigma) := by
  rw [balanced_split]
  grind

theorem exponent_certificate :
    let delta0 : Rat := 1/32
    let gamma : Rat := 1/256
    let sigma : Rat := 1/256
    let delta := vaughanExponent delta0 - gamma
    delta = 59/256 ∧ 2*(gamma+sigma) < 1/2 ∧
      highExponent delta gamma sigma = 231/256 ∧
      lowExponent delta0 gamma sigma = 231/256 ∧
      1 - (231/256 : Rat) = 25/256 ∧ (25/256 : Rat) > 0 := by decide +kernel

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def TwoSided (value radius : R) := -radius ≤ value ∧ value ≤ radius

/-- At x=N^(1/512), x^9 is the packet and separation cost and x^59 the
square root of the level threshold. C includes the N^epsilon allowance. -/
def HighLevelLargeSieve (N x value C : R) : Prop :=
  TwoSided (value*x^59) (C*N*x^9)

/-- The low levels cost one extra x from the sum of g^(-1/2).
The denominator x^60 is sqrt(N^(15/64)). -/
def ZetaRHMobiusBound (N x value C : R) : Prop :=
  TwoSided (value*x^60) (C*N*x^10)

private theorem power_positive (x : R) (hx : 0 < x) (k : Nat) : 0 < x^k := by
  induction k with
  | zero => simp only [Semiring.pow_zero]; grind
  | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih hx

private theorem cancel_price (N x value C : R) (hx : 0 < x) (root : N = x^512)
    (u v : Nat) (balance : 462+v = 512+u)
    (estimate : TwoSided (value*x^v) (C*N*x^u)) : TwoSided value (C*x^462) := by
  have fact : C*N*x^u = C*x^462*x^v := by
    rw [root,Semiring.mul_assoc,Semiring.mul_assoc,← Semiring.pow_add,← Semiring.pow_add,balance]
  rw [TwoSided,fact,← Ring.neg_mul] at estimate
  exact ⟨(Field.IsOrdered.mul_le_mul_iff_of_pos_right (power_positive x hx v)).mp estimate.1,
    (Field.IsOrdered.mul_le_mul_iff_of_pos_right (power_positive x hx v)).mp estimate.2⟩

theorem low_frequency_saving (N x high low Ch Cl : R) (hx : 0 < x) (root : N = x^512)
    (h : HighLevelLargeSieve N x high Ch) (l : ZetaRHMobiusBound N x low Cl) :
    TwoSided (high+low) ((Ch+Cl)*x^462) := by
  obtain ⟨hl,hu⟩ := cancel_price N x high Ch hx root 9 59 (by decide) h
  obtain ⟨ll,lu⟩ := cancel_price N x low Cl hx root 10 60 (by decide) l
  unfold TwoSided
  rw [Semiring.right_distrib]
  grind

end AB1
