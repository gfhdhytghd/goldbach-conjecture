prelude
import Sub17150PowerSavingShort1Plus1.Envelope
import Sub17150PowerSavingShort1Plus1.Schedule
import Sub17150PowerSavingShort1Plus1.Transfer

namespace Sub17150PowerSavingShort1Plus1

/-- Applying the calculated rate to an analytic block family, with the actual
rational-power floors and the genuine two-prime exception predicate. -/
theorem maskedWindow {θ a : Rat} (ha : 0 < a) (cap : a ≤ 1/128) (windowFits : thetaBoundary+a ≤ θ)
    {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] {x D A : Nat} (hx : 0 < x)
    (blocks : ∀ z, x ≤ z → z < x+rationalFloor x θ →
      ∃ l, 0 < l ∧ l ≤ 2*rationalFloor x θ ∧
        Nonempty (ArcBlock K z l (rationalFloor x (rate a)) D A)) :
    let d := rate a
    let k := θ.den*d.den
    (exceptions x (rationalFloor x θ))^k ≤ (6*(D+A))^k *
      x^(θ.num.toNat*d.den-d.num.toNat*θ.den) := by
  have bounds := schedule ha cap
  have hp : 0 < conductor a := bounds.1
  have hw : 400*(conductor a) ≤ a := bounds.2.1
  unfold thetaBoundary shortBoundary at windowFits
  exact rational_power_window (by unfold rate; grind) (by unfold rate; grind) hx blocks

theorem genuineMissing {n : Nat} :
    missing n ↔ 4 ≤ n ∧ n%2 = 0 ∧ ¬ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=n :=
  missing_iff

/-- A positive rational analytic loss is incorporated before rounding the saving power. -/
theorem maskedWindowWithLoss {θ a ε : Rat} (ha : 0 < a) (cap : a ≤ 1/128)
    (windowFits : thetaBoundary+a ≤ θ) (loss : 0 < ε) (positive : ε < rate a)
    {K : Type} [Lean.Grind.Field K] [LE K] [LT K] [Std.LawfulOrderLT K]
    [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K] {x D A : Nat} (hx : 0 < x)
    (blocks : ∀ z, x ≤ z → z < x+rationalFloor x θ →
      ∃ l, 0 < l ∧ l ≤ 2*rationalFloor x θ ∧
        Nonempty (ArcBlock K z l (rationalFloor x (rate a-ε)) D A)) :
    let d := rate a-ε
    let k := θ.den*d.den
    (exceptions x (rationalFloor x θ))^k ≤ (6*(D+A))^k *
      x^(θ.num.toNat*d.den-d.num.toNat*θ.den) := by
  have hw := (schedule ha cap).2.1
  unfold thetaBoundary shortBoundary at windowFits
  apply rational_power_window (by grind) _ hx blocks
  unfold rate
  grind

end Sub17150PowerSavingShort1Plus1
