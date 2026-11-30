import Sub723EffectiveGoldbach1Plus1.Localization
import Sub723EffectiveGoldbach1Plus1.Rectangle
import Sub723EffectiveGoldbach1Plus1.Overlap
import Sub723EffectiveGoldbach1Plus1.Gram

namespace Sub723EffectiveGoldbach1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

/-- Translate an effective gap in conductor units into the log-block units
used in the real-zero test. The analytic lower bound is an explicit premise. -/
theorem real_gap_test {c delta : Rat} (cmax : c≤1/2) (nonneg : 0≤delta)
    (source : 3/1000 ≤ c*delta) : 3/500≤delta := by
  have h := Rat.mul_le_mul_of_nonneg_right cmax nonneg
  grind only

theorem no_close_parameters : Detectors.M*(25/87 : Rat)=1 ∧
    (25/87 : Rat)<5/12 ∧ (62/87 : Rat)<18/25 ∧ 1-(25/87 : Rat)=62/87 := by
  decide +kernel

set_option exponentiation.threshold 18000 in
/-- Integer-power form for the genuine exceptional set, with separate
ordinary and attenuated analytic energy providers. -/
theorem global_13001_18000 {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {A B D start Z : Nat}
    (blocks : ∀ k, start ≤ k → ClassEvidence R (block (2^k)))
    (discard : ∀ k h, (blocks k h).discards*(scale 18000 k)^4999 ≤ D*2^k)
    (normal : ∀ k h, (blocks k h).normalEnergy.budget*(((scale 18000 k)^4999 : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).normal.height^2)
    (attenuated : ∀ k h, (blocks k h).attenuatedEnergy.budget*(((scale 18000 k)^4999 : Nat) : R) ≤
      ((B*2^k : Nat) : R)*(blocks k h).attenuated.height^2)
    (hz : 4 ≤ Z) :
    (E Z)^18000 ≤ (18000*(A+B+D+(2^start)^4999)*2^18000*2^13001)^18000 * Z^13001 :=
  global_from_analytic_inputs (s := 4999) (d := 18000) (by decide) blocks discard normal attenuated hz

/-- With the uniform real-gap input all blocks use the constant-height class. -/
theorem global_62_87 {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {A D start Z : Nat}
    (blocks : ∀ k, start ≤ k → ArcData R (block (2^k)))
    (energy : ∀ k h, TierEnergy (blocks k h))
    (discard : ∀ k h, (block (2^k)).countP (blocks k h).bad*(scale 87 k)^25 ≤ D*2^k)
    (normal : ∀ k h, (energy k h).budget*(((scale 87 k)^25 : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).height^2)
    (hz : 4 ≤ Z) :
    (E Z)^87 ≤ (87*(A+D+(2^start)^25)*2^87*2^62)^87 * Z^62 := by
  apply from_eventual_blocks (s := 25) (d := 87) (C := A+D) (by decide) _ hz
  intro k h
  simpa only [Nat.add_mul] using (blocks k h).tier_count (energy k h) (discard k h) (normal k h)

/-- Exact localized version of the single-height reduction. The analytic
Fourier cost is K and every discarded progression is counted in the actual window. -/
theorem uniform_gap_window {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {X H K : Nat} (a : ArcData R (window X H))
    (t : TierEnergy a) (periods : List Nat)
    (cover : ∀ n ∈ window X H, a.bad n → ∃ q ∈ periods, q ∣ n)
    (budget : t.budget ≤ (K : R)*a.height^2) :
    localE X H ≤ K+(periods.map (hits X H)).sum := by
  have disc := progression_budget periods a.bad cover
  have fit : t.budget*((1 : Nat) : R) ≤ (K : R)*a.height^2 := by
    simpa only [Semiring.natCast_one,Semiring.mul_one] using budget
  simpa only [localE,Nat.mul_one] using a.tier_count (s := 1) t
    (by simpa only [Nat.mul_one] using disc) fit

end Sub723EffectiveGoldbach1Plus1
