import SiegelZeroGoldbach1Plus1.Congruences

namespace SiegelZeroGoldbach1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

private def oneLarge (t : TwoPart) (three : Bool) (p : Nat) (hp : Prime p) (large : 5 ≤ p) :
    Conductor where
  two := t
  hasThree := three
  largePrimes := [p]
  prime := by simpa using hp
  large := by simpa using large
  separate := by simp

def cond28 := oneLarge .four false 7 (by decide) (by decide)
def cond20 := oneLarge .four false 5 (by decide) (by decide)
def cond21 := oneLarge .one true 7 (by decide) (by decide)
def cond15 := oneLarge .one true 5 (by decide) (by decide)

theorem counterexample_at_two :
    cond28.modulus = 28 ∧ cancellationCongruences cond28 .even 14 ∧
    cond20.modulus = 20 ∧ cond20.star ∣ 10 ∧ smallPhase cond20 .odd 10 = .plus := by
  unfold cancellationCongruences
  decide

theorem counterexample_at_three :
    cond21.modulus = 21 ∧ cancellationCongruences cond21 .even 14 ∧
    cond15.modulus = 15 ∧ cond15.star ∣ 10 ∧ smallPhase cond15 .odd 10 = .plus := by
  unfold cancellationCongruences
  decide

set_option exponentiation.threshold 320 in
theorem even_counterexample_in_window :
    InWindow cond28 200 300 (28^200 + 14) ∧ cancellationCongruences cond28 .even (28^200 + 14) := by
  unfold InWindow cancellationCongruences
  decide

private def chi4 (n : Nat) : Int :=
  if n%2 = 0 then 0 else if n%4 = 1 then 1 else -1

private def chi7 (n : Nat) : Int :=
  if n%7 = 0 then 0 else if n%7 = 1 ∨ n%7 = 2 ∨ n%7 = 4 then 1 else -1

private def chi5 (n : Nat) : Int :=
  if n%5 = 0 then 0 else if n%5 = 1 ∨ n%5 = 4 then 1 else -1

private def residueSums (q n : Nat) (chi : Nat → Int) : Int × Nat :=
  let a := List.range q
  let reflect := fun i => (n%q + q-i)%q
  ((a.map (fun i => chi i * chi (reflect i))).sum,
    a.countP (fun i => decide (Nat.Coprime i q ∧ Nat.Coprime (reflect i) q)))

/-- Direct sums over all residues, independent of the normalized-product implementation. -/
theorem direct_character_counterexamples :
    let c28 := fun n => chi4 n * chi7 n
    let c20 := fun n => chi4 n * chi5 n
    c28 27 = 1 ∧ residueSums 28 14 c28 = (-12,12) ∧
    c20 19 = -1 ∧ residueSums 20 10 c20 = (8,8) := by decide

end SiegelZeroGoldbach1Plus1
