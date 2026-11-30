import SubFiveSeventhsEffective1Plus1.Localization
import SubFiveSeventhsEffective1Plus1.Rectangle
import SubFiveSeventhsEffective1Plus1.Overlap
import SubFiveSeventhsEffective1Plus1.Orbit

namespace SubFiveSeventhsEffective1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

/-- Translate an effective gap in conductor units into the log-block units
used in the real-zero test. The analytic lower bound is an explicit premise. -/
theorem real_gap_test {c delta : Rat} (cmax : c≤51/100) (nonneg : 0≤delta)
    (source : 3/1000 ≤ c*delta) : 1/170≤delta := by
  have h := Rat.mul_le_mul_of_nonneg_right cmax nonneg
  grind only

theorem no_close_parameters : (10/3 : Rat)*(3/10)=1 ∧
    (3/10 : Rat)<5/12 ∧ 1-(3/10 : Rat)=7/10 := by decide +kernel

set_option exponentiation.threshold 1000 in
/-- Integer-power form for the genuine exceptional set, with separate
ordinary and attenuated analytic energy providers. -/
theorem global_713_1000 {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {A B D start Z : Nat}
    (blocks : ∀ k, start ≤ k → ClassEvidence R (block (2^k)))
    (discard : ∀ k h, (blocks k h).discards*(scale 1000 k)^287 ≤ D*2^k)
    (normal : ∀ k h, (blocks k h).normalEnergy.budget*(((scale 1000 k)^287 : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).normal.height^2)
    (attenuated : ∀ k h, (blocks k h).attenuatedEnergy.budget*(((scale 1000 k)^287 : Nat) : R) ≤
      ((B*2^k : Nat) : R)*(blocks k h).attenuated.height^2)
    (hz : 4 ≤ Z) :
    (E Z)^1000 ≤ (1000*(A+B+D+(2^start)^287)*2^1000*2^713)^1000 * Z^713 :=
  global_from_analytic_inputs (s := 287) (d := 1000) (by decide) blocks discard normal attenuated hz

/-- With the uniform real-gap input all blocks use the constant-height class. -/
theorem global_7_10 {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] {A D start Z : Nat}
    (blocks : ∀ k, start ≤ k → ArcData R (block (2^k)))
    (energy : ∀ k h, TierEnergy (blocks k h))
    (discard : ∀ k h, (block (2^k)).countP (blocks k h).bad*(scale 10 k)^3 ≤ D*2^k)
    (normal : ∀ k h, (energy k h).budget*(((scale 10 k)^3 : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).height^2)
    (hz : 4 ≤ Z) :
    (E Z)^10 ≤ (10*(A+D+(2^start)^3)*2^10*2^7)^10 * Z^7 := by
  apply from_eventual_blocks (s := 3) (d := 10) (C := A+D) (by decide) _ hz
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

/-- An integer lower scale for the periods in the uniform-gap window.
The factor D absorbs the fixed small-conductor lcm in the analytic argument. -/
def gapPeriod (X D : Nat) := max 1 ((scale 10 X.log2)^3/D)

theorem period_total {X H J : Nat} (jpos : 0<J) (periods : List Nat)
    (large : ∀ q∈periods, J≤q) :
    (periods.map (hits X H)).sum ≤ periods.length*(H/J+1) := by
  induction periods with
  | nil => simp
  | cons q qs ih =>
    have hq := large q (by simp)
    have part := hits_le X H (Nat.lt_of_lt_of_le jpos hq)
    have divs := Nat.div_le_div_left (a := H) hq jpos
    have rest := ih (fun a ha => large a (by simp [ha]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

/-- A power-scale form of the local uniform-gap theorem, for any rational
Fourier exponent alpha/beta exceeding 7/12. -/
theorem uniform_gap_window_rates {R : Type} [Field R] [LE R] [LT R]
    [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]
    {X H K D alpha beta : Nat} (_den : 0<beta) (_epsilon : 7*beta<12*alpha)
    (a : ArcData R (window X H)) (e : TierEnergy a) (periods : List Nat)
    (cover : ∀ n∈window X H, a.bad n → ∃ q∈periods, q ∣ n)
    (large : ∀ q∈periods, gapPeriod X D≤q)
    (fourier : e.budget ≤ (((K*upperScale X alpha beta : Nat) : R))*a.height^2) :
    localE X H ≤ K*upperScale X alpha beta + periods.length*(H/gapPeriod X D+1) := by
  have first := uniform_gap_window a e periods cover fourier
  have pos : 0 < gapPeriod X D := Nat.lt_of_lt_of_le (by decide : 0<1) (Nat.le_max_left ..)
  exact Nat.le_trans first (Nat.add_le_add_left (period_total pos periods large) _)

end SubFiveSeventhsEffective1Plus1
