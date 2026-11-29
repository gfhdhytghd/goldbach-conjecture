import TwoZoneZeroDensity1Plus1.Aggregation
import TwoZoneZeroDensity1Plus1.Density

namespace TwoZoneZeroDensity1Plus1
open Std Lean.Grind

set_option exponentiation.threshold 11000

/-- Integer comparisons for the rational exponential enclosures at B = 5275 and 5274. -/
theorem joint_box_certificate :
    10^103*2^24*5275*100000^253*1000 < 5077*271828^253*2339 ∧
    5076*271829^253*2226 < 10^103*2^24*5274*100000^253*1000 := by decide

/-- Weakening an integer-power estimate preserves its multiplicative constant. -/
theorem weaken_power {e K X a b c d : Nat} (hX : 0 < X) (hb : b ≠ 0)
    (original : e^b ≤ K^b*X^a) (order : a*d ≤ c*b) : e^d ≤ K^d*X^c := by
  apply (Nat.pow_le_pow_iff_left hb).mp
  have byPower := Nat.pow_le_pow_left original d
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at byPower
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d b]
  exact Nat.le_trans byPower (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hX order))

/-- Pintz's external ineffective 18/25 bound implies 19/24 even without epsilon. -/
theorem pintz_comparison {K : Nat} (pintz : ∀ X ≥ 4, (E X)^25 ≤ K^25*X^18)
    (X : Nat) (hx : 4 ≤ X) : (E X)^24 ≤ K^24*X^19 :=
  weaken_power (by omega) (by decide) (pintz X hx) (by decide)

/-- Use the published large-X formulation directly. Its threshold absorbs the
finite initial range and controls the ineffective multiplicative constant. -/
theorem pintz_from_threshold {X₀ : Nat} (pintz : ∀ X > X₀, (E X)^25 ≤ X^18)
    (X : Nat) (hx : 4 ≤ X) : (E X)^24 ≤ (X₀+1)^24*X^19 := by
  apply pintz_comparison (K := X₀+1) _ X hx
  intro Y hy
  have u : 1 ≤ (X₀+1)^25 := Nat.pow_pos (by omega)
  by_cases h : X₀ < Y
  · exact Nat.le_trans (pintz Y h) (by simpa using Nat.mul_le_mul_right (Y^18) u)
  · have cnt : E Y ≤ Y := by
      simpa only [E, List.length_range'] using List.countP_le_length (p := exceptional) (l := List.range' 1 Y)
    have small : E Y ≤ X₀+1 := by omega
    have v : 1 ≤ Y^18 := Nat.pow_pos (by omega)
    exact Nat.le_trans (Nat.pow_le_pow_left small 25) (by simpa using Nat.mul_le_mul_left ((X₀+1)^25) v)

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

abbrev certifiedPage (j : Nat) (hj : 2 ≤ j) := pageSchedule j (5275*j) hj (by omega)
abbrev certifiedSiegel (j : Nat) (hj : 2 ≤ j) := siegelSchedule j (5275*j) hj (by omega)

theorem certified_page_family (j : Nat) (hj : 2 ≤ j) (h : AnalyticInputs R (certifiedPage j hj))
    (X : Nat) (hx : 4 ≤ X) :
    (E X)^(4*(5275*j)) ≤ (globalConstant (certifiedPage j hj) h.constant h.start)^(4*(5275*j)) *
      X^(4*(5275*j) - (2*j-3)) := all_cutoffs h X hx

theorem certified_siegel_family (j : Nat) (hj : 2 ≤ j) (h : AnalyticInputs R (certifiedSiegel j hj))
    (X : Nat) (hx : 4 ≤ X) :
    (E X)^(4*(5275*j)) ≤ (globalConstant (certifiedSiegel j hj) h.constant h.start)^(4*(5275*j)) *
      X^(4*(5275*j) - (4*j-3)) := all_cutoffs h X hx

private theorem scheduled_weaken {r : Regime} {p : Schedule r} (h : AnalyticInputs R p)
    {u v : Nat} (order : (p.period-p.saving)*v ≤ u*p.period)
    (X : Nat) (hx : 4 ≤ X) :
    (E X)^v ≤ (globalConstant p h.constant h.start)^v * X^u :=
  weaken_power (Nat.lt_of_lt_of_le (by decide : 0 < 4) hx)
    (Nat.ne_of_gt (Nat.lt_of_le_of_lt (Nat.zero_le _) p.proper)) (all_cutoffs h X hx) order

theorem certified_page_bound (h : AnalyticInputs R (certifiedPage 15827 (by decide)))
    (X : Nat) (hx : 4 ≤ X) :
    (E X)^10551 ≤ (globalConstant (certifiedPage 15827 (by decide)) h.constant h.start)^10551 *
      X^10550 := scheduled_weaken h (by decide) X hx

theorem certified_siegel_bound (h : AnalyticInputs R (certifiedSiegel 3957 (by decide)))
    (X : Nat) (hx : 4 ≤ X) :
    (E X)^5276 ≤ (globalConstant (certifiedSiegel 3957 (by decide)) h.constant h.start)^5276 *
      X^5275 := scheduled_weaken h (by decide) X hx

/-- These wider schedules require new analytic inputs at their stated arc width. -/
abbrev widePage := pageSchedule 82 400 (by decide) (by decide)
abbrev wideSiegel := siegelSchedule 82 400 (by decide) (by decide)

theorem wide_page_transfer (h : AnalyticInputs R widePage) (X : Nat) (hx : 4 ≤ X) :
    (E X)^1600 ≤ (globalConstant widePage h.constant h.start)^1600 * X^1439 :=
  all_cutoffs h X hx

theorem wide_siegel_transfer (h : AnalyticInputs R wideSiegel) (X : Nat) (hx : 4 ≤ X) :
    (E X)^64 ≤ (globalConstant wideSiegel h.constant h.start)^64 * X^51 :=
  weaken_power (by omega) (by decide) (all_cutoffs h X hx) (by decide)

/-- Each finite schedule is strictly inside the projected bulk boundary. -/
abbrev interiorPage (j : Nat) (hj : 1 ≤ j) :=
  pageSchedule (5*j-1) (24*j) (by omega) (by omega)
abbrev interiorSiegel (j : Nat) (hj : 1 ≤ j) :=
  siegelSchedule (5*j-1) (24*j) (by omega) (by omega)

theorem interior_page_transfer (j : Nat) (hj : 1 ≤ j) (h : AnalyticInputs R (interiorPage j hj))
    (X : Nat) (hx : 4 ≤ X) :
    (E X)^(96*j) ≤ (globalConstant (interiorPage j hj) h.constant h.start)^(96*j) *
      X^(86*j+5) := by
  have t := all_cutoffs h X hx
  change (E X)^(4*(24*j)) ≤ _^(4*(24*j)) * X^(4*(24*j) - (2*(5*j-1)-3)) at t
  simpa only [show 4*(24*j) = 96*j by omega, show 96*j-(2*(5*j-1)-3) = 86*j+5 by omega] using t

theorem interior_siegel_transfer (j : Nat) (hj : 1 ≤ j) (h : AnalyticInputs R (interiorSiegel j hj))
    (X : Nat) (hx : 4 ≤ X) :
    (E X)^(96*j) ≤ (globalConstant (interiorSiegel j hj) h.constant h.start)^(96*j) *
      X^(76*j+7) := by
  have t := all_cutoffs h X hx
  change (E X)^(4*(24*j)) ≤ _^(4*(24*j)) * X^(4*(24*j) - (4*(5*j-1)-3)) at t
  simpa only [show 4*(24*j) = 96*j by omega, show 96*j-(4*(5*j-1)-3) = 76*j+7 by omega] using t

end TwoZoneZeroDensity1Plus1
