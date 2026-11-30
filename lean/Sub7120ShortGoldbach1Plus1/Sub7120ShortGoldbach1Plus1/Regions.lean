import Std
import Init.Grind.Ordered.Field

namespace Sub7120ShortGoldbach1Plus1.Regions
open Std Lean.Grind

/-- r is the modulus exponent, a the square-root window exponent. -/
theorem conductor_height (a r : Rat) (hr : r ≤ a) :
    r + (1 - a - r) = 1-a ∧ 2*r + (1-a-r) ≤ 1 := by grind

theorem density_log_budget {K B c d : Rat} (hK : 0 ≤ K) (hc : c ≤ 2)
    (hd : 2*(5*K+15+2*B) ≤ d) :
    (5/2)*K*c + 14 ≤ d/2-2*B-1 := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hc hK
  grind

/-- The expressions are the three nontrivial cases of the hybrid value count,
with positive denominators cleared. Case A uses the prime-factor log saving. -/
def powerTests (k u a : Rat) : Prop :=
  1-u ≤ 2*k*a ∧ 1-a ≤ 2*k*u ∧ (2*k-1)*u ≤ 1+2*(k-1)*a

private theorem large_power {k u a : Rat} (hk : 1 ≤ k) (_ha : 0 ≤ a)
    (hu : 0 < u) (hl : 1 ≤ (k+1)*u) (hh : k*u ≤ 1)
    (_hka : 1 ≤ 2*k*a) (hua : u ≤ 2*a) : powerTests k u a := by
  have h₁ := OrderedRing.mul_nonneg (show 0 ≤ k-1 by grind) (show 0 ≤ u by grind)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hua (show 0 ≤ k-1 by grind)
  unfold powerTests
  grind

/-- Taking k=floor(1/u) always satisfies the two reciprocal inequalities. -/
theorem one_tenth {k : Nat} {u : Rat} (hu : 0 < u) (cap : u ≤ 9/85)
    (lo : 1 < ((k:Rat)+1)*u) (hi : (k:Rat)*u ≤ 1) :
    powerTests k u (1/20) := by
  have hk : 9 ≤ k := by
    apply Classical.byContradiction
    intro h
    have hn : (k:Rat) ≤ 8 := Rat.natCast_le_natCast.mpr (show k ≤ 8 by omega)
    have := OrderedRing.mul_le_mul_of_nonneg_right hn (show 0 ≤ u by grind)
    grind
  by_cases e : k=9
  · subst k; unfold powerTests; grind
  · have hk' : 10 ≤ k := by omega
    have hq : (10:Rat) ≤ (k:Rat) := Rat.natCast_le_natCast.mpr (show 10 ≤ k by omega)
    have mult := OrderedRing.mul_le_mul_of_nonneg_right hq (show 0 ≤ u by grind)
    exact large_power (by grind) (by decide +kernel) hu (by grind) hi (by grind) (by grind)

theorem two_twentyfirsts {k : Nat} {u : Rat} (hu : 0 < u) (cap : u ≤ 13/133)
    (lo : 1 < ((k:Rat)+1)*u) (hi : (k:Rat)*u ≤ 1) :
    powerTests k u (1/21) := by
  have hk : 10 ≤ k := by
    apply Classical.byContradiction
    intro h
    have hn : (k:Rat) ≤ 9 := Rat.natCast_le_natCast.mpr (show k ≤ 9 by omega)
    have := OrderedRing.mul_le_mul_of_nonneg_right hn (show 0 ≤ u by grind)
    grind
  by_cases e : k=10
  · subst k; unfold powerTests; grind
  · have hk' : 11 ≤ k := by omega
    have hq : (11:Rat) ≤ (k:Rat) := Rat.natCast_le_natCast.mpr (show 11 ≤ k by omega)
    have mult := OrderedRing.mul_le_mul_of_nonneg_right hq (show 0 ≤ u by grind)
    exact large_power (by grind) (by decide +kernel) hu (by grind) hi (by grind) (by grind)

theorem one_eleventh {k : Nat} {u : Rat} (hu : 0 < u) (cap : u ≤ 20/209)
    (lo : 1 < ((k:Rat)+1)*u) (hi : (k:Rat)*u ≤ 1) :
    powerTests k u (1/22) := by
  have hk : 10 ≤ k := by
    apply Classical.byContradiction
    intro h
    have hn : (k:Rat) ≤ 9 := Rat.natCast_le_natCast.mpr (show k ≤ 9 by omega)
    have := OrderedRing.mul_le_mul_of_nonneg_right hn (show 0 ≤ u by grind)
    grind
  by_cases e : k=10
  · subst k; unfold powerTests; grind
  · have hk' : 11 ≤ k := by omega
    have hq : (11:Rat) ≤ (k:Rat) := Rat.natCast_le_natCast.mpr (show 11 ≤ k by omega)
    have mult := OrderedRing.mul_le_mul_of_nonneg_right hq (show 0 ≤ u by grind)
    exact large_power (by grind) (by decide +kernel) hu (by grind) hi (by grind) (by grind)

/-- All three terms from the single-polynomial theorem after summing over
characters. v and w are unnormalized levels, m is the first length exponent. -/
theorem guth_maynard_box {a r m v w : Rat} (ha : 1/22 ≤ a) (hb : a ≤ 1/18)
    (hq : r ≤ a) (hm : m ≤ 3/4+1/2000)
    (hv : 9/16-1/2000 ≤ v) (hw : w ≤ 7/40+1/2000) :
    r+2*m-2*v + 2*(v+w) ≤ 2-1/100 ∧
    r+(18/5)*m-4*v + 2*(v+w) ≤ 2-1/100 ∧
    1-a+(12/5)*m-4*v + 2*(v+w) ≤ 2-1/100 := by grind

/-- With balanced factors at level N^(3/4), none of the three elementary
cardinality budgets gives a strict power saving, for any positive total degree. -/
theorem balanced_obstruction {j : Nat} (hj : 1 ≤ j) {a r : Rat}
    (ha : a ≤ 1/18) (hr : 0 ≤ r) :
    (1/2 : Rat) ≤ max (1-a-(j:Rat)/4) ((j:Rat)/4) ∧
    (1/2 : Rat) ≤ max (max (r+(j:Rat)/4) (r+3*(j:Rat)/10)) (1-a-3*(j:Rat)/10) := by
  by_cases e : j=1
  · subst j; grind
  · have hj' : 2 ≤ j := by omega
    have hq : (2:Rat) ≤ (j:Rat) := Rat.natCast_le_natCast.mpr (show 2 ≤ j by omega)
    grind

theorem threshold_products :
    ((21/40:Rat)/9 = 7/120) ∧ ((13/25:Rat)/9 = 13/225) ∧
    ((21/40:Rat)/10 = 21/400) ∧ ((13/25:Rat)/10 = 13/250) ∧
    ((21/40:Rat)*(2/21) = 1/20) ∧ ((13/25:Rat)*(2/21) = 26/525) ∧
    ((21/40:Rat)/11 = 21/440) ∧ ((13/25:Rat)/11 = 13/275) ∧
    ((21/40:Rat)/20 = 21/800) ∧ ((13/25:Rat)/20 = 13/500) ∧
    ((13/25:Rat)*(2/43) = 26/1075) := by decide +kernel

end Sub7120ShortGoldbach1Plus1.Regions
