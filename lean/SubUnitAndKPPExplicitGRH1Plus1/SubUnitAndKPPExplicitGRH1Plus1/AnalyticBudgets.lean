import SubUnitAndKPPExplicitGRH1Plus1.ArcAssembly

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The continuum majorant for 1/sqrt(2-x) after clearing its positive denominator. -/
theorem gamma_chord (x : R) (hx : 0 ≤ x) (h1 : x ≤ 1) :
    1 ≤ ((5+2*x)/7)^2*(2-x) := by
  have h := OrderedRing.mul_nonneg (by grind only : 0 ≤ 1-x)
    (by have := OrderedRing.sq_nonneg (a := x); grind only : 0 ≤ 1+16*x+4*x^2)
  grind only

/-- Uniform ellipse from the transform's quadratic loss in sin²(theta). -/
theorem gamma_ellipse (s t : R) (hs : 0 ≤ s) (h1 : s ≤ 1) (ht : 0 ≤ t)
    (tilt : t ≤ 1-s/15) : t^4 ≤ 1-s+(7/8:R)^2*s := by
  have h := square_mono ht tilt
  have hh := square_mono (OrderedRing.sq_nonneg (a := t)) h
  have ps := OrderedRing.sq_nonneg (a := s)
  have v := OrderedRing.mul_nonneg hs (by grind only : 0 ≤ 1-s)
  have k := OrderedRing.mul_nonneg v (by grind only : 0 ≤ 1291-59*s+s^2)
  grind only

/-- Count the proper prime powers up to an integer cutoff by covering the set
with squares and bounded higher powers. The three cutoffs may be exact
integer roots or any outward integer bounds satisfying the inequalities. -/
theorem number_of_proper_powers (n s c ell : Nat)
    (hs : n < (s+1)^2) (hc : n < (c+1)^3) (he : n < 2^(ell+1)) :
    (List.range (n+1)).countP proper ≤ s + ell*c := by
  classical
  let squares := (List.range s).map (fun i => (i+1)^2)
  let higher := (List.range ell).flatMap (fun j => (List.range c).map (fun i => (i+1)^(j+1)))
  have sub : (List.range (n+1)).filter proper ⊆ squares++higher := by
    intro u hu
    obtain ⟨hi, hp⟩ := List.mem_filter.mp hu
    have hu' := List.mem_range.mp hi
    have power : ProperPower u := by simpa [proper] using hp
    obtain ⟨p,k,prime,hk,rfl⟩ := power
    have hp2 := prime.1
    have hp' : p-1+1 = p := by omega
    by_cases two : k = 2
    · subst k
      have root : p ≤ s := by
        by_cases hh : s+1 ≤ p
        · have := Nat.pow_le_pow_left hh 2; omega
        · omega
      exact List.mem_append_left _ (List.mem_map.mpr
        ⟨p-1, List.mem_range.mpr (by omega), by rw [hp']⟩)
    · have cube : p^3 ≤ p^k := Nat.pow_le_pow_right (by omega) (by omega)
      have base : p ≤ c := by
        by_cases hh : c+1 ≤ p
        · have := Nat.pow_le_pow_left hh 3; omega
        · omega
      have hk' : k ≤ ell := by
        by_cases hh : ell+1 ≤ k
        · have lo := Nat.pow_le_pow_right (n := 2) (by decide) hh
          have hi := Nat.pow_le_pow_left hp2 k
          omega
        · omega
      apply List.mem_append_right
      exact List.mem_flatMap.mpr ⟨k-1, List.mem_range.mpr (by omega),
        List.mem_map.mpr ⟨p-1, List.mem_range.mpr (by omega), by rw [hp', show k-1+1=k by omega]⟩⟩
  have nd : ((List.range (n+1)).filter proper).Nodup := List.nodup_range.filter proper
  have card := nd.length_le_of_subset sub
  simpa [squares, higher, List.countP_eq_length_filter, List.length_flatMap,
    List.map_const', List.sum_replicate_nat] using card

end SubUnitAndKPPExplicitGRH1Plus1
