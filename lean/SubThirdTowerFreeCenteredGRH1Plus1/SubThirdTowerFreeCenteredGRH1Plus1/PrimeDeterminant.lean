import SubThirdTowerFreeCenteredGRH1Plus1.Determinant
import SubThirdTowerFreeCenteredGRH1Plus1.Primes
import SubThirdTowerFreeCenteredGRH1Plus1.Blocks

namespace SubThird.PrimeDeterminant

open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Both atoms must be interior evaluation points with positive weight.
For a closed arithmetic window take a strictly larger profile domain. -/
def PairAt (N : Nat) (keep : Nat → Prop) (p : Nat) : Prop :=
  Nat.Prime p ∧ ∃ q, Nat.Prime q ∧ p+q=N ∧ p≠q ∧ keep p ∧ keep q

open Classical in
noncomputable def primeMass (N : Nat) (keep : Nat → Prop) (weight : Nat→R) : List Nat → R
  | [] => 0
  | p::ps => (if PairAt N keep p then weight p else 0) + primeMass N keep weight ps

/-- Each retained interior atom has positive weight in the ground profile. -/
theorem mass_criterion (N : Nat) (keep : Nat → Prop) (weight : Nat→R)
    (positive : ∀ p, PairAt N keep p → 0<weight p) (xs : List Nat) :
    0≤primeMass N keep weight xs ∧
    (primeMass N keep weight xs=0 ↔ ∀ p ∈ xs, ¬PairAt N keep p) := by
  induction xs with
  | nil => simp [primeMass]
  | cons p ps ih =>
    by_cases hp : PairAt N keep p
    · rw [primeMass, ite_eq_left hp]
      have h1 := positive p hp
      have h2 := ih.1
      constructor
      · grind only
      · constructor
        · intro hz
          exfalso
          grind only
        · intro empty
          exact False.elim (empty p (by simp) hp)
    · rw [primeMass, ite_eq_right hp,
        show (0:R)+primeMass N keep weight ps=primeMass N keep weight ps by grind only]
      refine ⟨ih.1,?_,?_⟩
      · intro zero r mem
        rcases List.mem_cons.mp mem with eq | tail
        · exact eq ▸ hp
        · exact ih.2.mp zero r tail
      · intro empty
        exact ih.2.mpr fun r tail => empty r (List.mem_cons_of_mem _ tail)

/-- The prime-only determinant criterion. The two Rayleigh inequalities
refer to the *computed arithmetic ground mass*. Positivity, distinctness,
primality and both window constraints enter through the finite sum. -/
theorem segment_iff_primes (N : Nat) (keep : Nat → Prop) (weight : Nat→R)
    (positive : ∀ p, PairAt N keep p → 0<weight p)
    {a t gap normB : R} (ha : 0<a) (cap : t≤a) (gapPositive : 0<gap)
    (eigen : Nat→R) (upper : ∀ j, eigen j≤t)
    (attained : t=a → ∃ j, eigen j=a)
    (isZero : R→Prop) (productZeros : ∀ z, isZero z ↔ ∃ j, z*eigen j=1)
    (below : gap*primeMass N keep weight (List.range (N+1)) ≤ (gap+normB)*(a-t))
    (above : a-t≤primeMass N keep weight (List.range (N+1))) :
    (∀ z, 0≤z → z*a≤1 → ¬isZero z) ↔ ∃ p, PairAt N keep p := by
  apply Fredholm.atom_segment ha cap eigen upper attained isZero productZeros
  obtain ⟨nonneg,zero⟩ := mass_criterion N keep weight positive (List.range (N+1))
  rw [Fredholm.ground_equality cap gapPositive nonneg below above, zero]
  constructor
  · rintro empty ⟨p,pair⟩
    obtain ⟨q,_,eq,_⟩ := pair.2
    exact empty p (List.mem_range.mpr (by omega)) pair
  · intro empty p _ pair
    exact empty ⟨p,pair⟩

end SubThird.PrimeDeterminant
