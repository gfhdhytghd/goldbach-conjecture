prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Modular

namespace TrackQ
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

/-- A compatible primitive additive phase on the cyclic group of positive order q.
The factorization b*d=q indexes the subgroup of order d without division. -/
structure AdditivePhase (q : Nat) (R : Type) [CommRing R] where
  positive : 0 < q
  e : Int → R
  periodic : ∀ {x y}, Cong q x y → e x = e y
  zero : e 0 = 1
  add : ∀ x y, e (x+y) = e x * e y
  orthogonal : ∀ b d : Nat, b*d = q → ∀ k : Int,
    sum d (fun x => e (b*(x : Int)*k)) = if (d : Int) ∣ k then (d : R) else 0

variable {R : Type} [CommRing R] {q : Nat}

def AdditivePhase.restrict (E : AdditivePhase q R) (b d : Nat) (h : b*d = q) :
    AdditivePhase d R where
  positive := Nat.pos_of_mul_pos_left (h ▸ E.positive : 0 < b*d)
  e x := E.e (b*x)
  periodic := by
    intro x y hxy
    apply E.periodic
    obtain ⟨z,hz⟩ := cong_iff.mp hxy
    apply cong_iff.mpr
    refine ⟨z,?_⟩
    rw [← h, Int.natCast_mul]
    grind
  zero := by simpa only [Int.mul_zero] using E.zero
  add x y := by rw [Int.mul_add, E.add]
  orthogonal c m hcm k := by
    have he := E.orthogonal (b*c) m (by rw [Nat.mul_assoc,hcm,h]) k
    simpa only [Int.natCast_mul, Int.mul_assoc] using he

theorem AdditivePhase.full (E : AdditivePhase q R) (k : Int) :
    sum q (fun x => E.e (x*k)) = if (q : Int) ∣ k then (q : R) else 0 := by
  simpa only [Int.natCast_one, Int.one_mul] using E.orthogonal 1 q (Nat.one_mul _) k

def ramanujan (E : AdditivePhase q R) (k : Int) : R :=
  sum q fun a => if a.Coprime q then E.e (a*k) else 0

/-- Euler's totient, counted on the half-open system of representatives. -/
def phi (q : Nat) : Int := sum q fun a => if a.Coprime q then 1 else 0

/-- The integer in Kluyver's formula. -/
def ramInt (q : Nat) (k : Int) : Int :=
  divisorSum q fun d t => if (d : Int) ∣ k then (d : Int) * moebius t else 0

theorem kluyver_integer (E : AdditivePhase q R) (k : Int) :
    ramanujan E k = (ramInt q k : R) := by
  have hs := sieve_lifts E.positive 1 (fun a => E.e (a*k))
  simp only [Nat.mul_one, Int.natCast_mul] at hs
  unfold ramanujan
  rw [hs, divisor_flip E.positive]
  unfold ramInt divisorSum
  rw [cast_sum]
  apply sum_congr
  intro d _
  by_cases h : 0 < d ∧ d ∣ q
  · simp only [h]
    rw [E.orthogonal _ _ (Nat.div_mul_cancel h.2)]
    by_cases hk : (d : Int) ∣ k <;> simp [hk, muR, Ring.intCast_mul, Ring.intCast_natCast, Ring.intCast_zero] <;> grind
  · simp [h, Ring.intCast_zero]

end TrackQ
