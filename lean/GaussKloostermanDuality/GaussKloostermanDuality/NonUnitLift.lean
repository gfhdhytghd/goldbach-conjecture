import GaussKloostermanDuality.Fourier

namespace TrackQ
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

/-- The original unit fiber. Its congruence is b*a = -h (mod r). -/
def unitLift {g r} (E : AdditivePhase (g*r) R) (b h L : Int) : R :=
  sum (g*r) fun a => if UnitAt (g*r) a ∧ Cong r (b*a) (-h) then E.e (a*(-L)) else 0

/-- Equivalent lift condition in the original inverse notation. -/
theorem unitLift_residues {g r} (E : AdditivePhase (g*r) R) (b h L : Int) (hb : UnitAt r b) :
    unitLift E b h L = sum (g*r) (fun a =>
      if UnitAt (g*r) a ∧ Cong r a (-h * inverse r b) then E.e (a*(-L)) else 0) := by
  apply sum_congr
  intro a _
  simp only [solve_unit hb,Int.mul_comm (inverse r b) (-h)]

/-- M5. The modulus r may be one, and L may have either sign. -/
theorem non_unit_lift {g r} (E : AdditivePhase (g*r) R) (b h L : Int)
    (hb : UnitAt r b) (hh : UnitAt r h) :
    unitLift E b h L = divisorSum g (fun d t =>
      if d.Coprime r ∧ (t : Int) ∣ L then
        muR d * (t : R) * (E.restrict g r rfl).e (h*(L/t)*inverse r (d*b)) else 0) := by
  have hg := Nat.pos_of_mul_pos_right E.positive
  have hneg : UnitAt r (-h) := by simpa [UnitAt] using hh
  let f := fun a : Nat => if Cong r (b*a) (-h) then E.e (a*(-L)) else 0
  have hstart : unitLift E b h L = sum (g*r) (fun a => if a.Coprime g then f a else 0) := by
    apply sum_congr
    intro a _
    by_cases he : Cong r (b*a) (-h)
    · have hu := (unitAt_mul.mp ((unitAt_congr he).mpr hneg)).2
      change (if UnitAt (g*r) a ∧ _ then _ else _) = (if UnitAt g a then f a else _)
      simp [unitAt_product,hu,he,f]
    · simp [he,f]
  rw [hstart,sieve_lifts hg]
  apply divisor_congr hg
  intro d t _ _ hdt
  let A := E.restrict d (r*t) (by rw [← hdt]; grind)
  have hcong (x : Nat) : b*(↑(d*x) : Int) = (d*b)*x := by simp only [Int.natCast_mul]; grind
  by_cases hcop : d.Coprime r
  · have hu := unitAt_mul.mpr ⟨show UnitAt r (d : Int) from hcop,hb⟩
    have hf : sum (t*r) (fun x => f (d*x)) =
        sum (r*t) (fun x => if Cong r x (inverse r (d*b)*(-h)) then A.e (x*(-L)) else 0) := by
      rw [Nat.mul_comm t r]
      apply sum_congr
      intro x _
      simp only [f,hcong,solve_unit hu]
      split <;> first | rfl | (change E.e _ = E.e _; congr 1; simp [Int.natCast_mul,Int.mul_assoc])
    rw [hf,phase_fiber]
    by_cases ht : (t : Int) ∣ L
    · have hc : d.Coprime r ∧ (t : Int) ∣ L := ⟨hcop,ht⟩
      rw [ite_eq_left hc]
      simp only [Int.dvd_neg, ht, ite_true, Int.neg_ediv, Int.sub_zero]
      rw [← Semiring.mul_assoc]
      congr 1
      change E.e _ = E.e _
      congr 1
      have he := congrArg (Nat.cast (R := Int)) hdt
      simp only [Int.natCast_mul] at he
      grind
    · simp [ht,Semiring.mul_zero]
  · have hempty (x : Nat) : ¬ Cong r (b*↑(d*x)) (-h) := by
      rw [hcong]
      intro he
      exact hcop (unitAt_mul.mp (unitAt_of_cong_mul hneg he)).1
    have hz (x : Nat) : f (d*x) = 0 := ite_eq_right (hempty x)
    simp [hz,hcop,Semiring.mul_zero]

end TrackQ
