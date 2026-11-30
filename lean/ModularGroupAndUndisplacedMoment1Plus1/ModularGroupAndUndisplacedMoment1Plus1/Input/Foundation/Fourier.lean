prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Lifts

namespace TrackQ
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R] {q : Nat}

/-- The unnormalized finite Fourier transform, with positive exponential. -/
def fourier (E : AdditivePhase q R) (f : Int → R) (s : Int) : R :=
  sum q fun a => f a * E.e (a*s)

theorem fourier_recover (E : AdditivePhase q R) (f : Int → R)
    (hf : ∀ {a b}, Cong q a b → f a = f b) (v : Int) :
    sum q (fun s => E.e (-(s : Int)*v) * fourier E f s) = (q : R) * f v := by
  let j := rep q v
  have hj : j < q := rep_lt E.positive _
  calc
    _ = sum q (fun s => sum q (fun a => f a * E.e ((s : Int)*(a-v)))) := by
      apply sum_congr
      intro s _
      unfold fourier
      rw [← sum_scale]
      apply sum_congr
      intro a _
      have he : E.e ((s : Int)*(a-v)) = E.e (-(s : Int)*v) * E.e ((a : Int)*s) := by
        rw [← E.add]; congr 1; grind
      rw [he]; grind
    _ = _ := sum_swap _ _ _
    _ = sum q (fun a => if a = j then (q : R) * f a else 0) := by
      apply sum_congr
      intro a ha
      rw [sum_scale, E.full]
      have hh : (q : Int) ∣ a-v ↔ a = j := by
        rw [← cong_iff, ← cong_small ha hj]
        change _ = _ ↔ _ = _
        rw [rep_cong E.positive]
      by_cases h : a = j <;> simp [hh, h] <;> grind
    _ = _ := (sum_pick hj _).trans (by rw [hf (rep_cong E.positive v)])

noncomputable def kloosterman (E : AdditivePhase q R) (s T : Int) : R :=
  sum q fun a => if a.Coprime q then E.e (s*a + T*inverse q a) else 0

private theorem inverse_congr {a b : Int} (ha : UnitAt q a) (hc : Cong q a b) :
    Cong q (inverse q a) (inverse q b) := by
  apply inverse_unique ((unitAt_congr hc).mp ha)
  exact (Cong.mul (q := q) hc.symm (show Cong q (inverse q a) (inverse q a) from rfl)).trans (inverse_spec ha)

/-- Fourier inversion of the extension by zero, including nonunits. -/
theorem kloosterman_all (E : AdditivePhase q R) (v T : Int) :
    sum q (fun s => E.e (-(s : Int)*v) * kloosterman E s T) =
      (q : R) * (if UnitAt q v then E.e (T*inverse q v) else 0) := by
  let f := fun a : Int => if UnitAt q a then E.e (T*inverse q a) else 0
  have hper : ∀ {a b}, Cong q a b → f a = f b := by
    intro a b h
    by_cases ha : UnitAt q a
    · simp only [f, ha, (unitAt_congr h).mp ha, ite_true]
      exact E.periodic ((show Cong q T T from rfl).mul (inverse_congr ha h))
    · have hb : ¬ UnitAt q b := fun hb => ha ((unitAt_congr h).mpr hb)
      simp [f,ha,hb]
  have hh (s : Int) : fourier E f s = kloosterman E s T := by
    apply sum_congr
    intro a _
    change (if a.Coprime q then _ else _) * _ = _
    split <;> simp [E.add, Int.mul_comm (a : Int) s] <;> grind
  simpa only [hh, f] using fourier_recover E f hper v

end TrackQ
