prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.RamanujanArithmetic

namespace TrackQ
open Lean.Grind Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

theorem sum_class {r} (hr : 0 < r) (t) (c : Int) (f : Nat → R) :
    sum (r*t) (fun a => if Cong r a c then f a else 0) =
      sum t (fun x => f (r*x + rep r c)) := by
  rw [sum_blocks]
  apply sum_congr
  intro x _
  apply Eq.trans _ (sum_pick (rep_lt hr c) (fun y => f (r*x+y)))
  apply sum_congr
  intro y hy
  have hh : Cong r (r*x+y : Nat) c ↔ y = rep r c := by
    have hc : Cong r (r*x+y : Nat) y := by simp [Cong, Int.natCast_add, Int.natCast_mul]
    rw [← cong_small hy (rep_lt hr c)]
    change _ = _ ↔ _ = _
    rw [hc, rep_cong hr c]
  simp only [hh]

theorem sum_periods {d} (_hd : 0 < d) (t) (f : Int → R)
    (hf : ∀ {a b}, Cong d a b → f a = f b) :
    sum (d*t) (fun a => f a) = (t : R) * sum d (fun a => f a) := by
  rw [sum_blocks, ← sum_const]
  apply sum_congr
  intro x _
  apply sum_congr
  intro y _
  exact hf (by simp [Cong, Int.natCast_add, Int.natCast_mul])

theorem cong_cancel_unit {q a x y} (ha : UnitAt q a) :
    Cong q (a*x) (a*y) ↔ Cong q x y := by
  constructor
  · intro h
    have hi := inverse_spec ha
    have hix := hi.mul (show Cong q x x from rfl)
    have hiy := hi.mul (show Cong q y y from rfl)
    have he := h.mul (show Cong q (inverse q a) (inverse q a) from rfl)
    simp only [Int.one_mul] at hix hiy
    apply hix.symm.trans (Eq.trans _ hiy)
    simpa only [Cong, Int.mul_right_comm a] using he
  · exact fun h => (show Cong q a a from rfl).mul h

theorem solve_unit {q a x c} (ha : UnitAt q a) :
    Cong q (a*x) c ↔ Cong q x (inverse q a*c) := by
  rw [← cong_cancel_unit (x := x) (y := inverse q a*c) ha]
  have h := (inverse_spec ha).mul (show Cong q c c from rfl)
  simp only [Int.one_mul, Int.mul_assoc] at h
  change _ = _ ↔ _ = _
  rw [h]

/-- Complete sum of a periodic phase along a fiber modulo r, inside modulus r*t. -/
theorem phase_fiber {r t} (E : AdditivePhase (r*t) R) (c k : Int) :
    sum (r*t) (fun a => if Cong r a c then E.e (a*k) else 0) =
    if (t : Int) ∣ k then (t : R) * (E.restrict t r (Nat.mul_comm ..)).e (c*(k/t)) else 0 := by
  have hr := Nat.pos_of_mul_pos_right E.positive
  rw [sum_class hr]
  have h := sum_scale_right t (E.e ((rep r c : Int)*k)) (fun x => E.e ((r : Int)*x*k))
  rw [E.orthogonal r t rfl] at h
  calc
    _ = _ := (sum_congr (g := fun x => E.e ((r : Int)*x*k) * E.e ((rep r c : Int)*k))
      (fun x _ => by rw [← E.add]; congr 1; simp only [Int.natCast_add, Int.natCast_mul]; grind)).trans h
    _ = _ := by
      split <;> rename_i hk
      · congr 1
        change E.e _ = E.e (t*(c*(k/t)))
        apply E.periodic
        obtain ⟨z,hz⟩ := cong_iff.mp (rep_cong hr c)
        have hkt := Int.mul_ediv_cancel' hk
        apply cong_iff.mpr
        exact ⟨z*(k/t),by simp only [Int.natCast_mul]; grind⟩
      · grind

/-- If a multiple is a unit modulo r, its multiplier is a unit. -/
theorem unitAt_of_cong_mul {r a b c} (hc : UnitAt r c) (h : Cong r (a*b) c) :
    UnitAt r a := (unitAt_mul.mp ((unitAt_congr h).mpr hc)).1

theorem inverse_unique {r a b} (ha : UnitAt r a) (h : Cong r (a*b) 1) :
    Cong r b (inverse r a) :=
  (cong_cancel_unit ha).mp (h.trans (inverse_spec ha).symm)

end TrackQ
