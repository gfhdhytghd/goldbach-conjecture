prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Lifts
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.OrderedSums

namespace AH1
open TrackQ TrackQ.Dirichlet Dispersion

theorem unit_reduction {a k r : Nat} (h : a.Coprime (k*r)) : a.Coprime r :=
  (Nat.coprime_mul_iff_right.mp h).2

/-- Count actual unit representatives in one residue class, including modulus one. -/
def fiber (k r : Nat) (c : Int) : Int :=
  sum (k*r) fun a => if a.Coprime (k*r) ∧ Cong r a c then 1 else 0

private theorem unrestricted_class {r} (hr : 0 < r) (t : Nat) (c : Int) :
    sum (t*r) (fun a => if Cong r a c then (1 : Int) else 0) = t := by
  rw [Nat.mul_comm t r, sum_class hr t c (fun _ => (1 : Int)), sum_const, Int.mul_one]

theorem fiber_le {r} (hr : 0 < r) (k : Nat) (c : Int) : fiber k r c ≤ k := by
  rw [← unrestricted_class hr k c]
  apply sum_mono
  intro a _
  split <;> split <;> simp_all

private def degree (k r : Nat) : Int :=
  divisorSum k fun d t => if d.Coprime r then moebius d * t else 0

private theorem fiber_formula {k r} (hk : 0 < k) (hr : 0 < r) {c : Int}
    (hc : UnitAt r c) : fiber k r c = degree k r := by
  have eqn : fiber k r c = sum (k*r) (fun a =>
      if a.Coprime k then (if Cong r a c then (1 : Int) else 0) else 0) := by
    apply sum_congr
    intro a _
    by_cases h : Cong r a c
    · have ha : a.Coprime r := (unitAt_congr h).mpr hc
      simp only [Nat.coprime_mul_iff_right,h,and_true,ite_true]; grind
    · simp [h]
  rw [eqn, sieve_lifts hk]
  unfold degree
  apply divisor_congr hk
  intro d t _ _ _
  by_cases h : d.Coprime r
  · have eqclass (x : Nat) : Cong r (d*x : Nat) c ↔ Cong r x (inverse r d * c) := by
      simpa only [Int.natCast_mul] using (solve_unit (x := (x : Int)) (c := c)
        (show UnitAt r (d : Int) from h))
    rw [ite_eq_left h]
    simp only [eqclass, unrestricted_class hr]
    rfl
  · have empty (x : Nat) : ¬ Cong r (d*x : Nat) c := by
      intro hx
      exact h (unitAt_of_cong_mul (a := (d : Int)) (b := (x : Int)) hc (by simpa using hx))
    rw [ite_eq_right h]
    simp only [empty, ite_false, sum_zero, Int.mul_zero]

private theorem fiber_total {r} (hr : 0 < r) (k : Nat) :
    sum r (fun c => fiber k r c) = phi (k*r) := by
  unfold fiber phi
  rw [sum_swap]
  apply sum_congr
  intro a _
  have hc (c : Nat) (h : c < r) : Cong r (a : Int) c ↔ c = rep r (a : Int) := by
    rw [← cong_small h (rep_lt hr _)]
    constructor
    · exact fun hh => hh.symm.trans (rep_cong hr _).symm
    · exact fun hh => (hh.trans (rep_cong hr _)).symm
  by_cases hu : a.Coprime (k*r)
  · rw [ite_eq_left hu]
    apply Eq.trans _ ((sum_single r (rep r a) (1 : Int)).trans (ite_eq_left (rep_lt hr _)))
    exact sum_congr fun c h => by have := hc c h; grind
  · simp [hu]

/-- The cross-multiplied formula is exact even when the two factors of the modulus overlap. -/
theorem fiber_times_phi {k r} (hk : 0 < k) (hr : 0 < r) {c : Int}
    (hc : UnitAt r c) : fiber k r c * phi r = phi (k*r) := by
  rw [fiber_formula hk hr hc, ← fiber_total hr, phi, ← sum_scale]
  apply sum_congr
  intro a _
  by_cases h : a.Coprime r
  · rw [ite_eq_left h,Int.mul_one,fiber_formula hk hr (show UnitAt r (a : Int) from h)]
  · rw [ite_eq_right h,Int.mul_zero]
    symm
    apply Eq.trans _ (sum_zero (k*r))
    apply sum_congr
    intro b _
    apply ite_eq_right
    exact fun ⟨unit,eqn⟩ => h ((unitAt_congr eqn).mp (unit_reduction unit))

theorem exact_unit_fiber {k r} (hk : 0 < k) (hr : 0 < r) {c : Int} (hc : UnitAt r c) :
    fiber k r c = phi (k*r) / phi r ∧ 0 < fiber k r c ∧ fiber k r c ≤ k := by
  have he := fiber_times_phi hk hr hc
  have hp := phi_pos hr
  have hq := phi_pos (Nat.mul_pos hk hr)
  constructor
  · rw [← he,Int.mul_ediv_cancel _ (by omega)]
  constructor
  · by_cases hh : 0 < fiber k r c
    · exact hh
    · have := Int.mul_nonpos_of_nonpos_of_nonneg (by omega : fiber k r c ≤ 0) (by omega : 0 ≤ phi r)
      omega
  · exact fiber_le hr k c

theorem poisson_zero_iff (r : Nat) : Nat.Coprime 0 r ↔ r = 1 := by simp [Nat.Coprime]

end AH1
