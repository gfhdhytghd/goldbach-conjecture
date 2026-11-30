prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Congruence

namespace AH4
open Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [CommRing R]

/-- Sort all lifted numerators by their reduced denominator, preserving
any weight on that denominator. Taking weight mu/phi gives the double mean. -/
theorem principal_ramanujan {t m : Nat} (E : AdditivePhase (t*m) R)
    (weight : Nat → R) (N : Int) :
    sum (t*m) (fun v => if v.Coprime m then
      weight ((t / v.gcd t)*m) * E.e (v*N) else 0) =
    divisorSum t (fun j b => if j.Coprime m then weight (b*m)*(ramInt (b*m) N : R) else 0) := by
  have ht := Nat.pos_of_mul_pos_right E.positive
  let column := fun (j b v : Nat) =>
    if v.gcd t = j ∧ v.Coprime m then weight (b*m) * E.e (v*N) else 0
  have pick (v : Nat) : (if v.Coprime m then weight ((t/v.gcd t)*m)*E.e (v*N) else 0) =
      divisorSum t (fun j b => column j b v) := by
    symm
    apply Eq.trans _ (divisor_pick ht (Nat.gcd_dvd_right v t) (fun _ b =>
      if v.Coprime m then weight (b*m)*E.e (v*N) else 0))
    apply divisor_congr ht
    intro j b _ _ _
    unfold column
    by_cases h : v.gcd t = j <;> by_cases co : v.Coprime m <;> grind only
  rw [sum_congr (fun v _ => pick v),← divisor_sum_exchange]
  apply divisor_congr ht
  intro j b hj _ hjb
  have eqn : j*(b*m) = t*m := by rw [← Nat.mul_assoc,hjb]
  have multiples : sum (t*m) (column j b) = sum (b*m) (fun u => column j b (j*u)) := by
    conv => lhs; arg 1; rw [← eqn]
    apply Eq.trans _ (sum_multiples hj (b*m) (column j b))
    apply sum_congr
    intro v _
    by_cases dv : j ∣ v
    · rw [ite_eq_left dv]
    · rw [ite_eq_right dv]
      unfold column
      exact ite_eq_right (fun (h : v.gcd t = j ∧ v.Coprime m) => dv (h.1 ▸ Nat.gcd_dvd_left v t))
  rw [multiples]
  let D := E.restrict j (b*m) eqn
  have localGcd (u : Nat) : (j*u).gcd t = j ↔ u.Coprime b := by
    rw [← hjb,Nat.gcd_mul_left]
    exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hj (h.trans (Nat.mul_one j).symm),
      fun h => by rw [show u.gcd b = 1 from h,Nat.mul_one]⟩
  by_cases co : j.Coprime m
  · rw [ite_eq_left co,← kluyver_integer D,ramanujan,← sum_scale]
    apply sum_congr
    intro u _
    unfold column
    have mask : (j*u).gcd t = j ∧ (j*u).Coprime m ↔ u.Coprime (b*m) := by
      simp only [localGcd,Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
      grind only
    by_cases h : u.Coprime (b*m)
    · rw [ite_eq_left h,ite_eq_left (mask.mpr h)]
      change _ = weight (b*m)*E.e ((j:Int)*(u*N))
      rw [Int.natCast_mul,Int.mul_assoc]
    · rw [ite_eq_right h,ite_eq_right (fun hh => h (mask.mp hh))]
      grind only
  · rw [ite_eq_right co]
    apply Eq.trans _ (sum_zero (b*m))
    apply sum_congr
    intro u _
    exact ite_eq_right (fun h => co (Nat.coprime_mul_iff_left.mp h.2).1)

end AH4
