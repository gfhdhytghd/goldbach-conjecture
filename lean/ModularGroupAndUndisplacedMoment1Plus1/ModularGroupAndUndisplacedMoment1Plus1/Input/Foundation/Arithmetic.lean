prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.PrimePowers

namespace TrackQ
open Lean.Grind TrackQ.Dirichlet

/-- The classical divisor recurrence for the integer Möbius function. -/
def moebius (n : Nat) : Int :=
  if n = 1 then 1 else
    -sum n fun d => if _h : d < n then
      if 0 < d ∧ d ∣ n then moebius d else 0 else 0
termination_by n

theorem moebius_mul_one {n : Nat} (hn : 0 < n) :
    conv moebius (fun _ => 1) n = unitSeq n := by
  unfold conv divisorSum
  rw [sum]
  simp only [hn, Nat.dvd_refl, and_self, ite_true, Int.mul_one]
  rw [moebius.eq_def n]
  by_cases h : n = 1
  · subst n; decide
  · simp only [h, ite_false, unitSeq]
    have hh := sum_congr (n := n) (f := fun d => if _ : d < n then
        if 0 < d ∧ d ∣ n then moebius d else 0 else 0)
      (g := fun d => if 0 < d ∧ d ∣ n then moebius d else 0)
      (fun d hd => by simp [hd])
    rw [hh]; omega

variable {R : Type}

structure AdditiveLog (R : Type) [CommRing R] where
  L : Nat → R
  one : L 1 = 0
  mul : ∀ m n, 0 < m → 0 < n → L (m*n) = L m + L n
section Ring
variable [CommRing R]

attribute [local instance] Ring.intCast

def muR (n : Nat) : R := Int.cast (moebius n)

theorem cast_sum (k) (f : Nat → Int) :
    Int.cast (R := R) (sum k f) = sum k (fun i => Int.cast (f i)) := by
  induction k with
  | zero => exact Ring.intCast_zero
  | succ k ih => simp only [sum, Ring.intCast_add, ih]

theorem moebius_mul_one_cast {n} (hn : 0 < n) :
    conv (muR (R := R)) (fun _ => 1) n = unitSeq n := by
  have h := congrArg (fun z : Int => Int.cast (R := R) z) (moebius_mul_one hn)
  simp only [conv, divisorSum, Int.mul_one, cast_sum, unitSeq] at h
  unfold conv divisorSum unitSeq
  apply Eq.trans (b := sum (n+1) fun d => Int.cast (R := R) (if 0 < d ∧ d ∣ n then moebius d else 0))
  · apply sum_congr
    intro d _
    split <;> simp [muR, Ring.intCast_zero, Semiring.mul_one]
  · rw [h]
    split <;> simp [Ring.intCast_zero, Ring.intCast_one]

theorem vonMangoldt_mul_one (l : AdditiveLog R) {n} (hn : 0 < n) :
    conv (fun _ => 1) (vonMangoldt l.L) n = l.L n := by
  rw [divisor_vonMangoldt _ hn]
  apply prime_induction (P := fun k => factorWeight l.L k = l.L k) _ _ hn
  · rw [factorWeight_one, l.one]
  · intro p k hp hk ih
    rw [factorWeight_prime_mul _ hp hk, l.mul _ _ (by have := hp.1; omega) hk, ih]

end Ring
end TrackQ
