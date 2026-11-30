prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.CyclotomicTrace
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Stripping

namespace Dispersion
open Std Lean.Grind TrackQ TrackQ.Dirichlet
attribute [local instance] Semiring.natCast Ring.intCast

section Divisors
variable {R : Type} [CommRing R]

theorem bounded_divisors (f : Nat → R) {k T : Nat} (hk : 0 < k) (hb : k ≤ T) :
    sum (T+1) (fun d => if 0 < d ∧ d ∣ k then f d else 0) = divisorSum k (fun d _ => f d) := by
  unfold divisorSum
  apply sum_extend _ (by omega)
  intro d hd _
  have hn : ¬ (0 < d ∧ d ∣ k) := fun h => by have := Nat.le_of_dvd hk h.2; omega
  rw [ite_eq_right hn]

theorem ramanujan_partition {v T : Nat} (hv : 0 < v) (hb : v ≤ T) (k : Nat) :
    sum (T+1) (fun q => if 0 < q ∧ q ∣ v then ((ramInt q k : Int) : R) else 0) =
    if v ∣ k then (v:R) else 0 := by
  rw [bounded_divisors _ hv hb]
  have hp := congrArg (Int.cast (R := R)) (trace_partition hv (k:Int))
  simp only [divisorSum, cast_sum, Int.natCast_dvd_natCast] at hp
  unfold divisorSum
  calc
    _ = sum (v+1) (fun q => Int.cast (R := R) (if 0 < q ∧ q ∣ v then ramInt q k else 0)) := by
      apply sum_congr
      intro q _
      split <;> simp_all [Ring.intCast_zero]
    _ = _ := hp.trans (by split <;> simp_all [Ring.intCast_natCast, Ring.intCast_zero])

end Divisors

/-- On divisor pairs the reverse sample is omega(k/(v Q)); at non-divisors its value is free.
In particular the finite identity retains the actual non-divisor samples in every modulus. -/
structure DeltaProfile (R : Type) [Zero R] where
  sample : Nat → R
  reverseSample : Nat → Nat → R
  atZero : ∀ v, 0 < v → reverseSample 0 v = 0
  onDivisor : ∀ k v, 0 < k → 0 < v → v ∣ k → reverseSample k v = sample (k/v)

variable {R : Type} [Field R] [IsCharP R 0]

def normal (D : DeltaProfile R) (T : Nat) : R :=
  sum (T+1) fun v => if 0 < v then D.sample v else 0

def slice (D : DeltaProfile R) (k v : Nat) : R :=
  if 0 < v then (D.sample v - D.reverseSample k v)/(v:R) else 0

def deltaAt (D : DeltaProfile R) (T q k : Nat) : R :=
  (normal D T)⁻¹ * sum (T+1) (fun v =>
    (if 0 < q ∧ q ∣ v then ((ramInt q k : Int) : R) else 0) * slice D k v)

omit [IsCharP R 0] in
private theorem fold_samples (D : DeltaProfile R) {k T : Nat} (hb : k ≤ T) :
    sum (T+1) (fun v => if 0 < v ∧ v ∣ k then D.sample v - D.reverseSample k v else 0) =
    if k = 0 then normal D T else 0 := by
  by_cases hz : k = 0
  · subst k
    rw [ite_eq_left rfl]
    apply sum_congr
    intro v _
    by_cases hv : 0 < v
    · rw [ite_eq_left ⟨hv,Nat.dvd_zero _⟩, D.atZero v hv, ite_eq_left hv]; grind
    · simp [hv]
  · rw [ite_eq_right hz, bounded_divisors _ (by omega) hb]
    have he := divisor_flip (by omega : 0 < k) (fun a _ => D.sample a)
    unfold divisorSum at he
    calc
      _ = sum (k+1) (fun d => (if 0 < d ∧ d ∣ k then D.sample d else 0) -
          (if 0 < d ∧ d ∣ k then D.sample (k/d) else 0)) := by
        apply sum_congr
        intro d _
        by_cases hd : 0 < d ∧ d ∣ k
        · rw [ite_eq_left hd, ite_eq_left hd, ite_eq_left hd]
          dsimp only
          rw [D.onDivisor _ _ (by omega) hd.1 hd.2]
        · simp [hd]; grind
      _ = _ := by rw [sum_sub,he]; grind

/-- Exact finite, normalized Duke–Friedlander–Iwaniec / Heath-Brown divisor delta. -/
theorem smooth_delta (D : DeltaProfile R) {k T : Nat} (hb : k ≤ T) (hn : normal D T ≠ 0) :
    sum (T+1) (fun q => deltaAt D T q k) = if k = 0 then 1 else 0 := by
  unfold deltaAt
  rw [sum_scale, sum_swap]
  have inner : sum (T+1) (fun v => sum (T+1) fun q =>
      (if 0 < q ∧ q ∣ v then ((ramInt q k : Int) : R) else 0) * slice D k v) =
      if k = 0 then normal D T else 0 := by
    apply Eq.trans _ (fold_samples D hb)
    apply sum_congr
    intro v hv
    rw [sum_scale_right]
    by_cases hpos : 0 < v
    · rw [ramanujan_partition hpos (by omega), slice, ite_eq_left hpos]
      by_cases hd : v ∣ k
      · rw [ite_eq_left hd, ite_eq_left ⟨hpos,hd⟩, CommSemiring.mul_comm]
        exact Field.div_mul_cancel (Field.natCast_ne_zero (by omega))
      · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2)]; grind
    · rw [slice, ite_eq_right hpos, ite_eq_right (fun h => hpos h.1)]; grind
  rw [inner]
  by_cases hz : k = 0
  · rw [ite_eq_left hz, ite_eq_left hz, CommSemiring.mul_comm, Field.mul_inv_cancel hn]
  · rw [ite_eq_right hz, ite_eq_right hz]; grind

end Dispersion
