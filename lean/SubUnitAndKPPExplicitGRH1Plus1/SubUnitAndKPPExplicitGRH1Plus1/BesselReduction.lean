import Std

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Real and imaginary parts. The frequency index type is arbitrary. -/
structure Coefficient (R : Type) where
  re : R
  im : R

def distanceSq (s h : Coefficient R) : R :=
  (h.re - s.re)^2 + (h.im - s.im)^2

def energy {ι : Type} (K : List ι) (s h : ι → Coefficient R) : R :=
  ((K.map fun k => distanceSq (s k) (h k))).sum

theorem square_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  have := OrderedRing.mul_nonneg (a := b-a) (b := b+a) (by grind) (by grind)
  grind

theorem count_gap_le_energy {ι : Type} (K : List ι) (E : ι → Bool)
    (s h : ι → Coefficient R) {D low : R} (gap : D < low)
    (small : ∀ k ∈ K, E k = true → (s k).re ≤ D)
    (large : ∀ k ∈ K, E k = true → low ≤ (h k).re) :
    (K.countP E : R) * (low-D)^2 ≤ energy K s h := by
  induction K with
  | nil => simp [energy, Semiring.natCast_zero, Semiring.zero_mul, List.sum_nil]
  | cons k ks ih =>
    have tail := ih (fun j hj => small j (by simp [hj]))
                    (fun j hj => large j (by simp [hj]))
    have him := OrderedRing.sq_nonneg (R := R) (a := (h k).im-(s k).im)
    have hre := OrderedRing.sq_nonneg (R := R) (a := (h k).re-(s k).re)
    by_cases hk : E k = true
    · have hs := small k (by simp) hk
      have hh := large k (by simp) hk
      have := square_mono (a := low-D) (b := (h k).re-(s k).re) (by grind) (by grind)
      simp only [energy, List.map_cons, List.sum_cons, distanceSq] at tail ⊢
      simp [hk, Semiring.natCast_succ]
      grind
    · simp only [energy, List.map_cons, List.sum_cons, distanceSq] at tail ⊢
      simp [hk]
      grind

/-- K1. On a duplicate-free enumeration of K, countP is the cardinality
of its exceptional subset. The same proof also works with multiplicity. -/
theorem bessel_reduction {ι : Type} (K : List ι) (E : ι → Bool)
    (s h : ι → Coefficient R) {D low U M : R}
    (bessel : energy K s h ≤ U^2 * M) (gap : D < low)
    (small : ∀ k ∈ K, E k = true → (s k).re ≤ D)
    (large : ∀ k ∈ K, E k = true → low ≤ (h k).re) :
    (K.countP E : R) * (low-D)^2 ≤ U^2 * M :=
  Std.le_trans (count_gap_le_energy K E s h gap small large) bessel

/-- K1 with an explicitly enumerated finite subset in arbitrary order. -/
theorem bessel_reduction_subset {ι : Type} (K E : List ι) (distinct : E.Nodup)
    (subset : E ⊆ K) (s h : ι → Coefficient R) {D low U M : R}
    (bessel : energy K s h ≤ U^2*M) (gap : D < low)
    (small : ∀ k ∈ E, (s k).re ≤ D) (large : ∀ k ∈ E, low ≤ (h k).re) :
    (E.length : R)*(low-D)^2 ≤ U^2*M := by
  classical
  let member := fun k => decide (k ∈ E)
  have h := bessel_reduction K member s h bessel gap
    (fun k _ h => small k (of_decide_eq_true h))
    (fun k _ h => large k (of_decide_eq_true h))
  have cover : E ⊆ K.filter member := by
    intro k hk
    exact List.mem_filter.mpr ⟨subset hk, decide_eq_true hk⟩
  have card := distinct.length_le_of_subset cover
  rw [← List.countP_eq_length_filter] at card
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.natCast_le_natCast_of_le _ _ card) OrderedRing.sq_nonneg) h

end SubUnitAndKPPExplicitGRH1Plus1
