import RamanujanFourier1Plus1.Basic

/-! A translated Fejér kernel on the grid. The two factors are the positive and
negative phase sums; the proof only uses addition of phases and orthogonality. -/
namespace TrackY5
open Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [CommRing R]

def fejerSample {M s : Nat} (E : AdditivePhase M R) (C : AdditivePhase s R)
    (N : Nat) (b k : Int) : R :=
  (sum N (fun j => E.e (k*j) * C.e (-(b*j)))) *
  (sum N (fun l => E.e (-(k*l)) * C.e (b*l)))

private theorem fejer_expand {M s : Nat} (E : AdditivePhase M R) (C : AdditivePhase s R)
    (N : Nat) (b k : Int) :
    fejerSample E C N b k = sum N (fun j => sum N (fun l =>
      C.e (b*((l : Int)-j)) * E.e (k*((j : Int)-l)))) := by
  unfold fejerSample
  rw [← sum_scale_right]
  apply sum_congr
  intro j _
  rw [← sum_scale]
  apply sum_congr
  intro l _
  have hc : C.e (b*((l : Int)-j)) = C.e (-(b*j)) * C.e (b*l) := by
    rw [← C.add]; congr 1; grind
  have he : E.e (k*((j : Int)-l)) = E.e (k*j) * E.e (-(k*l)) := by
    rw [← E.add]; congr 1; grind
  rw [hc,he]; grind

/-- The total mass on every M-grid equals M*N, at every rational center b/s,
whether or not that center lies on the grid. -/
theorem translated_fejer_grid_mass {N M s : Nat} (hNM : N ≤ M)
    (E : AdditivePhase M R) (C : AdditivePhase s R) (b : Int) :
    sum M (fun k => fejerSample E C N b k) = (M : R) * (N : R) := by
  simp only [fejer_expand]
  rw [sum_swap]
  calc
    _ = sum N (fun _ => (M : R)) := by
      apply sum_congr
      intro j hj
      rw [sum_swap]
      apply Eq.trans _ ((sum_single N j (M : R)).trans (ite_eq_left hj))
      apply sum_congr
      intro l hl
      rw [sum_scale,E.full]
      have equiv : (M : Int) ∣ (↑j : Int)-l ↔ l = j := by
        have hs := cong_small (Nat.lt_of_lt_of_le hj hNM) (Nat.lt_of_lt_of_le hl hNM)
        exact cong_iff.symm.trans (hs.trans eq_comm)
      by_cases h : l = j
      · subst l
        simp [C.zero] <;> grind
      · simp only [ite_eq_right h, ite_eq_right (fun hd => h (equiv.mp hd))]; grind
    _ = _ := by rw [sum_const]; grind

end TrackY5
