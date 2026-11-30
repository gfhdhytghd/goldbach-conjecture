import SubGoldenRoughChowla1Plus1.Grid

namespace SubGoldenRoughChowla1Plus1

/-- A strict rational lower bound on the margin, with a uniform gap for taking limits. -/
def PositiveBox (b : Bounds) (gap : Rat) : Prop :=
  0 ≤ b.iLo ∧ b.uHi + gap < 1+b.iLo+b.iLo*b.iLo ∧ b.uHi + gap < 4*b.iLo

instance {b g} : Decidable (PositiveBox b g) := by unfold PositiveBox; infer_instance

def NegativeBox (b : Bounds) : Prop :=
  0 ≤ b.iLo ∧ 1+b.iHi+b.iHi*b.iHi + 1/100000 < b.uLo

instance {b} : Decidable (NegativeBox b) := by unfold NegativeBox; infer_instance

private theorem square_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) : x*x ≤ y*y := by
  have := Rat.mul_nonneg (by grind : 0 ≤ y-x) (by grind : 0 ≤ y+x)
  grind

theorem positive_margin {b : Bounds} {gap i u : Rat}
    (test : PositiveBox b gap) (s : Inside b i u) :
    u + gap < 1+i+i*i ∧ u + gap < 4*i := by
  have := square_mono test.1 s.1
  simp only [PositiveBox,Inside] at *
  grind

theorem negative_margin {b : Bounds} {i u : Rat} (test : NegativeBox b) (s : Inside b i u) :
    1+i+i*i+1/100000 < u := by
  have := square_mono (Rat.le_trans test.1 s.1) s.2.1
  simp only [NegativeBox,Inside] at *
  grind

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

theorem published_bracket :
    NegativeBox (gridBox .published 5 (399/1000) (1/2)) ∧
    PositiveBox (gridBox .published 5 (2/5) (1/2)) (1/100000) := by decide +kernel

theorem direct_bracket :
    NegativeBox (gridBox .direct 5 (383/1000) (1/2)) ∧
    PositiveBox (gridBox .direct 5 (387/1000) (1/2)) (1/100000) := by decide +kernel

theorem transferred_bracket :
    NegativeBox (gridBox .transferred 6 (378/1000) (1/2)) ∧
    PositiveBox (gridBox .transferred 6 (379/1000) (1/2)) (1/100000) := by decide +kernel

def witnessCut : Rat := 11/29
def witnessBox := gridBox .transferred 6 witnessCut (1/2)

theorem subgolden_numbers :
    (379/1000 : Rat) < witnessCut ∧ witnessCut < 38/100 ∧
    (38/100 : Rat) < 405652806706/1000000000000 := by decide +kernel

theorem witness_separation : PositiveBox witnessBox (2/1000) := by decide +kernel

/-- Every refinement, with its tags chosen arbitrarily, satisfies the two strict inequalities. -/
theorem witness_sums {i u : Rat} (h : Refines .transferred 6 witnessCut (1/2) i u) :
    u+2/1000 < 1+i+i*i ∧ u+2/1000 < 4*i :=
  positive_margin witness_separation (by
    unfold witnessBox
    rw [gridBox_eq]
    exact quadrature_correct h (by decide +kernel) (by decide +kernel) Rat.le_refl)

/-- z is exactly the ceiling of N^(11/29); no floating cutoff enters the proof. -/
def WitnessCutoff (N z : Nat) := (z-1)^29 < N^11 ∧ N^11 ≤ z^29

theorem cubic_of_witness {N z : Nat} (hN : 2 ≤ N) (cut : WitnessCutoff N z) :
    2 ≤ z ∧ N ≤ z^3 := by
  have hn : 0 < N := by omega
  have p := Nat.pow_le_pow_right hn (show 29 ≤ 33 by decide)
  have q := Nat.pow_le_pow_left cut.2 3
  simp only [← Nat.pow_mul] at q
  have u : N^29 ≤ (z^3)^29 := by
    rw [← Nat.pow_mul]
    exact Nat.le_trans p q
  have hc := (Nat.pow_le_pow_iff_left (n := 29) (by decide)).mp u
  constructor
  · by_cases hz : z = 0 <;> by_cases h : z = 1 <;> simp_all <;> omega
  · exact hc

/-- Sieve and measured score bounds are in units of the same positive scale W.
    The model values themselves are never substituted for measured correlations. -/
theorem two_primes_at_subgolden_cut {N z : Nat} {W : Rat} (hN : 2 ≤ N)
    (cut : WitnessCutoff N z) (hw : 0 < W)
    (upper : conv (r N z) (b N z) ≤ (witnessBox.uHi+1/1000)*W)
    (measured : 4*((1+witnessBox.iLo+witnessBox.iLo*witnessBox.iLo)-1/1000)*W ≤ score N z) :
    ∃ p q, Prime p ∧ Prime q ∧ p+q = N := by
  obtain ⟨hz,hc⟩ := cubic_of_witness hN cut
  have gap := witness_separation.2.1
  have strict := Rat.mul_lt_mul_of_pos_right gap hw
  apply extract_at_target hz hc
  grind

end SubGoldenRoughChowla1Plus1
