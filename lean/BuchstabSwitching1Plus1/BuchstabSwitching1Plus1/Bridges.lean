import BuchstabSwitching1Plus1.Switching

namespace BuchstabSwitching1Plus1

theorem parity_accounting (I : Rat) :
    (1 + I - 2*I) + (2*I - I) = 1 ∧
    (1 + I - 2*I) + (2*I - (I + I^2)) + I^2 = 1 := by grind

theorem positive_square_margin (I : Rat) (h : I ≠ 1) :
    (1+I)^2 - 4*I = (1-I)^2 ∧ 0 < (1-I)^2 := by
  refine ⟨by grind, ?_⟩
  by_cases hlt : I < 1
  · have d : 0 < 1-I := by grind
    have := Rat.mul_pos d d
    grind
  · have d : 0 < I-1 := by grind
    have := Rat.mul_pos d d
    grind

/-- Partial sums of 2 atanh(1/3); the manuscript derives the geometric tail. -/
def logTwoPartial : Nat → Rat
  | 0 => 0
  | k+1 => logTwoPartial k + 2*(1/3 : Rat)^(2*k+1) / ((2*k+1 : Nat) : Rat)

theorem log_two_series_certificate :
    let s := logTwoPartial 12
    let t := 2*(1/3 : Rat)^25 / (25*(1-(1/3 : Rat)^2))
    s = 346617686907988864/500063617986634845 ∧ t = 1/9414317882700 ∧
      693147180/1000000000 < s ∧ s+t < 693147181/1000000000 := by decide +kernel

/-- Transfer the rational enclosure to the decreasing squared margin. -/
theorem rational_margin_enclosure (x : Rat)
    (hl : 693147180/1000000000 ≤ x) (hu : x ≤ 693147181/1000000000) :
    9415865/100000000 ≤ (1-x)^2 ∧ (1-x)^2 ≤ 9415866/100000000 := by
  let lo : Rat := 693147180/1000000000
  let hi : Rat := 693147181/1000000000
  change lo ≤ x at hl
  change x ≤ hi at hu
  have hhi : hi < 1 := by decide +kernel
  have floor : (9415865/100000000 : Rat) ≤ (1-hi)^2 := by decide +kernel
  have ceil : (1-lo)^2 ≤ (9415866/100000000 : Rat) := by decide +kernel
  have up := Rat.mul_nonneg (show 0 ≤ x-lo by grind) (show 0 ≤ 2-x-lo by grind)
  have dn := Rat.mul_nonneg (show 0 ≤ hi-x by grind) (show 0 ≤ 2-hi-x by grind)
  grind

/-- All entries are raw counts except I,c (coefficients), W (scale) and the
    two absolute error budgets. This is a hypothesis on the actual indicators. -/
structure Q22Bounds (N z : Nat) (I W c e₁ e₂ : Rat) : Prop where
  primeLower : (2*I)*W-e₁ ≤ conv (a N z) (r N z)
  switchedUpper : conv (r N z) (b N z) ≤ (2*I)*W+e₂
  correctionLower : c*W ≤ conv (b N z) (b N z)

theorem Q22_count_lower {N z : Nat} {I W c e₁ e₂ : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (h : Q22Bounds N z I W c e₁ e₂) : c*W-e₁-e₂ ≤ conv (a N z) (a N z) := by
  have eqn := (dual_switching_identities hz hN).1
  obtain ⟨_,_,_⟩ := h
  grind

theorem Q22_positivity_at {N z : Nat} {I W c e₁ e₂ : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (h : Q22Bounds N z I W c e₁ e₂) (room : e₁+e₂ < c*W) : Goldbach N := by
  have := Q22_count_lower hz hN h
  exact true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))

structure RoughPairBounds (N z : Nat) (I W η e : Rat) : Prop where
  pairLower : (4*I+η)*W ≤ conv (r N z) (r N z)
  switchedUpper : conv (r N z) (b N z) ≤ (2*I)*W+e

theorem rough_pair_count_lower {N z : Nat} {I W η e : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (h : RoughPairBounds N z I W η e) : η*W-2*e ≤ conv (a N z) (a N z) := by
  have eqn := (dual_switching_identities hz hN).2.2
  obtain ⟨_,_⟩ := h
  grind

theorem rough_pair_margin_at {N z : Nat} {I W η e : Rat} (hz : 2 ≤ z) (hN : N < z^3)
    (h : RoughPairBounds N z I W η e) (room : 2*e < η*W) : Goldbach N := by
  have := rough_pair_count_lower hz hN h
  exact true_primes_of_positive (by grind : 0 < conv (a N z) (a N z))

def verifiedLimit : Nat := 4 * 10^18

def FiniteGoldbach : Prop := ∀ N : Nat, 4 ≤ N → N % 2 = 0 → N ≤ verifiedLimit → Goldbach N
def StrongGoldbach : Prop := ∀ N : Nat, 4 ≤ N → N % 2 = 0 → Goldbach N

/-- The first unverified even integer is B+2. The finite verification is an input. -/
theorem finite_overlap {N₀ : Nat} (small : FiniteGoldbach) (overlap : N₀ ≤ verifiedLimit+2)
    (tail : ∀ N, N₀ ≤ N → N % 2 = 0 → Goldbach N) : StrongGoldbach := by
  intro N h4 even
  by_cases h : N ≤ verifiedLimit
  · exact small N h4 even h
  · exact tail N (by unfold verifiedLimit at overlap h; omega) even

theorem Q22_positivity_implies_strong_goldbach_1plus1 {N₀ : Nat}
    (small : FiniteGoldbach) (overlap : N₀ ≤ verifiedLimit+2) (tail : ∀ N, N₀ ≤ N → N % 2 = 0 →
      ∃ z I W c e₁ e₂, 2 ≤ z ∧ N < z^3 ∧ Q22Bounds N z I W c e₁ e₂ ∧ e₁+e₂ < c*W) :
    StrongGoldbach := by
  apply finite_overlap small overlap
  intro N hn even
  obtain ⟨_,_,_,_,_,_,hz,hN,h,room⟩ := tail N hn even
  exact Q22_positivity_at hz hN h room

theorem rough_pair_margin_implies_strong_goldbach_1plus1 {N₀ : Nat}
    (small : FiniteGoldbach) (overlap : N₀ ≤ verifiedLimit+2) (tail : ∀ N, N₀ ≤ N → N % 2 = 0 →
      ∃ z I W η e, 2 ≤ z ∧ N < z^3 ∧ RoughPairBounds N z I W η e ∧ 2*e < η*W) :
    StrongGoldbach := by
  apply finite_overlap small overlap
  intro N hn even
  obtain ⟨_,_,_,_,_,hz,hN,h,room⟩ := tail N hn even
  exact rough_pair_margin_at hz hN h room

end BuchstabSwitching1Plus1
