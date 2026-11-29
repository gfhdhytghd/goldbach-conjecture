import Std

namespace GuthMaynardShort1Plus1

def huxleyFamilyTail (σ : Rat) : Rat :=
  if σ ≤ 5/6 then 3/(3*σ-1) else 2

def inghamHuxley (σ : Rat) : Rat :=
  if σ ≤ 3/4 then 3/(2-σ) else huxleyFamilyTail σ

def inghamGuthMaynard (σ : Rat) : Rat :=
  if σ ≤ 7/10 then 3/(2-σ) else if σ ≤ 4/5 then 15/(3+5*σ) else huxleyFamilyTail σ

/-- Strict off the junction, on the whole rational interval. -/
theorem gm_strict {σ : Rat} (hi : σ ≤ 1) (h : σ ≠ 7/10) :
    inghamGuthMaynard σ < 30/13 := by
  unfold inghamGuthMaynard
  split
  · apply (Rat.div_lt_iff (by grind : 0 < 2-σ)).2
    grind
  · split
    · apply (Rat.div_lt_iff (by grind : 0 < 3+5*σ)).2
      grind
    · unfold huxleyFamilyTail
      split
      · apply (Rat.div_lt_iff (by grind : 0 < 3*σ-1)).2
        grind
      · decide +kernel

theorem ih_strict {σ : Rat} (hi : σ ≤ 1) (h : σ ≠ 3/4) :
    inghamHuxley σ < 12/5 := by
  unfold inghamHuxley
  split
  · apply (Rat.div_lt_iff (by grind : 0 < 2-σ)).2
    grind
  · unfold huxleyFamilyTail
    split
    · apply (Rat.div_lt_iff (by grind : 0 < 3*σ-1)).2
      grind
    · decide +kernel

/-- An attained upper bound is also the least upper bound. -/
theorem gm_maximum :
    inghamGuthMaynard (7/10) = 30/13 ∧
    ∀ σ : Rat, 1/2 ≤ σ → σ ≤ 1 →
      inghamGuthMaynard σ ≤ 30/13 ∧ (inghamGuthMaynard σ = 30/13 ↔ σ = 7/10) := by
  have atPeak : inghamGuthMaynard (7/10) = 30/13 := by decide +kernel
  refine ⟨atPeak, fun σ _ hi => ?_⟩
  by_cases h : σ = 7/10
  · simp [h, atPeak]
  · have strict := gm_strict hi h
    grind

theorem ih_maximum :
    inghamHuxley (3/4) = 12/5 ∧
    ∀ σ : Rat, 1/2 ≤ σ → σ ≤ 1 →
      inghamHuxley σ ≤ 12/5 ∧ (inghamHuxley σ = 12/5 ↔ σ = 3/4) := by
  have atPeak : inghamHuxley (3/4) = 12/5 := by decide +kernel
  refine ⟨atPeak, fun σ _ hi => ?_⟩
  by_cases h : σ = 3/4
  · simp [h, atPeak]
  · have strict := ih_strict hi h
    grind

def primeIntervalThreshold (densityCap : Rat) : Rat := 1 - 1 / densityCap

/-- Cleared numerator in the change from the Guth–Maynard level-set estimate
to the classical mean value in the Type-I detector. -/
theorem detector_switch_margin (σ : Rat) :
    15*(1-σ)*(13-10*σ)-(18-20*σ)*(3+5*σ) =
        250*(σ-3/4)^2+3/8 ∧
    3/8 ≤ 15*(1-σ)*(13-10*σ)-(18-20*σ)*(3+5*σ) := by
  have h := Lean.Grind.OrderedRing.sq_nonneg (a := σ-3/4)
  grind

theorem threshold_arithmetic :
    primeIntervalThreshold (12/5) = 7/12 ∧ primeIntervalThreshold (30/13) = 17/30 ∧
    (7/12 : Rat) * (1/3) = 7/36 ∧ (17/30 : Rat) * (1/3) = 17/90 ∧
    (17/30 : Rat) * (8/33) = 68/495 ∧
    (11/20 : Rat) < 17/30 ∧ (17/30 : Rat) < 7/12 ∧ (17/30 : Rat) < 29/50 ∧
    (29/50 : Rat) < 3/5 ∧ (68/495 : Rat) < 17/90 ∧ (17/90 : Rat) < 7/36 ∧
    (7/36 : Rat) < 8/33 := by decide +kernel

/-- Strict feasibility of two successive power-scale inequalities. -/
theorem product_threshold {a b θ : Rat} (hb : 0 < b) :
    (∃ y : Rat, a < y ∧ y*b < θ) ↔ a*b < θ := by
  constructor
  · rintro ⟨y, hy, hθ⟩
    exact Std.lt_trans ((Rat.mul_lt_mul_right hb).mpr hy) hθ
  · intro h
    have ha := (Rat.lt_div_iff hb).mpr h
    refine ⟨(a + θ/b)/2, by grind, ?_⟩
    exact (Rat.lt_div_iff hb).mp (by grind)

/-- The small prime can be in a dyadic interval longer than H but shorter than X.
Strict margins also permit a positive slack in the minor-arc exponent. -/
theorem localized_scale_feasible {a b θ : Rat} (ha : a < 1) (hb : 0 < b)
    (hb' : b < 1) (hθ : 0 < θ) (hθ' : θ < 1) :
    (∃ y : Rat, θ < y ∧ a < y ∧ y < 1 ∧ y*b < θ) ↔ a*b < θ := by
  constructor
  · rintro ⟨y, _, ay, _, byθ⟩
    exact Std.lt_trans ((Rat.mul_lt_mul_right hb).mpr ay) byθ
  · intro target
    have atDiv := (Rat.lt_div_iff hb).mpr target
    have thb : θ*b < θ := by
      have u := (Rat.mul_lt_mul_left hθ).mpr hb'
      grind
    have θDiv := (Rat.lt_div_iff hb).mpr thb
    let lo := max a θ
    let hi := min 1 (θ/b)
    have room : lo < hi := by dsimp [lo, hi]; grind
    let y := (lo+hi)/2
    have yl : lo < y := by dsimp [y]; grind
    have yu : y < hi := by dsimp [y]; grind
    refine ⟨y, ?_, ?_, ?_, (Rat.lt_div_iff hb).mp ?_⟩ <;> dsimp [lo, hi] at * <;> grind

end GuthMaynardShort1Plus1
