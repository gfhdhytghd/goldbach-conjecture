import Std

namespace GoldenRoughChowla1Plus1

open Lean.Grind Std in
theorem golden_model {F : Type} [CommRing F] (I W : F) :
    (3*(1+I)^2+(1-I)^2-16*I)*W = 4*(I^2-3*I+1)*W := by grind

open Lean.Grind Std in
theorem golden_root {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
    [LawfulOrderLT F] [OrderedRing F] (s I : F) (hs : 0 < s) (h5 : s^2 = 5) (hi : I ≤ 1) :
    0 < I^2-3*I+1 ↔ 2*I < 3-s := by
  have hb : 0 < 3-2*I+s := by grind
  have eqn : (3-2*I-s)*(3-2*I+s) = 4*(I^2-3*I+1) := by grind
  have hpos := @OrderedRing.mul_pos_iff F _ _ _ _ _ _ (3-2*I-s) (3-2*I+s)
  grind

open Lean.Grind Std in
/-- In particular (3-√5)/2 > 2-√3 in the reals. -/
theorem root_separation {F : Type} [CommRing F] [LE F] [LT F] [IsLinearOrder F]
    [LawfulOrderLT F] [OrderedRing F] (s t : F) (_hs : 0 < s) (ht : 0 < t)
    (h5 : s^2 = 5) (h3 : t^2 = 3) : 2*(2-t) < 3-s := by
  have a : 17 < 10*t := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_nonneg (show 0 ≤ 17-10*t by grind) (show 0 ≤ 17+10*t by grind)
    grind
  have b : 10*s < 24 := by
    apply Classical.byContradiction
    intro h
    have := OrderedRing.mul_nonneg (show 0 ≤ 10*s-24 by grind) (show 0 ≤ 10*s+24 by grind)
    grind
  grind

/-- The strict rational lower cut of (3-√5)/2. -/
def belowGolden (x : Rat) : Prop := 0 < 3-2*x ∧ 5 < (3-2*x)^2

def rootLo : Rat := 38196601125010/100000000000000
def rootHi : Rat := 38196601125011/100000000000000
def gammaLo : Rat := 405652806706/1000000000000
def gammaHi : Rat := 405652806707/1000000000000

theorem golden_isolation : belowGolden rootLo ∧ 0 < 3-2*rootHi ∧ (3-2*rootHi)^2 < 5 := by
  unfold belowGolden
  decide +kernel

theorem cap_of_cut {x : Rat} (h : belowGolden x) : x < rootHi := by
  have hi := golden_isolation.2
  unfold belowGolden at h
  apply Classical.byContradiction
  intro hn
  have := Rat.mul_nonneg (show 0 ≤ (3-2*rootHi)-(3-2*x) by grind)
    (show 0 ≤ (3-2*rootHi)+(3-2*x) by grind)
  grind

def fac : Nat → Rat
  | 0 => 1
  | n+1 => ((n : Rat)+1) * fac n

theorem fac_pos (n : Nat) : 0 < fac n := by
  induction n with
  | zero => decide
  | succ n ih =>
    exact Rat.mul_pos (by have := (show 0 ≤ (n : Rat) from Rat.natCast_nonneg); grind) ih

def partialSeries (t : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n+1 => partialSeries t n + t n

theorem prefix_mono {t : Nat → Rat} (h : ∀ i, 0 ≤ t i) {i j : Nat} (hij : i ≤ j) :
    partialSeries t i ≤ partialSeries t j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst i
    exact Rat.le_refl
  | succ j ih =>
    by_cases hit : i = j+1
    · subst i; exact Rat.le_refl
    · have h₁ := ih (by omega)
      have h₂ := h j
      simp only [partialSeries]
      grind

/-- A nonnegative series represents its supremum. These bounds hold for every
    finite tail, hence also in the order completion of the rationals. -/
theorem series_tail {t : Nat → Rat} (hpos : ∀ i, 0 ≤ t i) (n : Nat) (C : Rat)
    (hC : 0 ≤ C) (step : ∀ j, n ≤ j → t j+C*t (j+1) ≤ C*t j) (k : Nat) :
    partialSeries t k ≤ partialSeries t n + C*t n := by
  by_cases hk : k ≤ n
  · have h := prefix_mono hpos hk
    have e := Rat.mul_nonneg hC (hpos n)
    grind
  · have inv (j : Nat) : partialSeries t (n+j) + C*t (n+j) ≤ partialSeries t n + C*t n := by
      induction j with
      | zero => exact Rat.le_refl
      | succ j ih =>
        have h := step (n+j) (by omega)
        change partialSeries t (n+j) + t (n+j) + C*t (n+j+1) ≤ _
        grind
    have h := inv (k-n)
    have heq : n+(k-n) = k := by omega
    rw [heq] at h
    have hp := Rat.mul_nonneg hC (hpos k)
    grind

def expTerm (x : Rat) (k : Nat) := x^k / fac k
def expSum (x : Rat) (n : Nat) := partialSeries (expTerm x) n

private theorem exp_nonneg {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k :=
  Rat.mul_nonneg (Rat.pow_nonneg hx) (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos k)))

private theorem exp_ratio (x : Rat) (j : Nat) :
    expTerm x (j+1)*((j : Rat)+1) = expTerm x j*x := by
  have h₁ := fac_pos j
  have h₂ := fac_pos (j+1)
  have h₃ := Rat.div_mul_cancel (a := x^(j+1)) (show fac (j+1) ≠ 0 by grind)
  have h₄ := Rat.div_mul_cancel (a := x^j) (show fac j ≠ 0 by grind)
  change expTerm x (j+1) * fac (j+1) = x^(j+1) at h₃
  change expTerm x j * fac j = x^j at h₄
  rw [fac, Rat.pow_succ] at h₃
  have eq := congrArg (· * x) h₄
  apply Rat.le_antisymm
  all_goals
    apply Rat.le_of_mul_le_mul_right (c := fac j) _ h₁
    grind

/-- Taylor lower and upper estimates of exp(x) on the nonnegative half-line. -/
theorem exp_taylor {x : Rat} (hx : 0 ≤ x) (n : Nat) (hn : 2*x ≤ (n : Rat)+1)
    (k : Nat) : expSum x k ≤ expSum x n + 2*expTerm x n := by
  apply series_tail (exp_nonneg hx) n 2 (by decide)
  intro j hj
  have h := exp_ratio x j
  have hj' := Rat.natCast_le_natCast.mpr hj
  have hm := Rat.mul_le_mul_of_nonneg_left
    (show 2*x ≤ (j : Rat)+1 by grind) (exp_nonneg hx j)
  apply Rat.le_of_mul_le_mul_right (c := (j : Rat)+1) _ (by
    have : 0 ≤ (j : Rat) := Rat.natCast_nonneg; grind)
  grind

private theorem expSum_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (k : Nat) :
    expSum x k ≤ expSum y k := by
  have power (j : Nat) : x^j ≤ y^j := by
    induction j with
    | zero => simp only [Rat.pow_zero]; exact Rat.le_refl
    | succ j ih =>
      rw [Rat.pow_succ,Rat.pow_succ]
      exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih hx)
        (Rat.mul_le_mul_of_nonneg_left h (Rat.pow_nonneg (Rat.le_trans hx h)))
  induction k with
  | zero => exact Rat.le_refl
  | succ k ih =>
    change expSum x k + expTerm x k ≤ expSum y k + expTerm y k
    have ht : expTerm x k ≤ expTerm y k := Rat.mul_le_mul_of_nonneg_right (power k)
      (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos k)))
    grind

/-- For g>0, these are strict rational certificates on either side of
    1/(1+exp(root)). The exponential is the supremum of ALL Taylor prefixes
    at ALL nonnegative rational arguments strictly below the algebraic root. -/
def belowGamma (g : Rat) : Prop :=
  0 < g ∧ ∃ U : Rat, g*(1+U) < 1 ∧
    ∀ x : Rat, 0 ≤ x → belowGolden x → ∀ k : Nat, expSum x k ≤ U

def aboveGamma (g : Rat) : Prop :=
  0 < g ∧ ∃ x : Rat, 0 ≤ x ∧ belowGolden x ∧ ∃ k : Nat, 1 < g*(1+expSum x k)

theorem gamma_isolation : belowGamma gammaLo ∧ aboveGamma gammaHi := by
  constructor
  · refine ⟨by decide +kernel, expSum rootHi 14 + 2*expTerm rootHi 14, by decide +kernel, ?_⟩
    intro x hx hc k
    exact Rat.le_trans (expSum_mono hx (Rat.le_of_lt (cap_of_cut hc)) k)
      (exp_taylor (x := rootHi) (by decide +kernel) 14 (by decide +kernel) k)
  · exact ⟨by decide +kernel, rootLo, by decide +kernel, golden_isolation.1, 14, by decide +kernel⟩

end GoldenRoughChowla1Plus1
