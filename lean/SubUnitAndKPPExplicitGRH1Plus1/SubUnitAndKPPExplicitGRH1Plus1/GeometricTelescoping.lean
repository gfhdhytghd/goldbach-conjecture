import SubUnitAndKPPExplicitGRH1Plus1.BesselReduction
import Init.Grind.Ordered.Field

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Only the following ordinary real-function laws are needed in pure Std.
The floor specification also supplies the Archimedean property. -/
structure RealScale (R : Type) [Field R] [LE R] [LT R] where
  floorNat : R → Nat
  floor_le : ∀ x, 0 ≤ x → (floorNat x : R) ≤ x
  lt_succ : ∀ x, x < ((floorNat x + 1 : Nat) : R)
  sqrt : R → R
  sqrt_nonneg : ∀ x, 0 ≤ x → 0 ≤ sqrt x
  sqrt_sq : ∀ x, 0 ≤ x → (sqrt x)^2 = x
  log : R → R
  log_one : log 1 = 0
  log_mono : ∀ {x y}, 0 < x → x ≤ y → log x ≤ log y

def RealScale.weight (s : RealScale R) (x : R) := s.sqrt x * (s.log x)^3

theorem RealScale.weight_nonneg (s : RealScale R) {x : R} (hx : 1 ≤ x) : 0 ≤ s.weight x := by
  have h := s.log_mono (x := 1) (by grind) hx
  rw [s.log_one] at h
  have h2 := OrderedRing.sq_nonneg (a := s.log x)
  have h3 := OrderedRing.mul_nonneg h2 h
  exact OrderedRing.mul_nonneg (s.sqrt_nonneg _ (by grind)) (by grind)

/-- The square-root and logarithm factors are contracted separately. -/
theorem RealScale.weight_contract (s : RealScale R) {r x : R}
    (hr : 0 < r) (hr1 : r < 1) (hx : 0 ≤ x) (hy : 1 ≤ x*r^2) :
    s.weight (x*r^2) ≤ r * s.weight x := by
  have r_sq := square_mono (Preorder.le_of_lt hr) (Preorder.le_of_lt hr1)
  have hxy : x*r^2 ≤ x := by
    have := OrderedRing.mul_le_mul_of_nonneg_left r_sq hx
    grind
  have hlog : s.log (x*r^2) ≤ s.log x := s.log_mono (by grind) hxy
  have hly := s.log_mono (x := 1) (by grind) hy
  rw [s.log_one] at hly
  have hroot := s.sqrt_sq x hx
  have hroot' := s.sqrt_sq (x*r^2) (by grind)
  have hpos := s.sqrt_nonneg x hx
  have hpos' := s.sqrt_nonneg (x*r^2) (by grind)
  have hrpos := OrderedRing.mul_nonneg (Preorder.le_of_lt hr) hpos
  have heq : s.sqrt (x*r^2) = r*s.sqrt x := by
    have hprod : (s.sqrt (x*r^2) - r*s.sqrt x)*(s.sqrt (x*r^2) + r*s.sqrt x) = 0 := by
      grind
    rcases (Field.of_mul_eq_zero hprod) with h | h <;> grind
  have hs := square_mono hly hlog
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right hs hly
  have h2 := OrderedRing.mul_le_mul_of_nonneg_left hlog (OrderedRing.sq_nonneg (a := s.log x))
  have hc : (s.log (x*r^2))^3 ≤ (s.log x)^3 := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_left hc hrpos
  unfold weight
  rw [heq]
  grind

/-- K2. Parameterize any geometric ratio α > 1 by r = 1 / sqrt α.
The budget form Cseg ≤ C₀(1-r) avoids a division. Induction covers all
real cutoffs, including a last block that straddles the verified range. -/
theorem geometric_telescoping (s : RealScale R) (E : R → Nat)
    {cut r Cseg C₀ : R} (hcut : 4 ≤ cut) (hr : 0 < r) (hr1 : r < 1)
    (hC : 0 ≤ C₀) (budget : Cseg ≤ C₀*(1-r))
    (mono : ∀ {a b}, 0 ≤ a → a ≤ b → E a ≤ E b) (finiteCheck : E cut = 0)
    (segment : ∀ y, cut < y → (E y : R) - (E (y*r^2) : R) ≤ Cseg*s.weight y)
    (X : R) (hX : 4 ≤ X) : (E X : R) ≤ C₀*s.weight X := by
  let step := (1-r^2)*cut
  have r2pos := OrderedRing.sq_nonneg (a := r)
  have prod := OrderedRing.mul_pos (a := 1-r) (b := 1+r) (by grind) (by grind)
  have hstep : 0 < step := OrderedRing.mul_pos (by grind) (by grind)
  have base {x : R} (hx : 0 ≤ x) (h : x ≤ cut) : E x = 0 := by
    have := mono hx h
    omega
  have inductionBound (n : Nat) : ∀ y : R, 4 ≤ y → y ≤ cut+(n:R)*step →
      (E y : R) ≤ C₀*s.weight y := by
    induction n with
    | zero =>
      intro y hy h
      rw [base (by grind) (by grind [Semiring.natCast_zero])]
      rw [Semiring.natCast_zero]
      exact OrderedRing.mul_nonneg hC (s.weight_nonneg (by grind))
    | succ n ih =>
      intro y hy hbound
      have hw := s.weight_nonneg (x := y) (by grind)
      by_cases h : cut < y
      · have inc := segment y h
        have hy' := OrderedRing.mul_nonneg (a := y) (by grind) r2pos
        have hdec := OrderedRing.mul_le_mul_of_nonneg_right
          (Preorder.le_of_lt h) (c := 1-r^2) (by grind)
        have next : y*r^2 ≤ cut + (n:R)*step := by
          rw [Semiring.natCast_succ] at hbound
          dsimp [step] at *
          grind
        have money := OrderedRing.mul_le_mul_of_nonneg_right budget hw
        by_cases hs : 4 ≤ y*r^2
        · have prev := ih _ hs next
          have sh := s.weight_contract hr hr1 (by grind) (by grind : 1 ≤ y*r^2)
          have := OrderedRing.mul_le_mul_of_nonneg_left sh hC
          grind
        · have hz := base hy' (by grind)
          rw [hz, Semiring.natCast_zero] at inc
          have := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hC (Preorder.le_of_lt hr)) hw
          grind
      · rw [base (by grind) (by grind), Semiring.natCast_zero]
        exact OrderedRing.mul_nonneg hC hw
  let n := s.floorNat ((X-cut)/step) + 1
  have hn : (X-cut)/step ≤ (n:R) := Preorder.le_of_lt (s.lt_succ _)
  rw [Field.div_eq_mul_inv] at hn
  have hn' := OrderedRing.mul_le_mul_of_nonneg_right hn (Preorder.le_of_lt hstep)
  rw [Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hstep), Semiring.mul_one] at hn'
  exact inductionBound n X hX (by grind)

/-- The conventional α-parameterization, with an actual quotient budget. -/
theorem geometric_telescoping_alpha (s : RealScale R) (E : R → Nat)
    {cut α Cseg C₀ : R} (hcut : 4 ≤ cut) (hα : 1 < α) (hC : 0 ≤ C₀)
    (budget : Cseg / (1 - s.sqrt (1/α)) ≤ C₀)
    (mono : ∀ {a b}, 0 ≤ a → a ≤ b → E a ≤ E b) (finiteCheck : E cut = 0)
    (segment : ∀ y, cut < y → (E y : R) - (E (y/α) : R) ≤ Cseg*s.weight y)
    (X : R) (hX : 4 ≤ X) : (E X : R) ≤ C₀*s.weight X := by
  let r := s.sqrt (1/α)
  have ha : 0 < α := by grind
  have inv := Field.IsOrdered.inv_pos_iff.mpr ha
  have oneDiv : (1:R)/α = α⁻¹ := by rw [Field.div_eq_mul_inv, Semiring.one_mul]
  have p : 0 < 1/α := oneDiv ▸ inv
  have rnon := s.sqrt_nonneg _ (Preorder.le_of_lt p)
  have rsq : r^2 = 1/α := s.sqrt_sq _ (Preorder.le_of_lt p)
  have hr : 0 < r := by
    change 0 ≤ r at rnon
    by_cases h : r = 0 <;> grind
  have less : 1/α < 1 := by
    apply (Field.IsOrdered.mul_lt_mul_iff_of_pos_right ha).mp
    rw [Field.div_mul_cancel (Preorder.ne_of_gt ha), Semiring.one_mul]
    exact hα
  have hr1 : r < 1 := by
    apply Classical.byContradiction
    intro bad
    have := square_mono (a := (1:R)) (b := r) (by grind) (by grind)
    grind
  have den : 0 < 1-r := by grind
  have money := OrderedRing.mul_le_mul_of_nonneg_right budget (Preorder.le_of_lt den)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt den)] at money
  apply geometric_telescoping s E hcut hr hr1 hC money mono finiteCheck _ X hX
  intro y hy
  rw [rsq, oneDiv, ← Field.div_eq_mul_inv]
  exact segment y hy

end SubUnitAndKPPExplicitGRH1Plus1
