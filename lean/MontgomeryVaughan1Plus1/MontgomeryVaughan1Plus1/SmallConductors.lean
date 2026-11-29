import MontgomeryVaughan1Plus1.Basic

namespace MontgomeryVaughan1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- The seven signed nontrivial fundamental discriminants with conductor dividing 24. -/
inductive SmallD where | neg3 | neg4 | pos8 | neg8 | pos12 | pos24 | neg24 deriving DecidableEq

def SmallD.modulus : SmallD → Nat
  | .neg3 => 3 | .neg4 => 4 | .pos8 | .neg8 => 8
  | .pos12 => 12 | .pos24 | .neg24 => 24

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Character sums over a full period beginning at residue 1; zeros are omitted. -/
def period (d : SmallD) (w : Nat → R) (a : Nat) : R :=
  match d with
  | .neg3 => w a - w (a+1)
  | .neg4 => w a - w (a+2)
  | .pos8 => w a - w (a+2) - w (a+4) + w (a+6)
  | .neg8 => w a + w (a+2) - w (a+4) - w (a+6)
  | .pos12 => w a - w (a+4) - w (a+6) + w (a+10)
  | .pos24 => w a + w (a+4) - w (a+6) - w (a+10) - w (a+12) - w (a+16) + w (a+18) + w (a+22)
  | .neg24 => w a + w (a+4) + w (a+6) + w (a+10) - w (a+12) - w (a+16) - w (a+18) - w (a+22)

/-- Elementary properties of w(n)=n^(-sigma) on positive integers, 1/2 ≤ sigma ≤ 1.
The last inequality says that each fixed positive difference decreases in n. -/
structure PowerWeightWindow (w : Nat → R) : Prop where
  unit : w 1 = 1
  upper : ∀ n : Nat, 0 < n → (n : R) * w n ^ 2 ≤ 1
  lower : ∀ n : Nat, 0 < n → 1 ≤ (n : R) * w n
  decreasing : ∀ a h, 0 < a → w (a+h) ≤ w a
  convex : ∀ a h k, 0 < a → w (a+k) - w (a+k+h) ≤ w a - w (a+h)

theorem period_nonneg {w : Nat → R} (h : PowerWeightWindow w) (d : SmallD) {a : Nat} (ha : 0 < a) :
    0 ≤ period d w a := by
  have mon := h.decreasing
  have cv := h.convex
  cases d with
  | neg3 => have := mon a 1 ha; grind [period]
  | neg4 => have := mon a 2 ha; grind [period]
  | pos8 => have := cv a 2 4 ha; grind [period]
  | neg8 => have := mon a 4 ha; have := mon (a+2) 4 (by omega); grind [period]
  | pos12 => have := cv a 4 6 ha; grind [period]
  | pos24 => have := cv a 6 12 ha; have := cv (a+4) 6 12 (by omega); grind [period]
  | neg24 =>
    have := mon a 12 ha; have := mon (a+4) 12 (by omega)
    have := mon (a+6) 12 (by omega); have := mon (a+10) 12 (by omega)
    grind [period]

private theorem weight_upper {v b n : R} (hb : 0 ≤ b) (hn : 0 < n)
    (h : n*v^2 ≤ 1) (hc : 1 ≤ n*b^2) : v ≤ b := by
  apply Classical.byContradiction
  intro no
  have h1 : 0 < v-b := by grind
  have h2 : 0 < v+b := by grind
  have pos := OrderedRing.mul_pos h1 h2
  have pos' := OrderedRing.mul_pos hn pos
  grind

/-- A direct rational lower bound for the first Dirichlet block, uniform in sigma. -/
theorem first_period {w : Nat → R} (hw : PowerWeightWindow w) (d : SmallD) :
    1/16 ≤ period d w 1 := by
  have w1 := hw.unit
  have h2 := weight_upper (b := (3/4:R)) (by grind) (by grind) (hw.upper 2 (by decide)) (by grind)
  have h3 := weight_upper (b := (3/5:R)) (by grind) (by grind) (hw.upper 3 (by decide)) (by grind)
  have h5 := weight_upper (b := (9/20:R)) (by grind) (by grind) (hw.upper 5 (by decide)) (by grind)
  have h7 := weight_upper (b := (2/5:R)) (by grind) (by grind) (hw.upper 7 (by decide)) (by grind)
  have h13 := weight_upper (b := (3/10:R)) (by grind) (by grind) (hw.upper 13 (by decide)) (by grind)
  have lo7 := hw.lower 7 (by decide)
  have lo11 := hw.lower 11 (by decide)
  have lo19 := hw.lower 19 (by decide)
  cases d with
  | neg8 => have := hw.decreasing 3 4 (by decide); grind [period]
  | pos24 => have := hw.convex 5 6 12 (by decide); grind [period]
  | neg24 =>
    have := hw.decreasing 5 12 (by decide); have := hw.decreasing 7 12 (by decide)
    have := hw.decreasing 11 12 (by decide); grind [period]
  | _ => grind [period]

def partialPeriods (d : SmallD) (w : Nat → R) : Nat → R
  | 0 => 0
  | k+1 => partialPeriods d w k + period d w (1+k*d.modulus)

theorem partial_lower {w : Nat → R} (h : PowerWeightWindow w) (d : SmallD) (k : Nat) :
    1/16 ≤ partialPeriods d w (k+1) := by
  induction k with
  | zero => have := first_period h d; simp [partialPeriods]; grind
  | succ k ih =>
    have := period_nonneg h d (a := 1+(k+1)*d.modulus) (by omega)
    rw [partialPeriods]
    grind

/-- Only the upper half of the usual limit definition is required. No sign hypothesis on L. -/
theorem smallConductor_L_positive {w : Nat → R} (h : PowerWeightWindow w) (d : SmallD) (L : R)
    (limit : ∀ e : R, 0 < e → ∃ K : Nat, ∀ k ≥ K, partialPeriods d w k < L+e) :
    1/16 ≤ L := by
  apply Classical.byContradiction
  intro bad
  have pos : 0 < (1/16:R)-L := by grind
  obtain ⟨K,hK⟩ := limit _ pos
  have upper := hK (K+1) (by omega)
  have lower := partial_lower h d K
  grind

end MontgomeryVaughan1Plus1
