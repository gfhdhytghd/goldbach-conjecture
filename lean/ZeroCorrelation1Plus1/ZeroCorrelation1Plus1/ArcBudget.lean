import ZeroCorrelation1Plus1.Basic

namespace ZeroCorrelation1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def units (q : Nat) : List Nat := (List.range q).filter (fun a => a.gcd q == 1)

def fractions (order : Nat) : List (Nat × Nat) :=
  (List.range order).flatMap fun j => (units (j+1)).map fun a => (j+1, a)

/-- One reduced numerator. The two weights already contain the powers of log X.
The coherent variance is measured BEFORE dividing by the totient. -/
structure FareyArc (R : Type) [Field R] [LE R] [LT R] where
  denominator : Nat
  numerator : Nat
  phi : R
  totient_eq : phi = ((units denominator).length : R)
  coherent : R
  variance : R
  mixedWeight : R
  fourthWeight : R
  mixed : R
  fourth : R
  phi_pos : 0 < phi
  variance_nonneg : 0 ≤ variance
  mixedWeight_nonneg : 0 ≤ mixedWeight
  fourthWeight_nonneg : 0 ≤ fourthWeight
  explicitFormula : phi * variance ≤ 2 * coherent + 2 * phi
  localMixed : mixed ≤ (16 * variance) * mixedWeight
  peak : R
  mass : R
  mass_nonneg : 0 ≤ mass
  normalizedSobolev : peak ≤ 53 * variance
  integralMass : mass ≤ 2 * variance
  integrateFourth : fourth ≤ (peak * mass) * fourthWeight

/-- The calibration is one in normalized units. Replacing the RHS by phi²
leaves a factor depending on the denominator after division. -/
def CoherentDPC (a : FareyArc R) : Prop := a.coherent ≤ a.phi

theorem variance_le_four (a : FareyArc R) (h : CoherentDPC a) : a.variance ≤ 4 := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (a := a.variance) (b := 4) a.phi_pos).mp
  have := a.explicitFormula
  unfold CoherentDPC at h
  grind

/-- Split core and complement integrals. All four spectral integrals are
normalized by X². The two fourth-moment pieces share the same total. -/
structure ArcIntegrals (R : Type) [Field R] [LE R] [LT R] (L : R) where
  arcs : List (FareyArc R)
  order : Nat
  enumeration : arcs.map (fun a => (a.denominator, a.numerator)) = fractions order
  coreFourth : R
  outerFourth : R
  outerModel : R
  major : R
  minor : R
  core_nonneg : 0 ≤ coreFourth
  outer_nonneg : 0 ≤ outerFourth
  fourthSplit : coreFourth + outerFourth ≤ total arcs FareyArc.fourth
  majorSplit : major ≤ 8 * total arcs FareyArc.mixed + 2 * coreFourth
  minorSplit : minor ≤ 8 * outerFourth + 8 * outerModel
  modelTail : outerModel ≤ 128 * L^6
  mixedWeights : total arcs FareyArc.mixedWeight ≤ 4 * L^6
  fourthWeights : total arcs FareyArc.fourthWeight ≤ 8 * L^9

theorem farey_sums_on {L : R} (arcs : List (FareyArc R))
    (wm : total arcs FareyArc.mixedWeight ≤ 4*L^6)
    (wf : total arcs FareyArc.fourthWeight ≤ 8*L^9)
    (dpc : ∀ a ∈ arcs, CoherentDPC a) :
    total arcs FareyArc.mixed ≤ 256*L^6 ∧ total arcs FareyArc.fourth ≤ 13568*L^9 := by
  have hm : ∀ a ∈ arcs, a.mixed ≤ 64 * a.mixedWeight := by
    intro a ha
    have hv := variance_le_four a (dpc a ha)
    have fac : 16 * a.variance ≤ 64 := by grind
    exact Std.le_trans a.localMixed (OrderedRing.mul_le_mul_of_nonneg_right fac a.mixedWeight_nonneg)
  have hf : ∀ a ∈ arcs, a.fourth ≤ 1696 * a.fourthWeight := by
    intro a ha
    have hv := variance_le_four a (dpc a ha)
    have hp := a.normalizedSobolev
    have hm := a.integralMass
    have lower := OrderedRing.mul_le_mul_of_nonneg_right
      (show a.peak ≤ 212 by grind) a.mass_nonneg
    have fac : a.peak * a.mass ≤ 1696 := by grind
    exact Std.le_trans a.integrateFourth (OrderedRing.mul_le_mul_of_nonneg_right fac a.fourthWeight_nonneg)
  have sumM := total_le hm
  have sumF := total_le hf
  rw [total_mul] at sumM sumF
  grind

private theorem sixth_le_ninth {L : R} (hL : 1 ≤ L) : L^6 ≤ L^9 := by
  have hs := sq_mono (a := (1:R)) (b := L) (by grind) hL
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right hs (c := L) (by grind)
  have hp := OrderedRing.mul_nonneg (a := L^3-1) (b := (L^3)^2) (by grind) OrderedRing.sq_nonneg
  grind

private theorem total_filter_le {ι : Type} (xs : List ι) (p : ι → Bool) (f : ι → R)
    (nonneg : ∀ a, 0 ≤ f a) : total (xs.filter p) f ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have := nonneg a
    cases h : p a <;> simp [total, h] at ih ⊢ <;> grind

def coreArcs {L : R} (b : ArcIntegrals R L) (cutoff : Nat) :=
  b.arcs.filter (fun a => a.denominator ≤ cutoff)

/-- Local version: no coherent estimate on denominators above the major cutoff. -/
theorem major_from_core_DPC {L : R} (b : ArcIntegrals R L) (cutoff : Nat) (hL : 1 ≤ L)
    (localSplit : b.major ≤ 8*total (coreArcs b cutoff) FareyArc.mixed +
      2*total (coreArcs b cutoff) FareyArc.fourth)
    (dpc : ∀ a ∈ coreArcs b cutoff, CoherentDPC a) : b.major ≤ 29184*L^9 := by
  have wm := total_filter_le b.arcs (fun a => decide (a.denominator ≤ cutoff))
    FareyArc.mixedWeight FareyArc.mixedWeight_nonneg
  have wf := total_filter_le b.arcs (fun a => decide (a.denominator ≤ cutoff))
    FareyArc.fourthWeight FareyArc.fourthWeight_nonneg
  obtain ⟨hm,hf⟩ := farey_sums_on (coreArcs b cutoff) (Std.le_trans wm b.mixedWeights)
    (Std.le_trans wf b.fourthWeights) dpc
  have := sixth_le_ninth hL
  grind

theorem major_arc_L2 {L : R} (b : ArcIntegrals R L) (hL : 1 ≤ L)
    (dpc : ∀ a ∈ b.arcs, CoherentDPC a) : b.major ≤ 29184 * L^9 := by
  obtain ⟨hm,hf⟩ := farey_sums_on b.arcs b.mixedWeights b.fourthWeights dpc
  have h := sixth_le_ninth hL
  have hs := b.fourthSplit
  have ho := b.outer_nonneg
  have hj := b.majorSplit
  grind

theorem full_arc_L2 {L : R} (b : ArcIntegrals R L) (hL : 1 ≤ L)
    (dpc : ∀ a ∈ b.arcs, CoherentDPC a) : b.major + b.minor ≤ 111616 * L^9 := by
  obtain ⟨hm,hf⟩ := farey_sums_on b.arcs b.mixedWeights b.fourthWeights dpc
  have h := sixth_le_ninth hL
  have hs := b.fourthSplit
  have hc := b.core_nonneg
  have hj := b.majorSplit
  have hn := b.minorSplit
  have ht := b.modelTail
  grind

/-- The exact arithmetic behind the two energies and the cost of one exception. -/
theorem rational_certificate :
    (8 * (16 * 4) * 4 + 2 * (106 * 4^2) * 8 : Rat) = 29184 ∧
    (8 * (16 * 4) * 4 + 8 * (106 * 4^2) * 8 + 8 * 128 : Rat) = 111616 ∧
    (111616 / (13/32 - 1/32)^2 : Rat) = 7143424 / 9 := by
  decide +kernel

end ZeroCorrelation1Plus1
