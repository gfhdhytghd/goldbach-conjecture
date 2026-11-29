import ExceptionalSetGRH.Witness
import ExceptionalSetGRH.ExceptionalCount
import ExceptionalSetGRH.SeriesBounds

namespace ExceptionalSetGRH
open Std Lean.Grind Field.NormNum Witness
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
local notation "ι" => (ofRat (α := R))

/-- Analytic interface for one block. The Fourier coefficients are divided
by Y, masses by Y log Y, and amplitudes by Y^(3/4) log Y. In particular the
Bessel input retains the separate outside and core energies. -/
structure CircleBlock (s : RealScale R) (y : R) where
  S : Nat → Coefficient R
  H : Nat → Coefficient R
  outsideZero : R
  coreZero : R
  outsideMass : R
  coreS : R
  coreH : R
  singular : Nat → R
  truncated : Nat → R
  convolution : Nat → R
  outsideZeroNonneg : 0 ≤ outsideZero
  coreZeroNonneg : 0 ≤ coreZero
  outsideMassNonneg : 0 ≤ outsideMass
  /-- Radical-free forms of the Poisson and lattice estimates before
      the numerical bounds for Ps, Pz, Q, or U have been applied. -/
  poissonOutside : 3*outsideZero^8 ≤ ι outerPower
  poissonCore : coreZero^4 ≤ ι corePower
  parsevalS : outsideMass+coreS^2 ≤ ι (mass+coreResidual)
  plancherelH : coreH^2 ≤ ι (mass/2)
  bessel : energy (blockFrequencies s (y*(ι rho)^2) y) S H ≤
    ((outsideZero+ι outerResidual)^2*outsideMass +
     (coreZero+ι coreResidual)^2*(coreS+coreH)^2)*s.weight y
  primePowers : ∀ k ∈ blockFrequencies s (y*(ι rho)^2) y,
    IsExceptional k → (S k).re ≤ ι D
  eulerProduct : ∀ k ∈ blockFrequencies s (y*(ι rho)^2) y,
    IsExceptional k → ι rawSingular ≤ singular k
  eulerTail : ∀ k ∈ blockFrequencies s (y*(ι rho)^2) y,
    IsExceptional k → singular k*(1-ι rawTail) ≤ truncated k
  plateau : ∀ k ∈ blockFrequencies s (y*(ι rho)^2) y,
    IsExceptional k → ι overlap ≤ convolution k
  extension : ∀ k ∈ blockFrequencies s (y*(ι rho)^2) y,
    IsExceptional k → convolution k*truncated k - ι rawArc*singular k ≤ (H k).re

/-- The published finite verification and the analytic estimates proved in
SHARPENED_H1.md under Dirichlet GRH. Neither input is a bound on the size
of the exceptional set above the finite verification. -/
structure ExplicitCircleInputs (s : RealScale R) : Prop where
  finiteCheck : ∀ k ≤ cutoff, ¬ IsExceptional k
  circle : ∀ y, (cutoff : R) < y → Nonempty (CircleBlock s y)

private theorem norm_cap {z cap residual budget : R} (hz : 0 ≤ z) (hr : 0 ≤ residual)
    (room : 0 ≤ cap-residual) (h : z^2 ≤ budget) (budgeted : budget ≤ (cap-residual)^2) :
    (z+residual)^2 ≤ cap^2 := by
  have := le_of_sq_le_sq room (Std.le_trans h budgeted)
  exact square_mono (by grind) (by grind)

private theorem CircleBlock.energy_bound {s : RealScale R} {y : R} (B : CircleBlock s y)
    (hy : 1 ≤ y) : energy (blockFrequencies s (y*(ι rho)^2) y) B.S B.H ≤
    (ι U)^2*(ι M*s.weight y) := by
  let cert := bessel_budgets
  have hE := rat_le (R := R) cert.outerSq
  have hC := rat_le (R := R) cert.coreSq
  have rE := rat_nonneg (R := R) cert.outerRoom
  have rC := rat_nonneg (R := R) cert.coreRoom
  rw [ofRat_npow, ofRat_sub] at hE hC
  rw [ofRat_sub] at rE rC
  have eo := Std.le_trans B.poissonOutside (rat_le (R := R) calibration.outer)
  have ec := Std.le_trans B.poissonCore (rat_le (R := R) calibration.core)
  have three : ι (3:Rat) = 3 := (ofNat_eq (α := R) 3).symm
  rw [ofRat_mul, three, ofRat_npow] at eo
  rw [ofRat_npow] at ec
  have z₄ := le_of_sq_le_sq (OrderedRing.sq_nonneg (a := ι (Ps*Pz*Q)))
    (by grind : (B.outsideZero^4)^2 ≤ ((ι (Ps*Pz*Q))^2)^2)
  have ze := le_of_sq_le_sq (rat_nonneg (R := R) calibration.outerPos)
    (by grind : (B.outsideZero^2)^2 ≤ (ι (Ps*Pz*Q))^2)
  have zc := le_of_sq_le_sq (rat_nonneg (R := R) calibration.corePos)
    (by grind : (B.coreZero^2)^2 ≤ (ι (Ps*Pz*Qcore))^2)
  have out := norm_cap B.outsideZeroNonneg (rat_nonneg cert.outerResidualPos)
    rE ze hE
  have inside := norm_cap B.coreZeroNonneg (rat_nonneg cert.coreResidualPos)
    rC zc hC
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right out B.outsideMassNonneg
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right inside
    (OrderedRing.sq_nonneg (a := B.coreS+B.coreH))
  have hsep := rat_lt (R := R) cert.separate
  have hpos := rat_pos (R := R) cert.corePos
  have hd := OrderedRing.mul_pos (a := ι U-ι Ucore) (b := ι U+ι Ucore) (by grind) (by grind)
  have heq := congrArg (ofRat (α := R)) cert.multiplierEq
  simp only [ofRat_mul, ofRat_sub, ofRat_npow] at heq
  have h₃ := split_energy (p := B.coreS) (q := B.coreH) (by grind : (ι Ucore)^2 < (ι U)^2) heq
  have h₄ := OrderedRing.mul_le_mul_of_nonneg_left B.parsevalS (OrderedRing.sq_nonneg (a := ι U))
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_left B.plancherelH (rat_nonneg cert.multiplierPos)
  have h₆ := rat_le (R := R) cert.massBudget
  -- Keep the two mass terms intact to match the analytic interface.
  rw [ofRat_add, ofRat_mul, ofRat_mul, ofRat_mul, ofRat_npow] at h₆
  have hmass : (B.outsideZero+ι outerResidual)^2*B.outsideMass +
      (B.coreZero+ι coreResidual)^2*(B.coreS+B.coreH)^2 ≤ (ι U)^2*ι M := by grind
  have h := OrderedRing.mul_le_mul_of_nonneg_right hmass (s.weight_nonneg hy)
  exact Std.le_trans B.bessel (by grind)

private theorem CircleBlock.main_bound {s : RealScale R} {y : R} (B : CircleBlock s y)
    {k : Nat} (hk : k ∈ blockFrequencies s (y*(ι rho)^2) y) (he : IsExceptional k) :
    ι D + ι g ≤ (B.H k).re := by
  let cert := bessel_budgets
  have h₁ := Std.le_trans (rat_le (R := R) calibration.product) (B.eulerProduct k hk he)
  have hpos := rat_pos (R := R) cert.singularPos
  have hs : 0 ≤ B.singular k := by grind
  have tailRound := OrderedRing.mul_le_mul_of_nonneg_left (rat_le (R := R) calibration.tail) hs
  have arcRound := OrderedRing.mul_le_mul_of_nonneg_right (rat_le (R := R) calibration.arc) hs
  have htRaw := B.eulerTail k hk he
  have h₂ : B.singular k*(1-ι tail) ≤ B.truncated k := by grind
  have h₃ := B.plateau k hk he
  have h₄ := B.extension k hk he
  have hel := rat_pos (R := R) cert.overlapPos
  have ht := rat_lt (R := R) cert.tailSmall
  rw [ofRat_one] at ht
  have hn := OrderedRing.mul_nonneg (a := B.singular k) (b := 1-ι tail) (by grind) (by grind)
  have h₅ := OrderedRing.mul_le_mul_of_nonneg_right h₃ (by grind : 0 ≤ B.truncated k)
  have h₆ := OrderedRing.mul_le_mul_of_nonneg_left h₂ (Preorder.le_of_lt hel)
  have factor := rat_nonneg (R := R) cert.lowerPos
  rw [ofRat_sub, ofRat_mul, ofRat_sub, ofRat_one] at factor
  have h₇ := OrderedRing.mul_le_mul_of_nonneg_right h₁ factor
  have h₈ := rat_le (R := R) cert.gapBudget
  simp only [mainLower, ofRat_mul, ofRat_add, ofRat_sub, ofRat_one] at h₈
  grind

private theorem block_bound {s : RealScale R} {y : R} (B : CircleBlock s y)
    (hy : 4 ≤ y) : (exceptionalCount s y : R) -
      (exceptionalCount s (y*(ι rho)^2) : R) ≤ ι segment*s.weight y := by
  let cert := bessel_budgets
  have hpos := rat_pos (R := R) cert.gapPos
  have h := bessel_reduction _ exceptional B.S B.H (D := ι D) (low := ι D+ι g)
    (B.energy_bound (by grind)) (by grind)
    (fun k hk he => B.primePowers k hk (exceptional_spec.mp he))
    (fun _ hk he => B.main_bound hk (exceptional_spec.mp he))
  have budget := rat_le (R := R) cert.segmentBudget
  simp only [ofRat_mul, ofRat_npow] at budget
  have upper := OrderedRing.mul_le_mul_of_nonneg_right budget (s.weight_nonneg (by grind : 1 ≤ y))
  have hsq := OrderedRing.mul_pos hpos hpos
  have count : ((blockFrequencies s (y*(ι rho)^2) y).countP exceptional : R) ≤
      ι segment*s.weight y := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (c := (ι g)^2) (by grind)).mp
    grind
  have hr := rat_pos (R := R) cert.ratioPos
  have hr1 := rat_lt (R := R) cert.ratioSmall
  rw [ofRat_one] at hr1
  have hrr := square_mono (Preorder.le_of_lt hr) (Preorder.le_of_lt hr1)
  have hnext := OrderedRing.mul_le_mul_of_nonneg_left hrr (by grind : 0 ≤ y)
  have hnon := OrderedRing.mul_nonneg (by grind : 0 ≤ y) (OrderedRing.sq_nonneg (a := ι rho))
  have eqn := count_block s hnon (by grind : y*(ι rho)^2 ≤ y)
  rw [eqn, Semiring.natCast_add]
  grind

/-- K3. The conclusion counts the actual Goldbach exceptions at every real
cutoff, in any ordered-field implementation of the operations in RealScale. -/
theorem goldbach_exceptional_set_explicit (s : RealScale R) (inputs : ExplicitCircleInputs s)
    (X : R) (hX : 4 ≤ X) :
    (exceptionalCount s X : R) ≤ (4859/1000 : R)*s.sqrt X*(s.log X)^3 := by
  let cert := bessel_budgets
  have hcut : (4:R) ≤ (cutoff:R) := by
    have := OrderedRing.natCast_le_natCast_of_le (R := R) 4 cutoff (by decide +kernel)
    simpa only [← Semiring.ofNat_eq_natCast] using this
  have base : exceptionalCount s (cutoff:R) = 0 := by
    unfold exceptionalCount
    apply List.countP_eq_zero.mpr
    intro k hk
    have hn := List.mem_range.mp hk
    have fl := s.floor_le (cutoff:R) (by grind)
    have le := OrderedRing.le_of_natCast_le_natCast _ _ fl
    have h := inputs.finiteCheck k (by omega)
    simp [exceptional, h]
  have hr1 := rat_lt (R := R) cert.ratioSmall
  rw [ofRat_one] at hr1
  have budget := rat_le (R := R) cert.globalBudget
  rw [ofRat_mul, ofRat_sub, ofRat_one] at budget
  have total := geometric_telescoping s (exceptionalCount s) hcut (rat_pos cert.ratioPos) hr1
    (rat_nonneg (Rat.le_of_lt cert.coefficientPos)) budget (fun ha hab => count_mono s ha hab) base
    (fun y hy => let ⟨B⟩ := inputs.circle y hy; block_bound B (by grind)) X hX
  have castC : ι C0 = (4859/1000:R) := by
    have num : C0.num = Int.ofNat 4859 := by decide +kernel
    have den : C0.den = 1000 := by decide +kernel
    unfold ofRat
    rw [num, den, Int.ofNat_eq_natCast, Ring.intCast_natCast,
        ← Semiring.ofNat_eq_natCast, ← Semiring.ofNat_eq_natCast]
  rw [castC] at total
  unfold RealScale.weight at total
  grind

end ExceptionalSetGRH
