import SubUnitAndKPPExplicitGRH1Plus1.Layers

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Bounds on integer roots and the maximum exponent, before testing for primality. -/
structure PowerCover (k : Nat) where
  squareRoot : Nat
  cubeRoot : Nat
  exponent : Nat
  squares : k < (squareRoot+1)^2
  cubes : k < (cubeRoot+1)^3
  exponents : k < 2^(exponent+1)

/-- The observed real coefficient must be the actual finite convolution.
The supposition that a particular total lacks a prime pair is absent from all
input fields. The cover size may be chosen uniformly over a block. -/
structure PrimePowerSpectrum (I : List Nat) (D : R) where
  observed : Nat → Coefficient R
  model : Nat → Coefficient R
  weights : Nat → R
  normalization : R
  normNonnegative : 0 ≤ normalization
  support : ∀ i, weights i ≠ 0 → Nat.Prime i ∨ ProperPower i
  cap : Nat → R
  amplitude : ∀ k ∈ I, ∀ i ≤ k, 0 ≤ weights i ∧ weights i ≤ cap k
  coefficient : ∀ k ∈ I, (observed k).re = normalization * convolution weights weights k
  cover : (k : Nat) → PowerCover k
  size : ∀ k ∈ I, normalization*(2*((((cover k).squareRoot+(cover k).exponent*(cover k).cubeRoot):Nat):R)
    *(cap k)^2) ≤ D

theorem PrimePowerSpectrum.missing {I : List Nat} {D : R} (data : PrimePowerSpectrum I D)
    (k : Nat) (hk : k ∈ I) (ex : IsExceptional k) : (data.observed k).re ≤ D := by
  let c := data.cover k
  have card := number_of_proper_powers k c.squareRoot c.cubeRoot c.exponent c.squares c.cubes c.exponents
  have cast := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ card
  have sq := OrderedRing.sq_nonneg (a := data.cap k)
  have wt := OrderedRing.mul_le_mul_of_nonneg_right cast sq
  have strip := power_strip ex data.weights (data.amplitude k hk) (fun i _ => data.support i)
  have bound : convolution data.weights data.weights k ≤
      2*((c.squareRoot+c.exponent*c.cubeRoot : Nat):R)*(data.cap k)^2 := by grind only
  rw [data.coefficient k hk]
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left bound data.normNonnegative) (data.size k hk)

/-- Units Y/1000 for the common spectrum in Section 6. Lower bounds on the
model are uniformly on even targets, independent of which ones are missing. -/
structure GlobalIntegralData (s : RealScale R) (x : R) extends PrimePowerSpectrum (indices s x) (1/100:R) where
  outsideSq : R
  corePrime : R
  coreModel : R
  primeNorm : outsideSq+corePrime^2 ≤ 501/1000
  modelNorm : coreModel^2 ≤ 9/16
  modelLower : ∀ k ∈ indices s x, 4 ≤ k → k%2 = 0 → ∀ b ∈ layers,
    below s x b < k → 1/100+(b.height:R) ≤ (model k).re
  bessel : energy (indices s x) observed model ≤
    ((2/5)^2*outsideSq+(19/250)^2*(corePrime+coreModel)^2) *
    ((1000000*500/637)*s.weight x)

theorem goldbach_global (s : RealScale R) (verified : exceptionalCount s (verifiedLimit R) = 0)
    (integrals : ∀ x : R, verifiedLimit R < x → Nonempty (GlobalIntegralData s x))
    (x : R) (hx : 4 ≤ x) :
    (exceptionalCount s x : R) ≤ (2/3)*s.sqrt x*(s.log x)^3 := by
  apply global_two_thirds s verified _ x hx
  intro y hy
  obtain ⟨d⟩ := integrals y hy
  refine ⟨⟨d.observed, d.model, ?_, ?_⟩⟩
  · intro k hk b hb gate
    obtain ⟨ex,gt⟩ := Bool.and_eq_true_iff.mp gate
    have e := exceptional_spec.mp ex
    have lo := d.modelLower k hk e.1 e.2.1 b hb (of_decide_eq_true gt)
    have hi := d.toPrimePowerSpectrum.missing k hk e
    change (d.observed k).re ≤ (1/100:R) at hi
    grind only
  · have vy : (1:R) ≤ y := by change (4000000000000000000:R) < y at hy; grind
    have pos := s.weight_nonneg vy
    have p := split_energy d.outsideSq d.corePrime d.coreModel d.primeNorm d.modelNorm
    have b := OrderedRing.mul_le_mul_of_nonneg_right p
      (by grind : (0:R) ≤ (1000000*500/637)*s.weight y)
    have := d.bessel
    grind only

/-- Units Y for the compact window. The Fejér integral and the signed
character arc estimate enter independently. -/
structure ShortIntegralData (s : RealScale R) (x h : R)
    extends PrimePowerSpectrum (blockFrequencies s x (x+h)) (1/100000:R) where
  lowZeroNorm : R
  highZeroNorm : R
  remainderNorm : R
  cellNorm : R
  cellNonnegative : 0 ≤ cellNorm
  low : lowZeroNorm ≤ 552
  high : highZeroNorm ≤ 884
  rem : remainderNorm ≤ 20
  minkowski : cellNorm ≤ lowZeroNorm+highZeroNorm+remainderNorm
  intervalMass : R
  intervalPos : 0 ≤ intervalMass
  cells : intervalMass ≤ 6*cellNorm^2+8
  totalMass : R
  totalNorm : totalMass ≤ 12
  modelLower : ∀ k ∈ blockFrequencies s x (x+h), 4 ≤ k → k%2 = 0 →
    (1/100000:R)+9/100 ≤ (model k).re
  localIntegral : energy (blockFrequencies s x (x+h)) observed model ≤
    totalMass*intervalMass*(8*64*(3/2)^3)*shortWeight s x h

theorem goldbach_short (s : RealScale R) (log4 : 1 ≤ s.log 4)
    (integrals : ∀ x h : R, 4 ≤ x → 1024 ≤ h → h ≤ x → verifiedLimit R < x+h →
      Nonempty (ShortIntegralData s x h))
    (x h : R) (hx : 4 ≤ x) (hh : 1 ≤ h) (hle : h ≤ x) :
    (shortCount s x h : R) ≤ 60000000000000*s.sqrt h*(s.log x)^3 := by
  apply short_from_arc_estimates s log4 _ x h hx hh hle
  intro u v hu hv huv ht
  obtain ⟨d⟩ := integrals u v hu hv huv ht
  have cap : d.cellNorm ≤ (1456:R) := by
    have h₁ := d.low; have h₂ := d.high; have h₃ := d.rem; have h₄ := d.minkowski
    grind only
  have sq := square_mono d.cellNonnegative cap
  exact ⟨⟨d.observed, d.model, d.cellNorm^2, d.intervalMass, d.totalMass, by grind only,
    d.intervalPos, d.cells, d.totalNorm,
    (fun k hk ex => d.toPrimePowerSpectrum.missing k hk ex),
    (fun k hk ex => d.modelLower k hk ex.1 ex.2.1), d.localIntegral⟩⟩

end SubUnitAndKPPExplicitGRH1Plus1
