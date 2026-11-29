import ZeroCorrelation1Plus1.ArcBudget
import ZeroCorrelation1Plus1.PrimePowerBudget

namespace ZeroCorrelation1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Bessel for the real coefficient projection, with one fixed spectral gap per exception. -/
theorem count_by_energy (ks : List Nat) (diff : Nat → R)
    (gap : ∀ k ∈ ks, exceptional k = true → 3/8 ≤ diff k) :
    9 * (ks.countP exceptional : R) ≤ 64 * total ks (fun k => (diff k)^2) := by
  induction ks with
  | nil => simp [total, Semiring.natCast_zero, Semiring.mul_zero]
  | cons k ks ih =>
    have ht := ih (fun j hj => gap j (by simp [hj]))
    by_cases hk : exceptional k = true
    · have hh := sq_mono (a := (3/8 : R)) (by grind) (gap k (by simp) hk)
      simp only [total, List.map_cons, List.sum_cons] at ht ⊢
      simp [hk, Semiring.natCast_succ]
      grind
    · have hh := OrderedRing.sq_nonneg (a := diff k)
      simp only [total, List.map_cons, List.sum_cons] at ht ⊢
      simp [hk]
      grind

/-- Fourier weights and Bessel's inequality for the actual integer frequencies.
The scale in the model and the two integrals divides the original coefficients by x. -/
structure CircleBlock (s : Scale R) (x : R) where
  integrals : ArcIntegrals R (s.log x)
  weight : Nat → R
  model : Nat → R
  support : ∀ m, weight m ≠ 0 → Prime m ∨ ProperPrimePower m
  cubeBound : Nat → Nat
  pairCap : R
  cap_nonneg : 0 ≤ pairCap
  cube_lt : ∀ k ∈ block s x, k < (cubeBound k + 1)^3
  pair_le : ∀ k ∈ block s x, ∀ i ≤ k, weight i * weight (k-i) ≤ pairCap
  powerAllowance : ∀ k ∈ block s x,
    (((2*(k.sqrt + k.log2*cubeBound k) : Nat) : R) * pairCap) / x ≤ 1/32
  singular : Nat → R
  truncation : R
  extension : R
  truncation_le : truncation ≤ 1/16
  extension_le : extension ≤ 1/16
  singular_ge : ∀ k ∈ block s x, k % 2 = 0 → 1 ≤ singular k
  pole : ∀ k ∈ block s x, k % 2 = 0 →
    singular k * ((1-truncation)/2 - extension) ≤ model k
  bessel : total (block s x) (fun k => (model k - convolution k weight / x)^2) ≤
    integrals.major + integrals.minor

/-- Inputs from the explicit formula, the uniform coherent second moment for both
weights on all Farey cells, Fourier analysis, and the verified finite base. -/
structure ExplicitGRHPlusDPCInputs (s : Scale R) where
  finiteBase : exceptionalCount s ((2:R)^61) = 0
  data : ∀ x, (2:R)^60 ≤ x → CircleBlock s x
  coherent : ∀ x hx, ∀ a ∈ (data x hx).integrals.arcs, CoherentDPC a

theorem charge_block {s : Scale R} {x : R} (b : CircleBlock s x) (hx : 0 < x) :
    9*((block s x).countP exceptional : R) ≤ 64*(b.integrals.major+b.integrals.minor) := by
  have gap (k : Nat) (hk : k ∈ block s x) (he : exceptional k = true) :
      3/8 ≤ b.model k - convolution k b.weight / x := by
    obtain ⟨hk4,even,missing⟩ := (exceptional_iff _).mp he
    have cap := powerMass_le_explicit (by omega : 0 < k) (b.cube_lt k hk) b.cap_nonneg (b.pair_le k hk)
    have pp := b.powerAllowance k hk
    have normalized := OrderedRing.mul_le_mul_of_nonneg_right cap
      (Field.IsOrdered.inv_nonneg_iff.mpr (show 0 ≤ x by grind))
    rw [Field.div_eq_mul_inv] at pp
    have hs := b.singular_ge k hk even
    have ht := b.truncation_le
    have hext := b.extension_le
    have hpole := b.pole k hk even
    have floor := OrderedRing.mul_le_mul_of_nonneg_right hs
      (show 0 ≤ (1-b.truncation)/2-b.extension by grind)
    rw [convolution_eq_powerMass b.support missing, Field.div_eq_mul_inv]
    grind
  have count := count_by_energy (block s x) _ gap
  have bessel := b.bessel
  grind

/-- Core-only coherent variance suffices if the minor integral is supplied separately. -/
theorem polylog_if_minor_absorbed {s : Scale R} {x K : R} (b : CircleBlock s x)
    (hx : 0 < x) (hL : 1 ≤ s.log x) (cutoff : Nat)
    (localSplit : b.integrals.major ≤ 8*total (coreArcs b.integrals cutoff) FareyArc.mixed +
      2*total (coreArcs b.integrals cutoff) FareyArc.fourth)
    (dpc : ∀ a ∈ coreArcs b.integrals cutoff, CoherentDPC a)
    (minor : b.integrals.minor ≤ K*(s.log x)^9) :
    ((block s x).countP exceptional : R) ≤ (64/9)*(29184+K)*(s.log x)^9 := by
  have maj := major_from_core_DPC b.integrals cutoff hL localSplit dpc
  have cost := charge_block b hx
  grind

theorem polylog_dyadic {s : Scale R} (inputs : ExplicitGRHPlusDPCInputs s)
    {x : R} (hx : 2 ≤ x) :
    ((block s x).countP exceptional : R) ≤ (7143424/9) * (s.log x)^9 := by
  by_cases large : (2:R)^60 ≤ x
  · let b := inputs.data x large
    have energy := full_arc_L2 b.integrals (s.log_large x large) (inputs.coherent x large)
    have count := charge_block b (by grind : 0 < x)
    grind
  · have capped := count_mono s (a := 2*x) (b := (2:R)^61) (by grind) (by grind)
    rw [inputs.finiteBase, count_double s (by grind : 0 ≤ x)] at capped
    have hz : (block s x).countP exceptional = 0 := by omega
    rw [hz, Semiring.natCast_zero]
    have hl := s.log_nonneg x (by grind)
    have h9 := OrderedRing.mul_nonneg (a := ((s.log x)^4)^2) (b := s.log x)
      OrderedRing.sq_nonneg hl
    grind

private theorem pow_mono_nonneg {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    0 ≤ a^n ∧ a^n ≤ b^n := by
  induction n with
  | zero => simp [Semiring.pow_zero, OrderedRing.zero_le_one]
  | succ n ih =>
    obtain ⟨hp,hm⟩ := ih
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_right hm ha
    have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hab (Std.le_trans hp hm)
    simp only [Semiring.pow_succ]
    exact ⟨OrderedRing.mul_nonneg hp ha, Std.le_trans h₁ h₂⟩

private theorem log_step {a b : R} (ha : 0 ≤ a) (step : a + 1/2 ≤ b) :
    2*a^10 + a^9 ≤ 2*b^10 := by
  obtain ⟨hp,hm⟩ := pow_mono_nonneg ha (show a ≤ b by grind) 9
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right step hp
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_left hm (show 0 ≤ b by grind)
  grind

/-- The dyadic descent costs one logarithm and covers every real cutoff. -/
theorem polylog_all_cutoffs {s : Scale R} (inputs : ExplicitGRHPlusDPCInputs s)
    (X : R) (hX : 4 ≤ X) : (exceptionalCount s X : R) ≤ (14286848/9) * (s.log X)^10 := by
  have descend : ∀ k : Nat, ∀ y : R, s.floorNat y = k → 4 ≤ y →
      (exceptionalCount s y : R) ≤ (14286848/9) * (s.log y)^10 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro y hyfloor hy
      by_cases base : y ≤ (2:R)^61
      · have hz := count_mono s (by grind : 0 ≤ y) base
        rw [inputs.finiteBase] at hz
        rw [show exceptionalCount s y = 0 by omega, Semiring.natCast_zero]
        have := OrderedRing.sq_nonneg (a := (s.log y)^5)
        grind
      · let x := y/2
        have hxy : 2*x = y := by dsimp [x]; grind
        have hx : 4 ≤ x := by grind
        have hf := s.floor_le x (by grind)
        have hf' := s.lt_succ y
        have hlt : ((s.floorNat x + 1 : Nat) : R) < ((s.floorNat y + 1 : Nat) : R) := by
          rw [Semiring.natCast_succ]
          grind
        have hn := OrderedRing.lt_of_natCast_lt_natCast (R := R) _ _ hlt
        have prev := ih (s.floorNat x) (by omega) x rfl hx
        have inc := polylog_dyadic inputs (x := x) (by grind)
        have count := count_double s (by grind : 0 ≤ x)
        rw [hxy] at count
        have grow := log_step (s.log_nonneg x (by grind)) (s.log_double x (by grind))
        rw [hxy] at grow
        rw [count, Semiring.natCast_add]
        grind
  exact descend _ X rfl hX

end ZeroCorrelation1Plus1
