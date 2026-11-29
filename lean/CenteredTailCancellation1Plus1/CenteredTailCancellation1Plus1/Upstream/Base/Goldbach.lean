import CenteredTailCancellation1Plus1.Upstream.Base.Packets
import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.Physical
import CenteredTailCancellation1Plus1.Upstream.Base.Foundation.Singular

namespace AB1
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- small is the small-modulus cutoff (it can have a smooth transition);
its exact complement weights BOTH critical Vaughan terms. -/
structure Target (R : Type) [Field R] (N : Nat) where
  profile : DeltaProfile R
  w : Nat → R
  W : R
  small : Nat → R
  pole : Nat → R
  integral : R
  cutoff : Nat
  chosenCutoff : cutoff^64 ≤ N^15 ∧ N^15 < (cutoff+1)^64
  x : R
  pi : R
  traces : Packets R N
  degenerate : R
  truncation : R

def smallCentered {N} (l : PrimeLog R) (d : Target R N) : R :=
  sum (N+1) fun q => d.small q * (physical d.profile l d.w (vonMangoldt l.L) N q - d.pole q)

def critical {N} (l : PrimeLog R) (d : Target R N) (f : Nat → R) : R :=
  sum (N+1) fun q => (1-d.small q) * physical d.profile l d.w f N q

def criticalPole {N} (d : Target R N) : R :=
  sum (N+1) fun q => (1-d.small q)*d.pole q

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem physical_split [IsCharP R 0] {N} (l : PrimeLog R) (d : Target R N)
    (hn : normal d.profile N ≠ 0) :
    representation l d.w N = sum (N+1) d.pole + smallCentered l d +
      (critical l d (typeI l d.cutoff d.cutoff) - criticalPole d) +
      critical l d (typeII l d.cutoff d.cutoff) := by
  rw [← delta_representation d.profile l d.w N hn]
  unfold smallCentered critical criticalPole
  simp only [← sum_add,← sum_sub]
  apply sum_congr
  intro q _
  have := physical_vaughan d.profile l d.w d.cutoff d.cutoff N q
  grind

structure Costs (R : Type) where
  pole : R
  mixed : R
  doubleZero : R
  localTerm : R
  typeIAndPole : R
  highLevelConstant : R
  mobiusConstant : R
  offAndTail : R
  nonunitAndDegenerate : R

/-- Analytic matching and effective numerical inputs at this N. The trace
formula, RH and its constants are not axioms of the Lean package. -/
structure Inputs {N : Nat} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N) (c : Costs R) : Prop where
  normalNonzero : normal d.profile N ≠ 0
  weights : ∀ a ≤ N, 0 ≤ d.w a ∧ d.w a ≤ d.W
  integralPos : 0 < d.integral
  rootPositive : 0 < d.x
  root : (N:R) = d.x^512
  pole : (N:R)*d.integral*singularSeries C N - c.pole ≤ sum (N+1) d.pole
  smallModulusGRH : ∃ z1 z2 loc : R,
    smallCentered l d = z2-2*z1+loc ∧ z1 ≤ c.mixed ∧ -c.doubleZero ≤ z2 ∧ -c.localTerm ≤ loc
  typeI : -c.typeIAndPole ≤ critical l d (typeI l d.cutoff d.cutoff) - criticalPole d
  matching : critical l d (typeII l d.cutoff d.cutoff) = d.traces.total + d.degenerate + d.truncation
  highLevel : HighLevelLargeSieve (N:R) d.x (d.traces.part d.pi .highLevel) c.highLevelConstant
  smallLevel : ZetaRHMobiusBound (N:R) d.x (d.traces.part d.pi .smallLevel) c.mobiusConstant
  offRidge : -c.offAndTail ≤ d.traces.part d.pi .offRidge + d.truncation
  remainder : -c.nonunitAndDegenerate ≤ d.traces.part d.pi .largeG + d.degenerate

/-- A one-sided, pointwise price for the sole remaining regular ridge.
It tests the effective overlap at every target, including the first one
past the external finite check. -/
def RidgeBudget {N : Nat} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N) (c : Costs R) : Prop :=
  stripCap l d.W N + c.pole + 2*c.mixed + c.doubleZero + c.localTerm + c.typeIAndPole +
    (c.highLevelConstant+c.mobiusConstant)*d.x^462 + c.offAndTail + c.nonunitAndDegenerate <
    (N:R)*d.integral*(2*C.value) + d.traces.part d.pi .ridge

theorem ridge_implies_positive_surplus [IsCharP R 0] {N : Nat} (even : 2 ∣ N)
    (l : PrimeLog R) (C : TwinProduct R) (d : Target R N) (c : Costs R)
    (h : Inputs l C d c) (budget : RidgeBudget l C d c) :
    stripCap l d.W N < representation l d.w N := by
  have pos := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := R) (a := N))
    (Std.le_of_lt h.integralPos)
  have main := OrderedRing.mul_le_mul_of_nonneg_left (singular_series_positive C N even).2 pos
  have pole := h.pole
  obtain ⟨z1,z2,loc,eqn,mix,zeros,localLower⟩ := h.smallModulusGRH
  have ti := h.typeI
  have low := (low_frequency_saving _ _ _ _ _ _ h.rootPositive h.root h.highLevel h.smallLevel).1
  have off := h.offRidge
  have remn := h.remainder
  rw [physical_split l d h.normalNonzero,eqn,h.matching,partition d.traces d.pi]
  unfold RidgeBudget at budget
  grind

def Pair (N : Nat) : Prop := ∃ p q, TrackQ.Prime p ∧ TrackQ.Prime q ∧ p+q=N

theorem strong_binary_goldbach_of_ridge [IsCharP R 0]
    (l : PrimeLog R) (C : TwinProduct R) (data : (N : Nat) → Target R N) (costs : Nat → Costs R)
    (finite : ∀ N, 4 ≤ N → N ≤ 4*10^18 → 2 ∣ N → Pair N)
    (upstream : ∀ N, 4*10^18 < N → 2 ∣ N → Inputs l C (data N) (costs N))
    (ridge : ∀ N, 4*10^18 < N → 2 ∣ N → RidgeBudget l C (data N) (costs N)) :
    ∀ N, 4 ≤ N → 2 ∣ N → ∃ p q, TrackQ.Prime p ∧ TrackQ.Prime q ∧ p+q=N := by
  intro N four even
  by_cases small : N ≤ 4*10^18
  · exact finite N four small even
  · have big : 4*10^18 < N := by omega
    have h := upstream N big even
    obtain ⟨p,q,hp,hq,_,_,he⟩ := vonMangoldt_to_true_primes_1plus1 l (data N).w (data N).W
      (by omega : 6 ≤ N) even h.weights
      (ridge_implies_positive_surplus even l C _ _ h (ridge N big even))
    exact ⟨p,q,hp,hq,he.symm⟩

end AB1
