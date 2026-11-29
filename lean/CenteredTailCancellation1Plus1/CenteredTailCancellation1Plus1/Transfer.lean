import CenteredTailCancellation1Plus1.Goldbach
import CenteredTailCancellation1Plus1.PrimeDecomposition

namespace AE3
open Std Lean.Grind TrackQ Dirichlet Dispersion AB1 AD2
attribute [local instance] Semiring.natCast Ring.intCast

theorem pole_transfer {R : Type} [CommRing R] (typeI pole tail : R) :
    (typeI-pole)+tail = typeI+(tail-pole) := by grind

theorem endpoint_transfer {R : Type} [CommRing R] (i small tail s left right : R) :
    (i+small+tail)*s-left*right =
      i*s+small*s+(tail-left)*s+left*(s-right) := by grind

theorem symmetric_transfer {R : Type} [CommRing R] (i small tail s pole : R)
    (splitSum : s = i+small+tail) :
    s*s-pole*pole = (i+small+(tail-pole))*(s+pole) := by grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Coordinatewise error prices yield an energy bound before the prime endpoint is paired.
Coordinates may be flattened primitive samples (real and imaginary parts separately). -/
theorem centered_sample_energy (K : Nat) (sample price : Nat → R)
    (bound : ∀ i < K, -price i ≤ sample i ∧ sample i ≤ price i) :
    energy K sample ≤ energy K price := by
  apply sum_mono
  intro i hi
  have h := bound i hi
  have := OrderedRing.mul_nonneg (show 0 ≤ price i - sample i by grind)
    (show 0 ≤ price i + sample i by grind)
  grind

theorem centered_sample_pair (K : Nat) (sample right price : Nat → R)
    (bound : ∀ i < K, -price i ≤ sample i ∧ sample i ≤ price i) :
    (pairing K sample right)^2 ≤ energy K price * energy K right :=
  Std.le_trans (bilinear_cauchy ..) (OrderedRing.mul_le_mul_of_nonneg_right
    (centered_sample_energy K sample price bound) (sum_nonneg fun i _ =>
      OrderedRing.sq_nonneg (a := right i)))

/-- A one-endpoint continuous pole can be supplied in the same physical n-coordinate
as the original tail. Both sides use exactly the same supplied column. -/
def centeredTail {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) (poleColumn : Nat → R) : R :=
  pairing (N+1) (primeColumn l d) (fun n => tailColumn l d c n - poleColumn n)

def rightCorrection {N} (l : PrimeLog R) (d : Target R N) (poleColumn : Nat → R) : R :=
  pairing (N+1) (primeColumn l d) poleColumn - criticalPole d

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem physical_transfer {N} (l : PrimeLog R) (d : Target R N) (c : Cuts)
    (poleColumn : Nat → R) :
    geometric l d c .tail - criticalPole d =
      centeredTail l d c poleColumn + rightCorrection l d poleColumn := by
  rw [tail_pairing]
  unfold centeredTail rightCorrection pairing
  have distribute (x y z : R) : x*(y-z) = x*y-x*z := by grind
  simp only [distribute,sum_sub]
  grind

/-- Bounds at one target. Type I is priced directly. The right endpoint correction
and the signed centered tail occur explicitly in the final margin. -/
structure CenteredEvidence {N} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N)
    (c : Cuts) (b : Completion R c) (p : Prices R) : Prop where
  normalNonzero : normal d.profile N ≠ 0
  weights : ∀ a ≤ N, 0 ≤ d.w a ∧ d.w a ≤ d.W
  integralPos : 0 < d.integral
  pole : (N:R)*d.integral*singularSeries C N - p.pole ≤ sum (N+1) d.pole
  smallModulus : ∃ z1 z2 loc : R, smallCentered l d = z2-2*z1+loc ∧
    z1 ≤ p.mixed ∧ -p.doubleZero ≤ z2 ∧ -p.localTerm ≤ loc
  typeIDirect : -p.typeI ≤ critical l d (typeI l d.cutoff d.cutoff)
  short : -p.short ≤ geometric l d c .short
  admissible : ∀ i : Fin b.count, let row := b.rows i
    row.q ≤ N ∧ d.cutoff < row.a ∧ d.cutoff < row.v ∧ row.a*row.v ≤ N
  matching : ∀ keep : FactorFilter, selectedActive l d c keep = b.selected keep + b.errorAt keep
  zero : -p.zero ≤ freqMass b.count b.rows .zero
  lower : -p.lower ≤ freqMass b.count b.rows .lower
  truncation : -p.truncation ≤ b.errorAt allFactors

theorem centered_surplus [IsCharP R 0] {N} (even : 2 ∣ N) (l : PrimeLog R)
    (C : TwinProduct R) (d : Target R N) (c : Cuts) (b : Completion R c) (p : Prices R)
    (ev : CenteredEvidence l C d c b p) (poleColumn : Nat → R) :
    reserve l C d b p + centeredTail l d c poleColumn + rightCorrection l d poleColumn ≤
      representation l d.w N - stripCap l d.W N := by
  have pos := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := R) (a := N))
    (Std.le_of_lt ev.integralPos)
  have main := OrderedRing.mul_le_mul_of_nonneg_left (singular_series_positive C N even).2 pos
  obtain ⟨z1,z2,loc,eqn,h1,h2,h3⟩ := ev.smallModulus
  have hp := ev.pole
  have hi := ev.typeIDirect
  have hs := ev.short
  have hz := ev.zero
  have hl := ev.lower
  have ho := ev.truncation
  have identity := physical_transfer l d c poleColumn
  have matching : geometric l d c .active = rowTotal b.count b.rows + b.errorAt allFactors :=
    ev.matching allFactors
  rw [physical_split l d ev.normalNonzero,physical_partition l d c,matching,frequency_partition,eqn]
  unfold reserve
  grind

theorem strong_binary_goldbach_of_centered_tail [IsCharP R 0] (l : PrimeLog R) (C : TwinProduct R)
    (data : (N : Nat) → Target R N) (cuts : Nat → Cuts)
    (b : (N : Nat) → Completion R (cuts N)) (prices : Nat → Prices R) (poleColumn : Nat → Nat → R)
    (finite : ∀ N, 4 ≤ N → N ≤ 4*10^18 → 2 ∣ N → AB1.Pair N)
    (inputs : ∀ N, 4*10^18 < N → 2 ∣ N → CenteredEvidence l C (data N) (cuts N) (b N) (prices N))
    (margin : ∀ N, 4*10^18 < N → 2 ∣ N →
      0 < reserve l C (data N) (b N) (prices N) +
        centeredTail l (data N) (cuts N) (poleColumn N) + rightCorrection l (data N) (poleColumn N)) :
    ∀ N, 4 ≤ N → 2 ∣ N → ∃ a b, TrackQ.Prime a ∧ TrackQ.Prime b ∧ 2 ≤ a ∧ 2 ≤ b ∧ a+b=N := by
  intro N hn even
  by_cases small : N ≤ 4*10^18
  · obtain ⟨a,b,ha,hb,he⟩ := finite N hn small even
    exact ⟨a,b,ha,hb,ha.1,hb.1,he⟩
  · have big : 4*10^18 < N := by omega
    have ev := inputs N big even
    have h := centered_surplus even l C (data N) (cuts N) (b N) (prices N) ev (poleColumn N)
    have hm := margin N big even
    obtain ⟨a,b',ha,hb,_,_,eqn⟩ := vonMangoldt_to_true_primes_1plus1 l (data N).w (data N).W
      (by omega : 6 ≤ N) even ev.weights
      (show stripCap l (data N).W N < representation l (data N).w N by grind)
    exact ⟨a,b',ha,hb,ha.1,hb.1,eqn.symm⟩

end AE3
