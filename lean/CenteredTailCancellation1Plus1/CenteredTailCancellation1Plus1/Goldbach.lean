import CenteredTailCancellation1Plus1.Physical

namespace AD2
open Std Lean.Grind TrackQ TrackQ.Dirichlet Dispersion AB1
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

abbrev FactorFilter := Nat → Nat → Nat → Bool

def allFactors : FactorFilter := fun _ _ _ => true

def selectedActive {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) (keep : FactorFilter) : R :=
  sum (N+1) fun q => (1-d.small q) * physical d.profile l d.w
    (maskedII l d.cutoff d.cutoff fun a v _ =>
      if keep q a v then decide (c.sector q (a*v) = .active) else false) N q

structure Completion (R : Type) (c : Cuts) where
  count : Nat
  rows : Fin count → Row R c
  errorAt : FactorFilter → R

def Completion.selected {c} (b : Completion R c) (keep : FactorFilter) : R :=
  sum b.count fun i => if hi : i < b.count then
    let row := b.rows ⟨i,hi⟩
    if keep row.q row.a row.v then row.mass else 0 else 0

structure Prices (R : Type) where
  pole : R
  mixed : R
  doubleZero : R
  localTerm : R
  typeI : R
  short : R
  zero : R
  lower : R
  truncation : R

/-- Effective statements at one target. The geometric matching concerns the active
small-g component only. The large-g column is defined by the original finite kernel. -/
structure Evidence {N : Nat} (l : PrimeLog R) (C : TwinProduct R)
    (d : Target R N) (c : Cuts) (b : Completion R c) (p : Prices R) : Prop where
  normalNonzero : normal d.profile N ≠ 0
  weights : ∀ a ≤ N, 0 ≤ d.w a ∧ d.w a ≤ d.W
  integralPos : 0 < d.integral
  pole : (N:R)*d.integral*singularSeries C N - p.pole ≤ sum (N+1) d.pole
  smallModulus : ∃ z1 z2 loc : R, smallCentered l d = z2-2*z1+loc ∧
    z1 ≤ p.mixed ∧ -p.doubleZero ≤ z2 ∧ -p.localTerm ≤ loc
  typeI : -p.typeI ≤ critical l d (typeI l d.cutoff d.cutoff) - criticalPole d
  short : -p.short ≤ geometric l d c .short
  admissible : ∀ i : Fin b.count, let row := b.rows i
    row.q ≤ N ∧ d.cutoff < row.a ∧ d.cutoff < row.v ∧ row.a*row.v ≤ N
  matching : ∀ keep : FactorFilter, selectedActive l d c keep = b.selected keep + b.errorAt keep
  zero : -p.zero ≤ freqMass b.count b.rows .zero
  lower : -p.lower ≤ freqMass b.count b.rows .lower
  truncation : -p.truncation ≤ b.errorAt allFactors

def reserve {N : Nat} (l : PrimeLog R) (C : TwinProduct R)
    (d : Target R N) {c : Cuts} (b : Completion R c) (p : Prices R) : R :=
  (N:R)*d.integral*(2*C.value) + freqMass b.count b.rows .upper -
    (stripCap l d.W N + p.pole + 2*p.mixed + p.doubleZero + p.localTerm +
      p.typeI + p.short + p.zero + p.lower + p.truncation)

theorem signed_surplus [IsCharP R 0] {N} (even : 2 ∣ N) (l : PrimeLog R)
    (C : TwinProduct R) (d : Target R N) (c : Cuts) (b : Completion R c) (p : Prices R)
    (ev : Evidence l C d c b p) :
    reserve l C d b p + geometric l d c .tail ≤ representation l d.w N - stripCap l d.W N := by
  have pos := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := R) (a := N))
    (Std.le_of_lt ev.integralPos)
  have main := OrderedRing.mul_le_mul_of_nonneg_left (singular_series_positive C N even).2 pos
  obtain ⟨z1,z2,loc,eqn,h1,h2,h3⟩ := ev.smallModulus
  have hp := ev.pole
  have hi := ev.typeI
  have hs := ev.short
  have hz := ev.zero
  have hl := ev.lower
  have ho := ev.truncation
  have matchAll : geometric l d c .active = rowTotal b.count b.rows + b.errorAt allFactors :=
    ev.matching allFactors
  rw [physical_split l d ev.normalNonzero, physical_partition l d c, matchAll,
      frequency_partition, eqn]
  unfold reserve
  grind

/-- Explicit finite squared radius for a fixed target, with no asymptotic assertion. -/
def tailEnergy {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) : R :=
  energy (N+1) (primeColumn l d) * energy (N+1) (tailColumn l d c)

theorem tail_squared {N} (l : PrimeLog R) (d : Target R N) (c : Cuts) :
    (geometric l d c .tail)^2 ≤ tailEnergy l d c := by
  rw [tail_pairing]
  exact bilinear_cauchy ..

private theorem inside_radius {v e : R} (hv : 0 < v) (h : e^2 < v^2) : 0 < v+e := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_nonneg (show 0 ≤ -e-v by grind) (show 0 ≤ -e+v by grind)
  grind

/-- The signed test can exploit correlation of the tail with the upper ridge. -/
theorem pair_of_signed_margin [IsCharP R 0] {N} (hn : 6 ≤ N) (even : 2 ∣ N) (l : PrimeLog R)
    (C : TwinProduct R) (d : Target R N) (c : Cuts) (b : Completion R c) (p : Prices R)
    (ev : Evidence l C d c b p) (budget : 0 < reserve l C d b p + geometric l d c .tail) :
    ∃ a b, TrackQ.Prime a ∧ TrackQ.Prime b ∧ 2 ≤ a ∧ 2 ≤ b ∧ a+b=N := by
  have h := signed_surplus even l C d c b p ev
  obtain ⟨a,b,ha,hb,_,_,he⟩ := vonMangoldt_to_true_primes_1plus1 l d.w d.W hn even ev.weights
    (show stripCap l d.W N < representation l d.w N by grind)
  exact ⟨a,b,ha,hb,ha.1,hb.1,he.symm⟩

/-- The one-sided margin retains the sign of both the physical tail and the upper ridge. -/
theorem two_prime_goldbach_of_signed [IsCharP R 0] (l : PrimeLog R) (C : TwinProduct R)
    (data : (N : Nat) → Target R N) (cuts : Nat → Cuts)
    (b : (N : Nat) → Completion R (cuts N)) (prices : Nat → Prices R)
    (finite : ∀ N, 4 ≤ N → N ≤ 4*10^18 → 2 ∣ N → AB1.Pair N)
    (inputs : ∀ N, 4*10^18 < N → 2 ∣ N → Evidence l C (data N) (cuts N) (b N) (prices N))
    (margin : ∀ N, 4*10^18 < N → 2 ∣ N →
      0 < reserve l C (data N) (b N) (prices N) + geometric l (data N) (cuts N) .tail) :
    ∀ N, 4 ≤ N → 2 ∣ N → ∃ a b, TrackQ.Prime a ∧ TrackQ.Prime b ∧ 2 ≤ a ∧ 2 ≤ b ∧ a+b=N := by
  intro N hn even
  by_cases small : N ≤ 4*10^18
  · obtain ⟨a,b',ha,hb,he⟩ := finite N hn small even
    exact ⟨a,b',ha,hb,ha.1,hb.1,he⟩
  · have big : 4*10^18 < N := by omega
    exact pair_of_signed_margin (by omega) even l C (data N) (cuts N) (b N) (prices N)
      (inputs N big even) (margin N big even)

/-- An all-even sufficient condition with a calculated Cauchy radius. -/
theorem two_prime_goldbach_of_energy [IsCharP R 0] (l : PrimeLog R) (C : TwinProduct R)
    (data : (N : Nat) → Target R N) (cuts : Nat → Cuts)
    (b : (N : Nat) → Completion R (cuts N)) (prices : Nat → Prices R)
    (finite : ∀ N, 4 ≤ N → N ≤ 4*10^18 → 2 ∣ N → AB1.Pair N)
    (inputs : ∀ N, 4*10^18 < N → 2 ∣ N → Evidence l C (data N) (cuts N) (b N) (prices N))
    (margin : ∀ N, 4*10^18 < N → 2 ∣ N → let v := reserve l C (data N) (b N) (prices N)
      0 < v ∧ tailEnergy l (data N) (cuts N) < v^2) :
    ∀ N, 4 ≤ N → 2 ∣ N → ∃ a b, TrackQ.Prime a ∧ TrackQ.Prime b ∧ 2 ≤ a ∧ 2 ≤ b ∧ a+b=N := by
  apply two_prime_goldbach_of_signed l C data cuts b prices finite inputs
  intro N big even
  obtain ⟨pos,energyBound⟩ := margin N big even
  exact inside_radius pos (Std.lt_of_le_of_lt (tail_squared l (data N) (cuts N)) energyBound)

end AD2
