import GuthMaynardShort1Plus1.Primes

namespace GuthMaynardShort1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def latticePairs (x h n : Nat) : List Nat :=
  (List.range (n+1)).filter fun i => selected .centered x h i && selected .centered x h (n-i)

theorem lattice_floor {x h n : Nat} (short : 2*h ≤ x) (hn : n ∈ window x h) :
    h ≤ (latticePairs x h n).length := by
  have ⟨hx,hend,_,_⟩ := mem_window.mp hn
  have sub : List.range' (x/2+1) h ⊆ latticePairs x h n := by
    intro i hi
    obtain ⟨lo,hi⟩ := List.mem_range'_1.mp hi
    simp only [latticePairs, List.mem_filter, List.mem_range, selected, Bool.and_eq_true,
      decide_eq_true_eq]
    omega
  simpa only [List.length_range'] using (List.nodup_range' 1).length_le_of_subset sub

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- In the real specialization these functions are the natural logarithm (log 0 = 0),
real exponentiation and the binary Goldbach singular series. -/
structure Scale (K : Type) [Field K] [LE K] where
  log : Nat → K
  realPower : Nat → K → K
  singular : Nat → K
  log_nonneg : ∀ n, 0 ≤ log n
  log_mono : ∀ i j, i ≤ j → log i ≤ log j
  singular_floor : ∀ n, 4 ≤ n → n % 2 = 0 → 1 ≤ singular n

def PowerWindow (s : Scale K) (θ : K) (x h : Nat) : Prop :=
  (h : K) ≤ s.realPower x θ ∧ s.realPower x θ < (h : K)+1

def unitSize (kind : Shape) (x h : Nat) : Nat := match kind with
  | .centered => h
  | .unrestricted => x

def model (s : Scale K) (kind : Shape) (x h n : Nat) : K :=
  let integerFactor := match kind with
    | .centered => (latticePairs x h n).length
    | .unrestricted => n
  (integerFactor : K) * s.singular n

theorem model_floor (s : Scale K) (kind : Shape) {x h n : Nat} (hs : 2*h ≤ x)
    (hn : n ∈ window x h) : (unitSize kind x h : K) ≤ model s kind x h n := by
  have ⟨hx,_,h4,he⟩ := mem_window.mp hn
  have ss := s.singular_floor n h4 he
  cases kind with
  | centered =>
    have count := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (lattice_floor hs hn)
    have bound := OrderedRing.mul_le_mul_of_nonneg_left ss
      (OrderedRing.natCast_nonneg (R := K) (a := (latticePairs x h n).length))
    dsimp [unitSize, model]
    grind
  | unrestricted =>
    have count := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (Nat.le_of_lt hx)
    have bound := OrderedRing.mul_le_mul_of_nonneg_left ss (OrderedRing.natCast_nonneg (R := K) (a := n))
    dsimp [unitSize, model]
    grind

/-- Real major-arc coefficients on the target block. Symmetric arcs give real coefficients.
The minor coefficient is defined by subtraction so it refers to the same convolution. -/
structure ArcCoefficients (K : Type) where
  major : (precision x h n : Nat) → K

noncomputable def minor (s : Scale K) (kind : Shape) (arc : ArcCoefficients K)
    (a x h n : Nat) : K := convolution kind s.log x h n - arc.major a x h n

def majorEnergy (s : Scale K) (kind : Shape) (arc : ArcCoefficients K) (a x h : Nat) : K :=
  total (window x h) fun n => (arc.major a x h n - model s kind x h n)^2

/-- Positive integration on the minor arcs. For a long single sum use
density = |S|² and local α = ∫_{minor ∩ [α-1/(2h), α+1/(2h)]} |S(β)|² dβ. -/
structure LocalMass (K : Type) [Field K] [LE K] where
  points : Type
  integral : (points → K) → K
  monotone : ∀ f g, (∀ t, f t ≤ g t) → integral f ≤ integral g
  scale_right : ∀ f c, integral (fun t => f t*c) = integral f*c
  density : points → K
  nearby : points → K
  nonnegative : ∀ t, 0 ≤ density t

theorem local_mass_bound (m : LocalMass K) {globalCap localCap : K}
    (positive : 0 ≤ localCap) (g : m.integral m.density ≤ globalCap)
    (l : ∀ t, m.nearby t ≤ localCap) :
    m.integral (fun t => m.density t * m.nearby t) ≤ globalCap*localCap := by
  have bound := m.monotone _ _ (fun t =>
    OrderedRing.mul_le_mul_of_nonneg_left (l t) (m.nonnegative t))
  rw [m.scale_right] at bound
  exact Std.le_trans bound (OrderedRing.mul_le_mul_of_nonneg_right g positive)

/-- Two different Fourier estimates for short supported sums and long supported sums.
In the localized case the kernel inequality is the short-window Bessel/Poisson estimate.
Its localMass is the mass in a frequency interval of length 1/h on the minor arcs. -/
inductive MinorEstimate (xs : List Nat) (h : Nat) (coeff : Nat → K) (budget : K) : Shape → Prop
  | centered (s : FourierSpace K) (v : s.V) (peak secondMoment : K)
      (projection : ∀ n ∈ xs, coeff n = s.inner v (s.basis n))
      (fourth : s.inner v v ≤ peak^2 * secondMoment)
      (saving : peak^2 * secondMoment ≤ budget) : MinorEstimate xs h coeff budget .centered
  | unrestricted (m : LocalMass K) (kernelConstant globalCap localCap : K)
      (kernelPositive : 0 ≤ kernelConstant) (capPositive : 0 ≤ localCap)
      (poisson : total xs (fun n => (coeff n)^2) ≤ kernelConstant * (h : K) *
        m.integral (fun t => m.density t * m.nearby t))
      (parseval : m.integral m.density ≤ globalCap) (localized : ∀ t, m.nearby t ≤ localCap)
      (saving : kernelConstant * (h : K) * globalCap * localCap ≤ budget) :
      MinorEstimate xs h coeff budget .unrestricted

theorem minor_energy {kind : Shape} {xs : List Nat} {h : Nat} {coeff : Nat → K} {budget : K}
    (hx : xs.Nodup) (est : MinorEstimate xs h coeff budget kind) :
    total xs (fun n => (coeff n)^2) ≤ budget := by
  cases est with
  | centered s v peak mass proj fourth saving =>
    have replace : total xs (fun n => (coeff n)^2) =
        total xs (fun n => (s.inner v (s.basis n))^2) := by
      apply congrArg List.sum
      exact List.map_congr_left fun i hi => by rw [proj i hi]
    rw [replace]
    exact Std.le_trans (finite_bessel s xs hx v) (Std.le_trans fourth saving)
  | unrestricted m k g l hk hl poisson parseval localized saving =>
    have hi := local_mass_bound m hl parseval localized
    have bound := OrderedRing.mul_le_mul_of_nonneg_left hi
      (OrderedRing.mul_nonneg hk (OrderedRing.natCast_nonneg (R := K) (a := h)))
    grind

noncomputable def discrepancy (s : Scale K) (kind : Shape) (x h n : Nat) : K :=
  convolution kind s.log x h n - model s kind x h n

theorem mean_square (s : Scale K) (kind : Shape) (arc : ArcCoefficients K) (a x h : Nat)
    {budget : K} (small : MinorEstimate (window x h) h (minor s kind arc a x h) budget kind) :
    total (window x h) (fun n => (discrepancy s kind x h n)^2) ≤
      2*(majorEnergy s kind arc a x h+budget) := by
  let m := fun n => arc.major a x h n - model s kind x h n
  let r := minor s kind arc a x h
  have each (n : Nat) : (discrepancy s kind x h n)^2 ≤ 2*((m n)^2+(r n)^2) := by
    have diff : discrepancy s kind x h n = m n + r n := by dsimp [m, r, minor, discrepancy]; grind
    have := OrderedRing.sq_nonneg (a := m n - r n)
    rw [diff]
    grind
  have bound := total_le (xs := window x h) (fun i _ => each i)
  rw [total_split] at bound
  have sm := minor_energy (window_nodup x h) small
  change total (window x h) (fun n => (r n)^2) ≤ budget at sm
  change _ ≤ 2*(total (window x h) (fun n => (m n)^2)+budget)
  grind

/-- The finite conclusion controls the weighted sum of two actual primes and
extracts witnesses outside the very same exceptional set. -/
theorem strip_and_count (s : Scale K) (kind : Shape) (arc : ArcCoefficients K) (a x h : Nat)
    {d budget : K} (hd : 0 < d)
    (small : MinorEstimate (window x h) h (minor s kind arc a x h) budget kind)
    (allowance : ∀ n ∈ window x h, powerBudget s.log n ≤ d)
    (floor : ∀ n ∈ window x h, 2*d < model s kind x h n) :
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧
      (E.length : K)*d^2 ≤ 2*(majorEnergy s kind arc a x h+budget) ∧
      ∀ n ∈ window x h, n ∉ E →
        representation kind n h ∧
        -(2*d) ≤ primeConvolution kind s.log x h n - model s kind x h n ∧
        primeConvolution kind s.log x h n - model s kind x h n ≤ 2*d := by
  classical
  let diff := discrepancy s kind x h
  let E := outliers (window x h) diff d
  refine ⟨E, List.filter_sublist.subset, List.Pairwise.filter _ (window_nodup x h),
    Std.le_trans (outlier_charge _ _ (Std.le_of_lt hd)) (mean_square s kind arc a x h small), ?_⟩
  intro n hn good
  have close : ¬(diff n < -d ∨ d < diff n) := by
    intro far
    exact good (List.mem_filter.mpr ⟨hn, decide_eq_true far⟩)
  have ⟨hx,_,h4,_⟩ := mem_window.mp hn
  have ⟨below,above⟩ := prime_power_stripping kind s.log s.log_nonneg s.log_mono x h n (by omega)
  have pp := allowance n hn
  have mf := floor n hn
  dsimp [diff, discrepancy] at close
  have positive : 0 < primeConvolution kind s.log x h n := by grind
  exact ⟨prime_pair_of_positive kind s.log hx positive, by grind, by grind⟩

end GuthMaynardShort1Plus1
