import WideArcPowerSaving1Plus1.Goldbach

namespace WideArcPowerSaving1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem total_sublist {small large : List Nat} (sub : List.Sublist small large) (f : Nat → K)
    (pos : ∀ n ∈ large, 0 ≤ f n) : total small f ≤ total large f := by
  induction sub with
  | slnil => simp
  | cons n sub ih =>
    have tail := ih (fun t mem => pos t (List.mem_cons_of_mem _ mem))
    have head := pos n (by simp)
    simp only [total_cons]
    grind
  | cons_cons n sub ih =>
    have tail := ih (fun t mem => pos t (List.mem_cons_of_mem _ mem))
    simp only [total_cons]
    grind

/-- Quadrature data for the two distinct inputs. The Gram bound describes an
output majorant with a symmetric frequency neighborhood. Norms of the large
input use the whole grid, and the local bound on the small input uses only
minor frequencies. No field postulate about prime distribution is supplied. -/
structure LocalArcData (K : Type) [Field K] [LE K] (xs : List Nat) (residual : Nat → K) where
  grid : List Nat
  minor : List Nat
  rows : List Nat
  longSupport : List Nat
  minorGrid : List.Sublist minor grid
  outputRows : List.Sublist xs rows
  supportDistinct : longSupport.Nodup
  weight : Nat → K
  outputWeight : Nat → K
  f : Nat → K
  g : Nat → K
  longWeight : Nat → K
  cosPhase : Nat → Nat → K
  sinPhase : Nat → Nat → K
  longCos : Nat → Nat → K
  longSin : Nat → Nat → K
  mask : Nat → Nat → K
  k : K
  J : K
  kNonneg : 0 ≤ k
  jNonneg : 0 ≤ J
  weightNonneg : ∀ i ∈ grid, 0 ≤ weight i
  outputNonneg : ∀ n ∈ rows, 0 ≤ outputWeight n
  majorant : ∀ n ∈ xs, 1 ≤ outputWeight n
  fNonneg : ∀ i ∈ minor, 0 ≤ f i
  gNonneg : ∀ i ∈ minor, 0 ≤ g i
  maskNonneg : ∀ i ∈ minor, ∀ j ∈ minor, 0 ≤ mask i j
  symmetric : ∀ i ∈ minor, ∀ j ∈ minor, mask i j = mask j i
  kernel : ∀ i ∈ minor, ∀ j ∈ minor, gram rows outputWeight cosPhase sinPhase i j ≤ k*mask i j
  localMass : ∀ i ∈ minor, total minor (fun j => weight j*mask i j*(f j)^2) ≤ J
  residualCoord : ∀ n ∈ xs, residual n =
    coord minor (fun i => weight i*f i*g i) cosPhase n
  longTransform : ∀ i ∈ grid, (g i)^2 = sqCoeff longSupport longWeight longCos longSin i
  orthogonal : ∀ i ∈ longSupport, ∀ j ∈ longSupport,
    gram grid weight longCos longSin i j = if i = j then 1 else 0

theorem localized_bessel_parseval {xs : List Nat} {r : Nat → K} (b : LocalArcData K xs r) :
    total xs (fun n => (r n)^2) ≤ b.k*b.J*total b.longSupport (fun j => (b.longWeight j)^2) := by
  let z := fun i => b.weight i*b.f i*b.g i
  let en := sqCoeff b.minor z b.cosPhase b.sinPhase
  have nn (n : Nat) : 0 ≤ en n := by
    dsimp [en, sqCoeff]
    have := OrderedRing.sq_nonneg (a := coord b.minor z b.cosPhase n)
    have := OrderedRing.sq_nonneg (a := coord b.minor z b.sinPhase n)
    grind
  have cover := total_le (s := xs) (f := fun n => (r n)^2) (g := fun n => b.outputWeight n*en n)
    (fun n hn => by
      have h₁ := b.residualCoord n hn
      have h₂ := OrderedRing.sq_nonneg (a := coord b.minor z b.sinPhase n)
      have h₃ := OrderedRing.mul_le_mul_of_nonneg_right (b.majorant n hn) (nn n)
      change r n = coord b.minor z b.cosPhase n at h₁
      dsimp [en, sqCoeff] at *
      grind)
  have smooth := total_sublist b.outputRows (fun n => b.outputWeight n*en n)
    (fun n hn => OrderedRing.mul_nonneg (b.outputNonneg n hn) (nn n))
  have loc := localized_bessel b.rows b.minor b.outputWeight b.weight b.f b.g
    b.cosPhase b.sinPhase b.mask b.kNonneg (fun i hi => b.weightNonneg i (b.minorGrid.subset hi))
    b.fNonneg b.gNonneg b.maskNonneg b.symmetric b.kernel b.localMass
  have sub := total_sublist b.minorGrid (fun i => b.weight i*(b.g i)^2)
    (fun i hi => OrderedRing.mul_nonneg (b.weightNonneg i hi) OrderedRing.sq_nonneg)
  have eq : total b.grid (fun i => b.weight i*(b.g i)^2) =
      total b.longSupport (fun j => (b.longWeight j)^2) :=
    (total_congr (fun i hi => congrArg (b.weight i * ·) (b.longTransform i hi))).trans
      (finite_parseval _ _ b.supportDistinct _ _ _ _ b.orthogonal)
  rw [eq] at sub
  exact Std.le_trans cover (Std.le_trans smooth (Std.le_trans loc
    (OrderedRing.mul_le_mul_of_nonneg_left sub (OrderedRing.mul_nonneg b.kNonneg b.jNonneg))))

theorem power_saving_of_local_arcs (weight : Nat → K) (x h y S D A : Nat)
    (drop : Nat → Bool) (major : Nat → K) {gap : K} (positive : 0 < gap)
    (lower : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → drop n = false → gap ≤ major n)
    (discard : (window x h).countP drop * S ≤ D*h)
    (b : LocalArcData K (window x h) (fun n => primeMass weight y n-major n))
    (budget : b.k*b.J*total b.longSupport (fun j => (b.longWeight j)^2)*(S : K) ≤
      (A : K)*(h : K)*gap^2) : exceptions x h * S ≤ (D+A)*h :=
  power_saving_of_energy weight x h y S D A drop major positive lower discard
    (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right (localized_bessel_parseval b)
      (OrderedRing.natCast_nonneg (R := K) (a := S))) budget)

/-- h = floor(x^(a/b)), with a positive denominator and integer inputs. -/
def floorPower (x a b h : Nat) : Prop := 0 < b ∧ h^b ≤ x^a ∧ x^a < (h+1)^b

theorem floorPower_exists_unique (x a : Nat) {b : Nat} (pos : 0 < b) :
    ∃ h, floorPower x a b h ∧ ∀ k, floorPower x a b k → k=h := by
  have existsRoot (z : Nat) : ∃ h : Nat, h^b ≤ z ∧ z < (h+1)^b := by
    induction z with
    | zero => exact ⟨0,by simp [Nat.zero_pow pos],by simp⟩
    | succ z ih =>
      obtain ⟨h,low,high⟩ := ih
      by_cases next : z+1 = (h+1)^b
      · refine ⟨h+1,by omega,?_⟩
        rw [next]
        exact (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt pos)).mpr (by omega)
      · exact ⟨h,by omega,by omega⟩
  obtain ⟨h,low,high⟩ := existsRoot (x^a)
  refine ⟨h,⟨pos,low,high⟩,?_⟩
  rintro k ⟨_,kl,kh⟩
  have p := (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt pos)).mp (Nat.lt_of_le_of_lt kl high)
  have q := (Nat.pow_lt_pow_iff_left (Nat.ne_of_gt pos)).mp (Nat.lt_of_le_of_lt low kh)
  omega

/-- An explicit constant and threshold, uniform over all starts. Each scale is
specified by integer comparisons, so powers carry no rounding convention. -/
def WindowPowerBound (a b c d C x₀ : Nat) : Prop :=
  ∀ x h S, x₀ ≤ x → floorPower x a b h → floorPower x c d S → exceptions x h*S ≤ C*h

structure BlockInput (K : Type) [Field K] [LE K] [LT K] (x h S D A : Nat) where
  y : Nat
  weight : Nat → K
  major : Nat → K
  drop : Nat → Bool
  gap : K
  positive : 0 < gap
  lower : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → drop n = false → gap ≤ major n
  discard : (window x h).countP drop * S ≤ D*h
  arcs : LocalArcData K (window x h) (fun n => primeMass weight y n-major n)
  budget : arcs.k*arcs.J*total arcs.longSupport (fun j => (arcs.longWeight j)^2)*(S : K) ≤
    (A : K)*(h : K)*gap^2

theorem window_power_bound_of_arc_inputs (a b c d D A x₀ : Nat)
    (inputs : ∀ x h S, x₀ ≤ x → floorPower x a b h → floorPower x c d S →
      Nonempty (BlockInput K x h S D A)) : WindowPowerBound a b c d (D+A) x₀ := by
  intro x h S start hscale sscale
  obtain ⟨v⟩ := inputs x h S start hscale sscale
  exact power_saving_of_local_arcs v.weight x h v.y S D A v.drop v.major v.positive v.lower
    v.discard v.arcs v.budget

end WideArcPowerSaving1Plus1
