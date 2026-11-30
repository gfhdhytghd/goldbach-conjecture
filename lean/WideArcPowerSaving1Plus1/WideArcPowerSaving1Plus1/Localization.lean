import WideArcPowerSaving1Plus1.Transfer
import WideArcPowerSaving1Plus1.Schedule

namespace WideArcPowerSaving1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

/-- A representation on every retained even integer converts an explicit
conductor obstruction to a bound for actual two-prime exceptions. -/
theorem conductor_branch {x h d c a b : Nat} (hh : 0 < h) (hc : 0 < c)
    (hd : 0 < d) (ab : a ≤ b) (cut : h^a ≤ (c*d)^b)
    (reps : ∀ n ∈ window x h, 4 ≤ n → n%2 = 0 → ¬ d ∣ n → Goldbach n) :
    (exceptions x h)^b ≤ (2*c)^b*h^(b-a) := by
  have counts : exceptions x h ≤ multipleCount x h d := by
    apply List.countP_mono_left
    intro n hn missingN
    obtain ⟨four,even,fail⟩ := missing_iff.mp missingN
    by_cases hit : d ∣ n
    · simpa using hit
    · exact False.elim (fail (reps n hn four even hit))
  exact Nat.le_trans (Nat.pow_le_pow_left counts b) (progression_rational_power hh hc hd ab cut)

/-- Subinterval restriction for a full-scale estimate on ordinary exceptions. -/
theorem restrict_global_count (x h : Nat) : exceptions x h ≤ exceptions 0 (x+h) := by
  unfold exceptions window
  rw [← List.range'_append_1 (s := 0+1) (m := x) (n := h)]
  simp [List.countP_append, Nat.add_comm 1 x]

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A single full-scale minor residual with a major gap, after localizing the
progressions. The nonnegative pair weights can include cutoffs or log weights.
The finite budget below may use a larger block than the output window. -/
theorem localize_full_scale (x h : Nat) (block support ds : List Nat)
    (sub : List.Sublist (window x h) block) (weight : Nat → Nat → K)
    (major minor : Nat → K) {gap : K} (gp : 0 < gap)
    (split : ∀ n ∈ window x h, total support (fun p =>
      if p ≤ n ∧ isPrime p ∧ isPrime (n-p) then weight n p else 0) = major n + minor n)
    (lower : ∀ n ∈ window x h, 4 ≤ n → n%2 = 0 → (∀ d ∈ ds, ¬ d ∣ n) → gap ≤ major n) :
    (exceptions x h : K)*gap^2 ≤
      (((ds.map (multipleCount x h)).sum : Nat) : K)*gap^2 + total block (fun n => (minor n)^2) := by
  let drop := fun n => ds.any (fun d => decide (d ∣ n))
  have charge := count_charge (window x h) missing drop (fun n => (minor n)^2)
    (OrderedRing.sq_nonneg (a := gap)) (fun _ _ => OrderedRing.sq_nonneg) (by
      intro n hn bad retain
      obtain ⟨four,even,failure⟩ := missing_iff.mp bad
      have m := lower n hn four even (by simpa [drop] using retain)
      have s := split n hn
      have z : total support (fun p => if p ≤ n ∧ isPrime p ∧ isPrime (n-p)
          then weight n p else 0) = 0 := by
        conv => rhs; rw [← total_zero (K := K) support]
        apply total_congr
        intro p _
        split
        · rename_i yes
          exact False.elim (failure ⟨p,n-p,isPrime_iff.mp yes.2.1,isPrime_iff.mp yes.2.2,by omega⟩)
        · rfl
      have := OrderedRing.mul_nonneg (a := major n-gap) (b := major n+gap) (by grind) (by grind)
      have opposite : minor n = -major n := by grind
      rw [opposite]
      grind)
  have discard := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ (union_count (window x h) ds)
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right discard (OrderedRing.sq_nonneg (a := gap))
  have inc := total_sublist sub (fun n => (minor n)^2) (fun _ _ => OrderedRing.sq_nonneg)
  change (exceptions x h : K)*gap^2 ≤ _ at charge
  change ((window x h).countP drop : K)*gap^2 ≤ (((ds.map (multipleCount x h)).sum : Nat) : K)*gap^2 at cmp
  grind


/-- Bounds for the two branch-dependent input terms. The floors for the
arithmetic cover are evaluated at the actual start x and end x+h. -/
structure NativeBlock (K : Type) [Field K] [LE K] [LT K] (x h S D A : Nat) where
  rows : List Nat
  includesWindow : (window x h).Sublist rows
  support : List Nat
  periods : List Nat
  spacing : ∀ d ∈ periods, 0 < d
  pairWeight : Nat → Nat → K
  major : Nat → K
  residual : Nat → K
  gap : K
  positive : 0 < gap
  decomposition : ∀ n ∈ window x h, total support (fun p =>
    if p ≤ n ∧ isPrime p ∧ isPrime (n-p) then pairWeight n p else 0) = major n+residual n
  main : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → (∀ d ∈ periods, ¬d ∣ n) → gap ≤ major n
  progressionBudget : (periods.map (fun d => (x+h)/d-x/d)).sum * S ≤ D*h
  energyBudget : total rows (fun n => (residual n)^2)*(S : K) ≤ (A : K)*(h : K)*gap^2

theorem native_block_transfer {x h S D A : Nat} (v : NativeBlock K x h S D A) :
    exceptions x h*S ≤ (D+A)*h := by
  have ch := localize_full_scale x h v.rows v.support v.periods v.includesWindow v.pairWeight
    v.major v.residual v.positive v.decomposition v.main
  have hs := OrderedRing.natCast_nonneg (R := K) (a := S)
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right ch hs
  have eq (d : Nat) : multipleCount x h d = (x+h)/d-x/d := by
    have := multiple_count_exact x h d
    omega
  have paid : (v.periods.map (multipleCount x h)).sum*S ≤ D*h := by
    simpa only [show multipleCount x h = fun d => (x+h)/d-x/d from funext eq] using v.progressionBudget
  have dc := OrderedRing.natCast_le_natCast_of_le (R := K) _ _ paid
  rw [Semiring.natCast_mul, Semiring.natCast_mul] at dc
  have := OrderedRing.mul_le_mul_of_nonneg_right dc (OrderedRing.sq_nonneg (a := v.gap))
  have en := v.energyBudget
  have pp := OrderedRing.mul_pos v.positive v.positive
  apply Classical.byContradiction
  intro no
  have strict := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ (Nat.lt_of_not_ge no)
  simp only [Semiring.natCast_mul, Semiring.natCast_add] at strict
  have := OrderedRing.mul_lt_mul_of_pos_right strict pp
  grind

abbrev RateBound (θ δ : Rat) (C x₀ : Nat) :=
  WindowPowerBound θ.num.toNat θ.den δ.num.toNat δ.den C x₀

def NativeInputs (K : Type) [Field K] [LE K] [LT K] (θ δ : Rat) (D A x₀ : Nat) : Prop :=
  ∀ x h S, x₀ ≤ x → floorPower x θ.num.toNat θ.den h →
    floorPower x δ.num.toNat δ.den S → Nonempty (NativeBlock K x h S D A)

theorem ae1_localized_transfer {θ : Rat} {D A x₀ : Nat} (ht : 4/5 < θ) (unit : θ ≤ 1)
    (input : NativeInputs K θ (fullRate θ) D A x₀) :
    0 < fullRate θ ∧ RateBound θ (fullRate θ) (D+A) x₀ := by
  refine ⟨(full_witness ht unit).1,?_⟩
  intro x h S hx hh hs
  obtain ⟨v⟩ := input x h S hx hh hs
  exact native_block_transfer v

theorem wide_arc_transfer {θ : Rat} {D A x₀ : Nat} (ht : 1/3 < θ)
    (input : NativeInputs K θ (wideRate θ) D A x₀) :
    0 < wideRate θ ∧ RateBound θ (wideRate θ) (D+A) x₀ := by
  refine ⟨(wide_witness ht).1,?_⟩
  intro x h S hx hh hs
  obtain ⟨v⟩ := input x h S hx hh hs
  exact native_block_transfer v

theorem vaughan_transfer {θ : Rat} {D A x₀ : Nat} (ht : 1/2 < θ)
    (input : NativeInputs K θ (elementaryRate θ) D A x₀) :
    0 < elementaryRate θ ∧ RateBound θ (elementaryRate θ) (D+A) x₀ := by
  refine ⟨(elementary_witness ht).1,?_⟩
  intro x h S hx hh hs
  obtain ⟨v⟩ := input x h S hx hh hs
  exact native_block_transfer v

def effectiveRate (θ : Rat) := max (wideRate θ) (max (fullRate θ) (elementaryRate θ))

/-- Select the strongest of the three proved rates. Each branch takes its
own analytic inputs only on the range where that branch is available. -/
theorem effective_transfer {θ : Rat} {D A x₀ : Nat} (ht : 1/3 < θ) (unit : θ ≤ 1)
    (wide : NativeInputs K θ (wideRate θ) D A x₀)
    (full : 4/5 < θ → NativeInputs K θ (fullRate θ) D A x₀)
    (elementary : 1/2 < θ → NativeInputs K θ (elementaryRate θ) D A x₀) :
    0 < effectiveRate θ ∧ RateBound θ (effectiveRate θ) (D+A) x₀ := by
  have wb := wide_arc_transfer ht wide
  have fp (p : 0 < fullRate θ) : 4/5 < θ :=
    (full_range θ).mp (by unfold fullRate at p; grind)
  have ep (p : 0 < elementaryRate θ) : 1/2 < θ := by
    have len : elementarySup θ ≤ (θ-1/2)/2 := by rw [elementarySup, Rat.min_def]; split <;> grind
    unfold elementaryRate at p
    grind
  unfold effectiveRate
  rw [@Rat.max_def (fullRate θ) (elementaryRate θ)]
  split
  · rw [Rat.max_def]
    split
    · have pos : 0 < elementaryRate θ := by have := wb.1; grind
      exact vaughan_transfer (ep pos) (elementary (ep pos))
    · exact wb
  · rw [Rat.max_def]
    split
    · have pos : 0 < fullRate θ := by have := wb.1; grind
      exact ae1_localized_transfer (fp pos) unit (full (fp pos))
    · exact wb

end WideArcPowerSaving1Plus1
