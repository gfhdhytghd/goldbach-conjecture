import PowerSavingShort1Plus1.Transfer

namespace PowerSavingShort1Plus1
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


/-- The denominator 240 puts the output length, conductor spacings and the
full-scale energy count on one integer grid. All periods may exceed h. -/
structure FullScaleCover (x h S C : Nat) where
  periods : List Nat
  largeMinor : Nat → Bool
  spacing : ∀ d ∈ periods, S^2 ≤ d
  numberPeriods : periods.length ≤ C*S
  minorCount : (window 0 (x+h)).countP largeMinor ≤ C*S^210
  represent : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → largeMinor n = false →
    (∀ d ∈ periods, ¬ d ∣ n) → Goldbach n

theorem nine_tenths_of_full_scale (C x₀ : Nat)
    (covers : ∀ x h S, x₀ ≤ x → floorPower x 9 10 h → floorPower x 1 240 S →
      Nonempty (FullScaleCover x h S C)) : WindowPowerBound 9 10 1 240 (3*C) x₀ := by
  intro x h S hx hlen sscale
  by_cases zero : S=0
  · simp [zero]
  have sp : 0 < S := by omega
  have bound := Nat.lt_of_le_of_lt
    (Nat.pow_le_pow_left (show S^240 ≤ x by simpa using sscale.2.1) 9) hlen.2.2
  have key : (S^216)^10 < (h+1)^10 := by simpa [← Nat.pow_mul] using bound
  have length : S^216 ≤ h := by
    have := (Nat.pow_lt_pow_iff_left (by decide : 10 ≠ 0)).mp key
    omega
  have small : S^2 ≤ h := Nat.le_trans (Nat.pow_le_pow_right sp (by decide : 2 ≤ 216)) length
  have large : S^211 ≤ h := Nat.le_trans (Nat.pow_le_pow_right sp (by decide : 211 ≤ 216)) length
  obtain ⟨v⟩ := covers x h S hx hlen sscale
  let xs := window x h
  let drop := fun n => v.periods.any (fun d => decide (d ∣ n))
  have subset : List.Sublist xs (window 0 (x+h)) := by
    unfold xs window
    rw [← List.range'_append_1 (s := 0+1) (m := x) (n := h)]
    simp [Nat.add_comm 1 x]
  have cover : exceptions x h ≤ xs.countP (fun n => v.largeMinor n || drop n) := by
    apply List.countP_mono_left
    intro n hn bad
    obtain ⟨four,even,fail⟩ := missing_iff.mp bad
    by_cases m : v.largeMinor n
    · simp [m]
    by_cases hit : drop n
    · simp [hit]
    have keep : ∀ d ∈ v.periods, ¬ d ∣ n := by simpa [drop] using hit
    exact False.elim (fail (v.represent n hn four even (by simpa using m) keep))
  have minor := Nat.le_trans (List.Sublist.countP_le (p := v.largeMinor) subset) v.minorCount
  have each (d : Nat) (hd : d ∈ v.periods) : multipleCount x h d ≤ h/(S^2)+1 := by
    have pos := Nat.pow_pos (n := 2) sp
    exact Nat.le_trans (progression_discard x h (Nat.lt_of_lt_of_le pos (v.spacing d hd)))
      (Nat.add_le_add_right (Nat.div_le_div_left (v.spacing d hd) pos) 1)
  have sum_bound (ds : List Nat) (he : ∀ d ∈ ds, multipleCount x h d ≤ h/(S^2)+1) :
      (ds.map (multipleCount x h)).sum ≤ ds.length*(h/(S^2)+1) := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      have a := he d (by simp)
      have b := ih (fun e mem => he e (List.mem_cons_of_mem _ mem))
      simpa [Nat.succ_mul, Nat.add_comm] using Nat.add_le_add a b
  have discard : xs.countP drop ≤ (C*S)*(h/(S^2)+1) :=
    Nat.le_trans (union_count xs v.periods) (Nat.le_trans (sum_bound v.periods each)
      (Nat.mul_le_mul_right _ v.numberPeriods))
  have counts := Nat.le_trans cover (Nat.le_trans (count_union_le xs v.largeMinor drop)
    (Nat.add_le_add minor discard))
  have energy : C*S^210*S ≤ C*h := by
    simpa [Nat.pow_succ S 210, Nat.mul_assoc] using Nat.mul_le_mul_left C large
  have paid : (C*S*(h/S^2+1))*S ≤ C*h+C*h := by
    have a := Nat.mul_le_mul_left C (Nat.div_mul_le_self h (S^2))
    have b := Nat.mul_le_mul_left C small
    calc
      _ = C*((h/S^2)*S^2) + C*S^2 := by simp [Nat.pow_succ, Nat.mul_add,
          Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
      _ ≤ _ := Nat.add_le_add a b
  have all := Nat.mul_le_mul_right S counts
  rw [Nat.add_mul] at all
  have finalBound := Nat.le_trans all (Nat.add_le_add energy paid)
  simpa [Nat.succ_mul, Nat.add_mul, Nat.add_assoc] using finalBound

end PowerSavingShort1Plus1
