import SubQuarterLowLevelGamma01Plus1.Mean
import SubQuarterLowLevelGamma01Plus1.Regions
import SubQuarterLowLevelGamma01Plus1.Input.Reduction

namespace AI2
open Std Lean.Grind TrackQ Dispersion AH1 AH1.Ledger AH4
attribute [local instance] Semiring.natCast Ring.intCast

def highMask (cut : Nat) (p : InnerPacket R) := decide (cut ≤ p.ell)

def correction {R : Type} [Field R] (N mCap : Nat) (rows : List (MeanPacket R)) : R :=
  (rows.map (fun p => if p.m ≤ mCap then p.value N else 0)).sum

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Two-way transfer for the actual signed principal array P. A frame for R₁
and one for R_high-P price the corrected low array without a frame for P. -/
theorem moment_transfer {I J K : Nat} {one low principal remainder : Nat → R}
    (full : Frame I J one) (err : Frame I K remainder)
    (matchRows : ∀ i < I, one i = low i + principal i + remainder i) :
    let corrected := fun i => low i + principal i
    energy I corrected ≤ 2*(full.budget+err.budget) ∧
    energy I low ≤ 4*(full.budget+err.budget)+2*energy I principal ∧
    energy I principal ≤ 4*(full.budget+err.budget)+2*energy I low := by
  let corrected := fun i => low i + principal i
  have he := low_energy (low := corrected) matchRows
  have c : energy I corrected ≤ 2*(full.budget+err.budget) := by
    have h₁ := full.bound
    have h₂ := err.bound
    grind only
  have l := low_energy (full := corrected) (low := low) (high := principal)
    (fun i (_ : i < I) => rfl)
  have p := low_energy (full := corrected) (low := principal) (high := low)
    (fun i (_ : i < I) => show low i + principal i = principal i + low i by grind only)
  exact ⟨c,by grind only,by grind only⟩

theorem standalone_of_principal_frame {I J K L : Nat} {one low principal remainder : Nat → R}
    (full : Frame I J one) (err : Frame I K remainder) (price : Frame I L principal)
    (matchRows : ∀ i < I, one i = low i + principal i + remainder i) :
    energy I low ≤ 4*(full.budget+err.budget)+2*price.budget := by
  have h := (moment_transfer full err matchRows).2.1
  have b := price.bound
  grind only

variable [IsCharP R 0]

/-- The only signed spectrum in the margin has true level strictly below cut.
The arithmetic addend is the normalized, punctured, resummed numerator mean. -/
theorem pair_of_resummed_margin {N : Nat} {l : PrimeLog R} {C : TwinProduct R}
    {x : Target R N} (a : Matched x) (cut mCap : Nat) (rows : List (MeanPacket R))
    {cost outerCost innerCost κ : R} (hn : 6 ≤ N) (even : 2 ∣ N)
    (physical : PhysicalInput l C x cost) (outerBound : a.prefixCost ≤ outerCost)
    (innerBound : -innerCost ≤ innerSum a.inner (highMask cut) - correction N mCap rows)
    (reserve : stripCap l x.W N + cost + (outerCost+innerCost) < κ*mainTerm C x)
    (margin : -(1-κ)*mainTerm C x ≤
      innerSum a.inner (fun p => !highMask cut p) + correction N mCap rows) : PrimePair N := by
  have outer := (complete_outer_collapse a).1
  have partition := a.traceMatch.trans (split_inner a.inner (highMask cut))
  apply pair_of_signed_split hn even physical
    (omitted := highFast x + innerSum a.inner (highMask cut) - correction N mCap rows)
    (allowance := outerCost+innerCost) _ _ margin reserve <;> grind only

theorem strong_binary_goldbach_of_resummed_low (N₀ : Nat) (start : 4 ≤ N₀)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (cut mCap : Nat → Nat)
    (rows : Nat → List (MeanPacket R)) (cost oc ic : Nat → R) (κ : R)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → PrimePair n)
    (physical : ∀ n, N₀ < n → 2 ∣ n → PhysicalInput l C (x n) (cost n))
    (bounds : ∀ n, N₀ < n → 2 ∣ n → (a n).prefixCost ≤ oc n ∧
      -ic n ≤ innerSum (a n).inner (highMask (cut n)) - correction n (mCap n) (rows n))
    (reserve : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (x n).W n + cost n + (oc n+ic n) < κ*mainTerm C (x n))
    (margin : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (x n) ≤
      innerSum (a n).inner (fun p => !highMask (cut n) p) + correction n (mCap n) (rows n)) :
    ∀ n, 4 ≤ n → 2 ∣ n → PrimePair n := by
  intro n four even
  by_cases small : n ≤ N₀
  · exact finite n four small even
  · have big : N₀ < n := by omega
    obtain ⟨o,h⟩ := bounds n big even
    exact pair_of_resummed_margin (a n) _ _ _ (by omega) even (physical n big even)
      o h (reserve n big even) (margin n big even)

/-- A missing pair violates the corrected margin. The upper signed remainder
transfers this failure to R₁, whose Gram bound is independently available. -/
theorem exceptional_resummed (first I J : Nat) (start : 3 ≤ first)
    (l : PrimeLog R) (C : TwinProduct R) (x : (n : Nat) → Target R n)
    (a : (n : Nat) → Matched (x n)) (cut mCap : Nat → Nat)
    (rows : Nat → List (MeanPacket R)) (cost oc ic : Nat → R)
    (κ threshold : R) (pos : 0 ≤ threshold)
    (frame : Frame I J (fun i => narrowRidge (x (2*(first+i)))))
    (physical : ∀ i < I, let n := 2*(first+i); PhysicalInput l C (x n) (cost n))
    (bounds : ∀ i < I, let n := 2*(first+i)
      let err := innerSum (a n).inner (highMask (cut n)) - correction n (mCap n) (rows n)
      (a n).prefixCost ≤ oc n ∧ -ic n ≤ err ∧ err ≤ ic n)
    (reserve : ∀ i < I, let n := 2*(first+i)
      stripCap l (x n).W n + cost n + (oc n+ic n) < κ*mainTerm C (x n))
    (linear : ∀ i < I, let n := 2*(first+i); threshold + ic n ≤ (1-κ)*mainTerm C (x n)) :
    (countWhere I (fun i => ¬ PrimePair (2*(first+i))) : R)*threshold^2 ≤ frame.budget := by
  apply Std.le_trans _ frame.bound
  apply count_negative _ _ _ _ pos
  intro i hi missing
  let n := 2*(first+i)
  obtain ⟨outer,lower,upper⟩ := bounds i hi
  have fail : ¬ (-(1-κ)*mainTerm C (x n) ≤
      innerSum (a n).inner (fun p => !highMask (cut n) p) + correction n (mCap n) (rows n)) :=
    fun h => missing (pair_of_resummed_margin (a n) _ _ _ (by omega)
      (Nat.dvd_mul_right ..) (physical i hi) outer lower (reserve i hi) h)
  have partition := (a n).traceMatch.trans (split_inner (a n).inner (highMask (cut n)))
  have th := linear i hi
  change narrowRidge (x n) ≤ -threshold
  grind only

omit [IsCharP R 0] in
/-- Numeric conclusion of the preceding exception theorem on a Y-block.
root^2=Y and loss represents the factor Y^epsilon in the analytical budget. -/
theorem exceptional_half_power {first I : Nat} {Y root thresholdRatio C loss budget : R}
    (pos : 0 < Y) (sq : root^2 = Y)
    (missing : (countWhere I (fun i => ¬ PrimePair (2*(first+i))) : R)*(thresholdRatio*Y)^2 ≤ budget)
    (physicalBudget : budget ≤ C*root^5*loss) :
    (countWhere I (fun i => ¬ PrimePair (2*(first+i))) : R)*thresholdRatio^2 ≤ C*root*loss := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos pos pos)).mp
  have estimate := Std.le_trans missing physicalBudget
  rw [← sq] at estimate ⊢
  grind only

end AI2
