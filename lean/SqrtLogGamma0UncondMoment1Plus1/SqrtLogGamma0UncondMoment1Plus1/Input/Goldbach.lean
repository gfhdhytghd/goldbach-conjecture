import SqrtLogGamma0UncondMoment1Plus1.Input.Levels
import SqrtLogGamma0UncondMoment1Plus1.Input.Ledger
import SqrtLogGamma0UncondMoment1Plus1.Input.TargetEnergy

namespace AH1
open Std Lean.Grind TrackQ Dispersion Ledger
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R]
  [OrderedRing R] [IsCharP R 0]

def PrimePair (N : Nat) : Prop := ∃ p q, 2 ≤ p ∧ 2 ≤ q ∧ Prime p ∧ Prime q ∧ N = p+q

/-- The effective cost covers all eleven signed common rows in the physical ledger. -/
structure PhysicalInput {N : Nat} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N)
    (cost : R) : Prop where
  norm : normal d.profile N ≠ 0
  weights : ∀ a ≤ N, 0 ≤ d.w a ∧ d.w a ≤ d.W
  matching : Matching l d
  commonBound : -cost ≤ (common l C d).total

/-- For a corner test, residual = low + corner. For the cancelled-tail test,
residual = low. The local identity specifies the exact omitted sum. -/
theorem pair_of_signed_split {N : Nat} {l : PrimeLog R} {C : TwinProduct R} {d : Target R N}
    {cost residual omitted allowance κ : R}
    (hn : 6 ≤ N) (even : 2 ∣ N) (input : PhysicalInput l C d cost)
    (partition : highFast d + narrowRidge d = omitted + residual)
    (bound : -allowance ≤ omitted) (ridge : -(1-κ)*mainTerm C d ≤ residual)
    (surplus : stripCap l d.W N + cost + allowance < κ*mainTerm C d) : PrimePair N := by
  have ledger := physical_ledger l C d input.norm input.matching
  have commonBound := input.commonBound
  obtain ⟨p,q,hp,hq,_,_,eqn⟩ := vonMangoldt_to_true_primes_1plus1 l d.w d.W hn even
    input.weights (by grind only : stripCap l d.W N < representation l d.w N)
  exact ⟨p,q,hp.1,hq.1,hp,hq,eqn⟩

theorem strong_binary_goldbach_of_shrunk_corner (N₀ : Nat) (start : 4 ≤ N₀)
    (l : PrimeLog R) (C : TwinProduct R) (d : (n : Nat) → Target R n)
    (cost corner priced allowance : Nat → R) (κ : R)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → PrimePair n)
    (physical : ∀ n, N₀ < n → 2 ∣ n → PhysicalInput l C (d n) (cost n))
    (split : ∀ n, N₀ < n → 2 ∣ n → highFast (d n) = priced n + corner n)
    (upper : ∀ n, N₀ < n → 2 ∣ n → -(allowance n) ≤ priced n)
    (reserve : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (d n).W n + cost n + allowance n < κ*mainTerm C (d n))
    (ridge : ∀ n, N₀ < n → 2 ∣ n →
      -(1-κ)*mainTerm C (d n) ≤ narrowRidge (d n) + corner n) :
    ∀ n, 4 ≤ n → 2 ∣ n → PrimePair n := by
  intro n four even
  by_cases h : n ≤ N₀
  · exact finite n four h even
  · have big : N₀ < n := by omega
    apply pair_of_signed_split (by omega) even (physical n big even)
      _ (upper n big even) (ridge n big even) (reserve n big even)
    rw [split n big even]
    grind

/-- The omitted high row is the negative of its zero/slow prefix and its
off-window correction. Only the corrected prefix needs an effective upper allowance. -/
theorem strong_binary_goldbach_of_low_retained_ridge (N₀ : Nat) (start : 4 ≤ N₀)
    (l : PrimeLog R) (C : TwinProduct R) (d : (n : Nat) → Target R n)
    (cost prefixMass allowance : Nat → R) (κ : R)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → PrimePair n)
    (physical : ∀ n, N₀ < n → 2 ∣ n → PhysicalInput l C (d n) (cost n))
    (cancel : ∀ n, N₀ < n → 2 ∣ n → highFast (d n) = -prefixMass n)
    (upper : ∀ n, N₀ < n → 2 ∣ n → prefixMass n ≤ allowance n)
    (reserve : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (d n).W n + cost n + allowance n < κ*mainTerm C (d n))
    (ridge : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (d n) ≤ narrowRidge (d n)) :
    ∀ n, 4 ≤ n → 2 ∣ n → PrimePair n := by
  intro n four even
  by_cases h : n ≤ N₀
  · exact finite n four h even
  · have big : N₀ < n := by omega
    apply pair_of_signed_split (by omega) even (physical n big even) rfl _
      (ridge n big even) (reserve n big even)
    have := upper n big even
    rw [cancel n big even]
    grind only


/-- Missing genuine pairs fall under the negative low-ridge threshold at even targets
with the strict effective reserve. -/
theorem missing_pair_fails_low {N : Nat} {l : PrimeLog R} {C : TwinProduct R} {d : Target R N}
    {cost prefixMass allowance κ : R} (hn : 6 ≤ N) (he : 2 ∣ N)
    (input : PhysicalInput l C d cost) (cancel : highFast d = -prefixMass)
    (bound : prefixMass ≤ allowance)
    (reserve : stripCap l d.W N + cost + allowance < κ*mainTerm C d)
    (missing : ¬ PrimePair N) : narrowRidge d < -(1-κ)*mainTerm C d := by
  apply Classical.byContradiction
  intro hh
  exact missing (pair_of_signed_split hn he input rfl (by rw [cancel]; grind only)
    (by grind only) reserve)


/-- Apply the actual cyclic cancellation to every large even target. Its analytic
inputs price the zero, slow and geometric-minus-stationary terms separately. -/
theorem strong_binary_goldbach_of_matched_high_band (N₀ : Nat) (start : 4 ≤ N₀)
    (l : PrimeLog R) (C : TwinProduct R) (d : (n : Nat) → Target R n)
    (band : Nat → HighBand R) (cost cz cs co : Nat → R) (κ : R)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → PrimePair n)
    (physical : ∀ n, N₀ < n → 2 ∣ n → PhysicalInput l C (d n) (cost n))
    (prices : ∀ n, N₀ < n → 2 ∣ n →
      (band n).mass (band n).zero ≤ cz n ∧ (band n).mass (band n).slow ≤ cs n ∧
      (band n).off (highFast (d n)) ≤ co n)
    (reserve : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (d n).W n + cost n + (cz n+cs n+co n) < κ*mainTerm C (d n))
    (ridge : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (d n) ≤ narrowRidge (d n)) :
    ∀ n, 4 ≤ n → 2 ∣ n → PrimePair n := by
  apply strong_binary_goldbach_of_low_retained_ridge N₀ start l C d cost
    (fun n => (band n).mass (band n).zero + (band n).mass (band n).slow +
      (band n).off (highFast (d n))) (fun n => cz n+cs n+co n) κ finite physical
    (fun n _ _ => (band n).stationary_eq _) _ reserve ridge
  intro n big even
  obtain ⟨z,s,o⟩ := prices n big even
  grind only

noncomputable def countWhere (n : Nat) (bad : Nat → Prop) : Nat := by
  classical
  exact ((List.range n).filter (fun i => decide (bad i))).length

omit [IsCharP R 0] in
/-- A signed threshold with strict failure. Subsets of the failure set are allowed. -/
theorem count_negative (n : Nat) (r : Nat → R) (bad : Nat → Prop) (t : R) (pos : 0 ≤ t)
    (incl : ∀ i < n, bad i → r i ≤ -t) :
    (countWhere n bad : R)*t^2 ≤ sum n (fun i => (r i)^2) := by
  classical
  induction n with
  | zero => simp [countWhere,sum,Semiring.natCast_zero,Semiring.zero_mul]
  | succ n ih =>
    have last := ih (fun i hi => incl i (by omega))
    have sq := OrderedRing.sq_nonneg (a := r n)
    unfold countWhere at last ⊢
    simp only [List.range_succ, List.filter_append, List.length_append, sum]
    by_cases h : bad n
    · have neg := incl n (by omega) h
      have prod := OrderedRing.mul_nonneg (show 0 ≤ -r n-t by grind) (show 0 ≤ -r n+t by grind)
      simp [h,Semiring.natCast_succ]
      grind
    · simp [h]
      grind

/-- Count actual missing prime pairs on consecutive even targets. Only the full and
corrected-prefix sample arrays need independent Bessel certificates. -/
theorem goldbach_exceptional_of_decoupled_bessel (first I J L : Nat) (start : 3 ≤ first)
    (l : PrimeLog R) (C : TwinProduct R) (d : (n : Nat) → Target R n)
    (full prefixMass cost allowance : Nat → R) (κ threshold : R) (pos : 0 ≤ threshold)
    (allFrame : Frame I J full) (prefixFrame : Frame I L prefixMass)
    (split : ∀ i < I, let x := d (2*(first+i)); full i = narrowRidge x + highFast x)
    (cancel : ∀ i < I, highFast (d (2*(first+i))) = -prefixMass i)
    (upper : ∀ i < I, prefixMass i ≤ allowance i)
    (physical : ∀ i < I, PhysicalInput l C (d (2*(first+i))) (cost i))
    (reserve : ∀ i < I, let n := 2*(first+i)
      stripCap l (d n).W n + cost i + allowance i < κ*mainTerm C (d n))
    (thresholdBound : ∀ i < I, threshold ≤ (1-κ)*mainTerm C (d (2*(first+i)))) :
    (countWhere I (fun i => ¬ PrimePair (2*(first+i))) : R)*threshold^2 ≤
      2*(allFrame.budget+prefixFrame.budget) := by
  let low := fun i => narrowRidge (d (2*(first+i)))
  have energyBound := (decoupled_bessel (low := low) split cancel allFrame prefixFrame).2
  apply Std.le_trans _ energyBound
  apply count_negative I low _ threshold pos
  intro i hi missing
  have fail := missing_pair_fails_low (by omega) (Nat.dvd_mul_right ..) (physical i hi)
    (cancel i hi) (upper i hi) (reserve i hi) missing
  have hb := thresholdBound i hi
  dsimp [low]
  grind only

end AH1
