import GrandKuznetsovGoldbach1Plus1.Ledger
import GrandKuznetsovGoldbach1Plus1.MeanSquare

namespace AF2
open Std Lean.Grind TrackQ Dispersion
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

structure Common.Lower (x c : Common R) : Prop where
  loc : -c.localError ≤ x.localError
  full : -c.mixedFull ≤ x.mixedFull
  mixed : -c.mixedSmall ≤ x.mixedSmall
  doubleZero : -c.doubleSmall ≤ x.doubleSmall
  direct : -c.directI ≤ x.directI
  tail : -c.centered ≤ x.centered
  power : -c.powers ≤ x.powers
  short : -c.short ≤ x.short
  zero : -c.zero ≤ x.zero
  slow : -c.slow ≤ x.slow
  off : -c.off ≤ x.off

theorem Common.lower_total {x c : Common R} (h : x.Lower c) : -c.total ≤ x.total := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_⟩
  unfold Common.total
  grind

structure Inputs [IsCharP R 0] {N} (l : PrimeLog R) (C : TwinProduct R)
    (d : Target R N) (cost : Common R) : Prop where
  norm : normal d.profile N ≠ 0
  weights : ∀ a ≤ N, 0 ≤ d.w a ∧ d.w a ≤ d.W
  matchRows : Matching l d
  prices : (common l C d).Lower cost

def Pair (N : Nat) : Prop := ∃ p q, Prime p ∧ Prime q ∧ p+q=N

theorem of_reserve [IsCharP R 0] {N} {l : PrimeLog R} {C : TwinProduct R}
    {d : Target R N} {cost : Common R} (he : 2 ∣ N) (hn : 6 ≤ N)
    (h : Inputs l C d cost) (margin : stripCap l d.W N + cost.total <
      mainTerm C d + allLevelRidge d) : Pair N := by
  have eqn := physical_ledger l C d h.norm h.matchRows
  have low := Common.lower_total h.prices
  unfold allLevelRidge at margin
  obtain ⟨p,q,hp,hq,_,_,e⟩ := vonMangoldt_to_true_primes_1plus1 l d.w d.W hn he h.weights
    (by grind only : stripCap l d.W N < representation l d.w N)
  exact ⟨p,q,hp,hq,e.symm⟩

/-- The all-level regular (cuspidal and continuous) speed projection.
The finite verification and the effective overlap are separate inputs. -/
theorem strong_binary_goldbach_of_all_level_ridge [IsCharP R 0]
    (l : PrimeLog R) (C : TwinProduct R) (d : (n : Nat) → Target R n)
    (cost : Nat → Common R) (N₀ : Nat) (start : 4 ≤ N₀) {κ : R} (_positive : 0 < κ)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → Pair n)
    (analytic : ∀ n, N₀ < n → 2 ∣ n → Inputs l C (d n) (cost n))
    (overlap : ∀ n, N₀ < n → 2 ∣ n → stripCap l (d n).W n + (cost n).total < κ*mainTerm C (d n))
    (ridge : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (d n) ≤ allLevelRidge (d n)) :
    ∀ n, 4 ≤ n → 2 ∣ n → ∃ p q, Prime p ∧ Prime q ∧ p+q=n := by
  intro n four even
  by_cases h : n ≤ N₀
  · exact finite n four h even
  · have big : N₀ < n := by omega
    have := overlap n big even
    have := ridge n big even
    exact of_reserve even (by omega) (analytic n big even) (by grind only)

/-- Low spectral levels only. A lower bound for the omitted fast high levels is an
explicit analytic premise. AB1's old-cut high-level estimate does not fill it. -/
theorem strong_binary_goldbach_of_single_maass_ridge [IsCharP R 0]
    (l : PrimeLog R) (C : TwinProduct R) (d : (n : Nat) → Target R n)
    (cost : Nat → Common R) (highCost : Nat → R) (N₀ : Nat) (start : 4 ≤ N₀)
    {κ : R} (_positive : 0 < κ)
    (finite : ∀ n, 4 ≤ n → n ≤ N₀ → 2 ∣ n → Pair n)
    (analytic : ∀ n, N₀ < n → 2 ∣ n → Inputs l C (d n) (cost n))
    (highLevelLower : ∀ n, N₀ < n → 2 ∣ n → -(highCost n) ≤ highFast (d n))
    (overlap : ∀ n, N₀ < n → 2 ∣ n →
      stripCap l (d n).W n + (cost n).total + highCost n < κ*mainTerm C (d n))
    (ridge : ∀ n, N₀ < n → 2 ∣ n → -(1-κ)*mainTerm C (d n) ≤ narrowRidge (d n)) :
    ∀ n, 4 ≤ n → 2 ∣ n → ∃ p q, Prime p ∧ Prime q ∧ p+q=n := by
  intro n four even
  by_cases h : n ≤ N₀
  · exact finite n four h even
  · have big : N₀ < n := by omega
    have := overlap n big even
    have := ridge n big even
    have := highLevelLower n big even
    apply of_reserve even (by omega) (analytic n big even)
    unfold allLevelRidge
    grind only

noncomputable def countWhere (n : Nat) (bad : Nat → Prop) : Nat := by
  classical
  exact ((List.range n).filter (fun i => decide (bad i))).length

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

/-- Any ridge whose own energy is available. The AC1 analytic input is for all levels. -/
theorem failures_of_ridge_rms (first n : Nat) (ridge main : Nat → R) (κ t E : R)
    (pos : 0 ≤ t) (floorMain : ∀ i < n, t ≤ (1-κ)*main (2*(first+i)))
    (rms : sum n (fun i => (ridge (2*(first+i)))^2) ≤ E) :
    (countWhere n (fun i => ridge (2*(first+i)) < -(1-κ)*main (2*(first+i))) : R)*t^2 ≤ E := by
  apply Std.le_trans _ rms
  apply count_negative _ _ _ _ pos
  intro i hi h
  have := floorMain i hi
  grind only

/-- Bessel and the one-sided failure count in a single finite inequality. -/
theorem failures_of_bessel (first n J : Nat) (ridge main : Nat → R) (κ t D : R)
    (A : Nat → Nat → R) (c : Nat → R) (M : Nat → Nat → R) (pos : 0 ≤ t)
    (floorMain : ∀ i < n, t ≤ (1-κ)*main (2*(first+i)))
    (expand : ∀ i < n, ridge (2*(first+i)) = AC1.synthesis J A c i)
    (entries : ∀ j < J, ∀ k < J, -M j k ≤ AC1.gram n A j k ∧ AC1.gram n A j k ≤ M j k)
    (rows : ∀ j < J, sum J (M j) ≤ D) (cols : ∀ k < J, sum J (fun j => M j k) ≤ D) :
    (countWhere n (fun i => ridge (2*(first+i)) < -(1-κ)*main (2*(first+i))) : R)*t^2 ≤
      D*sum J (fun j => (c j)^2) := by
  apply failures_of_ridge_rms _ _ _ _ _ _ _ pos floorMain
  rw [sum_congr (fun i (hi : i < n) => congrArg (·^2) (expand i hi))]
  exact AC1.bessel n J A c M D entries rows cols

/-- An even target without two genuine primes fails the all-level budget. -/
theorem exceptional_goldbach [IsCharP R 0] (first n : Nat) (l : PrimeLog R) (C : TwinProduct R)
    (d : (j : Nat) → Target R j) (cost : Nat → Common R) (κ t E : R)
    (pos : 0 ≤ t) (start : 3 ≤ first)
    (data : ∀ i < n, let j := 2*(first+i); Inputs l C (d j) (cost j))
    (reserve : ∀ i < n, let j := 2*(first+i);
      stripCap l (d j).W j + (cost j).total < κ*mainTerm C (d j))
    (floorMain : ∀ i < n, t ≤ (1-κ)*mainTerm C (d (2*(first+i))))
    (energy : sum n (fun i => (allLevelRidge (d (2*(first+i))))^2) ≤ E) :
    (countWhere n (fun i => ¬ Pair (2*(first+i))) : R)*t^2 ≤ E := by
  apply Std.le_trans _ energy
  apply count_negative _ _ _ _ pos
  intro i hi missing
  have h := reserve i hi
  have f := floorMain i hi
  apply Classical.byContradiction
  intro notBad
  apply missing
  exact of_reserve (Nat.dvd_mul_right ..) (by omega) (data i hi) (by grind only)

end AF2
