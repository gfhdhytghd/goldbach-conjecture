import MaassRidgeExtension1Plus1.Base.Goldbach
import MaassRidgeExtension1Plus1.MeanSquare

namespace AC1
open Std Lean.Grind TrackQ Dispersion AB1
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R]

private theorem power_iterate (x : R) (a b : Nat) : (x^a)^b = x^(a*b) := by
  induction b with
  | zero => simp only [Nat.mul_zero, Semiring.pow_zero]
  | succ b ih => rw [Semiring.pow_succ, ih, Nat.mul_succ, Semiring.pow_add]

theorem physical_scales (x : R) (N : Nat) (root : (N:R) = x^512) :
    (x^56)^64 = (N:R)^7 ∧ (x^508)^128 = (N:R)^127 := by
  rw [root]
  simp only [power_iterate]
  trivial

variable [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- For x=N^(1/512), x^56=N^(7/64). Compare the actual phase speed
s*d*u/D to this cutoff. Each old ridge row is split at its own D. -/
noncomputable def below {N : Nat} (x : R) (row : Packet R N) : Prop :=
  ((row.index.s*row.index.d*row.index.g*row.index.b : Nat) : R) ≤ row.modulusScale*x^56

noncomputable def ridgePiece {N : Nat} (d : Target R N) (keepLower : Bool) : R := by
  classical
  exact sum d.traces.count fun i => if hi : i < d.traces.count then
    let p := d.traces.row ⟨i,hi⟩
    if decide (below d.x p) = keepLower then contribution d.pi p .ridge else 0
    else 0

theorem exact_ridge_split {N : Nat} (d : Target R N) :
    d.traces.part d.pi .ridge = ridgePiece d true + ridgePiece d false := by
  classical
  unfold Packets.part ridgePiece
  rw [← sum_add]
  apply sum_congr
  intro i hi
  simp only [dite_eq_left hi]
  split <;> simp_all <;> grind

/-- Lower-ridge constant includes the prescribed epsilon loss at the target.
The remainder includes rows with P > sqrt(N) if they are present. -/
def accounted {N} (l : PrimeLog R) (d : Target R N)
    (c : Costs R) (lowerConstant : R) : R :=
  stripCap l d.W N + c.pole + 2*c.mixed + c.doubleZero + c.localTerm + c.typeIAndPole +
    (c.highLevelConstant+c.mobiusConstant)*d.x^462 + c.offAndTail + c.nonunitAndDegenerate +
    lowerConstant*d.x^508

def TopBudget {N} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N)
    (c : Costs R) (K : R) : Prop :=
  accounted l d c K < (N:R)*d.integral*(2*C.value) + ridgePiece d false

theorem effective_ridge_budget {N} (l : PrimeLog R) (C : TwinProduct R) (d : Target R N)
    (c : Costs R) (K : R) (near : -(K*d.x^508) ≤ ridgePiece d true)
    (top : TopBudget l C d c K) : RidgeBudget l C d c := by
  unfold RidgeBudget
  rw [exact_ridge_split]
  unfold TopBudget accounted at top
  grind

theorem strong_binary_goldbach_of_top [IsCharP R 0]
    (l : PrimeLog R) (C : TwinProduct R) (data : (N : Nat) → Target R N)
    (costs : Nat → Costs R) (K : Nat → R)
    (finite : ∀ N, 4 ≤ N → N ≤ 4*10^18 → 2 ∣ N → Pair N)
    (inputs : ∀ N, 4*10^18 < N → 2 ∣ N → Inputs l C (data N) (costs N))
    (near : ∀ N, 4*10^18 < N → 2 ∣ N →
      -(K N*(data N).x^508) ≤ ridgePiece (data N) true)
    (top : ∀ N, 4*10^18 < N → 2 ∣ N → TopBudget l C (data N) (costs N) (K N)) :
    ∀ N, 4 ≤ N → 2 ∣ N → ∃ p q, TrackQ.Prime p ∧ TrackQ.Prime q ∧ p+q=N :=
  strong_binary_goldbach_of_ridge l C data costs finite inputs fun N big even =>
    effective_ridge_budget _ _ _ _ _ (near N big even) (top N big even)

/-- Consecutive even targets with no representation by two actual primes. -/
noncomputable def missingPairs (first I : Nat) : Nat := by
  classical
  exact ((List.range I).filter (fun i => decide (¬ Pair (2*(first+i))))).length

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem missing_le_bad (first I : Nat) (f : Nat → R) (radiusSq : R)
    (bad : ∀ i < I, ¬ Pair (2*(first+i)) → radiusSq ≤ (f i)^2) :
    missingPairs first I ≤ badCount I f radiusSq := by
  classical
  induction I with
  | zero => simp [missingPairs,badCount]
  | succ n ih =>
    specialize ih (fun i hi => bad i (by omega))
    unfold missingPairs badCount at ih ⊢
    simp only [List.range_succ,List.filter_append,List.length_append]
    by_cases h : Pair (2*(first+n))
    · by_cases large : radiusSq ≤ (f n)^2 <;> simp [h,large] at ih ⊢ <;> omega
    · have large := bad n (by omega) h
      simp [h,large] at ih ⊢
      omega

/-- When the effective non-top terms leave a reserve at every target,
a missing genuine prime pair is among the large top-error targets. -/
theorem goldbach_exceptional_count [IsCharP R 0]
    (first I : Nat) (start : 3 ≤ first) (l : PrimeLog R) (C : TwinProduct R)
    (data : (N : Nat) → Target R N) (cost : Nat → Costs R) (K : Nat → R)
    (y eps A : R) (hy : 0 < y) (heps : 0 ≤ eps)
    (inputs : ∀ i < I, let N := 2*(first+i); Inputs l C (data N) (cost N))
    (near : ∀ i < I, let N := 2*(first+i); -(K N*(data N).x^508) ≤ ridgePiece (data N) true)
    (reserve : ∀ i < I, let N := 2*(first+i);
      accounted l (data N) (cost N) (K N) + eps*y^4 ≤ (N:R)*(data N).integral*(2*C.value))
    (energy : sum I (fun i => (ridgePiece (data (2*(first+i))) false)^2) ≤ A*y^10) :
    (missingPairs first I : R)*eps^2 ≤ A*y^2 := by
  let f := fun i => ridgePiece (data (2*(first+i))) false
  have rad := OrderedRing.mul_nonneg heps (OrderedRing.sq_nonneg (a := y^2))
  have rad' : 0 ≤ eps*y^4 := by grind
  have misses := missing_le_bad first I f ((eps*y^4)^2) (by
    intro i hi miss
    let N := 2*(first+i)
    have even : 2 ∣ N := ⟨first+i,rfl⟩
    have six : 6 ≤ N := by dsimp [N]; omega
    have h := inputs i hi
    have money := reserve i hi
    have smallFails : f i ≤ -(eps*y^4) := by
      apply Classical.byContradiction
      intro hn
      have upper : TopBudget l C (data N) (cost N) (K N) := by
        change accounted l (data N) (cost N) (K N) < (N:R)*(data N).integral*(2*C.value) + f i
        change accounted l (data N) (cost N) (K N) + eps*y^4 ≤ _ at money
        grind
      have bound := effective_ridge_budget l C _ _ _ (near i hi) upper
      obtain ⟨p,q,hp,hq,_,_,eqn⟩ := vonMangoldt_to_true_primes_1plus1 l (data N).w (data N).W
        six even h.weights (ridge_implies_positive_surplus even l C _ _ h bound)
      exact miss ⟨p,q,hp,hq,eqn.symm⟩
    have := OrderedRing.mul_nonneg (show 0 ≤ -f i-eps*y^4 by grind)
      (show 0 ≤ eps*y^4-f i by grind)
    grind)
  have castLe := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ misses
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right castLe (OrderedRing.sq_nonneg ..))
    (exceptional_three_quarters I f y eps A hy energy)

end AC1
