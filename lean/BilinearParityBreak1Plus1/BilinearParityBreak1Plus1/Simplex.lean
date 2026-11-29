import BilinearParityBreak1Plus1.Geometry

namespace BilinearParityBreak1Plus1.Simplex

/-- The labelled insertion recurrence for permutations, weighted by -m per cycle.
An old permutation has one singleton extension and n insertions into old cycles. -/
def cycleSum (m : Nat) : Nat → Int
  | 0 => 1
  | n+1 => -(m : Int) * cycleSum m n + (n : Int) * cycleSum m n

theorem cycle_cancels (m r : Nat) (hr : m < r) : cycleSum m r = 0 := by
  induction r with
  | zero => omega
  | succ n ih =>
    by_cases h : n = m
    · subst n; simp only [cycleSum]; grind
    · have z := ih (by omega)
      simp [cycleSum,z]

theorem marked_cycle_cancels (m r : Nat) (δ freeMass : Rat)
    (hm : 0 < (m : Rat)) 
    (available : δ ≤ freeMass) (small : (m : Rat)*freeMass < (r : Rat)*δ)
    (hd : 0 < δ) : cycleSum m r = 0 := by
  apply cycle_cancels
  apply Classical.byContradiction
  intro h
  have le : r ≤ m := by omega
  have cast : (r : Rat) ≤ (m : Rat) := Rat.natCast_le_natCast.mpr le
  have x := Rat.mul_le_mul_of_nonneg_right cast (Rat.le_of_lt hd)
  have y := Rat.mul_le_mul_of_nonneg_left available (Rat.le_of_lt hm)
  grind

/-- At a=2/5 the limit rough cutoff is 1/5. Two disjoint pairs forbid
four or more coordinates on any blind rough simplex. -/
theorem four_rough_impossible (x y z t rest : Rat)
    (hx : 1/5 ≤ x) (hy : 1/5 ≤ y) (hz : 1/5 ≤ z) (ht : 1/5 ≤ t)
    (hr : 0 ≤ rest) (sum : x+y+z+t+rest = 1)
    (_blind1 : ¬(2/5 ≤ x+y ∧ x+y ≤ 3/5))
    (blind2 : ¬(2/5 ≤ z+t ∧ z+t ≤ 3/5)) : False := by grind

theorem no_two_next_to_giant (x y giant rest : Rat) (hx : 1/5 ≤ x)
    (hy : 1/5 ≤ y) (hg : 3/5 < giant) (hr : 0 ≤ rest)
    (sum : x+y+giant+rest = 1) : False := by grind

/-- Pointwise Darboux majorant for the density on the only charged stratum. -/
theorem triple_density (x y z : Rat) (hx : 1/5 ≤ x ∧ x ≤ 2/5)
    (hy : 1/5 ≤ y ∧ y ≤ 2/5) (hz : 1/5 ≤ z ∧ z ≤ 2/5)
    (hs : x+y+z=1) : 1/(x*y*z) ≤ 125/4 := by
  have u : 0 ≤ (2/5-x)*(2/5-y) := Rat.mul_nonneg (by grind) (by grind)
  have v : 0 ≤ (2/5-z)*(2/5-x) := Rat.mul_nonneg (by grind) (by grind)
  have w : 0 ≤ (2/5-z)*(2/5-y) := Rat.mul_nonneg (by grind) (by grind)
  have uz := Rat.mul_nonneg u (show 0 ≤ z by grind)
  have low : 4/125 ≤ x*y*z := by grind
  have hp : 0 < x*y*z := by grind
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  grind

structure Cell where
  x : Rat
  y : Rat
  z : Rat
  volume : Rat
  boundsX : 1/5 ≤ x ∧ x ≤ 2/5
  boundsY : 1/5 ≤ y ∧ y ≤ 2/5
  boundsZ : 1/5 ≤ z ∧ z ≤ 2/5
  total : x+y+z=1
  nonneg : 0 ≤ volume

/-- Every Darboux sum on the ordered triangle has this lower coefficient.
Its projected area is (3*(2/5)-1)^2/(2*3!) = 1/300. -/
theorem triple_dual (cells : List Cell)
    (area : sumOn cells Cell.volume ≤ 1/300) :
    19/24 ≤ 1-2*sumOn cells (fun c => c.volume * (1/(c.x*c.y*c.z))) := by
  have h := sum_mono (s := cells) (fun c _ => Rat.mul_le_mul_of_nonneg_left
    (triple_density c.x c.y c.z c.boundsX c.boundsY c.boundsZ c.total) c.nonneg)
  rw [← sum_mul] at h
  grind

theorem singleton_price_legal (gamma v dust : Rat) (level : 2/5 ≤ gamma)
    (crossing : v+dust ≤ 2/5) : v+dust ≤ gamma := by grind

/-- Exact rational reconstruction of the complete signed prime atom. -/
theorem corrected_prime_zero (debit : Rat) (hd : 1 < debit) :
    0 < 1/debit ∧ 1/debit ≤ 1 ∧ 1 + (1/debit)*(-debit) = 0 := by
  have hp : 0 < debit := by grind
  have inv := Rat.div_mul_cancel (a := (1:Rat)) (by grind : debit ≠ 0)
  refine ⟨(Rat.lt_div_iff hp).2 (by grind), ?_, ?_⟩
  · apply Rat.le_of_mul_le_mul_right _ hp
    rw [inv]; grind
  · grind

end BilinearParityBreak1Plus1.Simplex
