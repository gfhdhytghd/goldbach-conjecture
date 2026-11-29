import HarmanSieveLP.CycleIndex

namespace HarmanSieveLP
namespace Parity

def parity (n : Nat) : Rat := if n % 2 = 0 then 1 else -1

theorem parity_pow (n : Nat) : parity n = (-1 : Rat)^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Rat.pow_succ, ← ih]
    unfold parity
    split <;> split <;> first | decide +kernel | omega

theorem parity_add (m n : Nat) : parity (m+n) = parity m * parity n := by
  unfold parity
  split <;> split <;> split <;> first | decide +kernel | omega

def joint (L : Nat) (p q : Partition) : Rat :=
  reference L p * reference L q * (1-parity (p.length+q.length))

theorem joint_formula (L : Nat) (p q : Partition) :
    joint L p q = reference L p * reference L q *
      (1-(-1 : Rat)^(p.length+q.length)) := by rw [joint, parity_pow]

theorem reference_nonnegative (L : Nat) (p : Partition) : 0 ≤ reference L p := by
  rw [← Rat.num_nonneg, reference, Rat.num_mkRat]
  split
  · decide
  · exact Int.ediv_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)

theorem joint_nonnegative (L : Nat) (p q : Partition) : 0 ≤ joint L p q := by
  apply Rat.mul_nonneg (Rat.mul_nonneg (reference_nonnegative ..) (reference_nonnegative ..))
  unfold parity
  split <;> decide +kernel

theorem prime_prime_zero (L : Nat) : joint L [L] [L] = 0 := by
  unfold joint
  have h : (1-parity ([L].length+[L].length) : Rat) = 0 := by
    change (1-parity 2 : Rat) = 0
    decide +kernel
  rw [h, Rat.mul_zero]

theorem joint_symm (L : Nat) (p q : Partition) : joint L p q = joint L q p := by
  simp only [joint, Nat.add_comm p.length, Rat.mul_comm (reference L p)]

def signedMoment (L : Nat) (e : Partition) :=
  sumOn (partitions L) (fun q => incidence L e q * reference L q * parity q.length)

private theorem weight_normalization (k : Nat) (p : Partition)
    (hp : ∀ j ∈ p, 0<j ∧ j≤k) :
    CycleIndex.markedWeight (fun j => p.count j) k * (symmetry p : Rat) = parity p.length := by
  induction p with
  | nil =>
    simp only [List.count_nil,CycleIndex.weight_empty,symmetry,List.length_nil]
    decide +kernel
  | cons j p ih =>
    rw [List.forall_mem_cons] at hp
    have prev := ih hp.2
    have hn : ((j*(p.count j+1) : Nat) : Rat) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt (Nat.mul_pos hp.1.1 (by omega))
    rw [CycleIndex.weight_cons _ _ _ hp.1.1 hp.1.2,symmetry,List.length_cons,parity_add]
    have neg : parity 1 = -1 := by decide +kernel
    rw [neg]
    grind only

private theorem symmetry_pos (p : Partition) (hp : ∀ j ∈ p, 0<j) : 0<symmetry p := by
  induction p with
  | nil => decide
  | cons j p ih =>
    rw [List.forall_mem_cons] at hp
    exact Nat.mul_pos (Nat.mul_pos hp.1 (by omega)) (ih hp.2)

private theorem signed_reference (L : Nat) (p : Partition) (hp : p∈partitions L) :
    reference L p * parity p.length = (L : Rat) * CycleIndex.markedWeight (fun j => p.count j) L := by
  have bound := CycleIndex.parts_bounded L L p hp
  have norm := weight_normalization L p bound
  have nz : (symmetry p : Rat) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (symmetry_pos p (fun j h => (bound j h).1))
  rw [reference,Rat.mkRat_eq_div,Rat.intCast_natCast]
  grind only

/-- Symbolic cancellation for every grid size, on the same partition list as the LP. -/
theorem marked_all (L : Nat) (e : Partition) (h : e.sum+2≤L) : signedMoment L e=0 := by
  have vanish := CycleIndex.marked_vanishes (fun j => e.count j) L
    (by have := CycleIndex.degree_bound e L; omega)
  have expansion := CycleIndex.sum_atoms (fun j => e.count j) L L
  rw [← expansion] at vanish
  unfold signedMoment
  rw [sum_congr (g := fun p => (L : Rat) * CycleIndex.atomTerm (fun j => e.count j) (fun j => p.count j) L) (by
    intro p hp
    rw [CycleIndex.atom_as_incidence,Rat.mul_assoc,signed_reference _ _ hp]
    grind only), ← mul_sum]
  exact (congrArg ((L : Rat) * ·) vanish).trans (Rat.mul_zero _)

private theorem incidence_empty (k : Nat) (p : Partition) : incidence k [] p = 1 := by
  induction k with
  | zero => rfl
  | succ k ih => simpa only [incidence, List.count_nil, ite_true] using ih

/-- The unmarked signed cycle index on the actual partition grid. -/
theorem cycleIndex_vanishes (m : Nat) (hm : 2 ≤ m) :
    sumOn (partitions m) (fun p => (-1 : Rat)^p.length / (symmetry p : Rat)) = 0 := by
  have vanish := marked_all m [] (by simpa using hm)
  unfold signedMoment at vanish
  simp only [incidence_empty, Rat.one_mul, reference, Rat.mkRat_eq_div, Rat.intCast_natCast] at vanish
  have scaled : (m : Rat) *
      sumOn (partitions m) (fun p => (-1 : Rat)^p.length / (symmetry p : Rat)) = 0 := by
    rw [mul_sum]
    refine (sum_congr (g := fun p => ((m : Rat) / (symmetry p : Rat)) * parity p.length) ?_).trans vanish
    intro p _
    simp only [← parity_pow, Rat.div_def]
    rw [Rat.mul_comm (parity p.length), ← Rat.mul_assoc]
  have nonzero : (m : Rat) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  exact (Rat.mul_eq_zero.mp scaled).resolve_left nonzero

theorem right_moment_of_cancel (L : Nat) (p e : Partition) (he : signedMoment L e = 0) :
    sumOn (partitions L) (fun q => incidence L e q * joint L p q) =
    sumOn (partitions L) (fun q => incidence L e q * (reference L p * reference L q)) := by
  have splitTerm (q : Partition) :
      incidence L e q * joint L p q =
      incidence L e q * (reference L p * reference L q) +
      (-(reference L p * parity p.length)) *
      (incidence L e q * reference L q * parity q.length) := by
    unfold joint
    rw [parity_add]
    grind only
  rw [sum_congr (fun q _ => splitTerm q), sum_add, ← mul_sum]
  change _ + _ * signedMoment L e = _
  rw [he, Rat.mul_zero, Rat.add_zero]

/-- Condition on *any* opposite atom. The equality can then be tested against any weights. -/
theorem right_moment (L : Nat) (p e : Partition) (he : e.sum+2≤L) :
    sumOn (partitions L) (fun q => incidence L e q * joint L p q) =
    sumOn (partitions L) (fun q => incidence L e q * (reference L p * reference L q)) :=
  right_moment_of_cancel _ _ _ (marked_all L e he)

theorem left_moment (L : Nat) (q e : Partition) (he : e.sum+2≤L) :
    sumOn (partitions L) (fun p => incidence L e p * joint L p q) =
    sumOn (partitions L) (fun p => incidence L e p * (reference L p * reference L q)) := by
  simpa only [joint_symm L q,Rat.mul_comm (reference L q)] using right_moment L q e he

theorem bidirectional (L : Nat) (test : Partition → Rat) (e : Partition) (he : e.sum+2≤L) :
    (sumOn (partitions L) (fun p => test p *
       sumOn (partitions L) (fun q => incidence L e q * joint L p q)) =
     sumOn (partitions L) (fun p => test p *
       sumOn (partitions L) (fun q => incidence L e q * (reference L p * reference L q)))) ∧
    (sumOn (partitions L) (fun q => test q *
       sumOn (partitions L) (fun p => incidence L e p * joint L p q)) =
     sumOn (partitions L) (fun q => test q *
       sumOn (partitions L) (fun p => incidence L e p * (reference L p * reference L q)))) := by
  constructor <;> apply sum_congr <;> intro p _
  · rw [right_moment L p e he]
  · rw [left_moment L p e he]

end Parity
end HarmanSieveLP
