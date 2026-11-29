import Std

namespace HarmanSieveLP

/-- The index lists specify the finite rows and columns. -/
def sumOn (s : List α) (f : α → Rat) : Rat :=
  match s with
  | [] => 0
  | i :: t => f i + sumOn t f

theorem sum_congr {s : List α} {f g : α → Rat}
    (h : ∀ i ∈ s, f i = g i) : sumOn s f = sumOn s g := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.forall_mem_cons] at h
    simp only [sumOn, h.1, ih h.2]

theorem sum_mono {s : List α} {f g : α → Rat}
    (h : ∀ i ∈ s, f i ≤ g i) : sumOn s f ≤ sumOn s g := by
  induction s with
  | nil => exact Rat.le_refl
  | cons i s ih =>
    rw [List.forall_mem_cons] at h
    exact Rat.le_trans (Rat.add_le_add_right.mpr h.1) (Rat.add_le_add_left.mpr (ih h.2))

theorem sum_zero (s : List α) : sumOn s (fun _ => 0) = 0 := by
  induction s <;> simp [sumOn, *, Rat.zero_add]

theorem sum_add (s : List α) (f g : α → Rat) :
    sumOn s (fun i => f i + g i) = sumOn s f + sumOn s g := by
  induction s with
  | nil => simp [sumOn, Rat.zero_add]
  | cons i s ih => simp only [sumOn, ih]; ac_rfl

theorem mul_sum (s : List α) (b : Rat) (f : α → Rat) :
    b * sumOn s f = sumOn s (fun i => b * f i) := by
  induction s <;> simp [sumOn, Rat.mul_add, Rat.mul_zero, *]

theorem sum_mul (s : List α) (f : α → Rat) (b : Rat) :
    sumOn s f * b = sumOn s (fun i => f i * b) := by
  simpa only [Rat.mul_comm _ b] using mul_sum s b f

theorem sum_swap (s : List α) (t : List β) (f : α → β → Rat) :
    sumOn s (fun i => sumOn t (f i)) = sumOn t (fun j => sumOn s (fun i => f i j)) := by
  induction s with
  | nil => exact (sum_zero t).symm
  | cons i s ih => simp only [sumOn, ih, sum_add]

abbrev Partition := List Nat

/-- Enumerate each multiplicity of the largest allowed part, then recurse. -/
def partsUpTo : Nat → Nat → List Partition
  | 0, n => if n == 0 then [[]] else []
  | j+1, n =>
    (List.range (n+1)).flatMap fun d =>
      if d % (j+1) = 0 then
        (partsUpTo j (n-d)).map (· ++ List.replicate (d/(j+1)) (j+1))
      else []

def partitions (n : Nat) := partsUpTo n n

def patterns (t : Nat) := (List.range (t+1)).flatMap partitions

def symmetry : Partition → Nat
  | [] => 1
  | x :: xs => x * (xs.count x + 1) * symmetry xs

def reference (L : Nat) (p : Partition) : Rat := mkRat L (symmetry p)

/-- Rational binomial recurrence for selecting k occurrences from n.
It also returns zero for k > n. -/
def chooseRat : Nat → Nat → Rat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => ((n+1 : Nat) : Rat) * chooseRat n k / ((k+1 : Nat) : Rat)

def incidence : Nat → Partition → Partition → Rat
  | 0, _, _ => 1
  | j+1, e, p =>
    let m := e.count (j+1)
    if m=0 then incidence j e p else chooseRat (p.count (j+1)) m * incidence j e p

def primeCost (L : Nat) (p : Partition) : Rat := if p == [L] then 1 else 0

/-- Bit s is set precisely when some labelled subset has sum s. -/
def subSums (p : Partition) := p.foldl (fun mask j : Nat => mask ||| (mask <<< j)) 1

def window (lo hi : Nat) (p : Partition) : Bool :=
  lo ≤ hi && (subSums p >>> lo) % (2^(hi+1-lo)) != 0

end HarmanSieveLP
