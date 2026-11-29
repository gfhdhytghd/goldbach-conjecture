import HarmanSieveLP.JointParityWitness

namespace HarmanSieveLP

structure FiniteLP (ι α : Type) where
  rows : List ι
  atoms : List α
  A : ι → α → Rat
  ref : α → Rat
  cost : α → Rat
  hit : α → Bool

namespace FiniteLP

variable (P : FiniteLP ι α)

def moment (x : α → Rat) (i : ι) := sumOn P.atoms (fun j => P.A i j * x j)
def price (y : ι → Rat) (j : α) := sumOn P.rows (fun i => y i * P.A i j)
def frozen (h : α → Rat) (j : α) := if P.hit j then h j else 0
def objective (x : α → Rat) := sumOn P.atoms (fun j => P.cost j * x j)

def dualValue (y : ι → Rat) (h : α → Rat) :=
  sumOn P.rows (fun i => y i * P.moment P.ref i) +
  sumOn P.atoms (fun j => P.frozen h j * P.ref j)

def Primal (x : α → Rat) : Prop :=
  (∀ j ∈ P.atoms, 0 ≤ x j) ∧ (∀ i ∈ P.rows, P.moment x i = P.moment P.ref i) ∧
  (∀ j ∈ P.atoms, P.hit j = true → x j = P.ref j)

def Dual (y : ι → Rat) (h : α → Rat) : Prop :=
  ∀ j ∈ P.atoms, P.price y j + P.frozen h j ≤ P.cost j

theorem transpose (x : α → Rat) (y : ι → Rat) :
    sumOn P.rows (fun i => y i * P.moment x i) =
    sumOn P.atoms (fun j => P.price y j * x j) := by
  simp only [moment, price, mul_sum, sum_mul, Rat.mul_assoc]
  exact sum_swap _ _ _

theorem dualIdentity (x : α → Rat) (y : ι → Rat) (h : α → Rat) (hx : P.Primal x) :
    P.dualValue y h = sumOn P.atoms (fun j => (P.price y j + P.frozen h j) * x j) := by
  obtain ⟨_, moments, frozen_eq⟩ := hx
  unfold dualValue
  rw [sum_congr (g := fun i => y i * P.moment x i)
        (fun i hi => congrArg (y i * ·) (moments i hi).symm), P.transpose]
  rw [sum_congr (s := P.atoms) (f := fun j => P.frozen h j * P.ref j)
        (g := fun j => P.frozen h j * x j) (by
          intro j hj
          cases hhit : P.hit j with
          | false => simp [frozen, hhit, Rat.zero_mul]
          | true => rw [frozen_eq j hj hhit])]
  simp only [Rat.add_mul, sum_add]

/-- Finite weak duality, with unrestricted multipliers on the frozen columns. -/
theorem weakDuality (x : α → Rat) (y : ι → Rat) (h : α → Rat)
    (hx : P.Primal x) (hy : P.Dual y h) : P.dualValue y h ≤ P.objective x := by
  rw [P.dualIdentity x y h hx]
  exact sum_mono (fun j hj => Rat.mul_le_mul_of_nonneg_right (hy j hj) (hx.1 j hj))

def Minimum (v : Rat) : Prop :=
  (∃ x, P.Primal x ∧ P.objective x = v) ∧
  (∀ x, P.Primal x → v ≤ P.objective x)

theorem certifiedMinimum (x : α → Rat) (y : ι → Rat) (h : α → Rat) (v : Rat)
    (hx : P.Primal x) (hy : P.Dual y h) (hp : P.objective x = v)
    (hd : P.dualValue y h = v) : P.Minimum v :=
  ⟨⟨x,hx,hp⟩, fun z hz => hd ▸ P.weakDuality z y h hz hy⟩

end FiniteLP

def grid (L T lo hi : Nat) : FiniteLP Partition Partition where
  atoms := partitions L
  rows := patterns T
  A := incidence L
  ref := reference L
  cost := primeCost L
  hit := window lo hi


/-- Free multiplier on a frozen column which makes its price exact. -/
def hitPrice (P : FiniteLP ι α) (y : ι → Rat) (j : α) := P.cost j - P.price y j

/-- Evaluate a sparse change of mass before multiplying by its incidence column. -/
def residual (P : FiniteLP ι α) (d : α → Rat) (i : ι) :=
  sumOn P.atoms (fun j => if d j=0 then 0 else P.A i j * d j)

theorem residual_eq (P : FiniteLP ι α) (d : α → Rat) (i : ι) :
    residual P d i = P.moment d i := by
  apply sum_congr
  intro j _
  split <;> simp_all [Rat.mul_zero]

theorem minimum_of_slackness (P : FiniteLP ι α) (d : α → Rat) (y : ι → Rat) (v : Rat)
    (hn : ∀ j ∈ P.atoms, 0 ≤ P.ref j + d j)
    (hm : ∀ i ∈ P.rows, residual P d i = 0)
    (hh : ∀ j ∈ P.atoms, P.hit j = true → d j=0)
    (hs : ∀ j ∈ P.atoms, P.hit j = false →
      P.price y j ≤ P.cost j ∧ (P.price y j = P.cost j ∨ P.ref j + d j=0))
    (hv : P.objective (fun j => P.ref j + d j) = v) : P.Minimum v := by
  let x := fun j => P.ref j + d j
  have hx : P.Primal x := by
    refine ⟨hn,?_,?_⟩
    · intro i hi
      have zero := (residual_eq P d i).symm.trans (hm i hi)
      unfold FiniteLP.moment
      simp only [x, Rat.mul_add, sum_add]
      change P.moment P.ref i + P.moment d i = P.moment P.ref i
      rw [zero, Rat.add_zero]
    · intro j hj hit
      simp [x,hh j hj hit,Rat.add_zero]
  have col (j : α) (hj : j∈P.atoms) :
      (P.price y j + P.frozen (hitPrice P y) j ≤ P.cost j) ∧
      (P.price y j + P.frozen (hitPrice P y) j) * x j = P.cost j * x j := by
    cases h : P.hit j with
    | true =>
      simp only [FiniteLP.frozen,h,ite_true,hitPrice]
      grind only
    | false =>
      have hb := hs j hj h
      simp only [FiniteLP.frozen,h,Bool.false_eq_true,ite_false,Rat.add_zero]
      exact ⟨hb.1,hb.2.elim (fun he => by rw [he]) (fun he => by simp [x,he,Rat.mul_zero])⟩
  apply P.certifiedMinimum x y (hitPrice P y) v hx (fun j hj => (col j hj).1) hv
  exact (P.dualIdentity x y _ hx).trans ((sum_congr (fun j hj => (col j hj).2)).trans hv)

namespace Phases

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

private def oneY : Partition → Rat
  | [] => 1
  | [1] => -1
  | [2] => -1
  | [3] => -1
  | [1, 1] => 1
  | [1, 2] => 1
  | [1, 1, 1] => -1
  | _ => 0

theorem one : (grid 12 6 4 6).Minimum (1) := by
  apply minimum_of_slackness _ (fun _ => 0) oneY
  all_goals decide +kernel

private def fifteenY : Partition → Rat
  | [] => 1
  | [1] => -1
  | [1, 1] => 1
  | [2] => -1
  | [1, 1, 1] => -1
  | [1, 2] => 1
  | [3] => -1
  | [1, 1, 1, 1] => 1
  | [1, 1, 2] => -1
  | [1, 3] => 1
  | [2, 2] => 1
  | [4] => -1
  | _ => 0

private def fifteenDelta : Partition → Rat
  | [4, 4, 4] => -1/32
  | [4, 8] => 3/32
  | [12] => -1/16
  | _ => 0

theorem fifteen : (grid 12 6 5 6).Minimum (15/16) := by
  apply minimum_of_slackness _ fifteenDelta fifteenY
  all_goals decide +kernel

private def firstHalfY : Partition → Rat
  | [] => 1
  | [1] => -1
  | [1, 1] => 1
  | [2] => -1
  | [1, 1, 1] => -1
  | [1, 2] => 1
  | [3] => -1
  | [1, 1, 1, 1] => 1
  | [1, 1, 2] => -1
  | [1, 3] => 1
  | [2, 2] => 1
  | [4] => -1
  | [1, 1, 1, 1, 1] => -1
  | [1, 1, 1, 2] => 1
  | [1, 1, 3] => -1
  | [1, 2, 2] => -1
  | [1, 4] => 1
  | [2, 3] => 1
  | [5] => -1
  | _ => 0

private def firstHalfDelta : Partition → Rat
  | [1, 3, 4, 4] => -1/8
  | [1, 3, 8] => 1/8
  | [1, 4, 7] => 1/4
  | [1, 11] => -1/4
  | [2, 2, 3, 5] => 1/7
  | [2, 2, 8] => -1/7
  | [2, 3, 7] => -2/7
  | [2, 5, 5] => -3/25
  | [2, 10] => 71/175
  | [3, 4, 5] => -1/5
  | [3, 9] => 12/35
  | [4, 4, 4] => -1/32
  | [4, 8] => 47/160
  | [5, 7] => 52/175
  | [12] => -281/400
  | _ => 0

theorem firstHalf : (grid 12 6 6 6).Minimum (119/400) := by
  apply minimum_of_slackness _ firstHalfDelta firstHalfY
  all_goals decide +kernel

private def secondHalfY : Partition → Rat
  | [] => 1
  | [1] => -1
  | [1, 1] => 1
  | [2] => -1
  | [1, 1, 1] => -1
  | [1, 2] => 1
  | [3] => -1
  | [1, 1, 1, 1] => 1
  | [1, 1, 2] => -1
  | [1, 3] => 1
  | [2, 2] => 1
  | [4] => -1
  | [1, 1, 1, 1, 1] => -3
  | [1, 1, 1, 2] => -1
  | [1, 1, 3] => -3
  | [1, 2, 2] => -3
  | [1, 4] => -1
  | [2, 3] => -1
  | [5] => -3
  | [2, 5] => 3
  | [3, 4] => 2
  | [7] => 2
  | _ => 0

private def secondHalfDelta : Partition → Rat
  | [1, 3, 4, 4] => 1/10
  | [1, 3, 8] => -1/10
  | [1, 4, 7] => -1/5
  | [1, 11] => 1/5
  | [3, 4, 5] => -1/5
  | [3, 9] => 1/5
  | [4, 4, 4] => -1/32
  | [4, 8] => 47/160
  | [5, 7] => 1/5
  | [12] => -37/80
  | _ => 0

theorem secondHalf : (grid 12 7 6 6).Minimum (43/80) := by
  apply minimum_of_slackness _ secondHalfDelta secondHalfY
  all_goals decide +kernel

private def emptyWindowY (_ : Partition) : Rat := 0

theorem emptyWindow : (grid 12 6 1 0).Minimum (0) := by
  apply minimum_of_slackness _ (fun p => reference 12 p * Parity.parity p.length) emptyWindowY
  · decide +kernel
  · intro i hi
    rw [residual_eq]
    change sumOn _ (fun j => incidence 12 i j * (reference 12 j * Parity.parity j.length)) = 0
    simp only [← Rat.mul_assoc]
    exact Parity.marked_all _ _ ((by decide +kernel : ∀ e ∈ patterns 6, e.sum+2≤12) i hi)
  all_goals decide +kernel

end Phases
end HarmanSieveLP
