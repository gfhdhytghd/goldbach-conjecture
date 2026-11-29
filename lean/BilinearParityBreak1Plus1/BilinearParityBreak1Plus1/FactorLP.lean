import BilinearParityBreak1Plus1.Basic

/-! Labelled-subset incidence and exact weak duality on partition grids, adapted from Track N. -/
namespace BilinearParityBreak1Plus1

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

/-- Interpret the inclusive bit mask, including the case of an empty window. -/
theorem window_iff {lo hi : Nat} {p : Partition} :
    window lo hi p = true ↔ ∃ k, lo ≤ k ∧ k ≤ hi ∧ (subSums p).testBit k = true := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne]
  constructor
  · rintro ⟨bounds, hn⟩
    apply Classical.byContradiction
    intro miss
    apply hn
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, Nat.zero_testBit]
    cases bit : (subSums p).testBit (lo+j) <;> simp [*]
    have outside : ¬ lo+j ≤ hi := fun hj => miss ⟨lo+j, by omega, hj, bit⟩
    omega
  · rintro ⟨k, hk, hk', bit⟩
    refine ⟨by omega, fun hz => ?_⟩
    have h := congrArg (fun n : Nat => n.testBit (k-lo)) hz
    have len : k-lo < hi+1-lo := by omega
    have idx : lo+(k-lo) = k := by omega
    simp [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight, len, idx, bit] at h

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

/-- A uniform, strictly positive lower bound on the prime objective. -/
def Positive : Prop := ∃ v : Rat, 0 < v ∧ ∀ x, P.Primal x → v ≤ P.objective x

theorem positive_iff_of_minimum {v : Rat} (hm : P.Minimum v) : P.Positive ↔ 0 < v := by
  obtain ⟨⟨x, hx, obj⟩, lower⟩ := hm
  constructor
  · rintro ⟨w, hw, bound⟩
    have h := bound x hx
    grind
  · exact fun hv => ⟨v, hv, lower⟩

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

theorem patterns_mono {T U : Nat} (levels : T ≤ U) {i : Partition}
    (hi : i ∈ patterns T) : i ∈ patterns U := by
  obtain ⟨n, hn, he⟩ := List.mem_flatMap.mp hi
  have lt := List.mem_range.mp hn
  exact List.mem_flatMap.mpr ⟨n, List.mem_range.mpr (by omega), he⟩

theorem window_mono {a b c d : Nat} {p : Partition}
    (inside : ∀ k, a ≤ k → k ≤ b → c ≤ k ∧ k ≤ d)
    (hit : window a b p = true) : window c d p = true := by
  obtain ⟨k, h₁, h₂, bit⟩ := window_iff.mp hit
  exact window_iff.mpr ⟨k, (inside k h₁ h₂).1, (inside k h₁ h₂).2, bit⟩

/-- Raising the cutoff and enlarging the window can only add primal constraints. -/
theorem grid_primal_restrict {L T U a b c d : Nat} {x : Partition → Rat}
    (levels : T ≤ U) (windows : ∀ k, a ≤ k → k ≤ b → c ≤ k ∧ k ≤ d)
    (hx : (grid L U c d).Primal x) : (grid L T a b).Primal x := by
  exact ⟨hx.1, fun i hi => hx.2.1 i (patterns_mono levels hi),
    fun j hj hit => hx.2.2 j hj (window_mono windows hit)⟩

theorem grid_positive_mono {L T U a b c d : Nat}
    (levels : T ≤ U) (windows : ∀ k, a ≤ k → k ≤ b → c ≤ k ∧ k ≤ d)
    (hp : (grid L T a b).Positive) : (grid L U c d).Positive := by
  obtain ⟨v, hv, lower⟩ := hp
  exact ⟨v, hv, fun _ hx => lower _ (grid_primal_restrict levels windows hx)⟩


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

/-- Scale a rational exponent window to its inclusive grid indices. A valid window
has 0 < a ≤ b ≤ 1/2 and the Type I level is below one. -/
def shapeLP (L : Nat) (γ a b : Rat) : FiniteLP Partition Partition :=
  grid L (γ * L).floor.toNat (a * L).ceil.toNat (b * L).floor.toNat

end BilinearParityBreak1Plus1
