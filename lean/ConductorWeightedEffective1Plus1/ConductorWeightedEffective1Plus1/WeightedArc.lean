import ConductorWeightedEffective1Plus1.Aggregation

namespace ConductorWeightedEffective1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

private theorem sum_add (xs : List Nat) (x y : Nat → R) :
    total xs (fun i => x i+y i) = total xs x + total xs y := by
  induction xs with
  | nil => simp [total] <;> grind only
  | cons _ _ ih => simp only [total,List.map_cons,List.sum_cons] at *; grind only

private theorem sum_scale (xs : List Nat) (k : R) (x : Nat → R) :
    total xs (fun i => k*x i) = k*total xs x := by
  induction xs with
  | nil => simp [total,Semiring.mul_zero]
  | cons _ _ ih => simp only [total,List.map_cons,List.sum_cons] at *; grind only

private theorem sum_lower (xs : List Nat) (x y : Nat → R)
    (h : ∀ i ∈ xs, -x i ≤ y i) : -total xs x ≤ total xs y := by
  induction xs with
  | nil => simp [total] <;> grind only
  | cons i xs ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total,List.map_cons,List.sum_cons] at *; grind only

private theorem squares_nonneg (xs : List Nat) (x : Nat → R) : 0 ≤ total xs (fun i => (x i)^2) := by
  induction xs with
  | nil => simp [total] <;> grind only
  | cons i xs ih =>
    have := OrderedRing.sq_nonneg (a := x i)
    simp only [total,List.map_cons,List.sum_cons] at *; grind only

/-- The finite Cauchy inequality, including a vanishing norm.
Using the determinant identity avoids division by either norm. -/
theorem finite_cauchy (xs : List Nat) (x y : Nat → R) :
    (total xs (fun i => x i*y i))^2 ≤ total xs (fun i => (x i)^2)*total xs (fun i => (y i)^2) := by
  induction xs with
  | nil => simp [total] <;> grind only
  | cons j xs ih =>
    have sq := squares_nonneg xs (fun i => x j*y i-y j*x i)
    have expansion : (fun i => (x j*y i-y j*x i)^2) =
        (fun i => ((x j)^2*(y i)^2 + (y j)^2*(x i)^2) + (-2*x j*y j)*(x i*y i)) := by
      funext i; grind only
    rw [expansion,sum_add,sum_add,sum_scale,sum_scale,sum_scale] at sq
    simp only [total,List.map_cons,List.sum_cons] at *; grind only

/-- Normalized real parts of the two ordered linear terms and the ordered
regular pairs. The local Gauss estimate and arc Cauchy bounds enter here. -/
structure MajorTerms (R : Type) [Field R] [LE R] where
  slots : List Nat
  norm : Nat → R
  poleWeight : Nat → R
  excWeight : Nat → R
  pole : Nat → R
  exc : Nat → R
  pair : Nat → Nat → R
  poleBound : ∀ i ∈ slots, -(poleWeight i * norm i) ≤ pole i
  excBound : ∀ i ∈ slots, -(excWeight i * norm i) ≤ exc i
  pairBound : ∀ i ∈ slots, ∀ j ∈ slots, -(norm i * norm j) ≤ pair i j
  poleUpper : ∀ i ∈ slots, pole i ≤ poleWeight i * norm i
  excUpper : ∀ i ∈ slots, exc i ≤ excWeight i * norm i
  pairUpper : ∀ i ∈ slots, ∀ j ∈ slots, pair i j ≤ norm i * norm j

def MajorTerms.error (a : MajorTerms R) : R :=
  2*total a.slots a.pole + 2*total a.slots a.exc + total a.slots (fun i => total a.slots (a.pair i))

def MajorTerms.budget (a : MajorTerms R) : R :=
  2*total a.slots (fun i => a.poleWeight i*a.norm i) +
    2*total a.slots (fun i => a.excWeight i*a.norm i) + (total a.slots a.norm)^2

omit [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R] in
theorem major_expansion (p e r : R) : (p+e+r)^2-(p+e)^2 = 2*p*r+2*e*r+r^2 := by grind only

theorem MajorTerms.lower (a : MajorTerms R) : -a.budget ≤ a.error := by
  have p := sum_lower _ _ _ a.poleBound
  have e := sum_lower _ _ _ a.excBound
  have pairs := sum_lower a.slots (fun i => a.norm i * total a.slots a.norm)
    (fun i => total a.slots (a.pair i)) (fun i hi => by
      rw [← sum_scale]; exact sum_lower _ _ _ (a.pairBound i hi))
  have eqn : (fun i => a.norm i * total a.slots a.norm) =
      (fun i => total a.slots a.norm * a.norm i) := by funext i; grind only
  rw [eqn,sum_scale] at pairs
  unfold MajorTerms.budget MajorTerms.error; grind only

private theorem sum_upper (xs : List Nat) (x y : Nat → R)
    (h : ∀ i ∈ xs, x i ≤ y i) : total xs x ≤ total xs y := by
  induction xs with
  | nil => simp [total] <;> grind only
  | cons i xs ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total,List.map_cons,List.sum_cons] at *; grind only

/-- Both signs of the regular contribution obey the conductor-weighted budget. -/
theorem MajorTerms.two_sided (a : MajorTerms R) : -a.budget ≤ a.error ∧ a.error ≤ a.budget := by
  refine ⟨a.lower, ?_⟩
  have p := sum_upper _ _ _ a.poleUpper
  have e := sum_upper _ _ _ a.excUpper
  have pairs := sum_upper a.slots (fun i => total a.slots (a.pair i))
    (fun i => a.norm i * total a.slots a.norm) (fun i hi => by
      rw [← sum_scale]; exact sum_upper _ _ _ (a.pairUpper i hi))
  have eqn : (fun i => a.norm i * total a.slots a.norm) =
      (fun i => total a.slots a.norm * a.norm i) := by funext i; grind only
  rw [eqn,sum_scale] at pairs
  unfold MajorTerms.budget MajorTerms.error; grind only

private theorem minor_charge (xs : List Nat) (mask : Nat → Bool) (v : Nat → R) {H : R}
    (hh : 0 < H) (gap : ∀ n ∈ xs, mask n = true → H ≤ -v n) :
    (xs.countP mask : R)*H^2 ≤ total xs (fun n => (v n)^2) := by
  induction xs with
  | nil => simp [total,Semiring.natCast_zero,Semiring.zero_mul] <;> grind only
  | cons n xs ih =>
    have t := ih (fun m hm => gap m (by simp [hm]))
    by_cases a : mask n = true
    · have := sq_mono (Std.le_of_lt hh) (gap n (by simp) a)
      simp [total,a,Semiring.natCast_succ] at t ⊢; grind only
    · have := OrderedRing.sq_nonneg (a := v n)
      simp [total,a] at t ⊢; grind only

private theorem cover (xs : List Nat) (bad : Nat → Bool) :
    xs.countP exceptional ≤ xs.countP bad + xs.countP (fun n => exceptional n && !(bad n)) := by
  induction xs with
  | nil => simp
  | cons n xs ih => cases h : bad n <;> cases e : exceptional n <;> simp [h,e] <;> omega

structure WeightedBlock (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (k d s C D : Nat) where
  bad : Nat → Bool
  weight : Nat → R
  main : Nat → R
  minor : Nat → R
  unitScale : Nat → R
  terms : Nat → MajorTerms R
  height : R
  positive : 0 < height
  nonneg : ∀ n ∈ block (2^k), 0 ≤ unitScale n
  support : ∀ m, weight m ≠ 0 → Prime m ∨ ProperPrimePower m
  split : ∀ n ∈ block (2^k), convolution n weight = main n + unitScale n*(terms n).error + minor n
  gap : ∀ n ∈ block (2^k), 4 ≤ n → n%2 = 0 → bad n = false →
    height + unitScale n*(terms n).budget ≤ main n - powerMass n weight
  discard : (block (2^k)).countP bad * (scale d k)^s ≤ D*2^k
  energy : total (block (2^k)) (fun n => (minor n)^2) * (((scale d k)^s : Nat) : R) ≤
    ((C*2^k : Nat) : R)*height^2

theorem WeightedBlock.count {k d s C D : Nat} (a : WeightedBlock R k d s C D) :
    (block (2^k)).countP exceptional * (scale d k)^s ≤ (C+D)*2^k := by
  let xs := block (2^k)
  let mask := fun n => exceptional n && !(a.bad n)
  have gap (n : Nat) (hn : n ∈ xs) (h : mask n = true) : a.height ≤ -a.minor n := by
    obtain ⟨ex,good⟩ : exceptional n = true ∧ a.bad n = false := by simpa [mask] using h
    obtain ⟨lo,even,missing⟩ := (exceptional_iff n).mp ex
    have split := a.split n hn
    rw [convolution_eq_powerMass a.support missing] at split
    have main := a.gap n hn lo even good
    have reg := OrderedRing.mul_le_mul_of_nonneg_left (a.terms n).lower (a.nonneg n hn)
    grind only
  have charge := minor_charge xs mask a.minor a.positive gap
  have paid := OrderedRing.mul_le_mul_of_nonneg_right charge
    (show (0 : R) ≤ (((scale d k)^s : Nat) : R) from OrderedRing.natCast_nonneg)
  have Hpos : 0 < a.height^2 := by have := OrderedRing.mul_pos a.positive a.positive; grind only
  have e := a.energy
  have retained : xs.countP mask*(scale d k)^s ≤ C*2^k := by
    apply OrderedRing.le_of_natCast_le_natCast (R := R)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right Hpos).mp
    change total xs _ * _ ≤ _ at e
    simp only [Semiring.natCast_mul] at *; grind only
  have both := Nat.mul_le_mul_right ((scale d k)^s) (cover xs a.bad)
  change xs.countP exceptional*_ ≤ (xs.countP a.bad+xs.countP mask)*_ at both
  have discard := a.discard
  change xs.countP a.bad*_ ≤ _ at discard
  change xs.countP exceptional*_ ≤ _
  rw [Nat.add_mul] at both ⊢; omega

theorem weighted_all_cutoffs {d s C D start Y : Nat} (hs : s < d)
    (data : ∀ k, start ≤ k → WeightedBlock R k d s C D) (hy : 4 ≤ Y) :
    (E Y)^d ≤ (d*(C+D+(2^start)^s)*2^d*2^(d-s))^d * Y^(d-s) :=
  from_eventual_blocks hs (fun k hk => (data k hk).count) hy

section
set_option exponentiation.threshold 1100
variable {C D start Y : Nat}

theorem effective_924_transfer (data : ∀ k, start ≤ k → WeightedBlock R k 250 19 C D) (hy : 4 ≤ Y) :
    (E Y)^250 ≤ (250*(C+D+(2^start)^19)*2^250*2^231)^250 * Y^231 :=
  weighted_all_cutoffs (by decide) data hy

theorem effective_926_transfer (data : ∀ k, start ≤ k → WeightedBlock R k 500 37 C D) (hy : 4 ≤ Y) :
    (E Y)^500 ≤ (500*(C+D+(2^start)^37)*2^500*2^463)^500 * Y^463 :=
  weighted_all_cutoffs (by decide) data hy

end
end ConductorWeightedEffective1Plus1
