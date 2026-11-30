import DeuringHeilbronnEffective1Plus1.Aggregation

namespace DeuringHeilbronnEffective1Plus1
open Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [Std.LawfulOrderLT R] [Std.IsLinearOrder R] [OrderedRing R]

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

/-- Pointwise analytic data, prior to the discard and energy estimates. -/
structure ArcData (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (xs : List Nat) where
  bad : Nat → Bool
  weight : Nat → R
  main : Nat → R
  minor : Nat → R
  regular : Nat → R
  allowance : Nat → R
  height : R
  positive : 0 < height
  lower : ∀ n ∈ xs, -allowance n ≤ regular n
  support : ∀ m, weight m ≠ 0 → Prime m ∨ ProperPrimePower m
  split : ∀ n ∈ xs, convolution n weight = main n + regular n + minor n
  gap : ∀ n ∈ xs, 4 ≤ n → n%2 = 0 → bad n = false →
    height + allowance n ≤ main n - powerMass n weight

theorem ArcData.count {xs : List Nat} {s C D : Nat} (a : ArcData R xs)
    (discard : xs.countP a.bad * s ≤ D)
    (energy : total xs (fun n => (a.minor n)^2) * (s : R) ≤ (C : R)*a.height^2) :
    xs.countP exceptional * s ≤ C+D := by
  let mask := fun n => exceptional n && !(a.bad n)
  have gap (n : Nat) (hn : n ∈ xs) (h : mask n = true) : a.height ≤ -a.minor n := by
    obtain ⟨ex,good⟩ : exceptional n = true ∧ a.bad n = false := by simpa [mask] using h
    obtain ⟨lo,even,missing⟩ := (exceptional_iff n).mp ex
    have split := a.split n hn
    rw [convolution_eq_powerMass a.support missing] at split
    have main := a.gap n hn lo even good
    have reg := a.lower n hn
    grind only
  have charge := minor_charge xs mask a.minor a.positive gap
  have paid := OrderedRing.mul_le_mul_of_nonneg_right charge (OrderedRing.natCast_nonneg (R := R) (a := s))
  have Hpos : 0 < a.height^2 := by have := OrderedRing.mul_pos a.positive a.positive; grind only
  have retained : xs.countP mask*s ≤ C := by
    apply OrderedRing.le_of_natCast_le_natCast (R := R)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right Hpos).mp
    simp only [Semiring.natCast_mul]; grind only
  have both := Nat.mul_le_mul_right s (cover xs a.bad)
  change xs.countP exceptional*_ ≤ (xs.countP a.bad+xs.countP mask)*_ at both
  rw [Nat.add_mul] at both
  omega

/-- Summing the three analytic branches at all cutoffs, including the finite initial segment. -/
theorem effective_50_59_goldbach {C D start Y : Nat}
    (data : ∀ k, start ≤ k → ArcData R (block (2^k)))
    (discard : ∀ k hk, (block (2^k)).countP (data k hk).bad * (scale 59 k)^9 ≤ D*2^k)
    (energy : ∀ k hk, total (block (2^k)) (fun n => ((data k hk).minor n)^2) *
        (((scale 59 k)^9 : Nat) : R) ≤ ((C*2^k : Nat) : R)*(data k hk).height^2)
    (hy : 4 ≤ Y) :
    (E Y)^59 ≤ (59*(C+D+(2^start)^9)*2^59*2^50)^59 * Y^50 := by
  apply from_eventual_blocks (d := 59) (s := 9) (C := C+D) (start := start) (by decide) _ hy
  intro k hk
  simpa [Nat.add_mul] using (data k hk).count (discard k hk) (energy k hk)


/-- Native-scale minor energy, the possibly attenuated major height, and
the relative size of the arc level compared to the length of the window. -/
structure NativeEnergy {xs : List Nat} (a : ArcData R xs) (Y H s C G : Nat) where
  level : R
  loss : R
  levelPos : 0 < level
  minorEnergy : total xs (fun n => (a.minor n)^2)*level ≤ (C : R)*(Y : R)^3
  majorHeight : (Y : R)^2 ≤ (G : R)*loss*a.height^2
  reserve : (s : R)*loss*(Y : R) ≤ level*(H : R)

theorem NativeEnergy.charge {xs : List Nat} {a : ArcData R xs} {Y H s C G : Nat}
    (e : NativeEnergy a Y H s C G) :
    total xs (fun n => (a.minor n)^2)*(s : R) ≤ ((C*G*H : Nat) : R)*a.height^2 := by
  let cost := total xs (fun n => (a.minor n)^2)
  have first := OrderedRing.mul_le_mul_of_nonneg_right e.minorEnergy
    (OrderedRing.natCast_nonneg (R := R) (a := s))
  have cg := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := R) (a := C))
    (OrderedRing.natCast_nonneg (R := R) (a := G))
  have cy := OrderedRing.mul_nonneg (OrderedRing.natCast_nonneg (R := R) (a := C))
    (OrderedRing.natCast_nonneg (R := R) (a := Y))
  have second := OrderedRing.mul_le_mul_of_nonneg_right e.majorHeight
    (OrderedRing.mul_nonneg cy (OrderedRing.natCast_nonneg (R := R) (a := s)))
  have third := OrderedRing.mul_le_mul_of_nonneg_right e.reserve
    (OrderedRing.mul_nonneg cg (OrderedRing.sq_nonneg (a := a.height)))
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right e.levelPos).mp
  simp only [Semiring.natCast_mul]
  grind only

/-- A rational saving a/b on native dyadic blocks transfers at that same
fixed exponent, with the complete finite prefix charged to the constant. -/
theorem effective_from_native {a b C G D start Y : Nat} (hs : a < b)
    (arcs : ∀ k, start ≤ k → ArcData R (block (2^k)))
    (discard : ∀ k hk, (block (2^k)).countP (arcs k hk).bad * (scale b k)^a ≤ D*2^k)
    (native : ∀ k hk, NativeEnergy (arcs k hk) (2^k) (2^k) ((scale b k)^a) C G)
    (hy : 4 ≤ Y) :
    (E Y)^b ≤ (b*(C*G+D+(2^start)^a)*2^b*2^(b-a))^b * Y^(b-a) := by
  apply from_eventual_blocks (d := b) (s := a) (C := C*G+D) (start := start) hs _ hy
  intro k hk
  simpa [Nat.add_mul] using (arcs k hk).count (discard k hk) (native k hk).charge

theorem effective_50_59_from_arcs {C G D start Y : Nat}
    (arcs : ∀ k, start ≤ k → ArcData R (block (2^k)))
    (discard : ∀ k hk, (block (2^k)).countP (arcs k hk).bad * (scale 59 k)^9 ≤ D*2^k)
    (native : ∀ k hk, NativeEnergy (arcs k hk) (2^k) (2^k) ((scale 59 k)^9) C G)
    (hy : 4 ≤ Y) :
    (E Y)^59 ≤ (59*(C*G+D+(2^start)^9)*2^59*2^50)^59 * Y^50 := by
  exact effective_from_native (a := 9) (b := 59) (by decide) arcs discard native hy

end DeuringHeilbronnEffective1Plus1
