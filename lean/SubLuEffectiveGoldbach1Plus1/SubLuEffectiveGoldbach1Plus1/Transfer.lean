import SubLuEffectiveGoldbach1Plus1.Aggregation

namespace SubLuEffectiveGoldbach1Plus1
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
theorem effective_sub_lu_goldbach_1plus1 {C D start Y : Nat}
    (data : ∀ k, start ≤ k → ArcData R (block (2^k)))
    (discard : ∀ k hk, (block (2^k)).countP (data k hk).bad * (scale 31 k)^4 ≤ D*2^k)
    (energy : ∀ k hk, total (block (2^k)) (fun n => ((data k hk).minor n)^2) *
        (((scale 31 k)^4 : Nat) : R) ≤ ((C*2^k : Nat) : R)*(data k hk).height^2)
    (hy : 4 ≤ Y) :
    (E Y)^31 ≤ (31*(C+D+(2^start)^4)*2^31*2^27)^31 * Y^27 := by
  apply from_eventual_blocks (d := 31) (s := 4) (C := C+D) (start := start) (by decide) _ hy
  intro k hk
  simpa [Nat.add_mul] using (data k hk).count (discard k hk) (energy k hk)

end SubLuEffectiveGoldbach1Plus1
