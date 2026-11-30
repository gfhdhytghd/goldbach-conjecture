import SubLiEffectiveGoldbach1Plus1.Aggregation

namespace SubLiEffectiveGoldbach1Plus1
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

structure ArcBlock (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (k d s C D : Nat) where
  bad : Nat → Bool
  weight : Nat → R
  main : Nat → R
  minor : Nat → R
  regular : Nat → R
  allowance : Nat → R
  height : R
  positive : 0 < height
  lower : ∀ n ∈ block (2^k), -allowance n ≤ regular n
  support : ∀ m, weight m ≠ 0 → Prime m ∨ ProperPrimePower m
  split : ∀ n ∈ block (2^k), convolution n weight = main n + regular n + minor n
  gap : ∀ n ∈ block (2^k), 4 ≤ n → n%2 = 0 → bad n = false →
    height + allowance n ≤ main n - powerMass n weight
  discard : (block (2^k)).countP bad * (scale d k)^s ≤ D*2^k
  energy : total (block (2^k)) (fun n => (minor n)^2) * (((scale d k)^s : Nat) : R) ≤
    ((C*2^k : Nat) : R)*height^2

theorem ArcBlock.count {k d s C D : Nat} (a : ArcBlock R k d s C D) :
    (block (2^k)).countP exceptional * (scale d k)^s ≤ (C+D)*2^k := by
  let xs := block (2^k)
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
    (data : ∀ k, start ≤ k → ArcBlock R k d s C D) (hy : 4 ≤ Y) :
    (E Y)^d ≤ (d*(C+D+(2^start)^s)*2^d*2^(d-s))^d * Y^(d-s) :=
  from_eventual_blocks hs (fun k hk => (data k hk).count) hy

/-- Effective fixed-exponent transfer from the real-variable block estimates. -/
theorem effective_sub_li_goldbach_1plus1 {C D start Y : Nat}
    (data : ∀ k, start ≤ k → ArcBlock R k 250 29 C D) (hy : 4 ≤ Y) :
    (E Y)^250 ≤ (250*(C+D+(2^start)^29)*2^250*2^221)^250 * Y^221 :=
  weighted_all_cutoffs (by decide) data hy

end SubLiEffectiveGoldbach1Plus1
