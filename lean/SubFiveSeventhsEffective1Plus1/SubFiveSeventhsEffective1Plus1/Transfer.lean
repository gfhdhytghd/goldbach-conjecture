import SubFiveSeventhsEffective1Plus1.Aggregation
import SubFiveSeventhsEffective1Plus1.Fourier

namespace SubFiveSeventhsEffective1Plus1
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
  leftWeight : Nat → R
  rightWeight : Nat → R
  main : Nat → R
  minor : Nat → R
  regular : Nat → R
  allowance : Nat → R
  height : R
  positive : 0 < height
  lower : ∀ n ∈ xs, -allowance n ≤ regular n
  leftSupport : ∀ m, leftWeight m ≠ 0 → Prime m ∨ ProperPrimePower m
  rightSupport : ∀ m, rightWeight m ≠ 0 → Prime m ∨ ProperPrimePower m
  split : ∀ n ∈ xs, convolution n leftWeight rightWeight = main n + regular n + minor n
  gap : ∀ n ∈ xs, 4 ≤ n → n%2 = 0 → bad n = false →
    height + allowance n ≤ main n - powerMass n leftWeight rightWeight

theorem ArcData.count {xs : List Nat} {s C D : Nat} (a : ArcData R xs)
    (discard : xs.countP a.bad * s ≤ D)
    (energy : total xs (fun n => (a.minor n)^2) * (s : R) ≤ (C : R)*a.height^2) :
    xs.countP exceptional * s ≤ C+D := by
  let mask := fun n => exceptional n && !(a.bad n)
  have gap (n : Nat) (hn : n ∈ xs) (h : mask n = true) : a.height ≤ -a.minor n := by
    obtain ⟨ex,good⟩ : exceptional n = true ∧ a.bad n = false := by simpa [mask] using h
    obtain ⟨lo,even,missing⟩ := (exceptional_iff n).mp ex
    have split := a.split n hn
    rw [convolution_eq_powerMass a.leftSupport a.rightSupport missing] at split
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

/-- The global Fourier residual and the progression-restricted linear residual
have different mean-square estimates. They can overlap on the torus. -/
structure TierEnergy {xs : List Nat} (a : ArcData R xs) where
  V : Type
  space : FourierSpace R V
  f : V
  mode : Nat → V
  distinct : xs.Nodup
  normalized : ∀ n ∈ xs, space.dot (mode n) (mode n) = 1
  orthogonal : ∀ n ∈ xs, ∀ m ∈ xs, n ≠ m → space.dot (mode n) (mode m) = 0
  linear : Nat → R
  fit : ∀ n ∈ xs, a.minor n = space.dot f (mode n)+linear n
  fourierBudget : R
  linearBudget : R
  fourierBound : space.dot f f ≤ fourierBudget
  linearBound : total xs (fun n => (linear n)^2) ≤ linearBudget

def TierEnergy.budget {xs : List Nat} {a : ArcData R xs} (t : TierEnergy a) :=
  2*(t.fourierBudget+t.linearBudget)

theorem TierEnergy.bound {xs : List Nat} {a : ArcData R xs} (t : TierEnergy a) :
    total xs (fun n => (a.minor n)^2) ≤ t.budget := by
  have split (ys : List Nat) (covers : ∀ n ∈ ys, n ∈ xs) :
      total ys (fun n => (a.minor n)^2) ≤
        2*(total ys (fun n => (t.space.dot t.f (t.mode n))^2)+total ys (fun n => (t.linear n)^2)) := by
    induction ys with
    | nil => simp [total]; grind only
    | cons y ys ih =>
      have tail := ih (fun n hn => covers n (by simp [hn]))
      have fit := t.fit y (covers y (by simp))
      have sq := OrderedRing.sq_nonneg (a := t.space.dot t.f (t.mode y)-t.linear y)
      have each : (a.minor y)^2 ≤ 2*((t.space.dot t.f (t.mode y))^2+(t.linear y)^2) := by
        rw [fit]; grind
      simp only [total,List.map_cons,List.sum_cons] at tail ⊢
      grind only
  have both := split xs (fun _ h => h)
  have four := t.space.bessel xs t.mode t.f t.distinct t.normalized t.orthogonal
  have raw := t.fourierBound
  have lin := t.linearBound
  unfold budget; grind only

theorem ArcData.tier_count {xs : List Nat} {s C D : Nat} (a : ArcData R xs) (t : TierEnergy a)
    (discard : xs.countP a.bad * s ≤ D)
    (reserve : t.budget*(s : R) ≤ (C : R)*a.height^2) :
    xs.countP exceptional*s ≤ C+D :=
  a.count discard (Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right t.bound
    (OrderedRing.natCast_nonneg (R := R) (a := s))) reserve)

private theorem partition_count (xs : List Nat) (p : Nat → Bool) :
    xs.countP exceptional = (xs.filter p).countP exceptional +
      (xs.filter (fun n => !(p n))).countP exceptional := by
  induction xs with
  | nil => rfl
  | cons n xs ih => cases h : p n <;> cases e : exceptional n <;> simp [h,e,ih] <;> omega

/-- Separate prime weights and Fourier fits are allowed in the constant and
attenuated target classes. There is no uniform-height assumption across them. -/
structure ClassEvidence (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (xs : List Nat) where
  constantClass : Nat → Bool
  normal : ArcData R (xs.filter constantClass)
  attenuated : ArcData R (xs.filter (fun n => !(constantClass n)))
  normalEnergy : TierEnergy normal
  attenuatedEnergy : TierEnergy attenuated

def ClassEvidence.discards {xs : List Nat} (e : ClassEvidence R xs) :=
  (xs.filter e.constantClass).countP e.normal.bad +
    (xs.filter (fun n => !(e.constantClass n))).countP e.attenuated.bad

theorem ClassEvidence.count {xs : List Nat} (e : ClassEvidence R xs) {s A B D : Nat}
    (disc : e.discards*s ≤ D)
    (p : e.normalEnergy.budget*(s : R) ≤ (A : R)*e.normal.height^2)
    (q : e.attenuatedEnergy.budget*(s : R) ≤ (B : R)*e.attenuated.height^2) :
    xs.countP exceptional*s ≤ A+B+D := by
  have a := e.normal.tier_count e.normalEnergy (s := s) (Nat.le_refl _) p
  have b := e.attenuated.tier_count e.attenuatedEnergy (s := s) (Nat.le_refl _) q
  rw [partition_count xs e.constantClass, Nat.add_mul]
  unfold discards at disc
  rw [Nat.add_mul] at disc
  omega

/-- A quantitative transfer from the two separate Fourier energy budgets on each block. -/
theorem global_from_analytic_inputs {d s A B D start Z : Nat} (hs : s < d)
    (blocks : ∀ k, start ≤ k → ClassEvidence R (block (2^k)))
    (discard : ∀ k h, (blocks k h).discards*(scale d k)^s ≤ D*2^k)
    (normal : ∀ k h, (blocks k h).normalEnergy.budget*(((scale d k)^s : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).normal.height^2)
    (attenuated : ∀ k h, (blocks k h).attenuatedEnergy.budget*(((scale d k)^s : Nat) : R) ≤
      ((B*2^k : Nat) : R)*(blocks k h).attenuated.height^2)
    (hz : 4 ≤ Z) :
    (E Z)^d ≤ (d*(A+B+D+(2^start)^s)*2^d*2^(d-s))^d * Z^(d-s) := by
  apply from_eventual_blocks (C := A+B+D) hs _ hz
  intro k h
  simpa only [Nat.add_mul] using (blocks k h).count (discard k h) (normal k h) (attenuated k h)

end SubFiveSeventhsEffective1Plus1
