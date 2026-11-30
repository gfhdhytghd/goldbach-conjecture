import SubFiveSixthsEffective1Plus1.Aggregation
import SubFiveSixthsEffective1Plus1.Fourier
import SubFiveSixthsEffective1Plus1.Schedule

namespace SubFiveSixthsEffective1Plus1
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

/-- The actual arc functions and integral for a single intermediate band. -/
structure MeasuredBand (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] where
  X : Type
  integral : SectorIntegral R X
  model : X → Plane R
  regular : X → Plane R
  bounds : SectorBound R
  modelPos : 0 ≤ bounds.modelSq
  regularPos : 0 ≤ bounds.regularSq
  modelSup : ∀ x, (model x).normSq ≤ bounds.modelSq
  regularSup : ∀ x, (regular x).normSq ≤ bounds.regularSq
  errorMeas : integral.admissible (fun x => (Plane.error (model x) (regular x)).normSq)
  regularMeas : integral.admissible (fun x => (regular x).normSq)
  gram : integral.eval (fun x => (regular x).normSq) ≤ bounds.regularMass

def MeasuredBand.mass (s : MeasuredBand R) : R :=
  s.integral.eval (fun x => (Plane.error (s.model x) (s.regular x)).normSq)

private theorem band_sum (ss : List (MeasuredBand R)) :
    total ss MeasuredBand.mass ≤ total ss (fun s => s.bounds.cost) := by
  induction ss with
  | nil => exact Std.le_refl _
  | cons s ss ih =>
    have h : s.mass ≤ s.bounds.cost :=
      integrated_sector s.integral s.model s.regular s.modelPos s.regularPos
        s.modelSup s.regularSup s.errorMeas s.regularMeas s.gram
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    grind only

/-- Disjoint supports identify the norm of the error on the torus. The
coefficient at n is its real Fourier coefficient. This interface also accepts
an empty band list, for a one-tier prime-only estimate. -/
structure TierEnergy {xs : List Nat} (a : ArcData R xs) where
  V : Type
  space : FourierSpace R V
  error : V
  modes : Nat → V
  distinct : xs.Nodup
  unit : ∀ n ∈ xs, space.dot (modes n) (modes n) = 1
  orth : ∀ n ∈ xs, ∀ m ∈ xs, n ≠ m → space.dot (modes n) (modes m) = 0
  coefficient : ∀ n ∈ xs, a.minor n = space.dot error (modes n)
  bands : List (MeasuredBand R)
  outer : R
  partition : DisjointMass R (space.dot error error) outer (bands.map MeasuredBand.mass)

def TierEnergy.budget {xs : List Nat} {a : ArcData R xs} (t : TierEnergy a) :=
  t.outer+total t.bands (fun s => s.bounds.cost)

theorem TierEnergy.bound {xs : List Nat} {a : ArcData R xs} (t : TierEnergy a) :
    total xs (fun n => (a.minor n)^2) ≤ t.budget := by
  have vals : total xs (fun n => (a.minor n)^2) = total xs (fun n => (t.space.dot t.error (t.modes n))^2) :=
    congrArg List.sum (List.map_congr_left (fun n hn => by rw [t.coefficient n hn]))
  rw [vals]
  have h := t.space.bessel xs t.modes t.error t.distinct t.unit t.orth
  have h₁ : t.space.dot t.error t.error ≤ t.outer+total t.bands MeasuredBand.mass := t.partition.bound
  have h₂ := band_sum t.bands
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

theorem effective_21_26_goldbach {A B D start Z : Nat}
    (blocks : ∀ k, start ≤ k → ClassEvidence R (block (2^k)))
    (discard : ∀ k h, (blocks k h).discards*(scale 26 k)^5 ≤ D*2^k)
    (normal : ∀ k h, (blocks k h).normalEnergy.budget*(((scale 26 k)^5 : Nat) : R) ≤
      ((A*2^k : Nat) : R)*(blocks k h).normal.height^2)
    (attenuated : ∀ k h, (blocks k h).attenuatedEnergy.budget*(((scale 26 k)^5 : Nat) : R) ≤
      ((B*2^k : Nat) : R)*(blocks k h).attenuated.height^2)
    (hz : 4 ≤ Z) :
    (E Z)^26 ≤ (26*(A+B+D+(2^start)^5)*2^26*2^21)^26 * Z^21 := by
  apply from_eventual_blocks (d := 26) (s := 5) (C := A+B+D) (by decide) _ hz
  intro k h
  simpa only [Nat.add_mul] using (blocks k h).count (discard k h) (normal k h) (attenuated k h)

structure GlobalLedger (R : Type) [Field R] [LE R] [LT R] [Std.LawfulOrderLT R]
    [Std.IsLinearOrder R] [OrderedRing R] (k A B D : Nat) where
  classes : ClassEvidence R (block (2^k))
  spacing : classes.discards*(scale 26 k)^5 ≤ D*2^k
  normal : classes.normalEnergy.budget*(((scale 26 k)^5 : Nat) : R) ≤
    ((A*2^k : Nat) : R)*classes.normal.height^2
  attenuated : classes.attenuatedEnergy.budget*(((scale 26 k)^5 : Nat) : R) ≤
    ((B*2^k : Nat) : R)*classes.attenuated.height^2

/-- Dispatch on the single optional conductor per block. Both endpoints go
to their retained bin. The medium branch receives the four checked annuli. -/
theorem global_by_conductor {A B D start Z : Nat} (cond : Nat → Option Rat)
    (noClose : ∀ k, start ≤ k → cond k = none → GlobalLedger R k A B D)
    (smallCase : ∀ k c, start ≤ k → cond k = some c → c ≤ Schedule.small →
      GlobalLedger R k A B D)
    (middle : ∀ k c, start ≤ k → cond k = some c → Schedule.small < c → c ≤ Schedule.R →
      (∀ i, Schedule.ringTests (Schedule.ring i)) → GlobalLedger R k A B D)
    (large : ∀ k c, start ≤ k → cond k = some c → Schedule.R < c → GlobalLedger R k A B D)
    (hz : 4 ≤ Z) :
    (E Z)^26 ≤ (26*(A+B+D+(2^start)^5)*2^26*2^21)^26 * Z^21 := by
  let book (k : Nat) (h : start ≤ k) : GlobalLedger R k A B D := by
    cases o : cond k with
    | none => exact noClose k h o
    | some c =>
      by_cases s : c ≤ Schedule.small
      · exact smallCase k c h o s
      · by_cases m : c ≤ Schedule.R
        · exact middle k c h o (by grind only) m Schedule.each_annulus
        · exact large k c h o (by grind only)
  exact effective_21_26_goldbach (fun k h => (book k h).classes)
    (fun k h => (book k h).spacing) (fun k h => (book k h).normal)
    (fun k h => (book k h).attenuated) hz

end SubFiveSixthsEffective1Plus1
