import TwoZoneZeroDensity1Plus1.Basic
import Init.Data.Nat.Coprime

namespace TwoZoneZeroDensity1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

inductive TwoPart where | one | four | eight deriving DecidableEq

def TwoPart.modulus : TwoPart → Nat
  | .one => 1 | .four => 4 | .eight => 8

/-- Ramanujan sum at the exceptional 2-primary conductor, for even arguments. -/
def ramTwo (t : TwoPart) (n : Nat) : Int :=
  match t with
  | .one => 1
  | .four => if n % 4 = 0 then 2 else if n % 2 = 0 then -2 else 0
  | .eight => if n % 8 = 0 then 4 else if n % 4 = 0 then -4 else 0

theorem twoTable (n : Nat) (he : n % 2 = 0) :
    (ramTwo .four n = if n % 4 = 0 then 2 else -2) ∧
    (ramTwo .eight n = if n % 8 = 0 then 4 else if n % 8 = 4 then -4 else 0) := by
  simp [ramTwo, he]
  repeat' split <;> omega

/-- Complete additive sum minus the contribution of the nonunits. -/
def ramPrimePower (q p n : Nat) : Int :=
  (if q ∣ n then (q:Int) else 0) - (if q/p ∣ n then ((q/p:Nat):Int) else 0)

theorem ramTwo_from_complete (n : Nat) :
    ramPrimePower 4 2 n = ramTwo .four n ∧ ramPrimePower 8 2 n = ramTwo .eight n := by
  simp [ramPrimePower, ramTwo, Nat.dvd_iff_mod_eq_zero]
  constructor <;> (repeat' split) <;> omega

/-- Signed numerator and denominator before division by the ordinary local factor. -/
theorem odd_euler_factor (p n : Nat) (hp : 3 ≤ p) :
    let c : Int := if p ∣ n then (p:Int)-1 else -1
    let den := ((p:Int)-1)^2 + c
    0 < den ∧ (if p ∣ n then (p:Int)*c = den else (p:Int)*c*((p:Int)-2) = -den) := by
  have hp' : (3:Int) ≤ p := by omega
  have pos := Int.mul_pos (show 0 < (p:Int) by omega) (show 0 < (p:Int)-2 by omega)
  by_cases hd : p ∣ n <;> simp [hd] <;> grind

structure Conductor where
  two : TwoPart
  three : Bool
  factors : List Nat
  large : ∀ p ∈ factors, 5 ≤ p
  prime : ∀ p ∈ factors, Prime p
  odd : ∀ p ∈ factors, Nat.Coprime 2 p
  separate : factors.Pairwise Nat.Coprime

def Conductor.star (c : Conductor) := c.factors.prod
def Conductor.r (c : Conductor) := c.two.modulus * (if c.three then 3 else 1) * c.star

theorem conductor_le (c : Conductor) : c.r ≤ 24 * c.star := by
  apply Nat.mul_le_mul_right
  cases c.two <;> cases c.three <;> decide

theorem star_positive (c : Conductor) : 0 < c.star := by
    change 0 < c.factors.prod
    have h : ∀ p ∈ c.factors, 0 < p := fun p hp => by have := c.large p hp; omega
    generalize c.factors = ps at h ⊢
    induction ps with
    | nil => decide
    | cons p ps ih => exact Nat.mul_pos (h p (by simp)) (ih (fun q hq => h q (by simp [hq])))

theorem conductor_positive (c : Conductor) : 0 < c.r := by
    unfold Conductor.r
    apply Nat.mul_pos _ (star_positive c)
    cases c.two <;> cases c.three <;> decide

private theorem coprime_prod {a : Nat} {ps : List Nat}
    (h : ∀ p ∈ ps, Nat.Coprime a p) : Nat.Coprime a ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    exact Nat.coprime_mul_iff_right.mpr ⟨h p (by simp), ih (fun q hq => h q (by simp [hq]))⟩

private theorem prod_dvd {ps : List Nat} {n : Nat} (hs : ps.Pairwise Nat.Coprime)
    (h : ∀ p ∈ ps, p ∣ n) : ps.prod ∣ n := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hp, ht⟩ := List.pairwise_cons.mp hs
    exact (coprime_prod hp).mul_dvd_of_dvd_of_dvd (h p (by simp))
      (ih ht (fun q hq => h q (by simp [hq])))

def ratioDen (n : Nat) (ps : List Nat) : Nat :=
  match ps with
  | [] => 1
  | p :: rest => (if p ∣ n then 1 else p - 2) * ratioDen n rest

private theorem den_bounds (ps : List Nat) (n : Nat) (h : ∀ p ∈ ps, 5 ≤ p) :
    1 ≤ ratioDen n ps ∧ ((∃ p ∈ ps, ¬ p ∣ n) → 3 ≤ ratioDen n ps) := by
  induction ps with
  | nil => simp [ratioDen]
  | cons p ps ih =>
    have hp := h p (by simp)
    obtain ⟨ha,hb⟩ := ih (fun q hq => h q (by simp [hq]))
    by_cases hd : p ∣ n
    · simp only [ratioDen, ite_eq_left hd, Nat.one_mul]
      exact ⟨ha, fun ⟨q,hq,hn⟩ => hb ⟨q, (List.mem_cons.mp hq).resolve_left (by grind), hn⟩⟩
    · simp only [ratioDen, ite_eq_right hd]
      have lower := Nat.mul_le_mul (show 3 ≤ p-2 by omega) ha
      exact ⟨by omega, fun _ => by omega⟩

def ratioNum (c : Conductor) (n : Nat) := if ramTwo c.two n = 0 then 0 else 1

theorem ratio_unit (c : Conductor) (n : Nat) : ratioNum c n ≤ ratioDen n c.factors := by
  have h := (den_bounds c.factors n c.large).1
  unfold ratioNum
  split <;> omega

/-- Cross-multiplied exact magnitude, including the vanishing case at 8. -/
theorem singularSeriesRatio (c : Conductor) (n : Nat)
    (away : ¬ c.star ∣ n ∨ ramTwo c.two n = 0) :
    3 * ratioNum c n ≤ ratioDen n c.factors := by
  by_cases hz : ramTwo c.two n = 0
  · simp [ratioNum, hz]
  have hm : ∃ p ∈ c.factors, ¬p ∣ n := by
    apply Classical.byContradiction
    intro h
    exact (away.resolve_right hz) (prod_dvd c.separate (fun p hp =>
      Classical.byContradiction fun hn => h ⟨p, hp, hn⟩))
  simpa [ratioNum, hz] using (den_bounds c.factors n c.large).2 hm

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem one_third {p : Nat} (hp : 5 ≤ p) : (1:R) / ((p-2 : Nat) : R) ≤ 1/3 := by
  have h := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (show 3 ≤ p-2 by omega)
  have pos : (0:R) < ((p-2 : Nat) : R) := by grind
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right pos).mp
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt pos)]
  grind

/-- Counts any duplicate-free sublist of [1,X], including a dyadic interval. -/
theorem count_even_multiples (c : Conductor) (xs : List Nat) (X : Nat) (nd : xs.Nodup)
    (bounds : ∀ n ∈ xs, 0 < n ∧ n ≤ X) :
    xs.countP (fun n => decide (2 ∣ n ∧ c.star ∣ n)) ≤ 12*X / c.r := by
  let u := 2*c.star
  let f := fun n => decide (2 ∣ n ∧ c.star ∣ n)
  have odd := coprime_prod c.odd
  have starPos := star_positive c
  have up : 0 < u := Nat.mul_pos (by decide) starPos
  have cover : xs.filter f ⊆ (List.range' 1 (X/u)).map (u * ·) := by
    intro n hn
    obtain ⟨hm,hf⟩ := List.mem_filter.mp hn
    obtain ⟨he,hs⟩ := _root_.of_decide_eq_true hf
    obtain ⟨j,hj⟩ := odd.mul_dvd_of_dvd_of_dvd he hs
    have hb := bounds n hm
    refine List.mem_map.mpr ⟨j, List.mem_range'_1.mpr ⟨?_, ?_⟩, hj.symm⟩
    · apply Classical.byContradiction
      intro h
      have : j = 0 := by omega
      simp [this] at hj
      omega
    · have hle : j ≤ X/u := (Nat.le_div_iff_mul_le up).mpr (by simpa [u, Conductor.star, Nat.mul_comm, hj] using hb.2)
      omega
  have filtered : (xs.filter f).Nodup := nd.filter f
  have count := filtered.length_le_of_subset cover
  simp only [List.length_map, List.length_range', ← List.countP_eq_length_filter] at count
  have rp := conductor_positive c
  apply Nat.le_trans count ((Nat.le_div_iff_mul_le rp).mpr ?_)
  have h := Nat.div_mul_le_self X u
  have hc := Nat.mul_le_mul_left (X/u) (conductor_le c)
  change X / u * c.r ≤ 12 * X
  have heq : X/u * (24*c.star) = 12*(X/u*u) := by dsimp [u]; grind
  exact Nat.le_trans hc (heq ▸ Nat.mul_le_mul_left 12 h)

end TwoZoneZeroDensity1Plus1
