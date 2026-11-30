prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.ResidueSums

namespace TrackQ
open Lean.Grind

/-- Congruence of signed integers, including negative frequencies. -/
def Cong (q : Nat) (a b : Int) := a % q = b % q
instance (q a b) : Decidable (Cong q a b) := inferInstanceAs (Decidable (_ = _))

theorem cong_iff {q a b} : Cong q a b ↔ (q : Int) ∣ a-b :=
  Int.emod_eq_emod_iff_emod_sub_eq_zero.trans Int.dvd_iff_emod_eq_zero.symm

theorem Cong.add {q a b c d} (h : Cong q a b) (h' : Cong q c d) : Cong q (a+c) (b+d) := by
  unfold Cong at *
  rw [Int.add_emod, h, h', ← Int.add_emod]

theorem Cong.mul {q a b c d} (h : Cong q a b) (h' : Cong q c d) : Cong q (a*c) (b*d) := by
  unfold Cong at *
  rw [Int.mul_emod, h, h', ← Int.mul_emod]

theorem Cong.neg {q a b} (h : Cong q a b) : Cong q (-a) (-b) := by
  apply cong_iff.mpr
  obtain ⟨z,hz⟩ := cong_iff.mp h
  exact ⟨-z,by grind⟩

theorem Cong.reduce {q r a b} (h : Cong q a b) (hd : r ∣ q) : Cong r a b :=
  cong_iff.mpr (Int.dvd_trans (Int.natCast_dvd_natCast.mpr hd) (cong_iff.mp h))

theorem Cong.crt {q r a b} (hc : q.Coprime r) (h : Cong q a b) (h' : Cong r a b) :
    Cong (q*r) a b := by
  apply cong_iff.mpr
  apply Int.natAbs_dvd_natAbs.mp
  exact hc.mul_dvd_of_dvd_of_dvd (Int.natAbs_dvd_natAbs.mpr (cong_iff.mp h))
    (Int.natAbs_dvd_natAbs.mpr (cong_iff.mp h'))

def rep (q : Nat) (x : Int) := (x % q).toNat

theorem rep_eq {q} (hq : 0 < q) (x : Int) : ((rep q x : Nat) : Int) = x % q :=
  Int.toNat_of_nonneg (Int.emod_nonneg x (by omega))

theorem rep_lt {q} (hq : 0 < q) (x : Int) : rep q x < q := by
  have := rep_eq hq x
  have := Int.emod_lt_of_pos x (by omega : (0 : Int) < q)
  omega

theorem rep_cong {q} (hq : 0 < q) (x : Int) : Cong q (rep q x) x := by
  simp [Cong, rep_eq hq]

theorem cong_rep_eq {q a b} (h : Cong q a b) : rep q a = rep q b := congrArg Int.toNat h

theorem rep_small {q a : Nat} (h : a < q) : rep q a = a := by
  simp [rep, ← Int.natCast_emod, Nat.mod_eq_of_lt h]

theorem cong_small {q a b : Nat} (ha : a < q) (hb : b < q) :
    Cong q a b ↔ a = b := by
  simp [Cong, ← Int.natCast_emod, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Int.natCast_inj]

theorem cong_gcd {q a b} (h : Cong q a b) : Int.gcd a q = Int.gcd b q := by
  obtain ⟨z,hz⟩ := cong_iff.mp h
  have hh : a = b + z*q := by grind
  simp [hh]

def UnitAt (q : Nat) (a : Int) := Int.gcd a q = 1
instance (q a) : Decidable (UnitAt q a) := inferInstanceAs (Decidable (_ = _))

theorem unitAt_congr {q a b} (h : Cong q a b) : UnitAt q a ↔ UnitAt q b := by
  simp only [UnitAt, cong_gcd h]

theorem unitAt_mul {q a b} : UnitAt q (a*b) ↔ UnitAt q a ∧ UnitAt q b := by
  change (a*b).natAbs.Coprime q ↔ a.natAbs.Coprime q ∧ b.natAbs.Coprime q
  rw [Int.natAbs_mul, Nat.coprime_mul_iff_left]

theorem unitAt_product {q r a} : UnitAt (q*r) a ↔ UnitAt q a ∧ UnitAt r a :=
  Nat.coprime_mul_iff_right

theorem bezout_nat (a b : Nat) : ∃ x y : Int, (a.gcd b : Int) = a*x + b*y := by
  induction a, b using Nat.gcd.induction with
  | H0 n => exact ⟨0,1,by simp⟩
  | H1 a b _ ih =>
    obtain ⟨x,y,he⟩ := ih
    refine ⟨y-(b/a : Nat)*x,x,?_⟩
    rw [Nat.gcd_rec, he, Int.natCast_emod, Int.natCast_ediv]
    have := Int.mul_ediv_add_emod (b : Int) a
    grind

private theorem exists_inverse {q a} (h : UnitAt q a) : ∃ b, Cong q (a*b) 1 := by
  obtain ⟨x,y,he⟩ := bezout_nat a.natAbs q
  change a.natAbs.gcd q = 1 at h
  rw [h] at he
  rcases Int.natAbs_eq a with ha | ha
  · exact ⟨x,cong_iff.mpr ⟨-y,by grind⟩⟩
  · exact ⟨-x,cong_iff.mpr ⟨-y,by grind⟩⟩

noncomputable def inverse (q : Nat) (a : Int) : Int :=
  if h : UnitAt q a then Classical.choose (exists_inverse h) else 0

theorem inverse_spec {q a} (h : UnitAt q a) : Cong q (a*inverse q a) 1 := by
  simp only [inverse, dite_eq_left h]
  exact Classical.choose_spec (exists_inverse h)

theorem unitAt_of_inverse {q a b} (h : Cong q (a*b) 1) : UnitAt q a := by
  apply unitAt_mul.mp ((unitAt_congr h).mpr (by simp [UnitAt])) |>.1

theorem bezout_reciprocity {r u : Nat} (h : r.Coprime u) :
    Cong (r*u) (r*inverse u r + u*inverse r u) 1 := by
  apply Cong.crt h
  · have h₁ : Cong r (r*inverse u r) 0 := by simp [Cong]
    exact (h₁.add (inverse_spec (show UnitAt r u from h.symm))).trans (by simp)
  · have h₂ : Cong u (u*inverse r u) 0 := by simp [Cong]
    exact ((inverse_spec (show UnitAt u r from h)).add h₂).trans (by simp)

end TrackQ
