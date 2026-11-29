import MontgomeryVaughan1Plus1.Dichotomy

namespace MontgomeryVaughan1Plus1
open Std Lean.Grind

def savingDen : Nat := 45348
def blockScale (k : Nat) := 2^(k/(8*savingDen))
def envelope (k : Nat) := 2^(k-k/savingDen)

set_option exponentiation.threshold 512 in
theorem exponent_certificate :
    2*10^103*2^24 ≤ 2^((7558-198)/20) ∧
    ¬ 2*10^103*2^24 ≤ 2^((7557-198)/20) ∧
    2*198 ≤ 7558 ∧ 6*7558 = savingDen ∧
    (1/30232 : Rat) = 1/15116 - 1/30232 ∧ (1/savingDen : Rat) < 1/30232 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩ <;> (try simp only [savingDen]) <;> grind

theorem optimal_split (w e : Rat) : min e (w-e) ≤ w/2 := by
  by_cases h : e ≤ w-e <;> grind

def E (x : Nat) := (List.range' 1 x).countP exceptional

theorem four_is_represented : hasPrimePair 4 = true ∧ E 4 = 0 := by decide

theorem E_mono {a b : Nat} (h : a ≤ b) : E a ≤ E b :=
  (List.range'_sublist_right (s := 1) (step := 1) |>.mpr h).countP_le

theorem E_double (x : Nat) : E (2*x) = E x + (block x).countP exceptional := by
  unfold E block
  rw [show 2*x = x+x by omega, ← List.range'_append_1, List.countP_append, Nat.add_comm 1 x]

theorem E_dyadic_difference (x : Nat) : E (2*x) - E x = (block x).countP exceptional := by
  rw [E_double]
  omega

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- All analytic statements are parameters for sufficiently large blocks. Smaller
blocks are paid for by their length. No verification of Goldbach below a cutoff is assumed. -/
structure AnalyticInputs (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] where
  start : Nat
  constant : Nat
  circle : ∀ k ≥ start, CircleBlock R (2^k) (blockScale k)
  major : ∀ k hk, MajorArcZeroFreeOrSiegelDichotomy (circle k hk) constant
  minor : ∀ k hk, VaughanMinorArcMeanSquare (circle k hk) constant

def budget (C k₀ : Nat) := 256*(3*C+24)+2^k₀

private theorem round_scale (k : Nat) : 2^k ≤ 256*envelope k*(blockScale k)^8 := by
  unfold envelope blockScale
  rw [show (256:Nat) = 2^8 by decide, ← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold savingDen
  omega

theorem aligned_dyadic (h : AnalyticInputs R) (k : Nat) :
    E (2*(2^k))-E (2^k) ≤ budget h.constant h.start * envelope k := by
  rw [E_dyadic_difference]
  have ep : 0 < envelope k := Nat.pow_pos (by decide)
  by_cases hk : h.start ≤ k
  · have tpos : 0 < blockScale k := Nat.pow_pos (by decide)
    have bound := dyadic_transfer tpos (h.circle k hk) (h.major k hk) (h.minor k hk)
    have upper := Nat.mul_le_mul_left (3*h.constant+24) (round_scale k)
    have le := Nat.le_trans bound upper
    apply Nat.le_of_mul_le_mul_right (c := (blockScale k)^8) _ (Nat.pow_pos tpos)
    unfold budget
    calc
      _ ≤ (3*h.constant+24) * (256*envelope k*blockScale k^8) := le
      _ = (256*(3*h.constant+24))*envelope k*blockScale k^8 := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have size := List.countP_le_length (p := exceptional) (l := block (2^k))
    simp only [block, List.length_range'] at size
    have le := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ h.start by omega)
    have b : 2^h.start ≤ budget h.constant h.start := Nat.le_add_left ..
    have b' := Nat.mul_le_mul b ep
    rw [Nat.mul_one] at b'
    exact Nat.le_trans size (Nat.le_trans le b')

private theorem envelope_step (k : Nat) :
    envelope k ≤ envelope (k+1) ∧ 2*envelope k ≤ envelope (k+2) := by
  unfold envelope savingDen
  rw [Nat.mul_comm 2, ← Nat.pow_succ]
  constructor <;> apply Nat.pow_le_pow_right (by decide) <;> omega

theorem dyadicAggregation (K : Nat)
    (step : ∀ k : Nat, E (2*(2^k))-E (2^k) ≤ K*envelope k) (k : Nat) :
    E (2^k) ≤ 4*K*envelope k := by
  have next (j : Nat) : E (2^(j+1)) ≤ E (2^j) + K*envelope j := by
    have s := step j
    rwa [Nat.pow_succ, Nat.mul_comm _ 2, ← Nat.sub_le_iff_le_add']
  have small (y : Nat) (hy : y < 4) : E y = 0 := by
    apply List.countP_eq_zero.mpr
    intro n hn he
    have hi := (List.mem_range'_1.mp hn).2
    have lo := ((exceptional_iff n).mp he).1
    omega
  induction k using Nat.strongRecOn with
  | ind k ih =>
    match k with
    | 0 => rw [small _ (by decide)]; omega
    | 1 => rw [small _ (by decide)]; omega
    | j+2 =>
      have last := next (j+1)
      have prev := next j
      have base := ih j (by omega)
      have mono := envelope_step j
      have mono' := envelope_step (j+1)
      have cost := Nat.mul_le_mul_left K mono.2
      have a := Nat.mul_le_mul_left K mono.1
      have b := Nat.mul_le_mul_left K mono'.1
      grind only

private theorem envelope_power (k : Nat) :
    (envelope (k+1))^savingDen ≤ 4^savingDen * (2^k)^(savingDen-1) := by
  unfold envelope
  rw [show (4:Nat) = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold savingDen
  omega

/-- Exact integer form of E(Y) ≤ 16 K Y^(1-1/45348), including non-dyadic Y. -/
theorem all_cutoffs (h : AnalyticInputs R) (Y : Nat) (hy : 4 ≤ Y) :
    (E Y)^savingDen ≤ (16 * budget h.constant h.start)^savingDen * Y^(savingDen-1) := by
  let K := budget h.constant h.start
  let k := Y.log2
  have above := E_mono (Nat.le_of_lt (Nat.lt_log2_self (n := Y)))
  have hE := Nat.le_trans above (dyadicAggregation K (aligned_dyadic h) (k+1))
  have hY := Nat.pow_le_pow_left (Nat.log2_self_le (by omega : Y ≠ 0)) (savingDen-1)
  have env := Nat.le_trans (envelope_power k) (Nat.mul_le_mul_left _ hY)
  calc
    _ ≤ (4*K*envelope (k+1))^savingDen := Nat.pow_le_pow_left hE _
    _ = (4*K)^savingDen * (envelope (k+1))^savingDen := Nat.mul_pow ..
    _ ≤ (4*K)^savingDen * (4^savingDen * Y^(savingDen-1)) := Nat.mul_le_mul_left _ env
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_pow, show 4*K*4 = 16*K by omega]

theorem dyadic_all_X (h : AnalyticInputs R) (X : Nat) (hx : 2 ≤ X) :
    (E (2*X)-E X)^savingDen ≤ (32*budget h.constant h.start)^savingDen * X^(savingDen-1) := by
  let K := budget h.constant h.start
  have h1 := Nat.pow_le_pow_left (Nat.sub_le (E (2*X)) (E X)) savingDen
  have h2 := all_cutoffs h (2*X) (by omega)
  have h3 := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.sub_le savingDen 1)
  rw [Nat.mul_pow 2 X (savingDen-1)] at h2
  calc
    _ ≤ (16*K)^savingDen * (2^(savingDen-1)*X^(savingDen-1)) := Nat.le_trans h1 h2
    _ ≤ (16*K)^savingDen * (2^savingDen*X^(savingDen-1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
    _ = _ := by rw [← Nat.mul_assoc, ← Nat.mul_pow, show 16*K*2 = 32*K by omega]

end MontgomeryVaughan1Plus1
