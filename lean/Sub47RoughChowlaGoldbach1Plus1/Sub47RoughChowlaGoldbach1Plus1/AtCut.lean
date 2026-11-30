import Sub47RoughChowlaGoldbach1Plus1.Goldbach
import Sub47RoughChowlaGoldbach1Plus1.Roots

namespace Sub47RoughChowlaGoldbach1Plus1

set_option maxRecDepth 16384 in
theorem witness_13_35 (L : Rat → Rat) (samples : SampledLogs L) :
    (integrate preprint (13/35)).value L < 1802/1000 ∧
    18028/10000 < (scoreForm (13/35)).value L := by
  have c := (form_bounds samples (integrate preprint (13/35)) (by decide +kernel)).2
  have s := (form_bounds samples (scoreForm (13/35)) (by decide +kernel)).1
  have cc : (integrate preprint (13/35)).bounds.hi < 1802/1000 := by decide +kernel
  have ss : 18028/10000 < (scoreForm (13/35)).bounds.lo := by decide +kernel
  grind

/-- Exact integer ceiling for N^(13/35). -/
def AtCut (N z : Nat) := (z-1)^35 < N^13 ∧ N^13 ≤ z^35

theorem cube_at_cut {N z : Nat} (hz : 2 ≤ z) (h : AtCut N z) : N ≤ z^3 := by
  apply Classical.byContradiction
  intro h'
  have gr := Nat.pow_lt_pow_left (show z^3 < N by omega) (show 13 ≠ 0 by decide)
  have le := Nat.pow_le_pow_right (n := z) (by omega) (show 35 ≤ 3*13 by decide)
  rw [← Nat.pow_mul] at gr
  have bound := h.2
  omega

/-- The signed score and sieve budget refer to the SAME target and window.
    The witness allows 1/4000 relative error on each side of the model margin. -/
theorem two_primes_at_13_35 {N z : Nat} (hz : 2 ≤ z) (cut : AtCut N z)
    (L : Rat → Rat) (samples : SampledLogs L) (W : Rat) (positive : 0 < W)
    (sieved : conv (r N z) (b N z) ≤ ((integrate preprint (13/35)).value L+1/4000)*W)
    (measured : 4*((scoreForm (13/35)).value L-1/4000)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q = N := by
  have good := witness_13_35 L samples
  have lt : (integrate preprint (13/35)).value L+1/4000 <
      (scoreForm (13/35)).value L-1/4000 := by grind
  have scaled := Rat.mul_lt_mul_of_pos_right lt positive
  exact goldbach_of_margin hz (cube_at_cut hz cut) sieved (by grind)

end Sub47RoughChowlaGoldbach1Plus1
