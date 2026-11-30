import Sub370RoughChowla1Plus1.Profiles
import Sub370RoughChowla1Plus1.Goldbach

namespace Sub370RoughChowla1Plus1

set_option maxRecDepth 262144
set_option maxHeartbeats 12000000

theorem published_root_isolated :
    Isolated published (3757550591979/10^13) (3757550591980/10^13) := by
  apply isolate (a := 375755059197901/10^15) (b := 375755059197999/10^15) <;> decide +kernel

theorem preprint_root_isolated :
    Isolated preprint (3703129627031/10^13) (3703129627032/10^13) := by
  apply isolate (a := 370312962703101/10^15) (b := 370312962703199/10^15) <;> decide +kernel

theorem published_endpoint_signs : SignBrackets published (3757550591979/10^13) (3757550591980/10^13) := by
  apply signs <;> decide +kernel

theorem preprint_endpoint_signs : SignBrackets preprint (3703129627031/10^13) (3703129627032/10^13) := by
  apply signs <;> decide +kernel

def Cut (N z a d : Nat) := (z-1)^d < N^a ∧ N^a ≤ z^d

theorem cubical_cut {N z a d : Nat} (hz : 2 ≤ z) (ha : 0 < a)
    (hd : d ≤ 3*a) (h : Cut N z a d) : N ≤ z^3 := by
  apply Classical.byContradiction
  intro bad
  have high := Nat.pow_lt_pow_left (show z^3 < N by omega) (show a ≠ 0 by omega)
  have low := Nat.pow_le_pow_right (n := z) (by omega) hd
  rw [← Nat.pow_mul] at high
  have bound := h.2
  omega

def Bench (profile : List (Rat × Shape)) (g tol : Rat) : Prop :=
  ∀ L, SampledLogs L → (integrate profile g).value L + 2*tol < (scoreForm g).value L

private theorem bench_of_form {p g tol}
    (hv : (marginForm p g).valid) (hc : 2*tol < (marginForm p g).bounds.lo) : Bench p g tol := by
  intro L hl
  have b := (form_bounds hl (marginForm p g) hv).1
  change _ ≤ (scoreForm g).value L+ -1*(integrate p g).value L at b
  grind

theorem published_benchmark : Bench published (7/18) (1/25) := by
  apply bench_of_form <;> decide +kernel

theorem preprint_benchmark : Bench preprint (10/27) (1/10000) := by
  apply bench_of_form <;> decide +kernel

theorem extract_at {N z a d : Nat} {p : List (Rat × Shape)} {tol W : Rat}
    (hz : 2 ≤ z) (ha : 0 < a) (hd : d ≤ 3*a) (cut : Cut N z a d)
    (bench : Bench p ((a:Rat)/d) tol) (hW : 0 < W) (L : Rat → Rat) (sample : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate p ((a:Rat)/d)).value L + tol)*W)
    (scoreBound : 4*((scoreForm ((a:Rat)/d)).value L-tol)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N := by
  have gap := bench L sample
  have scaled := Rat.mul_lt_mul_of_pos_right (by grind :
    (integrate p ((a:Rat)/d)).value L+tol < (scoreForm ((a:Rat)/d)).value L-tol) hW
  exact goldbach_of_margin hz (cubical_cut hz ha hd cut) upper (by grind)

theorem two_primes_published {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 7 18)
    {W : Rat} (hW : 0 < W) (L : Rat → Rat) (sample : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate published (7/18)).value L+1/25)*W)
    (measured : 4*((scoreForm (7/18)).value L-1/25)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  extract_at hz (by decide) (by decide) cut published_benchmark hW L sample upper measured

theorem two_primes_preprint {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 10 27)
    {W : Rat} (hW : 0 < W) (L : Rat → Rat) (sample : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate preprint (10/27)).value L+1/10000)*W)
    (measured : 4*((scoreForm (10/27)).value L-1/10000)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  extract_at hz (by decide) (by decide) cut preprint_benchmark hW L sample upper measured

end Sub370RoughChowla1Plus1
