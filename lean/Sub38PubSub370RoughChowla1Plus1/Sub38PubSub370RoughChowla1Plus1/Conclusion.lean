import Sub38PubSub370RoughChowla1Plus1.Profiles
import Sub38PubSub370RoughChowla1Plus1.Goldbach

namespace Sub38PubSub370RoughChowla1Plus1

set_option maxRecDepth 262144
set_option maxHeartbeats 12000000

def publicDirectLevel (a : Rat) :=
  min (1-a) (min ((2+(3+kappa)*a)/(5+3*kappa)) ((2+a)/4))

theorem direct_public_gain {a : Rat} :
    27/49 < publicDirectLevel a ↔ 17/49 < a ∧ a < 22/49 := by
  unfold publicDirectLevel kappa
  grind

theorem direct_public_maximum (a : Rat) :
    publicDirectLevel a ≤ 167/284 ∧ publicDirectLevel (117/284) = 167/284 := by
  unfold publicDirectLevel kappa
  grind

theorem uniform_root_isolated :
    Isolated publishedUniform (3749423346495/10^13) (3749423346496/10^13) := by
  apply isolate (a := 374942334649501/10^15) (b := 374942334649599/10^15) <;> decide +kernel

theorem published_root_isolated :
    Isolated published (3741244892013/10^13) (3741244892014/10^13) := by
  apply isolate (a := 374124489201301/10^15) (b := 374124489201399/10^15) <;> decide +kernel

theorem preprint_root_isolated :
    Isolated preprint (3695484720516/10^13) (3695484720517/10^13) := by
  apply isolate (a := 369548472051601/10^15) (b := 369548472051699/10^15) <;> decide +kernel

theorem published_endpoint_signs : SignBrackets published (3741244892013/10^13) (3741244892014/10^13) := by
  apply signs <;> decide +kernel

theorem preprint_endpoint_signs : SignBrackets preprint (3695484720516/10^13) (3695484720517/10^13) := by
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

theorem published_benchmark : Bench published (3/8) (1/10000) := by
  apply bench_of_form <;> decide +kernel

theorem preprint_benchmark : Bench preprint (37/100) (1/1000) := by
  apply bench_of_form <;> decide +kernel

theorem uniform_benchmark : Bench publishedUniform (3/8) (1/10000) := by
  apply bench_of_form <;> decide +kernel

theorem numerical_benchmark_margins (L : Rat → Rat) (sample : SampledLogs L) :
    5390462093683/10^15 < (marginForm published (3/8)).value L ∧
    2613671226545/10^15 < (marginForm preprint (37/100)).value L := by
  constructor
  · have lo := (form_bounds sample (marginForm published (3/8)) (by decide +kernel)).1
    have num : 5390462093683/10^15 < (marginForm published (3/8)).bounds.lo := by decide +kernel
    grind
  · have lo := (form_bounds sample (marginForm preprint (37/100)) (by decide +kernel)).1
    have num : 2613671226545/10^15 < (marginForm preprint (37/100)).bounds.lo := by decide +kernel
    grind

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

theorem two_primes_published {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 3 8)
    {W : Rat} (hW : 0 < W) (L : Rat → Rat) (sample : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate published (3/8)).value L+1/10000)*W)
    (measured : 4*((scoreForm (3/8)).value L-1/10000)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  extract_at hz (by decide) (by decide) cut published_benchmark hW L sample upper measured

theorem two_primes_published_uniform {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 3 8)
    {W : Rat} (hW : 0 < W) (L : Rat → Rat) (sample : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate publishedUniform (3/8)).value L+1/10000)*W)
    (measured : 4*((scoreForm (3/8)).value L-1/10000)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  extract_at hz (by decide) (by decide) cut uniform_benchmark hW L sample upper measured

theorem two_primes_preprint {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 37 100)
    {W : Rat} (hW : 0 < W) (L : Rat → Rat) (sample : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate preprint (37/100)).value L+1/1000)*W)
    (measured : 4*((scoreForm (37/100)).value L-1/1000)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  extract_at hz (by decide) (by decide) cut preprint_benchmark hW L sample upper measured

end Sub38PubSub370RoughChowla1Plus1
