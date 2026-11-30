import ThreeBinSub372RoughChowla1Plus1.Profiles
import ThreeBinSub372RoughChowla1Plus1.Goldbach

namespace ThreeBinSub372RoughChowla1Plus1.AP3

set_option maxRecDepth 262144
set_option maxHeartbeats 0

theorem published_root_isolated :
    Isolated profile (3682226717192/10^13) (3682226717193/10^13) := by
  apply isolate (a := 368222671719201/10^15) (b := 368222671719299/10^15) <;> decide +kernel

theorem including_v1_root_isolated :
    Isolated profile (3682226717192/10^13) (3682226717193/10^13) := published_root_isolated

theorem endpoint_signs : SignBrackets profile (3682226717192/10^13) (3682226717193/10^13) := by
  apply signs <;> decide +kernel

def tested : List (Rat × Rat) :=
  [(3/8,39/1000),(28/75,29/1000),(373/1000,27/1000),(93/250,21/1000),
   (13/35,18/1000),(371/1000,15/1000),(10/27,12216758310/10^12),
   (369/1000,4407473168/10^12),(7/19,1123259350/10^12)]

theorem rational_benchmarks : tested.all (fun (g,m) => (marginForm profile g).valid &&
    decide (m < (marginForm profile g).bounds.lo)) := by decide +kernel

theorem frontier_negative (L : Rat → Rat) (logs : SampledLogs L) :
    (marginForm profile (11/30)).value L < -(8775804126/10^12) := by
  have b := (form_bounds logs (marginForm profile (11/30)) (by decide +kernel)).2
  have h : (marginForm profile (11/30)).bounds.hi < -(8775804126/10^12) := by decide +kernel
  grind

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

def tol : Rat := 1/10000

theorem extract_at {N z a d : Nat} {m W : Rat} (hz : 2 ≤ z) (ha : 0 < a)
    (hd : d ≤ 3*a) (cut : Cut N z a d) (hW : 0<W) (L : Rat → Rat) (sample : SampledLogs L)
    (mem : ((a:Rat)/d,m) ∈ tested) (room : 2*tol ≤ m)
    (upper : conv (r N z) (b N z) ≤ ((integrate profile ((a:Rat)/d)).value L+tol)*W)
    (measured : 4*((scoreForm ((a:Rat)/d)).value L-tol)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N := by
  have allok := List.all_eq_true.mp rational_benchmarks _ mem
  simp only [Bool.and_eq_true,decide_eq_true_eq] at allok
  have g := (form_bounds sample (marginForm profile ((a:Rat)/d)) allok.1).1
  change _ ≤ (scoreForm ((a:Rat)/d)).value L+ -1*(integrate profile ((a:Rat)/d)).value L at g
  have gap : (integrate profile ((a:Rat)/d)).value L+tol <
    (scoreForm ((a:Rat)/d)).value L-tol := by have := allok.2; grind
  have := Rat.mul_lt_mul_of_pos_right gap hW
  exact goldbach_of_margin hz (cubical_cut hz ha hd cut) upper (by grind)

theorem two_primes_published {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 10 27)
    {W : Rat} (hW : 0<W) (L : Rat → Rat) (logs : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate profile (10/27)).value L+tol)*W)
    (measured : 4*((scoreForm (10/27)).value L-tol)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  extract_at (m:=12216758310/10^12) hz (by decide) (by decide) cut hW L logs
    (by decide +kernel) (by decide +kernel) upper measured

theorem two_primes_published_seven_nineteenths {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 7 19)
    {W : Rat} (hW : 0<W) (L : Rat → Rat) (logs : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate profile (7/19)).value L+tol)*W)
    (measured : 4*((scoreForm (7/19)).value L-tol)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  extract_at (m:=1123259350/10^12) hz (by decide) (by decide) cut hW L logs
    (by decide +kernel) (by decide +kernel) upper measured

theorem two_primes_including_v1 {N z : Nat} (hz : 2 ≤ z) (cut : Cut N z 7 19)
    {W : Rat} (hW : 0<W) (L : Rat → Rat) (logs : SampledLogs L)
    (upper : conv (r N z) (b N z) ≤ ((integrate profile (7/19)).value L+tol)*W)
    (measured : 4*((scoreForm (7/19)).value L-tol)*W ≤ score N z) :
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N :=
  two_primes_published_seven_nineteenths hz cut hW L logs upper measured

end ThreeBinSub372RoughChowla1Plus1.AP3

namespace ThreeBinSub372RoughChowla1Plus1.AP3

theorem cubic_pointwise {N z : Nat} (hz : 2 ≤ z) (hc : N ≤ z^3) (i j : Fin (N+1)) :
    4*a N z i*a N z j = 3*r N z i*r N z j + signedR N z i*signedR N z j -
      2*(r N z i*b N z j + b N z i*r N z j) := by
  have split (v : Fin (N+1)) := parity_split (N:=N) hz v
  have h (v : Fin (N+1)) : r N z v=a N z v+b N z v ∧ signedR N z v= -a N z v+b N z v := by
    have a := split v
    have b := cubic_classes hz hc v
    grind
  rw [(h i).1,(h j).1,(h i).2,(h j).2]
  grind

end ThreeBinSub372RoughChowla1Plus1.AP3
