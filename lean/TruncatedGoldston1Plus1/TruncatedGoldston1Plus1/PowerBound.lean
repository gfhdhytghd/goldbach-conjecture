import TruncatedGoldston1Plus1.TruePrimes

namespace TruncatedGoldston1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type u} [CommRing K]

private theorem sumTo_swap (m k : Nat) (f : Nat → Nat → K) :
    sumTo m (fun i => sumTo k (f i)) = sumTo k (fun j => sumTo m (fun i => f i j)) := by
  induction m with
  | zero => simp only [sumTo, sumTo_zero]
  | succ m ih => simp only [sumTo, sumTo_add, ih]

private theorem sumTo_const (m : Nat) (c : K) : sumTo m (fun _ => c) = (m : K)*c := by
  induction m <;> simp only [sumTo, Semiring.natCast_zero, Semiring.natCast_succ, *] <;> grind

private theorem sumTo_single (m a : Nat) (c : K) :
    sumTo m (fun n => if n = a then c else 0) = if 0 < a ∧ a ≤ m then c else 0 := by
  induction m with
  | zero => simp only [sumTo, ite_eq_right (show ¬(0 < a ∧ a ≤ 0) by omega)]
  | succ m ih =>
    rw [sumTo, ih]
    split <;> split <;> split <;> first | omega | grind

private theorem power_rectangle {N p j : Nat} (hp : Prime p) (hn : p^(j+2) ≤ N) :
    p ≤ N.sqrt ∧ j+2 ≤ N.log2 := by
  have hp₂ := hp.1
  have hsq := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 2 ≤ j+2)
  rw [Nat.pow_two] at hsq
  have h2 := Nat.le_trans (Nat.pow_le_pow_left hp₂ (j+2)) hn
  have hp' : 0 < 2^(j+2) := Nat.pow_pos (by decide)
  refine ⟨?_, (Nat.le_log2 (by omega)).2 h2⟩
  apply Classical.byContradiction
  intro h
  have hs := Nat.lt_succ_sqrt N
  have hl : N.sqrt+1 ≤ p := by omega
  exact (Nat.not_le_of_lt hs) (Nat.le_trans (Nat.mul_le_mul hl hl) (Nat.le_trans hsq hn))

variable [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

private theorem sumTo_mono {m : Nat} {f g : Nat → K}
    (h : ∀ i, 0 < i → i ≤ m → f i ≤ g i) : sumTo m f ≤ sumTo m g := by
  have hh := sumTo_nonneg (m := m) (fun i hp hi => OrderedAdd.sub_nonneg_iff.mpr (h i hp hi))
  rw [sumTo_sub] at hh
  exact OrderedAdd.sub_nonneg_iff.mp hh

/-- At most floor(sqrt N) * floor(log₂ N) strict prime powers in the interval.
    This rectangle deliberately also counts bases which are not prime. -/
private theorem charge_bound (N : Nat) (c : K) (hc : 0 ≤ c) :
    letI := Classical.propDecidable
    sumTo (N-1) (fun n => if ProperPower n then c else 0) ≤ (N.sqrt : K)*(N.log2 : K)*c := by
  classical
  let hit (p k n : Nat) : K := if n = p^k then c else 0
  have nn (p k n : Nat) : 0 ≤ hit p k n := by unfold hit; split <;> grind
  have row (p n : Nat) := sumTo_nonneg (m := N.log2) (fun k _ _ => nn p k n)
  calc
    _ ≤ sumTo (N-1) (fun n => sumTo N.sqrt fun p => sumTo N.log2 fun k => hit p k n) := by
      apply sumTo_mono
      intro n _ hn
      split
      next proper =>
        obtain ⟨p,j,hp,rfl⟩ := proper
        obtain ⟨ha,hb⟩ := power_rectangle hp (by omega : p^(j+2) ≤ N)
        have hp₂ := hp.1
        have a := term_le_sumTo (m := N.log2) (i := j+2) (by omega) hb
          (fun k _ _ => nn p k (p^(j+2)))
        have b := term_le_sumTo (m := N.sqrt) (i := p) (by omega) ha
          (fun i _ _ => row i (p^(j+2)))
        exact Std.le_trans (by simpa only [hit, ite_true] using a) b
      next => exact sumTo_nonneg (fun i _ _ => row i n)
    _ = sumTo N.sqrt (fun p => sumTo N.log2 fun k => sumTo (N-1) (hit p k)) := by
      rw [sumTo_swap]
      apply sumTo_congr
      intro p _ _
      exact sumTo_swap _ _ _
    _ ≤ sumTo N.sqrt (fun _ => sumTo N.log2 fun _ => c) := by
      apply sumTo_mono
      intro p _ _
      apply sumTo_mono
      intro k _ _
      simp only [hit, sumTo_single]
      split <;> grind
    _ = _ := by simp only [sumTo_const]; grind

private theorem lambda_bounded (L : Nat → K) {H : K} {N n : Nat} (hH : 0 ≤ H) (hn : n ≤ N)
    (hL : ∀ p, Prime p → p ≤ N → 0 ≤ L p ∧ L p ≤ H) : 0 ≤ mangoldt L n ∧ mangoldt L n ≤ H := by
  classical
  by_cases e : ∃ p, BaseFor p n
  · obtain ⟨p,hp⟩ := e
    rw [mangoldt_at_power L hp]
    obtain ⟨pp,k,rfl⟩ := hp
    exact hL p pp (Nat.le_trans (Nat.le_pow (by omega)) hn)
  · simp only [mangoldt, dite_eq_right e]; grind

/-- A finite, explicitly bounded loss, with no representation hypotheses. -/
theorem powerMass_cap (N : Nat) (L : Nat → K) (H : K) (hH : 0 ≤ H)
    (hL : ∀ p, Prime p → p ≤ N → 0 ≤ L p ∧ L p ≤ H) :
    powerMass N L ≤ 2*(N.sqrt : K)*(N.log2 : K)*H^2 := by
  classical
  let charge (n : Nat) : K := if ProperPower n then H*H else 0
  have hc := OrderedRing.mul_nonneg hH hH
  have htotal : sumTo (N-1) charge ≤ (N.sqrt : K)*(N.log2 : K)*(H*H) :=
    charge_bound N (H*H) hc
  have reflected : sumTo (N-1) (fun n => charge (N-n)) = sumTo (N-1) charge :=
    interval_reflection N charge
  have bound : powerMass N L ≤ sumTo (N-1) (fun n => charge n + charge (N-n)) := by
    unfold powerMass
    apply sumTo_mono
    intro n _ hn
    have ⟨ha,ha'⟩ := lambda_bounded L hH (by omega : n ≤ N) hL
    have ⟨_,hb'⟩ := lambda_bounded L hH (Nat.sub_le N n) hL
    have hprod := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left hb' ha)
      (OrderedRing.mul_le_mul_of_nonneg_right ha' hH)
    by_cases a : ProperPower n <;> by_cases b : ProperPower (N-n) <;> simp [a,b,charge] <;> grind
  rw [sumTo_add, reflected] at bound
  grind

/-- Specialization to the actual Möbius divisor truncation with a numerical
    stripping budget. S is the full expected coefficient, including the factor N. -/
theorem truncated_goldston_cap_implies_strong_goldbach_1plus1
    (N M : Nat) (L : Nat → K) (logR H S η err : K)
    (hH : 0 ≤ H) (hL : ∀ p, Prime p → p ≤ N → 0 ≤ L p ∧ L p ≤ H)
    (hmain : S - err ≤ 2 * conv N (mangoldt L) (truncatedMangoldt M logR L) -
      conv N (truncatedMangoldt M logR L) (truncatedMangoldt M logR L))
    (hres : -(1-η)*S ≤ residual N (mangoldt L) (truncatedMangoldt M logR L))
    (hroom : 2*(N.sqrt : K)*(N.log2 : K)*H^2 + err < η*S) :
    ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ N = p₁ + p₂ := by
  have := powerMass_cap N L H hH hL
  exact goldston_residual_implies_strong_goldbach_1plus1 N L _ S η err hmain hres (by grind)

end TruncatedGoldston1Plus1
