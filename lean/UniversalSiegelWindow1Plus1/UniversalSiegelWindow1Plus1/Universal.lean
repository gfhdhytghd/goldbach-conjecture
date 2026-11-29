module
public import UniversalSiegelWindow1Plus1.Residues
public import UniversalSiegelWindow1Plus1.Window

@[expose] public section
namespace UniversalSiegelWindow1Plus1
open Real Filter
open scoped Topology

/-- Integral threshold for the unweighted roughness indicator. -/
noncomputable def cutoff (r N : ℕ) := max (r+1) ⌈(N:ℝ)^((3:ℝ)/8)⌉₊

theorem cutoff_spec {r N : ℕ} (hr : 2 ≤ r) (hN : 2 ≤ N) :
    r < cutoff r N ∧ 2 ≤ cutoff r N ∧ N < (cutoff r N)^3 := by
  have rsmall : r < cutoff r N := Nat.lt_of_lt_of_le (by omega : r < r+1) (le_max_left ..)
  refine ⟨rsmall,by omega,?_⟩
  have n1 : (1:ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have n0 := le_of_lt (lt_trans zero_lt_one n1)
  have hle : (N:ℝ)^((3:ℝ)/8) ≤ (cutoff r N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right (r+1) ⌈(N:ℝ)^((3:ℝ)/8)⌉₊))
  have hlt := Real.rpow_lt_rpow_of_exponent_lt n1 (by norm_num : (1:ℝ) < (3/8)*3)
  rw [Real.rpow_one,Real.rpow_mul n0,Real.rpow_ofNat] at hlt
  exact_mod_cast hlt.trans_le (pow_le_pow_left₀ (Real.rpow_nonneg n0 _) hle 3)

/-- Square cost is uniformly small even relative to the linear deficit V/H. -/
theorem eventually_square_budget {c B : ℝ} (hc : 0 < c) (hB : 0 < B) :
    ∀ᶠ H : ℝ in atTop, ∀ r N : ℕ, 2 ≤ r → H ≤ B*r → r^20 ≤ N → ∀ S : ℝ, 1 ≤ S →
      8*(N.sqrt:ℝ)*(Real.log N)^2 ≤ c/4*(exponent r N/H)*((N:ℝ)*S) := by
  have small := (isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0:ℝ) < 1/4)).bound
    (show 0 < c/(32*B) by positivity)
  obtain ⟨Y,hY⟩ := eventually_atTop.mp small
  filter_upwards [eventually_gt_atTop (0:ℝ),eventually_ge_atTop (B*Y)] with H Hpos BY
  intro r N hr conductor lo S sFloor
  have rN : r ≤ N := (show r ≤ r^20 by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 20)).trans lo
  have N0 : (0:ℝ) ≤ N := Nat.cast_nonneg N
  have YN : Y ≤ (N:ℝ) := (le_of_mul_le_mul_left (BY.trans conductor) hB).trans (by exact_mod_cast rN)
  have logs := hY _ YN
  let s := √(N:ℝ)
  let w := √s
  have w0 : 0 ≤ w := Real.sqrt_nonneg _
  have s0 : 0 ≤ s := Real.sqrt_nonneg _
  have ws : w*w = s := Real.mul_self_sqrt s0
  have ss : s*s = N := Real.mul_self_sqrt N0
  have wr : (N:ℝ)^((1:ℝ)/4) = w := by
    dsimp [w,s]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,← Real.rpow_mul N0]; norm_num
  simp only [Real.norm_eq_abs, Real.rpow_two, abs_of_nonneg (sq_nonneg (Real.log (N:ℝ))),
    wr, abs_of_nonneg w0] at logs
  have r4 := (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 4 ≤ 20)).trans lo
  have rW : (r:ℝ) ≤ w := by
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    calc ((r:ℝ)^2)^2 = (r:ℝ)^4 := by ring
         _ ≤ (N:ℝ) := by exact_mod_cast r4
  have upperH := conductor.trans (mul_le_mul_of_nonneg_left rW hB.le)
  have mass : (8*(N.sqrt:ℝ)*(Real.log N)^2)*H ≤ (c/4)*(N:ℝ) := by
    calc _ ≤ (8*s*(c/(32*B)*w))*(B*w) := by
            apply mul_le_mul _ upperH Hpos.le (by positivity)
            exact mul_le_mul (by linarith [Real.nat_sqrt_le_real_sqrt (a := N)] :
              8*(N.sqrt:ℝ) ≤ 8*s) logs (sq_nonneg _) (by positivity)
         _ = (c/4)*(s*(w*w)) := by field_simp; ring
         _ = _ := by rw [ws,ss]
  have v := exponent_floor hr lo
  have high := mul_le_mul (show 1 ≤ exponent r N by linarith) sFloor zero_le_one (by linarith)
  have a := mul_le_mul_of_nonneg_left high (show 0 ≤ c/4*(N:ℝ) by positivity)
  calc _ ≤ c/4*N/H := (le_div_iff₀ Hpos).mpr mass
       _ ≤ c/4*(exponent r N/H)*(N*S) := by
          apply (div_le_iff₀ Hpos).mpr
          field_simp
          nlinarith

/-- These are estimates on explicitly defined sums, with no prime-pair witnesses as inputs. -/
structure RoughEstimates (x : QuadraticValues) (r δ : ℕ) (H c L : ℝ)
    (S : ℕ → ℝ) (region : ℕ → Prop) : Prop where
  bounds : ∀ N, region N → Even N → Cancellation r δ N →
    let t := exponent r N / H
    let M := (N:ℝ)*S N
    c*t*M ≤ x.roughMass N (cutoff r N) ∧ x.multiMass N (cutoff r N) ≤ L*t^2*M

private theorem canceled_case {x : QuadraticValues} {r δ N : ℕ} {H c L : ℝ}
    {S : ℕ → ℝ} {region : ℕ → Prop} (data : x.ResidueData r δ)
    (est : RoughEstimates x r δ H c L S region) (hr : 2 ≤ r) (he : Even N) (w : region N)
    (lo : r^20 ≤ N) (floor : 1 ≤ S N) (bad : Cancellation r δ N) (hc : 0 < c) (hH : 0 < H)
    (small : L*(exponent r N/H) ≤ c/4)
    (squares : 8*(N.sqrt:ℝ)*(Real.log N)^2 ≤ c/4*(exponent r N/H)*((N:ℝ)*S N)) : Goldbach N := by
  have rN : r ≤ N := (show r ≤ r^20 by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 20)).trans lo
  obtain ⟨rz,hz,cube⟩ := cutoff_spec hr (hr.trans rN)
  have lock := QuadraticValues.locked_on_cancellation data (by omega) rz he bad
  obtain ⟨lower,upper⟩ := est.bounds N w he bad
  have tpos := div_pos (by linarith [exponent_floor hr lo] : 0 < exponent r N) hH
  have masspos := mul_pos (by exact_mod_cast (show 0 < N by omega) : (0:ℝ) < N) (by linarith : 0 < S N)
  exact (x.quadratic_extraction hz cube lock hc tpos masspos small lower upper
    ((x.squareMass_bound hz cube (by omega)).trans squares)).2

/-- No congruence exclusion in the expanding MM window; the two additional
estimates are needed only at canceled targets. -/
theorem universal_expanding_window {C d M B c L : ℝ} (hC : 0 < C) (hd : 0 < d) (hM : 0 < M)
    (hB : 0 < B) (hc : 0 < c) (hL : 0 ≤ L) :
    ∀ᶠ H : ℝ in atTop, ∀ (x : QuadraticValues) (r δ : ℕ) (S : ℕ → ℝ), 2 ≤ r →
      H ≤ B*r → x.ResidueData r δ → MMEstimate r δ H C d M S →
      RoughEstimates x r δ H c L S (InWindow (1/(18*M)) H r) →
      ∀ N, Even N → InWindow (1/(18*M)) H r N → 1 ≤ S N → Goldbach N := by
  let ε := 1/(18*M)
  have growth := ((tendsto_pow_atTop (by decide : (6:ℕ) ≠ 0)).comp Real.tendsto_log_atTop).eventually_ge_atTop (4*L*ε/c)
  filter_upwards [expanding_siegel_window hC hd hM hB,eventually_square_budget hc hB,
    growth,eventually_gt_atTop (1:ℝ)] with H good squares large H1
  intro x r δ S hr conductor data mm est N he w floor
  by_cases bad : Cancellation r δ N
  · have Hpos : 0 < H := by linarith
    have powpos : 0 < (Real.log H)^6 := pow_pos (Real.log_pos H1) _
    have rat : exponent r N/H ≤ ε/(Real.log H)^6 := by
      apply (div_le_div_iff₀ Hpos powpos).mpr
      exact (le_div_iff₀ powpos).mp w.2
    have sm : L*(ε/(Real.log H)^6) ≤ c/4 := by
      rw [← mul_div_assoc,div_le_iff₀ powpos]
      change 4*L*ε/c ≤ (Real.log H)^6 at large
      have h := (div_le_iff₀ hc).mp large
      linarith
    exact canceled_case data est hr he w w.1 floor bad hc Hpos
      ((mul_le_mul_of_nonneg_left rat hL).trans sm) (squares r N hr conductor w.1 _ floor)
  · exact (good r δ S hr conductor mm N he w floor bad).2

def LongerWindow (C₁ ε H : ℝ) (r N : ℕ) :=
  r^20 ≤ N ∧ C₁*Real.log H ≤ exponent r N ∧ exponent r N ≤ ε*H

/-- In the longer power window the exterior input is the fixed-accuracy
lower estimate for the actual Mangoldt mass, not MM 1.4's optimized error. -/
theorem universal_longer_window {B c L C₁ ε : ℝ} (hB : 0 < B) (hc : 0 < c)
    (hL : 0 ≤ L) (small : L*ε ≤ c/4) :
    ∀ᶠ H : ℝ in atTop, ∀ (x : QuadraticValues) (r δ : ℕ) (S : ℕ → ℝ), 2 ≤ r →
      H ≤ B*r → x.ResidueData r δ →
      (∀ N, Even N → LongerWindow C₁ ε H r N → ¬Cancellation r δ N →
        (N:ℝ)*S N/5 ≤ mangoldtMass N) →
      RoughEstimates x r δ H c L S (LongerWindow C₁ ε H r) →
      ∀ N, Even N → LongerWindow C₁ ε H r N → 1 ≤ S N → Goldbach N := by
  obtain ⟨Y,hY⟩ := eventually_atTop.mp eventually_power_budget
  filter_upwards [eventually_square_budget hc hB,eventually_ge_atTop (B*Y),eventually_gt_atTop (0:ℝ)] with H squares BY Hpos
  intro x r δ S hr conductor data ext est N he w floor
  by_cases bad : Cancellation r δ N
  · exact canceled_case data est hr he w w.1 floor bad hc Hpos
      ((mul_le_mul_of_nonneg_left ((div_le_iff₀ Hpos).mpr w.2.2) hL).trans small)
      (squares r N hr conductor w.1 _ floor)
  · have rN : r ≤ N := (show r ≤ r^20 by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 20)).trans w.1
    have strip := hY (N:ℝ) ((le_of_mul_le_mul_left (BY.trans conductor) hB).trans (by exact_mod_cast rN))
    have raw := ext N he w bad
    have pp := power_stripping (N := N) (by omega)
    have Npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have sf := mul_le_mul_of_nonneg_left floor Npos.le
    apply goldbach_of_primeMass_pos
    linarith

end UniversalSiegelWindow1Plus1
