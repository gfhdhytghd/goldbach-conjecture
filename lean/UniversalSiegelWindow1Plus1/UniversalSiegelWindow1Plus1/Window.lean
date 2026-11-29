module
public import UniversalSiegelWindow1Plus1.Congruence
public import UniversalSiegelWindow1Plus1.PrimeMass

@[expose] public section
namespace UniversalSiegelWindow1Plus1

open Real Filter
open scoped Topology

noncomputable def exponent (r N : ℕ) := Real.log N / Real.log r
noncomputable def windowTop (ε H : ℝ) := ε*H/(Real.log H)^6

def InWindow (ε H : ℝ) (r N : ℕ) := r^20 ≤ N ∧ exponent r N ≤ windowTop ε H

noncomputable def mmError (C d H V Y : ℝ) :=
  exp (-(C*√(V*Real.log H))) + exp (-(C*(Real.log Y)^d)) + V*(Real.log H)^6/H

/-- M absorbs the constant in MM 1.4 and the singular-series normalization.
The left hand side contains the actual additive von Mangoldt convolution. -/
def MMEstimate (r δ : ℕ) (H C d M : ℝ) (S : ℕ → ℝ) :=
  ∀ N : ℕ, Even N → r^10 ≤ N →
    |mangoldtMass N - N*S N*(1 + ratio r δ N)| ≤
      (M * mmError C d H (exponent r N) N) * (N*S N)

theorem windowTop_unbounded {ε : ℝ} (hε : 0 < ε) : Tendsto (windowTop ε) atTop atTop := by
  have little := (isLittleO_log_rpow_rpow_atTop 6 (by norm_num : (0:ℝ) < 1/2)).bound
    (show (0:ℝ) < 1 by norm_num)
  apply tendsto_atTop_mono' _ _ (Real.tendsto_sqrt_atTop.const_mul_atTop hε)
  filter_upwards [little,eventually_gt_atTop (1:ℝ)] with H h hH
  have logpos := Real.log_pos hH
  have Hpos : 0 < H := by linarith
  simp only [Real.norm_eq_abs,Real.rpow_ofNat, ← Real.sqrt_eq_rpow,
    abs_of_nonneg (show 0 ≤ Real.log H ^ 6 by positivity),
    abs_of_nonneg (Real.sqrt_nonneg H),one_mul] at h
  apply (le_div_iff₀ (show 0 < Real.log H ^ 6 by positivity)).mpr
  have h' := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg H)
  have : √H*(Real.log H)^6 ≤ H := by nlinarith [Real.sq_sqrt Hpos.le]
  simpa [mul_assoc] using mul_le_mul_of_nonneg_left this hε.le

theorem exponent_floor {r N : ℕ} (hr : 2 ≤ r) (lo : r^20 ≤ N) : 20 ≤ exponent r N := by
  have r1 : (1:ℝ) < r := by exact_mod_cast (show 1 < r by omega)
  apply (le_div_iff₀ (Real.log_pos r1)).2
  have h := Real.log_le_log (show (0:ℝ) < (r:ℝ)^20 by positivity)
    (by exact_mod_cast lo : (r:ℝ)^20 ≤ N)
  simpa [Real.log_pow] using h

/-- The conductor inequality H ≤ B r is the weak instance of MM (6) used here.
The same H threshold works for every integer in the entire window. -/
theorem uniform_error {C d M B : ℝ} (hC : 0 < C) (hd : 0 < d) (hM : 0 < M) (hB : 0 < B) :
    ∀ᶠ H : ℝ in atTop, ∀ r N : ℕ, 2 ≤ r → H ≤ B*r → InWindow (1/(18*M)) H r N →
      M*mmError C d H (exponent r N) N ≤ 1/6 ∧ 4*√(N:ℝ)*(Real.log N)^2 ≤ (N:ℝ)/6 := by
  let ε := 1/(18*M)
  have he : 0 < ε := by dsimp [ε]; positivity
  have first : Tendsto (fun H : ℝ => exp (-(C*√(20*Real.log H)))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp
      ((Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.const_mul_atTop (by norm_num : (0:ℝ)<20))).const_mul_atTop hC)
  have second : Tendsto (fun y : ℝ => exp (-(C*(Real.log y)^d))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (((tendsto_rpow_atTop hd).comp Real.tendsto_log_atTop).const_mul_atTop hC)
  obtain ⟨Y,hY⟩ := eventually_atTop.1 ((second.eventually_le_const he).and eventually_power_budget)
  filter_upwards [first.eventually_le_const he,eventually_gt_atTop (1:ℝ),eventually_ge_atTop (B*Y)] with H h1 H1 BY
  intro r N hr conductor w
  have rN : r ≤ N := (show r ≤ r^20 by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 20)).trans w.1
  have YN : Y ≤ (N:ℝ) := (le_of_mul_le_mul_left (BY.trans conductor) hB).trans (by exact_mod_cast rN)
  have h2 := hY (N:ℝ) YN
  refine ⟨?_,h2.2⟩
  have Hpos : 0 < H := by linarith
  have logpos := Real.log_pos H1
  have larger := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (exponent_floor hr w.1) logpos.le)
  have hfirst := (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left larger hC.le))).trans h1
  have hlast : exponent r N * (Real.log H)^6/H ≤ ε := by
    apply (div_le_iff₀ Hpos).mpr
    exact (le_div_iff₀ (show 0 < Real.log H ^ 6 by positivity)).mp w.2
  have sum : mmError C d H (exponent r N) N ≤ 3*ε := by unfold mmError; linarith [h2.1]
  calc M*_ ≤ M*(3*ε) := mul_le_mul_of_nonneg_left sum hM.le
       _ = 1/6 := by dsimp [ε]; field_simp; ring

/-- Pointwise count and true-prime witnesses, with a single choice of ε and H₀. -/
theorem expanding_siegel_window {C d M B : ℝ} (hC : 0 < C) (hd : 0 < d) (hM : 0 < M) (hB : 0 < B) :
    ∀ᶠ H : ℝ in atTop, ∀ (r δ : ℕ) (S : ℕ → ℝ), 2 ≤ r → H ≤ B*r → MMEstimate r δ H C d M S →
      ∀ N, Even N → InWindow (1/(18*M)) H r N → 1 ≤ S N → ¬Cancellation r δ N →
        (N:ℝ)*S N/(3*(Real.log N)^2) ≤ (pairs N).card ∧ Goldbach N := by
  filter_upwards [uniform_error hC hd hM hB] with H budget
  intro r δ S hr conductor mm N even w floor outside
  have ⟨err,strip⟩ := budget r N hr conductor w
  have cover := (Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 10 ≤ 20)).trans w.1
  have rN : r ≤ N := (show r ≤ r^10 by simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 10)).trans cover
  have Npos : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have NS := mul_pos Npos (show 0 < S N by linarith)
  have main := mul_le_mul_of_nonneg_left (margin_outside outside) NS.le
  have close := (abs_le.mp (mm N even cover)).1
  have error := mul_le_mul_of_nonneg_right err NS.le
  have power := power_stripping (N := N) (by omega)
  have one := mul_le_mul_of_nonneg_left floor Npos.le
  have lb : (N:ℝ)*S N/3 ≤ primeMass N := by linarith
  have count := primeMass_le_count (N := N) (by omega)
  have logpos := Real.log_pos (by exact_mod_cast (show 1 < N by omega) : (1:ℝ) < N)
  constructor
  · apply (div_le_iff₀ (by positivity)).2
    linarith
  · exact goldbach_of_primeMass_pos (lt_of_lt_of_le (by positivity) lb)

/-- Uniform coverage for an even character whose conductor is coprime to six. -/
theorem even_coprime_six {C d M B : ℝ} (hC : 0 < C) (hd : 0 < d) (hM : 0 < M) (hB : 0 < B) :
    ∀ᶠ H : ℝ in atTop, ∀ (r : ℕ) (S : ℕ → ℝ), 2 ≤ r → r.Coprime 6 → H ≤ B*r →
      MMEstimate r 0 H C d M S → ∀ N, Even N → InWindow (1/(18*M)) H r N → 1 ≤ S N →
        (N:ℝ)*S N/(3*(Real.log N)^2) ≤ (pairs N).card ∧ Goldbach N := by
  filter_upwards [expanding_siegel_window hC hd hM hB] with H thm
  intro r S hr cop conductor mm N he w floor
  exact thm r 0 S hr conductor mm N he w floor (even_unramified cop he)

end UniversalSiegelWindow1Plus1
