import SubQuarterLowLevelGamma01Plus1.Regions

namespace AM5.Power
open AI2.Regions

abbrev v : Rat := 15/64
abbrev rho : Rat := 1/256
abbrev sigma : Rat := 1/256
abbrev p₀ : Rat := 1/64
abbrev cap₀ : Rat := 49/256

/-- Four coordinates of the closed LP, with the open matching cuts imposed separately.
If mu reaches the geometric cap there is no discarded modulus. -/
def Feasible (beta p mu gain : Rat) : Prop :=
  0 < beta ∧ beta ≤ 3/8 ∧ rho+sigma < p ∧ p < v/2 ∧
  0 ≤ mu ∧ mu ≤ 1/2-beta ∧ 0 < gain ∧ gain ≤ beta/2 ∧
  (mu = 1/2-beta ∨ gain ≤ 2*mu-(1-v-beta)/2) ∧
  (p < beta ∨ gain ≤ v/2-p)

theorem rows_paid {beta p mu gain x a z b : Rat} (lp : Feasible beta p mu gain)
    (active : beta ≤ z ∧ z ≤ x ∧ x ≤ 1/2 ∧ v ≤ a ∧ 1/2-x ≤ b ∧ b ≤ 1/2-z) :
    1-z/2 ≤ 1-gain ∧ 1+min rho (x-z)/2-(a+z)/2 ≤ 1-gain ∧
    (mu < b → meanBound a z b ≤ 1-gain) ∧
    (z ≤ p → 1+p-v/2 ≤ 1-gain) := by
  rw [Rat.min_def]
  split <;> grind [Feasible, meanBound]

theorem raw_mean_vertex {beta mu a z b : Rat}
    (active : beta ≤ z ∧ v ≤ a ∧ mu ≤ b) (support : 0 ≤ beta ∧ beta ≤ 1/2 ∧
      0 ≤ mu ∧ mu ≤ 1/2-beta) :
    meanBound a z b ≤ 3/2-2*mu-(v+beta)/2 ∧
    meanBound v beta mu = 3/2-2*mu-(v+beta)/2 ∧
    (let x₀ : Rat := 1/2; beta ≤ x₀ ∧ 1/2-x₀ ≤ mu ∧ v ≤ 1/2+x₀-v) := by
  grind [meanBound]

theorem optimal_for_cut {beta : Rat} (hb : 0 < beta ∧ beta ≤ 3/8) :
    Feasible beta p₀ (min cap₀ (1/2-beta)) (beta/2) ∧
    ∀ p mu gain, Feasible beta p mu gain → gain ≤ beta/2 := by
  grind [Feasible]

/-- Zero is the open-cut infimum, including the overlapping slow row. -/
theorem zero_infimum (gap : Rat) (pos : 0 < gap) :
    (∀ b p m k, Feasible b p m k → 0 < b) ∧
    ∃ b p m k, Feasible b p m k ∧ b < gap := by
  constructor
  · intro b p m k h
    exact h.1
  · have small : ∃ b : Rat, (0 < b ∧ b ≤ 3/8) ∧ b < gap := by
      by_cases h : gap < 1/4
      · exact ⟨gap/2,by grind only⟩
      · exact ⟨1/8,by grind only⟩
    obtain ⟨b,hb,hg⟩ := small
    exact ⟨b, p₀, min cap₀ (1/2-b), b/2, (optimal_for_cut hb).1, hg⟩

theorem clean_infimum (gap : Rat) (pos : 0 < gap) :
    (∀ b p m k, Feasible b p m k → p < b → 1/128 < b) ∧
    ∃ b p m k, Feasible b p m k ∧ p < b ∧ b < 1/128+gap := by
  constructor
  · grind [Feasible]
  · have small : ∃ h : Rat, 0 < h ∧ h ≤ 1/256 ∧ 2*h < gap := by
      by_cases tiny : gap ≤ 1/64
      · exact ⟨gap/4,by grind only⟩
      · exact ⟨1/256,by grind only⟩
    obtain ⟨h,_,_,_⟩ := small
    refine ⟨1/128+2*h,1/128+h,cap₀,(1/128+2*h)/2,?_,?_,?_⟩ <;>
      grind [Feasible]

theorem proper_cap_ceiling {beta p mu gain : Rat} (h : Feasible beta p mu gain)
    (proper : mu < 1/2-beta) :
    gain < 79/512 ∧ (1-v-4*mu < beta) ∧ (mu ≤ 1/8 → 17/64 < beta) ∧
    (mu+rho ≤ 1/8 → 9/32 < beta) := by
  grind [Feasible]

theorem proper_supremum (gap : Rat) (pos : 0 < gap) :
    ∃ b p m k, Feasible b p m k ∧ m < 1/2-b ∧ 79/512-gap < k := by
  have small : ∃ h : Rat, 0 < h ∧ h ≤ 1/128 ∧ h ≤ gap := by
    by_cases tiny : gap ≤ 1/128
    · exact ⟨gap,by grind only⟩
    · exact ⟨1/128,by grind only⟩
  obtain ⟨h,_,_,_⟩ := small
  refine ⟨79/256-h,p₀,cap₀,(79/256-h)/2,?_,?_,?_⟩ <;>
    grind [Feasible]

theorem benchmark :
    Feasible (3/16) p₀ cap₀ (3/32) ∧ Feasible (1/4) p₀ cap₀ (1/8) ∧
    Feasible (7/32) p₀ cap₀ (7/64) ∧ Feasible (3/16) p₀ (19/128) (1/128) ∧
    Feasible (31/128) p₀ cap₀ (31/256) ∧
    cap₀+rho = 25/128 ∧ 1-(3/32:Rat) = 29/32 ∧
    min (rho/2) (min (v/4) (min ((v-rho)/2)
      (min ((1/2-v)/4) (min (v/2-p₀) (3/32))))) = 1/512 := by
  unfold Feasible
  decide +kernel

theorem energy_rows {beta p x a z b : Rat}
    (data : 0 < beta ∧ beta ≤ 3/8 ∧ beta ≤ z ∧ v ≤ a ∧ 1/2-x ≤ b ∧ x ≤ 1/2 ∧ p < v/2) :
    nonconstantRMS z b ≤ 1-beta/2 ∧ 3/4-z ≤ 3/4 ∧ 1-b-(a+z)/2 ≤ 1-beta/2 ∧
    1/2+p ≤ 3/4 ∧
    (1/4-z/2 ≤ b → nonconstantRMS z b ≤ 3/4) ∧
    (1/4-(a+z)/2 ≤ b → 1-b-(a+z)/2 ≤ 3/4) ∧
    (17/64 ≤ beta → 1-b-(a+z)/2 ≤ 3/4) := by
  grind [nonconstantRMS]

/-- The lower free-prime endpoint is material only if a V m has length N.
This statement allows the logarithmic buffer eta used in smooth truncation. -/
theorem volume_rows {beta a z b eta : Rat}
    (active : beta ≤ z ∧ 0 ≤ b ∧ 1-v-b-eta ≤ a) :
    meanBound a z b ≤ 1+(v-beta)/2-3*b/2+eta/2 := by
  grind [meanBound]

/-- The discrete prime error and the incomplete lower endpoint both save a power
above this reduced-modulus threshold. The completed composite integral vanishes. -/
theorem composite_tail {beta b₀ b z : Rat}
    (h : 0 < beta ∧ beta ≤ z ∧ 0 ≤ b₀ ∧ b₀ ≤ b ∧ (v-beta)/3 < b₀) :
    1-b-z/2 ≤ 1-b₀-beta/2 ∧ 1+(v-z)/2-3*b/2 ≤ 1+(v-beta)/2-3*b₀/2 ∧
    1-b₀-beta/2 < 1 ∧ 1+(v-beta)/2-3*b₀/2 < 1 := by
  grind only

theorem canonical_energy :
    meanBound v (3/8) 0 = 153/128 ∧ nonconstantRMS (3/8) 0 = 13/16 ∧
    (1:Rat)+2*(13/16) = 21/8 ∧ 1+(v-3/8)/2 = 119/128 ∧
    (1:Rat)+2*(119/128) = 183/64 ∧ 1+(v-31/128)/2 = 255/256 ∧
    (v-3/16)/3 = 1/64 ∧
    max (1-1/32-3/32) (1+(v-3/16)/2-3/64) = 125/128 ∧
    (1:Rat)+2*(125/128) = 189/64 := by
  decide +kernel

end AM5.Power
