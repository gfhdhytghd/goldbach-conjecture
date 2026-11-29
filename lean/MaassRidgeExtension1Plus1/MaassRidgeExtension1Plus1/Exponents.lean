import MaassRidgeExtension1Plus1.Base.Exponents

namespace AC1
open Std Lean.Grind

/-- At the unit edge, p = log_N P, ell = log_N k, v = log_N U.
The supplied loss is 3p/2 on RH and p with the cuspidal Lindelöf input. -/
def spectral (v p ell loss : Rat) : Rat :=
  1/2 - v/2 - ell/2 + loss + max (2*p) (1-ell)/2

def fixedLevel (v p ell loss : Rat) : Rat :=
  min (1-ell) (spectral v p ell loss)

/-- The spectral bound is summed over k ~ K. Geometric orthogonality saves sqrt(K). -/
def levelBlock (v p ell loss : Rat) : Rat :=
  min (1-ell/2) (spectral v p ell loss + ell)

theorem length_branch {v p ell loss : Rat} (h : 2*p ≤ 1-ell) :
    spectral v p ell loss = 1-v/2-ell+loss := by
  unfold spectral
  grind

theorem height_branch {v p ell loss : Rat} (h : 1-ell ≤ 2*p) :
    spectral v p ell loss = 1/2-v/2-ell/2+loss+p := by
  unfold spectral
  grind

theorem level_zero (v p loss : Rat) (hp : p ≤ 1/2) :
    levelBlock v p 0 loss = min 1 (1-v/2+loss) := by
  unfold levelBlock
  rw [length_branch (by grind)]
  grind

/-- Optimizing the whole level range includes level one. The two inequalities
give both a uniform upper bound and a witness attaining the envelope. -/
theorem optimal_joint (v p ell loss : Rat) (hv : v ≤ 1/4) (hp : p ≤ 1/2)
    (hl : 0 ≤ ell ∧ ell ≤ 1/2) (hpl : p ≤ loss) :
    levelBlock v p ell loss ≤ min 1 (1-v/2+loss) ∧
    levelBlock v p 0 loss = min 1 (1-v/2+loss) := by
  refine ⟨?_, level_zero _ _ _ hp⟩
  by_cases h : 1 ≤ 1-v/2+loss
  · unfold levelBlock
    grind
  · have hh : 2*p ≤ 1-ell := by grind
    unfold levelBlock
    rw [length_branch hh]
    grind

theorem zeta_spectral_threshold (v p : Rat) (hp : p ≤ 1/2) :
    levelBlock v p 0 (3*p/2) < 1 ↔ p < v/3 := by
  rw [level_zero _ _ _ hp]
  grind

theorem grand_spectral_threshold (v p : Rat) (hp : p ≤ 1/2) :
    levelBlock v p 0 p < 1 ↔ p < v/2 := by
  rw [level_zero _ _ _ hp]
  grind

theorem individual_level_gain (v p ell eta : Rat) (h : 2*p ≤ 1-ell)
    (width : p ≤ ell+v/2-eta) :
    fixedLevel v p ell p ≤ 1-eta := by
  unfold fixedLevel
  rw [length_branch h]
  grind

/-- Recombination on the geometric side at one level or in a level dyad.
The per-level estimate allows many h. The dyadic improvement uses the unit edge. -/
theorem geometric_twist_gains (v p ell eta : Rat) :
    (p ≤ ell+v/2-eta ↔ 1+p-ell-v/2 ≤ 1-eta) ∧
    (p ≤ ell/2+v/2-eta ↔ 1+p-ell/2-v/2 ≤ 1-eta) := by grind

theorem split_crossing (v loss z : Rat) :
    1-z/2 ≤ 1-v/2+loss ↔ v-2*loss ≤ z := by grind

/-- General fixed level: taking the better scalar estimate controls cyclic
aliasing even when the physical speed exceeds sqrt(N). -/
def generalGeometric (v p z : Rat) : Rat :=
  1-z+p/2+min 0 ((p-v)/2)+max 0 ((p-1/2)/2)

theorem general_level_threshold (v p z eta : Rat) (hv : v ≤ 1/2)
    (width : p ≤ z+v/2-eta) : generalGeometric v p z ≤ 1-eta := by
  unfold generalGeometric
  grind

def recombinedBand (v p z : Rat) : Rat := 1-z/2+min 0 (p-v/2)

theorem recombined_optimal (v p z : Rat) (hz : 0 ≤ z) :
    recombinedBand v p z ≤ recombinedBand v p 0 ∧
    recombinedBand v p 0 = min 1 (1-v/2+p) := by
  unfold recombinedBand
  grind

theorem fixed_hybrid_optimal (v p z loss : Rat) (hp : p ≤ 1/2)
    (hz : 0 ≤ z ∧ z ≤ 1/2) (hv : v ≤ 1/4) (hl : p ≤ loss) :
    fixedLevel v p z loss ≤ min 1 (1-v/2+loss) ∧
    fixedLevel v p 0 loss = min 1 (1-v/2+loss) := by
  have hd := (optimal_joint v p z loss hv hp hz hl).1
  have h : fixedLevel v p z loss ≤ levelBlock v p z loss := by
    unfold fixedLevel levelBlock
    grind
  have eqn := length_branch (v := v) (p := p) (ell := 0) (loss := loss) (by grind)
  exact ⟨Std.le_trans h hd, by unfold fixedLevel; rw [eqn]; grind⟩

theorem tunable_window (delta0 eta : Rat) (h : delta0/4 < eta) :
    1/8-eta < AB1.vaughanExponent delta0/2 := by
  unfold AB1.vaughanExponent
  grind

theorem example_certificates :
    let v : Rat := AB1.vaughanExponent (1/32)
    v/3 = 5/64 ∧ v/2 = 15/128 ∧
    (1/256 : Rat) < 9/128 ∧ (9/128 : Rat) < 5/64 ∧
    levelBlock v (9/128) 0 (3*(9/128)/2) = 253/256 ∧
    levelBlock v (7/64) 0 (7/64) = 127/128 ∧
    (7/64 : Rat) = 1/8-1/64 ∧
    (3/4 : Rat)*2-1 = 1/2 := by decide +kernel

end AC1
