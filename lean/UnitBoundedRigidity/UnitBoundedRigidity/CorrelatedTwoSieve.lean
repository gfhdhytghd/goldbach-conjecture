import UnitBoundedRigidity.SelbergLambda2

namespace UnitBoundedRigidity
open Mask

namespace TwoFlag

def localDensity (t : Rat) : Rat := 1 / (t - 1)

def correction (g : Rat) : Rat := (1 - g^2)⁻¹

private theorem density_bounds {t : Rat} (ht : 3 ≤ t) :
    0 < localDensity t ∧ localDensity t < 1 := by
  have hd : 0 < t-1 := by grind
  constructor
  · exact Rat.mul_pos (by decide : (0 : Rat) < 1) (Rat.inv_pos.mpr hd)
  · apply (Rat.div_lt_iff hd).2; grind

private theorem allowed_pos {g : Rat} (h₀ : 0 < g) (h₁ : g < 1) : 0 < 1-g^2 := by
  have := Rat.mul_pos (a := 1-g) (b := 1+g) (by grind) (by grind)
  grind

/-- Both ways to compute a single-flag probability and the probability of no flags. -/
theorem local_conditioning {t : Rat} (ht : 3 ≤ t) :
    let g := localDensity t
    g / (1+g) = 1/t ∧
    g * (1-g) / (1-g^2) = 1/t ∧
    1-2/t = (1-1/(t-1)^2)⁻¹ * (1-g)^2 := by
  let g := localDensity t
  change g / (1+g) = 1/t ∧ g*(1-g)/(1-g^2) = 1/t ∧
    1-2/t = (1-1/(t-1)^2)⁻¹ * (1-g)^2
  have ⟨h₀,h₁⟩ := density_bounds ht
  change 0 < g at h₀
  change g < 1 at h₁
  have hden : t-1 ≠ 0 := by grind
  have hg : g*(t-1) = 1 := Rat.div_mul_cancel hden
  have hplus := Rat.mul_inv_cancel (1+g) (by grind)
  have hnorm := Rat.mul_inv_cancel (1-g^2) (Rat.ne_of_gt (allowed_pos h₀ h₁))
  have htinv := Rat.mul_inv_cancel t (by grind)
  have hg₂ : 1/(t-1)^2 = g^2 := by
    simp only [g, localDensity, Rat.div_def, Rat.pow_succ, Rat.pow_zero, Rat.one_mul,
      Rat.inv_mul_rev]
  rw [hg₂]
  simp only [Rat.div_def, Rat.one_mul]
  exact ⟨by grind, by grind, by grind⟩

/-- Probabilities in the residue model where the two forbidden residues are distinct. -/
def residueAtom (t : Rat) (a b : Bool) : Rat :=
  if a && b then 0 else if a || b then 1/t else 1-2/t

theorem local_atom {t : Rat} (ht : 3 ≤ t) (a b : Bool) :
    let g := localDensity t
    residueAtom t a b =
      if a && b then 0 else correction g * bitProbability g a * bitProbability g b := by
  let g := localDensity t
  have hc := local_conditioning ht
  change g/(1+g) = 1/t ∧ g*(1-g)/(1-g^2) = 1/t ∧
    1-2/t = (1-1/(t-1)^2)⁻¹*(1-g)^2 at hc
  have hg₂ : 1/(t-1)^2 = g^2 := by
    simp only [g, localDensity, Rat.div_def, Rat.pow_succ, Rat.pow_zero, Rat.one_mul,
      Rat.inv_mul_rev]
  rw [hg₂] at hc
  obtain ⟨_, hs, hn⟩ := hc
  change residueAtom t a b = if a && b then 0 else correction g * bitProbability g a *
    bitProbability g b
  cases a <;> cases b <;> simp [residueAtom, bitProbability, correction] <;>
    simp only [Rat.div_def] at hs ⊢ <;> grind

structure OddPrime where
  val : Nat
  prime : Prime val
  three_le : 3 ≤ val

def OddPrime.site (p : OddPrime) : Site where
  prime := p.val
  isPrime := p.prime
  g := localDensity p.val
  positive := (density_bounds (Rat.natCast_le_natCast.mpr p.three_le)).1
  ltOne := (density_bounds (Rat.natCast_le_natCast.mpr p.three_le)).2

def productCorrection : List Site → Rat
  | [] => 1
  | p :: s => correction p.g * productCorrection s

/-- The event on which the independent pair of flag vectors is conditioned. -/
def compatible : Mask s → Mask s → Bool
  | .nil, .nil => true
  | .bit a d, .bit b e => !(a && b) && compatible d e

/-- Product of the actual local residue probabilities. -/
def residueMass : Mask s → Mask s → Rat
  | .nil, .nil => 1
  | @Mask.bit p _ a d, .bit b e => residueAtom p.prime a b * residueMass d e

private theorem correction_pos (s) : 0 < productCorrection s := by
  induction s with
  | nil => decide
  | cons p s ih =>
    exact Rat.mul_pos (Rat.inv_pos.mpr (allowed_pos p.positive p.ltOne)) ih

/-- Multiplicative conditioning for every configuration, including incompatible ones. -/
theorem finite_prime_conditioning (ps : List OddPrime) (d e : Mask (ps.map OddPrime.site)) :
    residueMass d e = if compatible d e then
      productCorrection (ps.map OddPrime.site) * independentMass d * independentMass e else 0 := by
  induction ps with
  | nil => cases d; cases e; simp [residueMass, compatible, productCorrection, independentMass]
  | cons p ps ih =>
    cases d with | bit a d =>
      cases e with | bit b e =>
        have ht : (3 : Rat) ≤ (p.val : Rat) := Rat.natCast_le_natCast.mpr p.three_le
        have he := ih d e
        have hl := local_atom ht a b
        change residueAtom p.site.prime a b = (if a && b then 0 else
          correction p.site.g * bitProbability p.site.g a * bitProbability p.site.g b) at hl
        simp only [List.map_cons, residueMass, independentMass, productCorrection, compatible, he, hl]
        cases a <;> cases b <;> cases compat : compatible d e <;> simp <;> grind

theorem residueMass_total (ps : List OddPrime) :
    let s := ps.map OddPrime.site
    total s (fun d => total s (fun e => residueMass d e)) = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    change total (p.site :: ps.map OddPrime.site) (fun d =>
      total (p.site :: ps.map OddPrime.site) (fun e => residueMass d e)) = 1
    change total (ps.map OddPrime.site) (fun d => total _ (fun e => residueMass d e)) = 1 at ih
    simp only [total, residueMass, total_scale, total_add, ih, residueAtom]
    simp
    grind

/-- A pointwise comparison of measures gives the bound for any nonnegative observable. -/
theorem finite_conditioned_expectation (ps : List OddPrime)
    (W : Mask (ps.map OddPrime.site) → Mask (ps.map OddPrime.site) → Rat)
    (hn : ∀ d e, 0 ≤ W d e) :
    let s := ps.map OddPrime.site
    total s (fun d => total s (fun e => residueMass d e * W d e)) ≤
      productCorrection s * total s (fun d => total s (fun e =>
        independentMass d * independentMass e * W d e)) := by
  let s := ps.map OddPrime.site
  change total s _ ≤ productCorrection s * total s _
  calc
    _ ≤ total s (fun d => total s (fun e => productCorrection s *
          (independentMass d * independentMass e * W d e))) := by
      apply total_mono
      intro d
      apply total_mono
      intro e
      rw [finite_prime_conditioning]
      split
      · grind
      · rw [Rat.zero_mul]
        exact Rat.mul_nonneg (Rat.le_of_lt (correction_pos s)) (Rat.mul_nonneg
          (Rat.mul_nonneg (independentMass_nonneg d) (independentMass_nonneg e)) (hn d e))
    _ = _ := by simp only [total_scale, s]

/-- In particular the independent expectation of A(d)B(e) factors. -/
theorem correlated_two_sieve_bound (ps : List OddPrime)
    (A B : Mask (ps.map OddPrime.site) → Rat) (hA : ∀ d, 0 ≤ A d) (hB : ∀ e, 0 ≤ B e) :
    let s := ps.map OddPrime.site
    total s (fun d => total s (fun e => residueMass d e * (A d * B e))) ≤
      productCorrection s * total s (fun d => independentMass d * A d) *
        total s (fun e => independentMass e * B e) := by
  have he := finite_conditioned_expectation ps (fun d e => A d * B e)
    (fun d e => Rat.mul_nonneg (hA d) (hB e))
  have factor (d e : Mask (ps.map OddPrime.site)) :
      independentMass d * independentMass e * (A d * B e) =
      (independentMass d * A d) * (independentMass e * B e) := by grind
  dsimp only at he ⊢
  simp only [factor, total_scale, total_mul_right] at he
  simpa only [Rat.mul_assoc] using he


/-- The correlated two-sieve estimate with both independent optimal means evaluated. -/
theorem correlated_optimal_sieves (ps : List OddPrime) {D₁ D₂ : Nat} (h₁ : 1 ≤ D₁) (h₂ : 1 ≤ D₂) :
    let s := ps.map OddPrime.site
    total s (fun d => total s (fun e => residueMass d e *
      (flagSieve (optimal D₁) d * flagSieve (optimal D₂) e))) ≤
      productCorrection s * (1 / normalizer s D₁) * (1 / normalizer s D₂) := by
  have hu := correlated_two_sieve_bound ps (flagSieve (optimal D₁)) (flagSieve (optimal D₂))
    (fun _ => square_nonneg _) (fun _ => square_nonneg _)
  dsimp only at hu ⊢
  simpa only [optimal_independent_mean _ h₁, optimal_independent_mean _ h₂] using hu

end TwoFlag
end UnitBoundedRigidity
