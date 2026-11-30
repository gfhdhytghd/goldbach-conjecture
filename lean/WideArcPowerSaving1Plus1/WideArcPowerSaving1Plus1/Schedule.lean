import Std

namespace WideArcPowerSaving1Plus1

def fullSup (θ : Rat) := min (2*(5*θ-4)/25) ((4*θ-3)/13)
def fullRate (θ : Rat) := 99*fullSup θ/100
def wideSup (θ : Rat) := min ((θ-1/3)/2) (1/96000)
def wideRate (θ : Rat) := 99*wideSup θ/100
def conductorExp (θ : Rat) := (wideRate θ+wideSup θ)/2
def modulusExp (θ : Rat) := 4*conductorExp θ
def shortSlack (θ : Rat) := 2*conductorExp θ

/-- w=1/B and g=f/B put the three rows of AE1 and the two local losses
on an affine scale. This is the exact open feasible region for a positive rate. -/
theorem localized_optimum (θ d : Rat) (positive : 0 < d) (unit : θ ≤ 1) :
    (∃ w g : Rat, 0 < g ∧ 2*g ≤ w ∧ 4*w+5*g < 1 ∧ 5*w+5*g/2 < 1 ∧
      d < g ∧ d < w-g-(1-θ)) ↔ d < fullSup θ := by
  unfold fullSup
  constructor
  · rintro ⟨w,g,_,_,h₁,h₂,h₃,h₄⟩
    grind
  · intro hd
    let g := (d+min (2*(5*θ-4)/25) ((4*θ-3)/13))/2
    exact ⟨1-θ+2*g,g,by dsimp [g]; grind,by grind,by dsimp [g]; grind,
      by dsimp [g]; grind,by dsimp [g]; grind,by dsimp [g]; grind⟩

theorem full_range (θ : Rat) : 0 < fullSup θ ↔ 4/5 < θ := by unfold fullSup; grind

theorem full_witness {θ : Rat} (ht : 4/5 < θ) (unit : θ ≤ 1) :
    0 < fullRate θ ∧ ∃ w g : Rat, 0 < g ∧ 2*g ≤ w ∧ 4*w+5*g < 1 ∧
      5*w+5*g/2 < 1 ∧ fullRate θ < g ∧ fullRate θ < w-g-(1-θ) := by
  have pos := (full_range θ).mpr ht
  have d : 0 < fullRate θ := by unfold fullRate; grind
  exact ⟨d,(localized_optimum θ _ d unit).mpr (by unfold fullRate; grind)⟩

/-- With the certified outer-arc cap, the optimized saving pays both
conductor branches, and the short window pays Mikawa's N^(1/3)/h term. -/
theorem wide_optimum {θ d : Rat} (pd : 0 < d) :
    (∃ l g s : Rat, 0 < l ∧ l ≤ 1/24000 ∧ s < θ-1/3 ∧
      d < g ∧ d < l/2-g ∧ d < s-g) ↔ d < wideSup θ := by
  have len : wideSup θ ≤ (θ-1/3)/2 := by rw [wideSup, Rat.min_def]; split <;> grind
  have cap : wideSup θ ≤ 1/96000 := by rw [wideSup, Rat.min_def]; split <;> grind
  constructor
  · rintro ⟨l,g,s,_,limit,hs,hg,hl,hd⟩
    rw [wideSup, Rat.min_def]
    split <;> grind
  · intro h
    let g := (d+wideSup θ)/2
    exact ⟨4*g,g,2*g,by dsimp [g]; grind,by dsimp [g]; grind,by dsimp [g]; grind,
      by dsimp [g]; grind,by dsimp [g]; grind,by dsimp [g]; grind⟩

/-- h has exponent 1/3+s, Q₀ exponent 13/40 and T_short exponent 27/40. -/
theorem wide_witness {θ : Rat} (ht : 1/3 < θ) :
    let s := shortSlack θ
    let l := modulusExp θ
    0 < wideRate θ ∧ 1/3+s < θ ∧ 0 < l ∧ l ≤ 1/24000 ∧
    l/2 ≤ s ∧ 13/40 < 1/3+s-l ∧ (1/6 : Rat) < 13/40 ∧ (27/40 : Rat) < 7/10 ∧
    l/2-l/4 > wideRate θ ∧ 1/5000 > 4*l+1/40000 ∧ 1/40000 > l/8 ∧
    4/6+5*l/4 < 1 ∧ 5/6+5*l/8 < 1 := by
  have pos : 0 < wideSup θ := by rw [wideSup, Rat.min_def]; split <;> first | decide +kernel | grind
  have len : wideSup θ ≤ (θ-1/3)/2 := by rw [wideSup, Rat.min_def]; split <;> grind
  have cap : wideSup θ ≤ 1/96000 := by rw [wideSup, Rat.min_def]; split <;> grind
  dsimp only [shortSlack, modulusExp, conductorExp, wideRate]
  repeat' apply And.intro
  all_goals grind

/-- The integrated Type II estimate gains the entire modulus exponent above
the square-root length. Here l/2 pays for each of the two conductor branches. -/
def elementarySup (θ : Rat) := min ((θ-1/2)/2) (1/48000)
def elementaryRate (θ : Rat) := 99*elementarySup θ/100

theorem elementary_witness {θ : Rat} (ht : 1/2 < θ) :
    let d := elementaryRate θ
    let g := (d+elementarySup θ)/2
    let l := 2*g
    0 < d ∧ d < g ∧ 1/2+l < θ ∧ l < 1/24000 ∧
      13/40 < 1/2+l-l ∧ d < l-g ∧ 1/40000 > l/4 ∧
      4/6+5*g < 1 ∧ 5/6+5*g/2 < 1 := by
  have pos : 0 < elementarySup θ := by
    rw [elementarySup, Rat.min_def]; split <;> first | decide +kernel | grind
  have len : elementarySup θ ≤ (θ-1/2)/2 := by rw [elementarySup, Rat.min_def]; split <;> grind
  have cap : elementarySup θ ≤ 1/48000 := by rw [elementarySup, Rat.min_def]; split <;> grind
  dsimp only [elementaryRate]
  repeat' apply And.intro
  all_goals grind

theorem elementary_benchmarks :
    elementaryRate (1/2) = 0 ∧ elementaryRate (17/30) = 33/1600000 ∧
    elementaryRate (3/4) = 33/1600000 ∧ elementaryRate (1/2+1/10000000) = 99/2000000000 :=
  by decide +kernel

/-- The extra power of the exceptional gap removes one full unit of demand.
u is the density slope (ct), k is the repulsion slope. -/
theorem repulsion_exponents {u k : Rat} (pk : 0 < k) :
    (1 < (1-u)/k ↔ u+k < 1) ∧ (1 < 1+(1-u)/k ↔ u < 1) := by
  have eq : (1-u)/k*k = 1-u := Rat.div_mul_cancel (Rat.ne_of_gt pk)
  have a := Rat.mul_lt_mul_right (a := (1 : Rat)) (b := (1-u)/k) pk
  have b := Rat.mul_lt_mul_right (a := (0 : Rat)) (b := (1-u)/k) pk
  grind

theorem equal_slopes {v : Rat} (pos : 0 < v) :
    (1 < (1-v)/v ↔ 2*v < 1) ∧ (1 < 1+(1-v)/v ↔ v < 1) := by
  have h := repulsion_exponents (u := v) pos
  grind

/-- In units of log X, z is the occupied real-part distance and L the
logarithm of the inverse exceptional gap. This is the support substitution
in the integrated bound, including its full linear prefactor. -/
theorem combined_log_gain {a k z L : Rat} (hk : 0 < k) (ha : a < 1)
    (occupied : L ≤ k*z) :
    (1+(1-a)/k)*L ≤ L+(1-a)*z := by
  have p : 0 ≤ 1-a := by grind
  have c : (1-a)/k*k = 1-a := Rat.div_mul_cancel (Rat.ne_of_gt hk)
  have q : 0 ≤ (1-a)/k := Rat.le_of_mul_le_mul_right (by grind) hk
  let m := (1-a)/k
  have h : L*m ≤ (k*z)*m := Rat.mul_le_mul_of_nonneg_right occupied q
  have cancel : (k*z)*m = (1-a)*z := by
    calc (k*z)*m = (m*k)*z := by grind
         _ = _ := congrArg (fun v : Rat => v*z) c
  rw [cancel] at h
  calc (1+m)*L = L+L*m := by grind
       _ ≤ L+(1-a)*z := by grind

/-- The uniform envelope of Pintz's two ordinary counts and his common
conductor repulsion, in units of log(Q²T). -/
theorem pintz_envelope (z : Rat) :
    min (3/2-3*z/4) (3/4+2*z) + 3/4+3*z/8 ≤ 189/88 := by grind

theorem envelope_equality :
    let z : Rat := 3/11
    min (3/2-3*z/4) (3/4+2*z) + 3/4+3*z/8 = 189/88 := by decide +kernel

theorem benchmark_values :
    fullSup (9/10) = 1/25 ∧ fullSup (29/30) = 1/15 ∧ fullSup 1 = 1/13 ∧
    fullRate (4/5) = 0 ∧ wideRate (1/3) = 0 ∧
    wideRate (17/50) = 33/3200000 ∧ wideRate (2/5) = 33/3200000 ∧
    wideRate (1/3+1/10000000) = 99/2000000000 ∧
    (17/90 : Rat) < 19/100 ∧ (19/100 : Rat) < 1/5 ∧ (7/24 : Rat) < 1/3 ∧
    (21/5 : Rat)/10000000+(229/100)*(13/30) < 1 ∧
    (2 : Rat)*2*(13/30) > 1 := by decide +kernel

end WideArcPowerSaving1Plus1
