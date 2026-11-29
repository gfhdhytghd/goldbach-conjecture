import Std

namespace PowerSavingShort1Plus1

/-- Feasibility of two open scale inequalities, with no analytic premise. -/
theorem candidate_scale (θ : Rat) :
    (∃ y : Rat, 17/30 < y ∧ y/3 < θ) ↔ 17/90 < θ := by
  constructor
  · rintro ⟨y, ly, hy⟩
    grind
  · intro h
    exact ⟨(17/30+3*θ)/2, by grind, by grind⟩

theorem candidate_arithmetic :
    (17/90 : Rat) < 19/100 ∧ (19/100 : Rat) < 1/5 ∧
    (341/600 : Rat) - 17/30 = 1/600 ∧
    (19/100 : Rat) - (341/600)/3 = 1/1800 ∧
    (173/400 : Rat) - (1-341/600) = 1/1200 ∧
    1-(30/13 : Rat)*(173/400) = 1/520 ∧
    (1/2 : Rat)-(173/400) = 27/400 ∧
    (1-(2 : Rat)*(173/400))/(2*(173/400)) = 27/173 ∧ (27/173 : Rat) < 1 := by
  decide +kernel

/-- Distances after scaling frequencies by Y. The minor center 2P is outside
the zero arc and separated from every other center; its window contains the
entire scaled interval [0,1/16]. -/
theorem uncut_peak_geometry {P Y R : Rat} (p : 1 ≤ P) (separate : 3*P^2 < Y)
    (radius : 2*P ≤ R) :
    P < 2*P ∧ (∀ a : Rat, Y/P ≤ a → P < a-2*P) ∧
    ∀ v : Rat, 0 ≤ v → v ≤ 1/16 → 2*P-R ≤ v ∧ v ≤ 2*P+R := by
  have positive : 0 < P := by grind
  have eq : Y/P*P = Y := Rat.div_mul_cancel (Rat.ne_of_gt positive)
  have space : 3*P < Y/P := (Rat.mul_lt_mul_right positive).mp (by grind)
  grind

/-- Uniform compact-strip margin for each of the four density coefficients.
Rational divisions are cleared using their positive denominators on these strips. -/
theorem compact_density (u : Rat) :
    (0 ≤ u → u ≤ 1/6 → (2 : Rat) ≤ 30/13) ∧
    (1/6 ≤ u → u ≤ 1/5 → 3 ≤ (30/13)*(2-3*u)) ∧
    (1/5 ≤ u → u ≤ 3/10 → 15 ≤ (30/13)*(8-5*u)) ∧
    (3/10 ≤ u → u ≤ 1/2 → 3 ≤ (30/13)*(1+u)) := by grind

/-- CGL v2 Theorem 1.2 at d ≤ P ≤ T, with losses for summing conductors,
the real-part mesh, and the arbitrarily small exponent in its statement. -/
theorem compact_family_example :
    let t : Rat := 173/400
    let conductorExp : Rat := 1/1000000
    let A : Rat := (30/13)*(t+conductorExp)
    conductorExp < t ∧ 1/12000 < (1-A)/20-conductorExp-A*conductorExp-conductorExp ∧
    1/12000 < 1/2-conductorExp-t-2*conductorExp ∧ conductorExp/4 = 1/4000000 := by decide +kernel

theorem no_uniform_near_one_margin {b δ v : Rat} (bpos : 0 < b) (δpos : 0 < δ)
    (vpos : 0 < v) : ∃ u : Rat, 0 < u ∧ u ≤ v ∧ b*u < δ := by
  have bp : 0 < 2*b := by grind
  have cancel : δ/(2*b)*(2*b) = δ := Rat.div_mul_cancel (Rat.ne_of_gt bp)
  have ep : 0 < δ/(2*b) := (Rat.mul_pos_iff_of_pos_right bp).mp (by rwa [cancel])
  by_cases hv : v ≤ δ/(2*b)
  · have := Rat.mul_le_mul_of_nonneg_right hv (Rat.le_of_lt bp)
    exact ⟨v,vpos,Rat.le_refl,by grind⟩
  · exact ⟨δ/(2*b),ep,by grind,by grind⟩

/-- Bounds on the coefficient of η log T when the detector uses Q = T. -/
theorem detector_geometry :
    (36 : Rat) < (4/3)*(693/100)*(390/100)/(1+1/10000000) ∧
    (4/3 : Rat)*(694/100)*(391/100) < 37 ∧
    (3 : Rat) < (879/10000)*36 ∧ (1107/100 : Rat)*37 < 410 ∧
    (267232/100000 : Rat)*37 < 100 ∧ (410/1000 : Rat) < 1 ∧ (1/3 : Rat) < 1/2 := by
  decide +kernel

/-- Limiting repulsion inequalities at full scale. The midpoint is strictly
inside the feasible interval exactly when the displayed width has room. -/
theorem repulsion_cutoff {B f : Rat} (hf : 0 < f) (hB : 6+5*f < B) :
    ∃ u : Rat, 0 < u ∧ u < 1/6 ∧ f/2 < (B-4)*u ∧
      2*(1+f) < (B-4)*(1-6*u) := by
  let u := (B-6+f)/(12*(B-4))
  have pos : 0 < (12*(B-4) : Rat) := by grind
  have eq : u*(12*(B-4)) = B-6+f := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  refine ⟨u, (Rat.mul_pos_iff_of_pos_right pos).mp ?_, (Rat.mul_lt_mul_right pos).mp ?_, ?_, ?_⟩ <;> grind

/-- The explicitly chosen scale leaves room for minor-arc energy, arithmetic
discards, and all three bounded-away-from-one zero ranges. -/
theorem effective_full_scale {θ f : Rat} (hθ : 5/6 < θ) (unit : θ ≤ 1) (hf : f = θ-5/6) :
    let B := 6+6*f
    let w := 1/B
    0 < f/16 ∧ 6+5*f < B ∧ 8*f < B ∧ 3*f/2 < 1 ∧
    f/16+f/100 < w*f ∧
    f/16+f/100 < θ-(1-w*(1-f)) ∧
    f/2 < (B-501/100)/5 ∧ f/2 < B/2-2 := by
  dsimp
  have pos : 0 < (6+6*f : Rat) := by grind
  have inv : (1/(6+6*f) : Rat)*(6+6*f) = 1 := Rat.div_mul_cancel (Rat.ne_of_gt pos)
  have fpos : 0 < f := by grind
  have wl : 1/7 ≤ 1/(6+6*f) := Rat.le_of_mul_le_mul_right (by grind) pos
  have wu : 1/(6+6*f) ≤ 1/6 := Rat.le_of_mul_le_mul_right (by grind) pos
  have low := Rat.mul_le_mul_of_nonneg_right wl (Rat.le_of_lt fpos)
  have high := Rat.mul_le_mul_of_nonneg_right wu (Rat.le_of_lt fpos)
  have id : (1/(6+6*f) : Rat) + 1/(6+6*f)*f = 1/6 := by grind
  grind

theorem effective_example :
    (9/10 : Rat)-5/6 = 1/15 ∧ (1/15 : Rat)/16 = 1/240 ∧
    1/(6+6*(1/15 : Rat)) = 5/32 ∧ (9/10 : Rat)-1/240 = 43/48 ∧
    (19/100 : Rat)-1/1000 = 189/1000 := by decide +kernel

end PowerSavingShort1Plus1
