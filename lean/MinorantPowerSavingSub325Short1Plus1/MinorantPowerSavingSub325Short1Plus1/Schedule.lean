import Std

namespace MinorantPowerSavingSub325Short1Plus1

theorem density_projection (b : Rat) :
    (∃ y : Rat, 30*(1-y) < 13 ∧ y < 5*b) ↔ 17/150 < b := by
  constructor
  · rintro ⟨y,h,k⟩; grind
  · intro h
    exact ⟨17/30+(b-17/150), by grind, by grind⟩

theorem huxley_projection (b : Rat) :
    (∃ y : Rat, 12*(1-y) < 5 ∧ y < 5*b) ↔ 7/60 < b := by
  constructor
  · rintro ⟨y,h,k⟩; grind
  · intro h
    exact ⟨7/12+(b-7/60), by grind, by grind⟩

theorem endpoint_contact {y b : Rat} (h : 30*(1-y) ≤ 13)
    (k : y ≤ 5*b) (cap : b ≤ 17/150) : y=17/30 ∧ b=17/150 := by grind

theorem witnesses : [23/200, 7/60, 2/17, 59/500, 3/25, 1].all
    (fun b : Rat => decide (17/150 < b ∧ b ≤ 1)) := by decide +kernel

theorem cgl_bases {t c : Rat} (hc : c ≤ 12*t) :
    7*c/3+2*t ≤ 30*(c+t)/13 := by grind

/-- Both small-conductor bounds fit the same budget, including the cost of
summing individually over primitive characters in the published route. -/
theorem regular_strip {a w u u₀ c t : Rat} (ha : 0 < a) (hw : 0 < w)
    (hu : u₀ ≤ u) (hz : 0 < u₀) (hcap : u₀ ≤ 1) (hsmall : 1000*w ≤ a*u₀)
    (hc : c ≤ 2*w) (ht : t ≤ 13/30-a+3*w) :
    (30*(c+t)/13-1)*u + 8*w ≤ -a*u₀ := by
  have hw' := Rat.mul_le_mul_of_nonneg_left hcap (Rat.le_of_lt ha)
  have hl : 30*(c+t)/13-1 ≤ -(2*a) := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right hl (show 0 ≤ u by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*a by grind)
  grind

theorem huxley_strip {a w u u₀ : Rat} (ha : 0 < a) (hz : 0 < u₀)
    (cap : u₀ ≤ 1) (hu : u₀ ≤ u) (hw : 0 < w) (small : 1000*w ≤ a*u₀) :
    (12/5*(5/12-a+7*w)-1)*u+8*w ≤ -a*u₀ := by
  have h₀ := Rat.mul_le_mul_of_nonneg_left cap (Rat.le_of_lt ha)
  have h₁ := Rat.mul_le_mul_of_nonneg_right
    (show 12/5*(5/12-a+7*w)-1 ≤ -(2*a) by grind) (show 0 ≤ u by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left hu (show 0 ≤ 2*a by grind)
  grind

theorem block_schedule {a w s v l : Rat} (ha : 0 < a) (cap : a ≤ 1/100)
    (hw : 0 < w) (small : 10^8*w ≤ a) (hs : 0 < s) (hsw : 1000*s ≤ w)
    (hv : v=s/1000) (hl : l=v/10^6) :
    let y := 17/30+a
    let b := 17/150+a
    y/5+10^6*l < b ∧ b < y/4 ∧ 0 < l ∧
    2*w < y ∧ 2*l < b-4*l ∧ w < b-4*l ∧ l+w < y ∧
    w-2*l > w/2 ∧ y-b+10*l < 1/2 ∧
    2*y-12/5*(y-b+10*l) > 1/25 ∧ y-(y-b+10*l)>1/10 ∧
    v/100 > 4*l+l/8 ∧ s > 2*v+4*l+l/8 ∧
    l/2-l/8 > l/32 ∧ l/16 > l/32 ∧ 1/2 < y-l ∧
    y-17/30-2*w > a/2 := by
  dsimp; repeat' apply And.intro
  all_goals grind

theorem bilinear_lengths {y m a : Rat} (hy : y=17/30+a)
    (lo : 13/30 ≤ m) (hi : m ≤ 17/30) : a ≤ y-m ∧ a ≤ y-(1-m) := by grind

theorem near_line_margins :
    (2.01 : Rat)*0.434/(1-6/10^9) < 7/8 ∧
    ((1-101/100*(7/8))*(1/8) : Rat) > 1/100 ∧
    (1/8 : Rat) - 1/100 - 1/1000 > 1/10 ∧
    (1/8 : Rat) - 1/1000 > 1/10 := by decide +kernel

end MinorantPowerSavingSub325Short1Plus1

namespace MinorantPowerSavingSub325Short1Plus1

/-- All analytic ceilings on omega may be imposed before choosing the
derivative and sparsity scales. The cost parameter can be arbitrarily large. -/
theorem schedule_exists {θ cut ceiling cost : Rat} (ht : 17/150 < θ)
    (hc : 0 < cut) (small : cut ≤ 1) (top : 0 < ceiling) (large : 1000 ≤ cost) :
    ∃ a w s v l : Rat, 0 < a ∧ a ≤ 1/100 ∧ 17/150+a ≤ θ ∧
    0 < w ∧ w ≤ ceiling ∧ 10^8*w ≤ a*cut ∧ 0 < s ∧ s*cost = w ∧
    v = s/1000 ∧ l = v/10^6 ∧
    0 < l/32 ∧ 17/150+a > (17/30+a)/5+10^6*l ∧
    2*v+4*l+l/8 < s := by
  let a := min (θ-17/150) (1/100)
  have ha : 0 < a ∧ a ≤ 1/100 ∧ 17/150+a ≤ θ := by
    dsimp [a]; rw [Rat.min_def]; split <;> grind
  let w := min ceiling (a*cut/10^8)
  have product := Rat.mul_pos ha.1 hc
  have pw : 0 < w ∧ w ≤ ceiling ∧ 10^8*w ≤ a*cut := by
    dsimp [w]; rw [Rat.min_def]; split <;> grind
  have le := Rat.mul_le_mul_of_nonneg_left small (Rat.le_of_lt ha.1)
  let s := w/cost
  have costpos : 0 < cost := by grind
  have ps : 0 < s := (Rat.lt_div_iff costpos).mpr (by simpa using pw.1)
  have ident : s*cost = w := by dsimp [s]; grind
  have sw := Rat.mul_le_mul_of_nonneg_right large (Rat.le_of_lt ps)
  let v := s/1000
  let l := v/10^6
  have sched := block_schedule ha.1 ha.2.1 pw.1 (by grind) ps (by grind) (v := v) (l := l) rfl rfl
  exact ⟨a,w,s,v,l, ha.1, ha.2.1, ha.2.2, pw.1, pw.2.1, pw.2.2, ps, ident,
    rfl, rfl, by grind, sched.1, by grind⟩

end MinorantPowerSavingSub325Short1Plus1
