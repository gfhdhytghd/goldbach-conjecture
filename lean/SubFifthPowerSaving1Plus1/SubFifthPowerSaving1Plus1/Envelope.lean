import Std

namespace SubFifthPowerSaving1Plus1

def montgomery (t u : Rat) := 3*t*u/(1+u)-u
def peripheral (t y u : Rat) := montgomery t u - (t-1+y)/2

private theorem clear_den (t u : Rat) (hu : 0 < 1+u) :
    montgomery t u*(1+u) = 3*t*u-u*(1+u) := by
  have h := Rat.div_mul_cancel (a := 3*t*u) (Rat.ne_of_gt hu)
  unfold montgomery
  grind

/-- With s²=3t the exact deficit from the unconstrained maximum is a square.
The cleared identity also applies to irrational critical points over the reals. -/
theorem square_identity {t u s : Rat} (hu : 0 ≤ u) (root : s*s = 3*t) :
    ((s-1)^2-montgomery t u)*(1+u) = (1+u-s)^2 := by
  have := clear_den t u (by grind)
  grind

theorem interior_maximum {t u s : Rat} (hu : 0 ≤ u) (root : s*s = 3*t) (hs : 1 ≤ s) :
    montgomery t u ≤ (s-1)^2 ∧ montgomery t (s-1) = (s-1)^2 := by
  have a := square_identity hu root
  have b := square_identity (u := s-1) (by grind) root
  have sq : 0 ≤ (1+u-s)^2 := by
    exact Lean.Grind.OrderedRing.sq_nonneg
  have subm (i j k : Rat) : (i-j)*k=i*k-j*k := by grind
  rw [subm] at a b
  have pos : 0 < 1+u := by grind
  have order (p q z : Rat) (e : q-p = z) (nz : 0 ≤ z) : p ≤ q := by grind
  have h := Rat.le_of_mul_le_mul_right (a := montgomery t u) (b := (s-1)^2) (c := 1+u)
    (order _ _ _ a sq) pos
  have eq : (montgomery t (s-1))*(1+(s-1)) = (s-1)^2*(1+(s-1)) := by grind
  have positive : 0 < 1+(s-1) := by grind
  exact ⟨h, Rat.le_antisymm (Rat.le_of_mul_le_mul_right (by rw [eq]; exact Rat.le_refl) positive)
    (Rat.le_of_mul_le_mul_right (by rw [eq]; exact Rat.le_refl) positive)⟩

/-- Cleared form valid in every ordered field, including extensions
containing the positive square root even when it is irrational. -/
theorem field_maximum {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
    {t u s f : K} (hu : 0 ≤ u) (root : s*s=3*t)
    (value : f*(1+u)=3*t*u-u*(1+u)) :
    ((s-1)^2-f)*(1+u)=(1+u-s)^2 ∧ f ≤ (s-1)^2 ∧
      (u=s-1 → f=(s-1)^2) := by
  have id : ((s-1)^2-f)*(1+u)=(1+u-s)^2 := by grind
  have order (i j z : K) (p : 0 < z) (good : 0 ≤ (j-i)*z) : i ≤ j := by
    apply Classical.byContradiction
    intro no
    have bad : j-i < 0 := by grind
    have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right bad p
    grind
  have pos : 0 < 1+u := by grind
  have upper := order f ((s-1)^2) (1+u) pos (by rw [id]; exact Lean.Grind.OrderedRing.sq_nonneg)
  refine ⟨id, upper, ?_⟩
  intro attains
  have vanish : ((s-1)^2-f)*(1+u)=0 := by rw [id]; grind
  have flip (i j z : K) (e : (i-j)*z=0) : (j-i)*z=0 := by grind
  have lower := order ((s-1)^2) f (1+u) pos (by rw [flip _ _ _ vanish]; grind)
  grind

/-- Comparison with either endpoint, with no irrational parameters. -/
theorem difference_identity {t u v : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (montgomery t u - montgomery t v)*(1+u)*(1+v) =
      (u-v)*(3*t-(1+u)*(1+v)) := by
  have a := congrArg (fun z : Rat => z*(1+v)) (clear_den t u (by grind))
  have b := congrArg (fun z : Rat => z*(1+u)) (clear_den t v (by grind))
  grind

private theorem endpoint_of_sign {t u v : Rat} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (sign : (u-v)*(3*t-(1+u)*(1+v)) ≤ 0) :
    montgomery t u ≤ montgomery t v := by
  have h := difference_identity (t := t) hu hv
  have p := Rat.mul_pos (show 0 < 1+u by grind) (show 0 < 1+v by grind)
  exact Rat.le_of_mul_le_mul_right (c := (1+u)*(1+v)) (by grind) p

theorem low_endpoint {t u : Rat} (h : 1/5 ≤ u) (ht : t ≤ 12/25) :
    montgomery t u ≤ montgomery t (1/5) := by
  apply endpoint_of_sign (by grind) (by decide +kernel)
  have p : (1+u)*(1+(1/5 : Rat)) ≥ 3*t := by grind
  have := Rat.mul_nonneg (show 0 ≤ u-1/5 by grind)
    (show 0 ≤ (1+u)*(1+(1/5 : Rat))-3*t by grind)
  grind

theorem high_endpoint {t u : Rat} (lo : 0 ≤ u) (h : u ≤ 1/2) (ht : 3/4 ≤ t) :
    montgomery t u ≤ montgomery t (1/2) := by
  apply endpoint_of_sign lo (by decide +kernel)
  have := Rat.mul_nonneg (show 0 ≤ 1/2-u by grind)
    (show 0 ≤ 3*t-(1+u)*(1+(1/2 : Rat)) by grind)
  grind

/-- This tangent at (3/4,1/2) covers the entire continuous rectangle.
Both terms on the right are nonpositive throughout the strip. -/
theorem tangent_identity {t y u : Rat} (hu : 0 ≤ u) :
    (peripheral t y u+(y-3/4)/2)*(1+u) =
      -(u-1/2)^2 - (3/4-t)*(5*u-1)/2 := by
  have := clear_den t u (by grind)
  unfold peripheral
  grind

theorem uniform_margin {t y u : Rat} (hu : 1/5 ≤ u) (ht : t ≤ 3/4) :
    peripheral t y u ≤ -(y-3/4)/2 := by
  have h := tangent_identity (t := t) (y := y) (u := u) (by grind)
  have := Rat.mul_nonneg (show 0 ≤ 3/4-t by grind) (show 0 ≤ 5*u-1 by grind)
  have sq : 0 ≤ (u-1/2)^2 := Lean.Grind.OrderedRing.sq_nonneg
  exact Rat.le_of_mul_le_mul_right (c := 1+u) (by grind) (by grind)

theorem rectangle {t y u : Rat} (hy : 3/4 < y) (_left : 1-y ≤ t)
    (right : t ≤ 1-y/3) (low : 1/5 ≤ u) (_high : u ≤ 1/2) :
    peripheral t y u ≤ -(y-3/4)/2 ∧ peripheral t y u < 0 := by
  have := uniform_margin (y := y) low (show t ≤ 3/4 by grind)
  grind

/-- The same uniform bound over any ordered field. The cleared equation
defines the signed exponent z, including at irrational t, y and u. -/
theorem field_rectangle {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
    {t y u z : K} (hy : 3 < 4*y) (ht : 4*t ≤ 3) (hu : 1 ≤ 5*u)
    (value : 2*z*(1+u) = 6*t*u-(2*u+t-1+y)*(1+u)) :
    8*z ≤ 3-4*y ∧ z < 0 := by
  have id : (8*z+4*y-3)*(1+u) = -2*(2*u-1)^2-(3-4*t)*(5*u-1) := by grind
  have sq : 0 ≤ (2*u-1)^2 := Lean.Grind.OrderedRing.sq_nonneg
  have := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 3-4*t by grind)
    (show 0 ≤ 5*u-1 by grind)
  have bound : 8*z ≤ 3-4*y := by
    apply Classical.byContradiction
    intro bad
    have := Lean.Grind.OrderedRing.mul_pos (show 0 < 8*z+4*y-3 by grind)
      (show 0 < 1+u by grind)
    grind
  grind

/-- Critical-line exponents for signed curvature and squared translated
Plancherel. A second-moment exponent is twice the amplitude exponent. -/
theorem critical_line (t y : Rat) :
    peripheral t y (1/2) = (t-y)/2 ∧
    t-1/2-(t-1+y)/2 = (t-y)/2 ∧ 1-y+t-1 = t-y := by
  unfold peripheral montgomery
  grind

/-- At the critical line a slope of at least two loses to the total count.
This includes both proposed replacements, even with no conductor loss. -/
theorem density_at_half {t A : Rat} (time : 0 ≤ t) (slope : 2 ≤ A) :
    t ≤ A*t/2 := by
  have := Rat.mul_le_mul_of_nonneg_right slope time
  grind

theorem replacement_slopes : (2 : Rat) < 12/5 ∧ (2 : Rat) < 30/13 := by decide +kernel


theorem outer_margin {t y u : Rat} (lo : 1/5 ≤ u) (hi : u ≤ 1/2) (edge : 3/4 ≤ t) :
    peripheral t y u ≤ (t-y)/2 := by
  have a := high_endpoint (t := t) (by grind : 0 ≤ u) hi edge
  have b := (critical_line t y).1
  unfold peripheral at *
  grind

/-- Two continuous rectangles, including the outer edge above height 3/4. -/
theorem field_outer {K : Type} [Lean.Grind.Field K] [LE K] [LT K]
    [Std.LawfulOrderLT K] [Std.IsLinearOrder K] [Lean.Grind.OrderedRing K]
    {t y u z : K} (h : 3 ≤ 4*t) (lo : 1 ≤ 5*u) (hi : 2*u ≤ 1)
    (value : 2*z*(1+u) = 6*t*u-(2*u+t-1+y)*(1+u)) : 2*z ≤ t-y := by
  have id : (t-y-2*z)*(1+u)=(1-2*u)*(2*t-1-u) := by grind
  have rhs := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ 1-2*u by grind)
    (show 0 ≤ 2*t-1-u by grind)
  apply Classical.byContradiction
  intro bad
  have := Lean.Grind.OrderedRing.mul_lt_mul_of_pos_right
    (show t-y-2*z < 0 by grind) (show 0 < 1+u by grind)
  grind

theorem short_strips {b y k : Rat} (hb : 0 < b) (_hy : 0 < y)
    (edge : k ≤ y-b) (feasible : y < 5*b) :
    2.01*k < 2*y ∧ 2.5*k < 2*y ∧ k < y := by grind

theorem geometry {b : Rat} (_cap : b ≤ 1/4) :
    (∃ y : Rat, 1-b < y ∧ y < 1 ∧ y < 5*b) ↔ 1/6 < b := by
  constructor
  · rintro ⟨_,_,_,_⟩; grind
  · intro h
    refine ⟨(1-b+min 1 (5*b))/2, ?_⟩
    simp only [Rat.min_def]
    split <;> grind

theorem near_one_strip {t y k l u : Rat} (id : k=t-1+y)
    (lo : 0 ≤ u) (hi : u ≤ 1/5) (ht : 0 ≤ t) (hy : 3/4 ≤ y) (hl : l ≤ 1/10000) :
    (2.01*(t+2*l)-1)*u-k/2 ≤ max (-k/2) (-7/100) := by
  by_cases s : 0 ≤ 2.01*(t+2*l)-1
  · have := Rat.mul_le_mul_of_nonneg_left hi s
    grind
  · have := Rat.mul_nonneg lo (show 0 ≤ 1-2.01*(t+2*l) by grind)
    grind

end SubFifthPowerSaving1Plus1
