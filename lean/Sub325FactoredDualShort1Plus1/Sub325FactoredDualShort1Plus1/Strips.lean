import Sub325FactoredDualShort1Plus1.Schedule

namespace Sub325FactoredDualShort1Plus1

/-- The comparison of the two fixed-modulus bases, in logarithmic units. -/
theorem cgl_base_ratio (c t : Rat) :
    7*c/3+2*t-(30/13)*(c+t)=(c-12*t)/39 := by grind

private theorem middle_bound {a s u : Rat} (pa : 0 ≤ a)
    (height : s ≤ 13/30-a) (level : 1/5 ≤ u) :
    ((30/13)*s-1)*u ≤ -(6/13)*a := by
  have slope : (30/13)*s-1 ≤ -(30/13)*a := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right slope (show 0 ≤ u by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left level (show 0 ≤ (30/13)*a by grind)
  grind

/-- The overhead 3w includes the modulus sum, the epsilon loss and logs. -/
theorem central_middle {a w c t u : Rat} (pa : 0 ≤ a) (cap : a ≤ 1/100)
    (sw : w ≤ a/1000000000000) (cq : c ≤ w)
    (lo : 13/30-a ≤ t) (hi : t ≤ 13/30-a+2*w) (level : 1/5 ≤ u) :
    c ≤ 12*t ∧
    (7*c/3+2*t-1)*u+3*w ≤ -a/3 ∧ ((30/13)*(t+c)-1)*u+3*w ≤ -a/3 := by
  have cmp : c ≤ 12*t := by grind
  have bases := cgl_base_ratio c t
  have order := Rat.mul_le_mul_of_nonneg_right
    (show 7*c/3+2*t-1 ≤ (30/13)*(t+c)-1 by grind) (show 0 ≤ u by grind)
  have sm : 0 ≤ a-3*w := by grind
  have gain := middle_bound (a := a-3*w) (s := t+c) sm (by grind) level
  exact ⟨cmp,by grind,by grind⟩

/-- With the conductor and cutoff losses removed the maximum is attained at
u=1/5 and k=0 throughout the a-scaled low interval. -/
theorem low_middle_max {a k u : Rat} (pa : 0 ≤ a)
    (low : k ≤ a/2) (level : 1/5 ≤ u) :
    ((30/13)*(13/30-a+k)-1)*u-k/2 ≤ -(6/13)*a-k/26 := by
  have bound := middle_bound (a := a-k) (s := 13/30-a+k) (by grind) (by grind) level
  grind

theorem low_middle {a l c t k u : Rat} (pa : 0 ≤ a) (cap : a ≤ 1/100)
    (sl : l ≤ a/1000000000000) (cq : c ≤ l)
    (pk : 0 ≤ k) (low : k ≤ a/2) (lo : 13/30-a+k ≤ t)
    (hi : t ≤ 13/30-a+k+l) (level : 1/5 ≤ u) :
    (7*c/3+2*t-1)*u-k/2+3*l ≤ -a/3 ∧
    ((30/13)*(t+c)-1)*u-k/2+3*l ≤ -a/3 := by
  have cmp : c ≤ 12*t := by grind
  have bases := cgl_base_ratio c t
  have order := Rat.mul_le_mul_of_nonneg_right
    (show 7*c/3+2*t-1 ≤ (30/13)*(t+c)-1 by grind) (show 0 ≤ u by grind)
  have gain := middle_bound (a := a-k-2*l) (s := t+c) (by grind) (by grind) level
  constructor <;> grind

theorem low_outer {a k l u : Rat} (pa : 0 ≤ a)
    (sl : l ≤ a/1000000000000) (low : k ≤ a/2) :
    ((0 ≤ u) → ((201/100)*(13/30-a+k+2*l)-1)*u-k/2 ≤ -k/2) ∧
    (1/2 ≤ u → 13/30-a+k+2*l-u-k/2 ≤ -1/15) := by
  constructor
  · intro pu
    have h := Rat.mul_le_mul_of_nonneg_right
      (show (201/100)*(13/30-a+k+2*l)-1 ≤ 0 by grind) pu
    grind
  · intro hu
    grind

theorem short_bulk_slopes {a l k : Rat} (pa : 0 ≤ a)
    (sl : l ≤ a/1000000000000) (top : k ≤ 34/75+8*l) :
    (201/100)*(k+2*l) ≤ 2*(17/30+a)-1/25 ∧
    (5/2)*(k+2*l) ≤ 2*(17/30+a)-a ∧ k+2*l ≤ 17/30+a-1/25 := by grind

theorem fixed_split_obstruction (a k : Rat) :
    ((30/13)*(13/30-a+k)-1)*(1/2)-k/2=(17*k-30*a)/26 ∧
    ((30/13)*(13/30-a+k)-1)*(3/10)-k/2=(5*k-18*a)/26 := by grind

theorem crossover_and_large_offset {y : Rat} (hi : y ≤ 3/5) :
    (3 : Rat)/(1+3/10)=30/13 ∧ 1/10 ≤ 1-y+2/5-1/2-(2/5)/2 ∧
    (2/5 : Rat) < 34/75 := by refine ⟨by decide +kernel,by grind,by decide +kernel⟩

theorem detector_constants :
    (445/100 : Rat)*(217/500)/1000+2/10^12 < 1/500 ∧
    (201/100)*(217/500)/(1-6/10^9) < (7/8 : Rat) ∧
    (1-6/10^9)/(8*(217/500)) > (1/4 : Rat) ∧
    1-(101/100)*(7/8)-(1/10 : Rat) = 13/800 ∧
    1-(21/20)*(7/8)-(1/10 : Rat) < 0 := by decide +kernel

/-- Signed exponents in the explicit derivative test for cells that already
supply length, phase magnitude and a lower bound on j times the length exponent. -/
theorem high_derivative_budget {a length phase loss jLength : Rat}
    (pa : 0 ≤ a) (cap : a ≤ 1/100) (len : a/2 ≤ length)
    (lo : a/8 ≤ phase) (hi : phase ≤ 1) (variation : loss ≤ a/100)
    (degree : 2 ≤ jLength) :
    loss-length ≤ -a/3 ∧ phase+loss-jLength ≤ -9/10 ∧
    -phase+loss ≤ -a/10 := by grind

theorem stationary_remainder {a k J : Rat} (pa : 0 < a) (cap : a ≤ 1/100)
    (degree : 4 ≤ J*a) (high : a/2 ≤ k) :
    1+(1/2-J)*k ≤ -1/4 ∧ 1+(-1/2-J)*k ≤ -1/4 := by
  have jpos : 1 ≤ J := by
    apply Classical.byContradiction
    intro small
    have := Rat.mul_le_mul_of_nonneg_right (show J ≤ 1 by grind) (Rat.le_of_lt pa)
    grind
  have prod := Rat.mul_le_mul_of_nonneg_left high (show 0 ≤ J-1/2 by grind)
  have kp : 0 ≤ k := by grind
  constructor <;> grind

end Sub325FactoredDualShort1Plus1
