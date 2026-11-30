import SubSevenTenthsEffective1Plus1.Detectors

namespace SubSevenTenthsEffective1Plus1.Detectors

/-- Meaning of the integer endpoints used by the row checker. -/
def I.encloses (a : I) (x : Rat) : Prop :=
  (a.lo : Rat) ≤ (unit : Rat)*x ∧ (unit : Rat)*x ≤ (a.hi : Rat)

theorem rounded_bounds (p d : Int) (hd : 0 < d) :
    p/d*d ≤ p ∧ p ≤ ceilDiv p d*d := by
  have nonzero : d ≠ 0 := by omega
  have lower := Int.ediv_mul_le p nonzero
  have upper := Int.ediv_mul_le (-p) nonzero
  exact ⟨lower, by simp only [ceilDiv,Int.neg_mul]; omega⟩

theorem fixed_rat_encloses (p d : Int) (hd : 0 < d) :
    (rat p d).encloses ((p : Rat)/(d : Rat)) := by
  obtain ⟨low,high⟩ := rounded_bounds (p*unit) d hd
  have l := Rat.intCast_le_intCast.mpr low
  have h := Rat.intCast_le_intCast.mpr high
  simp only [Rat.intCast_mul] at l h
  have dp := Rat.intCast_pos.mpr hd
  have cancel := Rat.mul_inv_cancel (d : Rat) (by grind only)
  constructor
  · apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp
    dsimp [rat]; grind only
  · apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right dp).mp
    dsimp [rat]; grind only

theorem fixed_add_encloses {a b : I} {x y : Rat} (hx : a.encloses x) (hy : b.encloses y) :
    (add a b).encloses (x+y) := by
  simp only [add,I.encloses,Rat.intCast_add] at *
  grind only

theorem fixed_sub_encloses {a b : I} {x y : Rat} (hx : a.encloses x) (hy : b.encloses y) :
    (sub a b).encloses (x-y) := by
  simp only [sub,I.encloses,Rat.intCast_sub] at *
  grind only

theorem fixed_int_encloses (n : Int) : (int n).encloses (n : Rat) := by
  simp only [int,I.encloses,Rat.intCast_mul]
  grind only

theorem fixed_scale_encloses {a : I} {x : Rat} (hx : a.encloses x) (n : Nat) :
    (scale a n).encloses (x*n) := by
  have positive : (0 : Rat) ≤ (n : Rat) := Rat.natCast_nonneg
  have l := Rat.mul_le_mul_of_nonneg_right hx.1 positive
  have h := Rat.mul_le_mul_of_nonneg_right hx.2 positive
  simp only [scale,I.encloses,Rat.intCast_mul,Rat.intCast_natCast]
  grind only

theorem fixed_divideBy_encloses {a : I} {x : Rat} (hx : a.encloses x) {n : Nat} (hn : 0<n) :
    (divideBy a n).encloses (x/n) := by
  have ni : 0 < (n : Int) := by omega
  have nr : 0 < (n : Rat) := Rat.intCast_pos.mpr ni
  have l := Rat.intCast_le_intCast.mpr (rounded_bounds a.lo n ni).1
  have h := Rat.intCast_le_intCast.mpr (rounded_bounds a.hi n ni).2
  simp only [Rat.intCast_mul,Rat.intCast_natCast] at l h
  have cancel := Rat.mul_inv_cancel (n : Rat) (by grind only)
  have recover : (unit : Rat)*(x/(n : Rat))*n = (unit : Rat)*x := by grind only
  constructor
  · apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right nr).mp
    rw [recover]
    exact Std.le_trans l hx.1
  · apply (Lean.Grind.Field.IsOrdered.mul_le_mul_iff_of_pos_right nr).mp
    rw [recover]
    exact Std.le_trans hx.2 h

private theorem product_between {l x h k lower upper : Rat} (xl : l ≤ x) (xh : x ≤ h)
    (left : lower ≤ l*k ∧ l*k ≤ upper) (right : lower ≤ h*k ∧ h*k ≤ upper) :
    lower ≤ x*k ∧ x*k ≤ upper := by
  by_cases pos : 0 ≤ k
  · have hl := Rat.mul_le_mul_of_nonneg_right xl pos
    have hh := Rat.mul_le_mul_of_nonneg_right xh pos
    grind only
  · have hl := Rat.mul_le_mul_of_nonneg_right xl (show 0 ≤ -k by grind only)
    have hh := Rat.mul_le_mul_of_nonneg_right xh (show 0 ≤ -k by grind only)
    grind only

theorem fixed_mul_encloses {a b : I} {x y : Rat} (hx : a.encloses x) (hy : b.encloses y) :
    (mul a b).encloses (x*y) := by
  let lower := min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi))
  let upper := max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))
  have corner (h k : Int) (l : lower ≤ h*k) (u : h*k ≤ upper) :
      (lower : Rat) ≤ (h : Rat)*(k : Rat) ∧ (h : Rat)*(k : Rat) ≤ (upper : Rat) := by
    simpa only [Rat.intCast_mul] using
      And.intro (Rat.intCast_le_intCast.mpr l) (Rat.intCast_le_intCast.mpr u)
  have left := product_between hx.1 hx.2
    (corner a.lo b.lo (by dsimp [lower]; omega) (by dsimp [upper]; omega))
    (corner a.hi b.lo (by dsimp [lower]; omega) (by dsimp [upper]; omega))
  have right := product_between hx.1 hx.2
    (corner a.lo b.hi (by dsimp [lower]; omega) (by dsimp [upper]; omega))
    (corner a.hi b.hi (by dsimp [lower]; omega) (by dsimp [upper]; omega))
  rw [Rat.mul_comm ((unit : Rat)*x) _] at left right
  have interior := product_between hy.1 hy.2 left right
  have l := Rat.intCast_le_intCast.mpr (rounded_bounds lower unit (by decide)).1
  have h := Rat.intCast_le_intCast.mpr (rounded_bounds upper unit (by decide)).2
  simp only [Rat.intCast_mul] at l h
  change ((lower/unit : Int) : Rat) ≤ (unit : Rat)*(x*y) ∧
    (unit : Rat)*(x*y) ≤ ((ceilDiv upper unit : Int) : Rat)
  grind only

theorem fixed_inv_encloses {a : I} {x : Rat} (hx : a.encloses x) (pos : 0 < a.lo) :
    (inv a).encloses (1/x) := by
  have lp := Rat.intCast_pos.mpr pos
  obtain ⟨xl,xh⟩ := hx
  have xp : 0 < x := by grind only
  have hp : 0 < (a.hi : Rat) := by grind only
  have cancel₁ := Rat.mul_inv_cancel (a.lo : Rat) (by grind only)
  have cancel₂ := Rat.mul_inv_cancel (a.hi : Rat) (by grind only)
  have cancel₃ := Rat.mul_inv_cancel x (by grind only)
  have l := Rat.mul_le_mul_of_nonneg_right xh (Std.le_of_lt (Rat.inv_pos.mpr hp))
  have l' := Rat.mul_le_mul_of_nonneg_right l (Std.le_of_lt (Rat.inv_pos.mpr xp))
  have h := Rat.mul_le_mul_of_nonneg_right xl (Std.le_of_lt (Rat.inv_pos.mpr lp))
  have h' := Rat.mul_le_mul_of_nonneg_right h (Std.le_of_lt (Rat.inv_pos.mpr xp))
  have denL := (fixed_rat_encloses unit a.hi (Rat.intCast_pos.mp hp)).1
  have denH := (fixed_rat_encloses unit a.lo pos).2
  have low : (unit : Rat)/(a.hi : Rat) ≤ 1/x := by
    calc
      _ = (unit*x*(a.hi : Rat)⁻¹)*x⁻¹ := by grind only
      _ ≤ _ := l'
      _ = 1/x := by grind only
  have high : 1/x ≤ (unit : Rat)/(a.lo : Rat) := by
    calc
      _ = ((a.lo : Rat)*(a.lo : Rat)⁻¹)*x⁻¹ := by grind only
      _ ≤ _ := h'
      _ = (unit : Rat)/(a.lo : Rat) := by grind only
  have gridpos : 0 ≤ (unit : Rat) := by decide
  exact ⟨Std.le_trans denL (Rat.mul_le_mul_of_nonneg_left low gridpos),
    Std.le_trans (Rat.mul_le_mul_of_nonneg_left high gridpos) denH⟩

theorem fixed_div_encloses {a b : I} {x y : Rat} (hx : a.encloses x) (hy : b.encloses y)
    (pos : 0 < b.lo) : (div a b).encloses (x/y) := by
  simpa only [div,Rat.div_def,Rat.one_mul] using fixed_mul_encloses hx (fixed_inv_encloses hy pos)

/-- A successful square-root witness dominates every root of
an enclosed argument. The conclusion uses the same scale as a price. -/
theorem fixed_root_bound {a : I} {r : Nat} {y : Rat} (valid : (upperRoot a r).ok = true)
    (enclosed : a.encloses (y^2)) :
    y ≤ (r : Rat)/(unit : Rat) := by
  simp only [upperRoot,Bool.and_eq_true,decide_eq_true_eq] at valid
  have square := valid.2.2
  have cap := Rat.intCast_le_intCast.mpr square
  simp only [Rat.intCast_mul,Rat.intCast_natCast] at cap
  have rh := enclosed.2
  have rp : (0 : Rat) ≤ (r : Rat) := Rat.natCast_nonneg
  by_cases bound : y ≤ (r : Rat)/(unit : Rat)
  · exact bound
  · have difference : 0 < (unit : Rat)*y-r := by grind only
    have sum : 0 < (unit : Rat)*y+r := by grind only
    have contradiction := Rat.mul_pos difference sum
    grind only

end SubSevenTenthsEffective1Plus1.Detectors
