import Sub55CenteredGoldbach1Plus1.Levels

namespace Sub55CenteredGoldbach1Plus1.Levels

set_option maxHeartbeats 0 in
/-- Exact continuous strip; no discretization of lengths or cardinality.
Only the first powers of the outside factors and the square of the third
factor enter the six alternatives below. -/
theorem continuous_strip {m n l τ r a b c : Rat}
    (tl : 89/200 ≤ τ) (th : τ ≤ 451/1000) (total : m+n+l=1)
    (order : m≤n) (width : n-m≤7/50) (bottom : 9/50≤l) (top : l<1-5*τ/3)
    (positive : 0<r) (M : LevelBounds m τ r a) (N : LevelBounds n τ r b)
    (L : LevelBounds (2*l) τ r (2*c)) : r<a+b+c := by
  rcases M with ⟨mv,_,gm⟩
  rcases N with ⟨nv,nh,_⟩
  rcases L with ⟨lv,lh,_⟩
  rcases mv with h|h <;> rcases gm with j|j|j <;> rcases nv with k|k <;>
    rcases nh with q|q <;> rcases lv with u|u <;> rcases lh with v|v <;> grind

/-- The upper edge throughout the continuous strip admits the same witness for every
monomial. Here a counts copies of either outside factor. -/
theorem sharp_edge {τ : Rat} (time : 24/55≤τ) (a b : Nat) :
    LevelBounds ((a:Rat)*(5*τ/6)+(b:Rat)*(1-5*τ/3)) τ (2*τ/3)
      ((a:Rat)*(τ/4)+(b:Rat)*(τ/6)) := by
  by_cases many : 4≤3*a+2*b
  · have h := Rat.natCast_le_natCast.mpr many
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at h
    have hτ := Rat.mul_le_mul_of_nonneg_right h (show 0≤τ by grind)
    have long : 2*τ/3 ≤ 2*((a:Rat)*(τ/4)+(b:Rat)*(τ/6)) := by grind
    exact ⟨.inl long,.inl long,.inl long⟩
  · have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold LevelBounds <;> grind

theorem sharp_edge_totals (τ : Rat) :
    2*(5*τ/6)+(1-5*τ/3)=1 ∧ 2*(τ/4)+τ/6=2*τ/3 := by grind

/-- At the sub-0.55 endpoint the upper edge is attained by an
obstruction even if all monomials, with arbitrarily high powers, are used. -/
theorem sharp_sub_endpoint (a b : Nat) :
    LevelBounds ((a:Rat)*(901/2400)+(b:Rat)*(299/1200)) (901/2000) (901/3000)
      ((a:Rat)*(901/8000)+(b:Rat)*(901/12000)) := by
  by_cases many : 4≤3*a+2*b
  · have h := Rat.natCast_le_natCast.mpr many
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at h
    have long : (901/3000:Rat) ≤ 2*((a:Rat)*(901/8000)+(b:Rat)*(901/12000)) := by grind
    exact ⟨.inl long,.inl long,.inl long⟩
  · have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold LevelBounds <;> decide +kernel

theorem sharp_sub_data :
    (1-5*(901/2000)/3:Rat)=299/1200 ∧ 2*(901/2400:Rat)+299/1200=1 ∧
    2*(901/8000:Rat)+901/12000=901/3000 := by decide +kernel

end Sub55CenteredGoldbach1Plus1.Levels
