import Sub055AlmostAllShort1Plus1.Polytope

namespace Sub055AlmostAllShort1Plus1.Polytope

private theorem low_pos (c : Cell) : 0 < product (low c) := by
  apply Rat.mul_pos
  · apply Rat.mul_pos
    · apply Rat.mul_pos
      · apply Rat.mul_pos <;> simp [low] <;> grind
      · simp [low]; grind
    · simp [low]; grind
  · simp [low]; grind

private theorem numerator_nonneg (c : Cell) : 0 ≤ (ticks:Rat)*volume c*6000^5 := by
  simp [volume,ticks]; grind

private theorem reciprocal_bound {x y z : Rat} (hx : 0 ≤ x) (hz : 0 < z) (h : z ≤ y) :
    x/y ≤ x/z := by
  have hy : 0 < y := by grind
  have n : 0 ≤ x/y := Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr hy))
  have hmul := Rat.mul_le_mul_of_nonneg_left h n
  apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hy)] at hmul
  simpa [Rat.div_mul_cancel (Rat.ne_of_gt hz)] using hmul

theorem local_charge {c : Cell} {v : V} (h : chamber v) (inside : inBox v c) :
    scaledMass c (profile v) ≤ (ceilingCharge c : Rat) := by
  have hden := (denominator_bounds h inside).1
  have hm := reciprocal_bound (numerator_nonneg c) (low_pos c) hden
  have hc := Rat.le_ceil (x:=scaledMass c (low c))
  apply Rat.le_trans hm
  unfold ceilingCharge
  exact Rat.le_trans hc (Rat.intCast_le_intCast.mpr (Int.self_le_toNat _))

private theorem sum_cap {xs : List Cell} {f : Cell → Rat} {g : Cell → Nat}
    (h : ∀ c ∈ xs, f c ≤ (g c : Rat)) :
    (xs.map f).sum ≤ ((xs.map g).sum:Rat) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    simp; grind

/-- Applies to every selection of one rational tag in each ordered polytope. -/
theorem tagged_density (tag : Cell → V)
    (h : ∀ c ∈ cells 10, chamber (tag c) ∧ inBox (tag c) c) :
    (1999/2000 : Rat) <
      1-4*((cells 10).map (fun c => scaledMass c (profile (tag c)))).sum/(ticks:Rat) := by
  have bound := sum_cap (xs:=cells 10) (f:=fun c => scaledMass c (profile (tag c))) fun c hc =>
    local_charge (h c hc).1 (h c hc).2
  have cert := certified_density
  unfold ticks at *
  grind

theorem local_floor {c : Cell} {v : V} (h : chamber v) (inside : inBox v c) :
    (floorCharge c : Rat) ≤ scaledMass c (profile v) := by
  obtain ⟨lo,hi⟩ := denominator_bounds h inside
  have pos : 0 < product (profile v) := by have := low_pos c; grind only
  have highPos : 0 < product (high c) := by grind only
  have nonneg : 0 ≤ scaledMass c (high c) :=
    Rat.mul_nonneg (numerator_nonneg c) (Rat.le_of_lt (Rat.inv_pos.mpr highPos))
  have floorPos : 0 ≤ (scaledMass c (high c)).floor := Rat.le_floor_iff.mpr nonneg
  have floorBound := Rat.floor_le (scaledMass c (high c))
  unfold floorCharge
  rw [← Rat.intCast_natCast, Int.toNat_of_nonneg floorPos]
  exact Rat.le_trans floorBound (reciprocal_bound (numerator_nonneg c) pos hi)

private theorem sum_floor {xs : List Cell} {f : Cell → Rat} {g : Cell → Nat}
    (h : ∀ c ∈ xs, (g c : Rat) ≤ f c) :
    ((xs.map g).sum:Rat) ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    simp; grind

/-- Both rational endpoints hold simultaneously for all tagged sums. -/
theorem tagged_enclosure (tag : Cell → V)
    (h : ∀ c ∈ cells 10, chamber (tag c) ∧ inBox (tag c) c) :
    let integralTicks := ((cells 10).map (fun c => scaledMass c (profile (tag c)))).sum
    103616460381 ≤ integralTicks ∧ integralTicks ≤ 117406484452 := by
  have lo := sum_floor (xs:=cells 10) (f:=fun c => scaledMass c (profile (tag c))) fun c hc =>
    local_floor (h c hc).1 (h c hc).2
  have hi := sum_cap (xs:=cells 10) (f:=fun c => scaledMass c (profile (tag c))) fun c hc =>
    local_charge (h c hc).1 (h c hc).2
  rw [ledger.2.2.1] at lo
  rw [ledger.2.2.2] at hi
  exact ⟨lo,hi⟩

/-- Numerators at alpha = 1999/10000, now in units of 1/1200000.
The affine contraction is centered at 1/5 with ratio 1/200. -/
def contracted (p : P) : P :=
  ⟨238800+p.a,238800+p.b,238800+p.c,238800+p.d,238800+p.e⟩

def vectorTicks : Nat := 10^25

def vectorNumerator (c : Cell) : Rat := (vectorTicks:Rat)*volume c/200^4*1200000^5
def vectorMass (c : Cell) (p : P) : Rat := vectorNumerator c / product (contracted p)
def vectorLow (c : Cell) : Nat := (vectorMass c (high c)).floor.toNat
def vectorHigh (c : Cell) : Nat := (vectorMass c (low c)).ceil.toNat

private theorem contracted_mono {p q : P} (h : below p q) : below (contracted p) (contracted q) := by
  simp [below,contracted] at *; grind only

theorem vector_local {c : Cell} {v : V} (h : chamber v) (hc : inBox v c) :
    (vectorLow c : Rat) ≤ vectorMass c (profile v) ∧ vectorMass c (profile v) ≤ (vectorHigh c : Rat) := by
  obtain ⟨lo,hi⟩ := bounds h hc
  have adm := profile_admissible h
  have lower := product_mono (contracted_mono lo) (by simp [contracted,low]; grind)
  have upper := product_mono (contracted_mono hi) (by simp [admissible,contracted] at *; grind)
  have lp : 0 < product (contracted (low c)) := by
    apply Rat.mul_pos
    · apply Rat.mul_pos
      · apply Rat.mul_pos
        · apply Rat.mul_pos <;> simp [contracted,low] <;> grind
        · simp [contracted,low]; grind
      · simp [contracted,low]; grind
    · simp [contracted,low]; grind
  have pp : 0 < product (contracted (profile v)) := by grind only
  have hp : 0 < product (contracted (high c)) := by grind only
  have nn : 0 ≤ vectorNumerator c := by simp [vectorNumerator,vectorTicks,volume]; grind
  have hm : 0 ≤ vectorMass c (high c) := Rat.mul_nonneg nn (Rat.le_of_lt (Rat.inv_pos.mpr hp))
  have fp : 0 ≤ (vectorMass c (high c)).floor := Rat.le_floor_iff.mpr hm
  constructor
  · unfold vectorLow
    rw [← Rat.intCast_natCast,Int.toNat_of_nonneg fp]
    exact Rat.le_trans (Rat.floor_le _) (reciprocal_bound nn pp upper)
  · exact Rat.le_trans (reciprocal_bound nn lp lower) (Rat.le_trans (Rat.le_ceil (x:=_))
      (Rat.intCast_le_intCast.mpr (Int.self_le_toNat _)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem vector_ledger :
    ((cells 10).map vectorLow).sum = 677951184969 ∧
    ((cells 10).map vectorHigh).sum = 678385736404 := by decide +kernel

/-- The weighted loss budget for the actual fixed cutoff used in the vector theorem. -/
theorem fixed_vector_budget (tag : Cell → V)
    (h : ∀ c ∈ cells 10, chamber (tag c) ∧ inBox (tag c) c) :
    let s := ((cells 10).map (fun c => vectorMass c (profile (tag c)))).sum
    677951184969 ≤ s ∧ s ≤ 678385736404 ∧ 400*4*s/(vectorTicks:Rat) < 1/10^9 := by
  have lo := sum_floor (xs:=cells 10) (f:=fun c => vectorMass c (profile (tag c))) fun c hc =>
    (vector_local (h c hc).1 (h c hc).2).1
  have hi := sum_cap (xs:=cells 10) (f:=fun c => vectorMass c (profile (tag c))) fun c hc =>
    (vector_local (h c hc).1 (h c hc).2).2
  rw [vector_ledger.1] at lo
  rw [vector_ledger.2] at hi
  refine ⟨lo,hi,?_⟩
  dsimp [vectorTicks]
  grind only

end Sub055AlmostAllShort1Plus1.Polytope
