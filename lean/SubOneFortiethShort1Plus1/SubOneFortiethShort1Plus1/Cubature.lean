import Init

namespace SubOneFortiethShort1Plus1.Cubature

abbrev Cell := Nat × Nat

def cells : List Cell := (List.range' 24 17).flatMap fun j =>
  (List.range' j (min 60 (120-2*j) + 1 - j)).map fun i => (i,j)

theorem mem_cells {i j : Nat} : (i,j) ∈ cells ↔
    24 ≤ j ∧ j ≤ i ∧ i ≤ 60 ∧ i+2*j ≤ 120 := by
  simp only [cells, List.mem_flatMap, List.mem_map, List.mem_range'_1, Prod.mk.injEq]
  constructor
  · rintro ⟨l, hl, k, hk, rfl, rfl⟩; omega
  · rintro ⟨_, _, _, _⟩; exact ⟨j, by omega, i, by omega, rfl, rfl⟩

theorem coverage {a b d : Nat} (hd : 0 < d) (hz : d ≤ 5*b)
    (hord : b ≤ a) (half : 2*a ≤ d) (hq : a+2*b ≤ d) :
    (120*a/d, 120*b/d) ∈ cells := by
  apply mem_cells.mpr
  have ha := Nat.mul_div_le (120*a) d
  have hb := Nat.mul_div_le (120*b) d
  refine ⟨(Nat.le_div_iff_mul_le hd).2 (by omega), Nat.div_le_div_right (by omega), ?_, ?_⟩
  · apply Nat.le_of_mul_le_mul_left (b := 60) (a := 120*a/d) (c := d) _ hd
    omega
  · apply Nat.le_of_mul_le_mul_left (b := 120) (a := 120*a/d+2*(120*b/d)) (c := d) _ hd
    simp only [Nat.mul_add, Nat.mul_left_comm d 2]
    omega

def extra (v : Cell) := 120-v.1-3*v.2
def numerator (v : Cell) := 10000000*120*(v.2+extra v)
def denominator (v : Cell) := v.1*v.2*v.2*(118-v.1-v.2)
def units (v : Cell) := numerator v / denominator v + 1

theorem certificate :
    cells.length = 383 ∧ (cells.map units).sum = 9180223 ∧
    cells.all (fun v => decide (0 < denominator v ∧ numerator v ≤ units v * denominator v)) = true := by
  decide +kernel

private theorem prod_le {a b A B : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : a ≤ A) (g : b ≤ B) : a*b ≤ A*B :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hb)
    (Rat.mul_le_mul_of_nonneg_left g (Rat.le_trans ha h))

/-- Mesh coordinates are 120 times the length exponents. E is the
nonnegative part of 120-A-3B. The bound is stated without division. -/
theorem cell_envelope {A B C i j k E e : Rat}
    (hi : 0 ≤ i) (hj : 0 ≤ j) (hk : 0 ≤ k)
    (ha : i ≤ A) (hb : j ≤ B) (hc : k ≤ C) (hE : 0 ≤ E) (he : E ≤ e) :
    i*j*j*k*(B+E) ≤ A*B*B*C*(j+e) := by
  have hABC := prod_le (Rat.mul_nonneg hi hj) hk (prod_le hi hj ha hb) hc
  have hjE := prod_le hj hE hb he
  have hplus : j*(B+E) ≤ B*(j+e) := by grind
  have aux := prod_le (Rat.mul_nonneg (Rat.mul_nonneg hi hj) hk)
    (Rat.mul_nonneg hj (by grind)) hABC hplus
  grind

theorem mesh_factors {A B C i j : Rat}
    (ha : i ≤ A ∧ A ≤ i+1) (hb : j ≤ B ∧ B ≤ j+1)
    (hc : A+B+C = 120) :
    118-i-j ≤ C ∧ max 0 (120-A-3*B) ≤ max 0 (120-i-3*j) := by
  grind

/-- Principal comparison constants (normalized to unit prime mass). -/
theorem principal_margins {debit credit : Rat} (hd : debit ≤ 9180223/10000000)
    (hc : 500/15529659 ≤ credit) :
    819777/10000000 ≤ 1-debit ∧
    819777/10000000 + 1/32000 < 1-debit+credit := by grind

theorem comparison_transfer {reference discrepancy observed : Rat}
    (hr : 819777/10000000 ≤ reference) (he : discrepancy ≤ 1/25)
    (hw : reference-discrepancy ≤ observed) : 1/25 < observed := by grind

end SubOneFortiethShort1Plus1.Cubature
