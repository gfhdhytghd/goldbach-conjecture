import BilinearParityBreak1Plus1.Geometry

/-! Rational hitting certificates for the coefficient-one criterion of Ford–Maynard.
The analytic theorem identifying this criterion with an asymptotic is external. -/
namespace BilinearParityBreak1Plus1.WindowPhase

def marks (n : Nat) : List Rat :=
  ((List.range (n/2)).map fun i => ((i+1 : Nat) : Rat) / n)

def folded (δ : Rat) (m : Nat) : List Rat :=
  (List.range m).filterMap fun i =>
    let t := ((i+1 : Nat) : Rat) * δ
    if t < 1 then some (min t (1-t)) else none

abbrev Hits (s : List Rat) (a b : Rat) : Prop := ∃ x ∈ s, a ≤ x ∧ x ≤ b

def Full (δ a b : Rat) : Prop :=
  let m := (1/δ).floor.toNat
  Hits (folded δ m) a b ∧ ∀ n, m < n → Hits (marks n) a b

private def colours (δ : Rat) (last : Nat) : List (List Rat) :=
  let m := (1/δ).floor.toNat
  folded δ m :: ((List.range (last-m)).map fun i => marks (m+1+i))

theorem lattice_hit {n : Nat} {a b : Rat} (hn : 0 < n) (ha : 0 < a)
    (hb : b ≤ 1/2) (width : 1 ≤ (b-a)*n) : Hits (marks n) a b := by
  let u := (a*n).ceil
  have positive := Rat.natCast_pos.mpr hn
  have hu : 0 < u := Rat.lt_ceil_iff.mpr (Rat.mul_pos ha positive)
  have cast : (u.toNat : Rat) = (u : Rat) := by
    rw [← Rat.intCast_natCast, Int.toNat_of_nonneg (Int.le_of_lt hu)]
  have low := (Rat.le_ceil (x := a*n))
  have high := (Rat.ceil_lt (x := a*n))
  change a*n ≤ (u : Rat) at low
  change (u : Rat) < a*n+1 at high
  have small : (2*u.toNat : Nat) ≤ n := by
    apply Rat.natCast_le_natCast.mp
    simp only [Rat.natCast_mul, Rat.natCast_ofNat, cast]
    have H := Rat.mul_le_mul_of_nonneg_right hb (Rat.le_of_lt positive)
    grind
  refine ⟨(u.toNat : Rat)/n, List.mem_map.mpr ⟨u.toNat-1, List.mem_range.mpr (by omega), ?_⟩, ?_, ?_⟩
  · have h : u.toNat-1+1 = u.toNat := by omega
    rw [h]
  · apply Rat.le_of_mul_le_mul_right _ positive
    rw [Rat.div_mul_cancel (Rat.ne_of_gt positive), cast]
    exact low
  · apply Rat.le_of_mul_le_mul_right _ positive
    rw [Rat.div_mul_cancel (Rat.ne_of_gt positive), cast]
    grind

private theorem hits_colours {δ a b : Rat} {last : Nat} (h : Full δ a b) :
    ∀ s ∈ colours δ last, Hits s a b := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | tail
  · exact h.1
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp tail
    exact h.2 _ (by omega)

private theorem full_of_check {δ a b : Rat} {last : Nat} (ha : 0 < a)
    (hb : b ≤ 1/2) (pos : 0 < b-a) (stop : 1 ≤ (b-a)*(last+1 : Nat))
    (h : ∀ s ∈ colours δ last, Hits s a b) : Full δ a b := by
  let m := (1/δ).floor.toNat
  refine ⟨h _ (List.mem_cons_self ..), fun n hn => ?_⟩
  by_cases before : n ≤ last
  · change m < n at hn
    apply h _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨n-(m+1), List.mem_range.mpr (by omega), ?_⟩))
    exact congrArg marks (by omega)
  · have step := Rat.natCast_le_natCast.mpr (show last+1 ≤ n by omega)
    exact lattice_hit (by omega) ha hb (Rat.le_trans stop
      (Rat.mul_le_mul_of_nonneg_left step (Rat.le_of_lt pos)))

/-- A shortest covering interval can start at its smallest enclosed mark. -/
private theorem width_of_barriers {cs : List (List Rat)} {a b w : Rat}
    {s₀ : List Rat} (nonempty : s₀ ∈ cs) (hit : ∀ s ∈ cs, Hits s a b)
    (block : ∀ t ∈ cs.flatten, ∃ s ∈ cs, ∀ x ∈ s, x < t ∨ t+w ≤ x) :
    w ≤ b-a := by
  let inside := cs.flatten.filter (fun x => decide (a ≤ x ∧ x ≤ b))
  have mem {x : Rat} {s : List Rat} (hs : s ∈ cs) (hx : x ∈ s) (bounds : a ≤ x ∧ x ≤ b) :
      x ∈ inside := List.mem_filter.mpr ⟨List.mem_flatten.mpr ⟨s,hs,hx⟩, decide_eq_true bounds⟩
  obtain ⟨x, hx, hax⟩ := hit _ nonempty
  cases hm : inside.min? with
  | none =>
    have e := List.min?_eq_none_iff.mp hm
    have h := mem nonempty hx hax
    simp [e] at h
  | some t =>
    have ⟨ht, least⟩ := List.min?_eq_some_iff.mp hm
    obtain ⟨allMarks, bounds⟩ := List.mem_filter.mp ht
    have within := of_decide_eq_true bounds
    obtain ⟨s, hs, gap⟩ := block t allMarks
    obtain ⟨y, hy, hyw⟩ := hit _ hs
    have first := least _ (mem hs hy hyw)
    have out := gap y hy
    grind

/-- Attainment and universal optimality for anchored and freely placed rational windows. -/
def Optimal (δ anchor a b : Rat) : Prop :=
  Full δ anchor (1/2) ∧ Full δ a b ∧
  (∀ l, Full δ l (1/2) → l ≤ anchor) ∧ (∀ l r, Full δ l r → b-a ≤ r-l)

private theorem optimal_of_checks {δ anchor a b : Rat} {last : Nat}
    (ranges : 0 < anchor ∧ anchor < 1/2 ∧ 0 < a ∧ a < b ∧ b ≤ 1/2)
    (stop : 1 ≤ (1/2-anchor)*(last+1 : Nat) ∧ 1 ≤ (b-a)*(last+1 : Nat))
    (covers : ∀ s ∈ colours δ last, Hits s anchor (1/2) ∧ Hits s a b)
    (barrier : ∃ s ∈ colours δ last, ∀ x ∈ s, x ≤ anchor)
    (gaps : ∀ t ∈ (colours δ last).flatten,
      ∃ s ∈ colours δ last, ∀ x ∈ s, x < t ∨ t+(b-a) ≤ x) :
    Optimal δ anchor a b := by
  refine ⟨full_of_check ranges.1 (Rat.le_refl) (by grind) stop.1 (fun s hs => (covers s hs).1),
    full_of_check ranges.2.2.1 ranges.2.2.2.2 (by grind) stop.2 (fun s hs => (covers s hs).2), ?_, ?_⟩
  · intro l h
    obtain ⟨s, hs, upper⟩ := barrier
    obtain ⟨x, hx, hl, _⟩ := hits_colours h s hs
    exact Rat.le_trans hl (upper x hx)
  · intro l r h
    exact width_of_barriers (List.mem_cons_self ..) (hits_colours h) gaps

theorem optimal_half : Optimal (1-1/2) (1/3) (1/3) (1/2) := by
  apply optimal_of_checks (last := 5) <;> decide +kernel

theorem optimal_four_sevenths : Optimal (1-4/7) (1/3) (1/3) (1/2) := by
  apply optimal_of_checks (last := 5) <;> decide +kernel

theorem optimal_three_fifths : Optimal (1-3/5) (1/3) (1/5) (1/3) := by
  apply optimal_of_checks (last := 7) <;> decide +kernel

theorem optimal_two_thirds : Optimal (1-2/3) (1/3) (1/5) (1/3) := by
  apply optimal_of_checks (last := 7) <;> decide +kernel

theorem optimal_three_quarters : Optimal (1-3/4) (2/5) (2/5) (1/2) := by
  apply optimal_of_checks (last := 9) <;> decide +kernel

theorem optimal_four_fifths : Optimal (1-4/5) (2/5) (1/9) (1/5) := by
  apply optimal_of_checks (last := 11) <;> decide +kernel

theorem optimal_nine_tenths : Optimal (1-9/10) (5/11) (5/11) (1/2) := by
  apply optimal_of_checks (last := 21) <;> decide +kernel

end BilinearParityBreak1Plus1.WindowPhase
