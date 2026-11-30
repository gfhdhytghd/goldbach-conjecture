import Std

namespace Sub325SignedMellinShort1Plus1

/-- Labelled choices, including separate occurrences of the same exponent. -/
def sums : List Rat → List Rat
  | [] => [0]
  | x :: xs => let tail := sums xs; tail ++ tail.map (x + ·)

theorem zero_mem_sums (xs : List Rat) : 0 ∈ sums xs := by
  induction xs with
  | nil => simp [sums]
  | cons x xs ih => exact List.mem_append_left _ ih

theorem sums_append (xs ys : List Rat) (v : Rat) :
    v ∈ sums (xs ++ ys) ↔ ∃ a ∈ sums xs, ∃ b ∈ sums ys, a+b=v := by
  induction xs generalizing v with
  | nil => simp [sums, Rat.zero_add]
  | cons x xs ih =>
    simp only [List.cons_append, sums, List.mem_append, List.mem_map, ih]
    constructor
    · rintro (⟨a, ha, b, hb, he⟩ | ⟨z, ⟨a, ha, b, hb, he⟩, hx⟩)
      · exact ⟨a, Or.inl ha, b, hb, he⟩
      · exact ⟨x+a, Or.inr ⟨a,ha,rfl⟩, b, hb, by grind⟩
    · rintro ⟨a, (ha | ⟨a',ha',rfl⟩), b, hb, he⟩
      · exact Or.inl ⟨a,ha,b,hb,he⟩
      · exact Or.inr ⟨a'+b,⟨a',ha',b,hb,rfl⟩,by grind⟩

theorem sums_range (xs : List Rat) (hn : ∀ x ∈ xs, 0 ≤ x) {a : Rat}
    (ha : a ∈ sums xs) : 0 ≤ a ∧ a ≤ xs.sum := by
  induction xs generalizing a with
  | nil => simp [sums] at ha; simp [ha]
  | cons x xs ih =>
    have hx := hn x (by simp)
    have ht := fun z hz => hn z (List.mem_cons_of_mem x hz)
    simp only [sums,List.mem_append,List.mem_map] at ha
    simp only [List.sum_cons]
    rcases ha with h | ⟨b,h,rfl⟩
    · have := ih ht h; grind
    · have := ih ht h; grind

private theorem crossing (xs : List Rat) {a β : Rat} (start : a < 1-β)
    (finish : 1-β ≤ a+xs.sum) (step : ∀ x ∈ xs, x ≤ 2*β-1) :
    ∃ t ∈ sums xs, 1-β ≤ a+t ∧ a+t ≤ β := by
  induction xs generalizing a with
  | nil => simp only [List.sum_nil] at finish; grind
  | cons x xs ih =>
    have hx := step x (by simp)
    by_cases hit : 1-β ≤ a+x
    · exact ⟨x,List.mem_append_right _ (List.mem_map.mpr ⟨0,zero_mem_sums xs,by grind⟩),
        hit, by grind⟩
    · have enough : 1-β ≤ (a+x)+xs.sum := by simp only [List.sum_cons] at finish; grind
      obtain ⟨t, ht, hlo, hhi⟩ := ih (a := a+x) (by grind) enough
        (fun z hz => step z (List.mem_cons_of_mem _ hz))
      exact ⟨x+t,List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩),by grind,by grind⟩

def Avoids (β s : Rat) (large : List Rat) : Prop :=
  ∀ a ∈ sums large, a+s < 1-β ∨ β < a

/-- Exact reduction of every small factor, including arbitrarily many Möbius
positions. The mass s survives the projection. -/
theorem no_split_iff (large small : List Rat) {β : Rat}
    (hn : ∀ x ∈ small, 0 ≤ x) (step : ∀ x ∈ small, x ≤ 2*β-1) :
    (¬ ∃ z ∈ sums (large++small), 1-β ≤ z ∧ z ≤ β) ↔ Avoids β small.sum large := by
  constructor
  · intro no a ha
    by_cases high : β < a
    · exact Or.inr high
    apply Or.inl
    apply Classical.byContradiction
    intro enough
    by_cases low : a < 1-β
    · obtain ⟨t,ht,hl,hh⟩ := crossing small low (by grind) step
      exact no ⟨a+t,(sums_append _ _ _).mpr ⟨a,ha,t,ht,rfl⟩,hl,hh⟩
    · exact no ⟨a,(sums_append _ _ _).mpr ⟨a,ha,0,zero_mem_sums _,by grind⟩,by grind,by grind⟩
  · rintro av ⟨z,hz,lo,hi⟩
    obtain ⟨a,ha,t,ht,rfl⟩ := (sums_append _ _ _).mp hz
    have := sums_range small hn ht
    rcases av a ha with h | h <;> grind

theorem mobius_small {m β : Rat} (cap : m ≤ 1/6) (lo : 7/12 ≤ β) :
    m ≤ 2*β-1 := by grind

private theorem total_nonneg (xs : List Rat) (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum :=
  (sums_range xs h (zero_mem_sums xs)).2

theorem at_most_five (xs : List Rat) {β : Rat} (lo : 7/12 ≤ β)
    (big : ∀ x ∈ xs, 2*β-1 < x) (cap : xs.sum ≤ 1) : xs.length ≤ 5 := by
  apply Classical.byContradiction
  intro long
  match xs with
  | a::b::c::d::e::f::rest =>
    have tail : 0 ≤ rest.sum := total_nonneg rest (by
      intro x hx
      have hx' : x ∈ a::b::c::d::e::f::rest := by simp [hx]
      have := big x hx'; grind)
    have aa := big a (by simp)
    have bb := big b (by simp)
    have cc := big c (by simp)
    have dd := big d (by simp)
    have ee := big e (by simp)
    have ff := big f (by simp)
    simp only [List.sum_cons] at cap
    grind
  | [] | [_] | [_,_] | [_,_,_] | [_,_,_,_] | [_,_,_,_,_] => simp at long

theorem at_least_three (xs : List Rat) {s β : Rat} 
    (norm : xs.sum+s=1) (single : ∀ x ∈ xs, x < 1-β)
    (lo : 7/12 ≤ β) (av : Avoids β s xs) : 3 ≤ xs.length := by
  match xs with
  | [] => have := av 0 (by decide +kernel); simp at norm; grind
  | [a] =>
    have := av a (by simp [sums, Rat.add_zero])
    have := single a (by simp)
    simp at norm; grind
  | [a,b] =>
    have := av a (by simp [sums, Rat.add_zero])
    have := single a (by simp)
    have := single b (by simp)
    simp at norm; grind
  | _::_::_::_ => simp

-- Explicit descriptions of the three possible residual cells.
theorem three_cell {a b c s β : Rat} (_hb : 7/12 ≤ β) (ord : c ≤ b ∧ b ≤ a)
    (_positive : 0 ≤ c ∧ 0 ≤ s) (norm : a+b+c+s=1) (small : a < 1-β) :
    Avoids β s [a,b,c] ↔ a+s < 1-β := by
  constructor
  · intro h; have := h a (by simp [sums, Rat.add_zero]); grind
  · intro h z hz
    simp [sums, Rat.add_zero] at hz
    repeat' rcases hz with hz | hz
    all_goals grind

theorem four_cell {a b c d s β : Rat} (hb : 7/12 ≤ β)
    (ord : d ≤ c ∧ c ≤ b ∧ b ≤ a) (pl : 2*β-1 < d) (ps : 0 ≤ s)
    (norm : a+b+c+d+s=1) (small : a < 1-β) :
    Avoids β s [a,b,c,d] ↔ a+s < 1-β ∧ β < a+d := by
  constructor
  · intro h
    have hs := h a (by simp [sums, Rat.add_zero])
    have hp := h (a+d) (by simp [sums, Rat.add_zero])
    grind
  · rintro ⟨h₁,h₂⟩ z hz
    simp [sums, Rat.add_zero] at hz
    repeat' rcases hz with hz | hz
    all_goals grind

theorem five_cell {a b c d e s β : Rat} (hb : 7/12 ≤ β)
    (ord : e ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a) (pl : 2*β-1 < e) (ps : 0 ≤ s)
    (norm : a+b+c+d+e+s=1) :
    Avoids β s [a,b,c,d,e] ↔ a+b+s < 1-β := by
  constructor
  · intro h; have := h (a+b) (by simp [sums, Rat.add_zero]); grind
  · intro h z hz
    simp [sums, Rat.add_zero] at hz
    repeat' rcases hz with hz | hz
    all_goals grind

theorem residual_three_mass {a b c s β : Rat} (ord : c ≤ b ∧ b ≤ a)
    (norm : a+b+c+s=1) (low : a+s < 1-β) :
    s < 1-3*β/2 ∧ c+s ≤ (1+2*s)/3 := by grind

theorem residual_four_mass {a b c d s β : Rat} (ord : d ≤ c ∧ c ≤ b)
    (norm : a+b+c+d+s=1) (low : a+s < 1-β) (high : β < a+d) :
    s < 1-5*β/3 := by grind

theorem residual_five_mass {a b c d e s β : Rat}
    (ord : e ≤ d ∧ d ≤ c ∧ c ≤ b ∧ b ≤ a)
    (norm : a+b+c+d+e+s=1) (low : a+b+s < 1-β) :
    s < 1-5*β/3 := by grind

theorem mixed_three {y : Rat} (_lo : 7/12 ≤ y) (hi : y ≤ 3/5) :
    (∀ z ∈ sums [3/10,3/10,3/10,1/10], ¬ (1-y < z ∧ z < y)) ∧
    y-1+3/10 < 0 ∧ (3*y-1)/2 ≤ 2/5 := by
  have hh : (sums [3/10,3/10,3/10,1/10]).all
      (fun z => decide (z ≤ 2/5 ∨ 3/5 ≤ z)) := by decide +kernel
  refine ⟨?_, by grind, by grind⟩
  intro z hz
  have := of_decide_eq_true (List.all_eq_true.mp hh z hz)
  grind

end Sub325SignedMellinShort1Plus1
