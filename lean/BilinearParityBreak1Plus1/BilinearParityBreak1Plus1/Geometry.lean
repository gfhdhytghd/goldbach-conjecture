import BilinearParityBreak1Plus1.Basic

namespace BilinearParityBreak1Plus1.Geometry

def mass : List Rat → Rat
  | [] => 0
  | x :: xs => x + mass xs

theorem mass_append (xs ys : List Rat) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs <;> simp [mass, *, Rat.add_assoc, Rat.zero_add]

/-- The two orientations of a proper split can both be tested by Type II. -/
def InWindow (a b x : Rat) := a ≤ x ∧ x ≤ b

def SplitHit (xs : List Rat) (a b : Rat) : Prop :=
  ∃ u v, xs = u ++ v ∧ u ≠ [] ∧ v ≠ [] ∧
    (InWindow a b (mass u) ∨ InWindow a b (mass v))

theorem crossing {xs : List Rat} {a δ : Rat} (ha : 0 < a)
    (total : a ≤ mass xs) (small : ∀ x ∈ xs, x < δ) :
    ∃ u v, xs = u ++ v ∧ a ≤ mass u ∧ mass u < a + δ := by
  induction xs generalizing a with
  | nil => simp [mass] at total; grind
  | cons x xs ih =>
    have hx := small x (by simp)
    simp only [mass] at total
    by_cases h : a ≤ x
    · exact ⟨[x], xs, rfl, by simpa [mass, Rat.add_zero], by simp [mass, Rat.add_zero]; grind⟩
    · obtain ⟨u,v,eq,lo,hi⟩ := ih (a := a-x) (by grind) (by grind)
          (fun y hy => small y (by simp [hy]))
      exact ⟨x::u, v, by simp [eq], by simp only [mass]; grind, by simp only [mass]; grind⟩

theorem hits_of_crossing {xs : List Rat} {a δ : Rat} (ha : 0 < a)
    (h : a+δ ≤ 1) (δpos : 0 < δ) (total : mass xs = 1) (small : ∀ x ∈ xs, x < δ) :
    SplitHit xs a (a+δ) := by
  obtain ⟨u,v,eq,lo,hi⟩ := crossing ha (by grind : a ≤ mass xs) small
  have uv := mass_append u v
  rw [← eq] at uv
  refine ⟨u,v,eq,?_,?_,Or.inl ⟨lo, Rat.le_of_lt hi⟩⟩
  · intro e; simp [e,mass] at lo; grind
  · intro e; simp [e,mass,Rat.add_zero] at uv; grind

/-- Fold the first crossing across 1/2. This holds at every rational mesh size. -/
theorem anchored_half_gap {xs : List Rat} {δ : Rat} (hd : 0 < δ) (hd' : δ < 1)
    (total : mass xs = 1) (small : ∀ x ∈ xs, x < δ) :
    SplitHit xs ((1-δ)/2) (1/2) := by
  let a := (1-δ)/2
  have ha : 0 < a := by dsimp [a]; grind
  obtain ⟨u,v,eq,lo,hi⟩ := crossing ha (by dsimp [a]; grind : a ≤ mass xs) small
  have uv := mass_append u v
  rw [← eq, total] at uv
  refine ⟨u,v,eq,?_,?_,?_⟩
  · intro e; simp [e,mass] at lo; grind
  · intro e; simp [e,mass,Rat.add_zero] at uv; dsimp [a] at hi; grind
  · dsimp [InWindow, a] at *
    by_cases h : mass u ≤ 1/2
    · exact Or.inl ⟨lo,h⟩
    · right; constructor <;> grind

/-- Uniform rational epsilon bound for the anchored window as the level tends to one. -/
theorem anchored_width_vanishes {γ ε : Rat} (hγ : 0 < γ ∧ γ < 1)
    (close : 1 - 2*ε < γ) :
    0 < 1/2 - γ/2 ∧ 1/2 - γ/2 < ε ∧
    ∀ xs : List Rat, mass xs = 1 → (∀ x ∈ xs, x < 1-γ) → SplitHit xs (γ/2) (1/2) := by
  refine ⟨by grind, by grind, ?_⟩
  intro xs total small
  have eq : (1-(1-γ))/2 = γ/2 := by grind
  rw [← eq]
  exact anchored_half_gap (by grind) (by grind) total small

/-- Every fundamental simplex of positive mass has more than 1/δ atoms. -/
theorem arity_bound {xs : List Rat} {δ : Rat} (total : mass xs = 1)
    (small : ∀ x ∈ xs, x < δ) : 1 < (xs.length : Rat) * δ := by
  have aux (ys : List Rat) (hs : ∀ x ∈ ys, x < δ) :
      mass ys ≤ (ys.length : Rat) * δ ∧ (ys ≠ [] → mass ys < (ys.length : Rat)*δ) := by
    induction ys with
    | nil => simp [mass, Rat.zero_mul]
    | cons y ys ih =>
      have t := (ih (fun z hz => hs z (by simp [hz]))).1
      have u := hs y (by simp)
      simp only [List.length_cons, Rat.natCast_add, Rat.add_mul, mass]
      constructor <;> grind
  have hn : xs ≠ [] := by intro e; simp [e,mass] at total
  exact total ▸ (aux xs small).2 hn

end BilinearParityBreak1Plus1.Geometry
