import ShortGap1Plus1RH.Basic

namespace ShortGap1Plus1RH

def sumQ (xs : List α) (f : α → Rat) : Rat :=
  match xs with
  | [] => 0
  | x :: tail => f x + sumQ tail f

theorem sumQ_mono {xs : List α} {f g : α → Rat}
    (h : ∀ i ∈ xs, f i ≤ g i) : sumQ xs f ≤ sumQ xs g := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons i xs ih =>
    have h₁ := h i (by simp)
    have h₂ := ih (fun j hj => h j (by simp [hj]))
    simp only [sumQ]
    grind

theorem sumQ_congr {xs : List α} {f g : α → Rat}
    (h : ∀ i ∈ xs, f i = g i) : sumQ xs f = sumQ xs g :=
  Rat.le_antisymm (sumQ_mono (fun i hi => (h i hi) ▸ Rat.le_refl))
    (sumQ_mono (fun i hi => (h i hi) ▸ Rat.le_refl))

theorem sumQ_add (xs : List α) (f g : α → Rat) :
    sumQ xs (fun i => f i + g i) = sumQ xs f + sumQ xs g := by
  induction xs with
  | nil => simp only [sumQ]; grind
  | cons i xs ih => simp only [sumQ, ih]; grind

theorem sumQ_scale (xs : List α) (k : Rat) (f : α → Rat) :
    sumQ xs (fun i => k * f i) = k * sumQ xs f := by
  induction xs with
  | nil => simp [sumQ]
  | cons i xs ih => simp only [sumQ, ih]; grind

theorem sumQ_const (xs : List α) (k : Rat) :
    sumQ xs (fun _ => k) = (xs.length : Rat)*k := by
  induction xs with
  | nil => simp [sumQ]
  | cons i xs ih => simp only [sumQ, List.length_cons, ih, Rat.natCast_add]; grind

theorem sumQ_swap (xs : List α) (ys : List β) (f : α → β → Rat) :
    sumQ xs (fun i => sumQ ys (f i)) =
      sumQ ys (fun j => sumQ xs (fun i => f i j)) := by
  induction xs with
  | nil => simp [sumQ, sumQ_const]
  | cons i xs ih => simp only [sumQ, ih, sumQ_add]

theorem sumQ_map (xs : List α) (f : α → β) (g : β → Rat) :
    sumQ (xs.map f) g = sumQ xs (fun i => g (f i)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [sumQ, ih]

theorem sumQ_append (xs ys : List α) (f : α → Rat) :
    sumQ (xs ++ ys) f = sumQ xs f + sumQ ys f := by
  induction xs with
  | nil => simp [sumQ, Rat.zero_add]
  | cons i xs ih => simp [sumQ, ih, Rat.add_assoc]

theorem sumQ_flatMap (xs : List α) (f : α → List β) (g : β → Rat) :
    sumQ (xs.flatMap f) g = sumQ xs (fun i => sumQ (f i) g) := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [sumQ, sumQ_append, ih]

def weighted (xs : List α) (w f : α → Rat) := sumQ xs (fun i => w i * f i)

theorem weighted_mono {xs : List α} {w f g : α → Rat} (hw : ∀ i ∈ xs, 0 ≤ w i)
    (h : ∀ i ∈ xs, f i ≤ g i) : weighted xs w f ≤ weighted xs w g :=
  sumQ_mono (fun i hi => Rat.mul_le_mul_of_nonneg_left (h i hi) (hw i hi))

theorem weighted_add (xs : List α) (w f g : α → Rat) :
    weighted xs w (fun i => f i + g i) = weighted xs w f + weighted xs w g := by
  simp only [weighted, Rat.mul_add, sumQ_add]

theorem weighted_scale (xs : List α) (w : α → Rat) (k : Rat) (f : α → Rat) :
    weighted xs w (fun i => k * f i) = k * weighted xs w f := by
  unfold weighted
  rw [← sumQ_scale]
  apply sumQ_congr
  intros; grind

noncomputable def miss (P : Prop) : Rat := by classical exact if P then 0 else 1

/-- We give each of the two reflected sites mass w(i). No independent-sample
    assumption occurs, and w may vanish at either member of a pair. -/
theorem weighted_mirror_overlap {xs : List α} {w : α → Rat} {A B : α → Prop}
    (hw : ∀ i ∈ xs, 0 ≤ w i)
    (strict : weighted xs w (fun i => miss (A i) + miss (B i)) <
              weighted xs w (fun _ => 1)) :
    ∃ i ∈ xs, A i ∧ B i := by
  classical
  apply Classical.byContradiction
  intro hn
  apply (Rat.not_le.mpr strict)
  apply weighted_mono hw
  intro i hi
  by_cases ha : A i
  · have hb : ¬ B i := fun hb => hn ⟨i, hi, ha, hb⟩
    simp [miss, ha, hb] <;> grind
  · by_cases hb : B i <;> simp [miss, ha, hb] <;> grind

/-- Measure version on any domain. An invariant outer measure suffices. The
    target can be any linearly ordered mass type, including real-valued mass. -/
theorem mirror_measure_overlap {S M : Type} [LE M] [LT M] [Add M]
    [Std.IsLinearOrder M] [Std.LawfulOrderLT M]
    (mass : (S → Prop) → M) (I good : S → Prop) (reflect : S → S)
    (stable : ∀ t, I t → I (reflect t))
    (mono : ∀ A B : S → Prop, (∀ t, A t → B t) → mass A ≤ mass B)
    (subadd : ∀ A B : S → Prop, mass (fun t => A t ∨ B t) ≤ mass A+mass B)
    (preserves : ∀ A : S → Prop, mass (fun t => A (reflect t)) = mass A)
    (half : mass (fun t => I t ∧ ¬good t) + mass (fun t => I t ∧ ¬good t) < mass I) :
    ∃ t, I t ∧ good t ∧ good (reflect t) := by
  classical
  let bad t := I t ∧ ¬good t
  apply Classical.byContradiction
  intro hn
  have cover (t) (ht : I t) : bad t ∨ bad (reflect t) := by
    by_cases hg : good t
    · exact Or.inr ⟨stable t ht, fun hr => hn ⟨t, ht, hg, hr⟩⟩
    · exact Or.inl ⟨ht, hg⟩
  have included := mono I _ cover
  have union := subadd bad (fun t => bad (reflect t))
  rw [preserves bad] at union
  change mass bad + mass bad < mass I at half
  grind

theorem mirror_pigeonhole_goldbach_1plus1 {x h : Rat} {sites : List Rat}
    {w : Rat → Rat} (hw : ∀ y ∈ sites, 0 ≤ w y)
    (strict : weighted sites w (fun y => miss (OddHit y h) + miss (OddHit (x-y) h)) <
              weighted sites w (fun _ => 1)) :
    ∃ g, Goldbach g ∧ x < (g : Rat) ∧ (g : Rat) ≤ x + 2*h := by
  obtain ⟨_, _, h₁, h₂⟩ := weighted_mirror_overlap hw strict
  obtain ⟨g, hg, hlo, hhi⟩ := add_hits h₁ h₂
  exact ⟨g, hg, hlo, by grind⟩

theorem empty_pair_deficit (a b : Rat) (h : a = 0 ∨ b = 0) :
    2*(a+b)-2 ≤ (a-1)^2 + (b-1)^2 := by
  have hs := Lean.Grind.OrderedRing.sq_nonneg (a := a+b-2)
  rcases h with rfl | rfl <;> grind

/-- Schur's bound for complex coefficients written as pairs of rationals.
    Equal frequencies and repetitions in the list are permitted. -/
theorem finite_schur {xs : List α} {K : α → α → Rat} (a b : α → Rat)
    (hK : ∀ i j, 0 ≤ K i j) (hsym : ∀ i j, K i j = K j i) :
    sumQ xs (fun i => sumQ xs (fun j => K i j * (a i*a j + b i*b j))) ≤
    sumQ xs (fun i => (a i^2 + b i^2) * sumQ xs (K i)) := by
  let E i := a i^2 + b i^2
  let F i j := (1/2 : Rat)*E i*K i j
  have l (i j) : K i j * (a i*a j + b i*b j) ≤ F i j + F j i := by
    have sa := Lean.Grind.OrderedRing.sq_nonneg (a := a i-a j)
    have sb := Lean.Grind.OrderedRing.sq_nonneg (a := b i-b j)
    have h : a i*a j + b i*b j ≤ (1/2 : Rat)*(E i + E j) := by dsimp [E]; grind
    have mh := Rat.mul_le_mul_of_nonneg_left h (hK i j)
    dsimp [F]
    rw [← hsym i j]
    grind
  have bd := sumQ_mono (xs := xs) (fun i _ => sumQ_mono (xs := xs) (fun j _ => l i j))
  have swap := sumQ_swap xs xs F
  simp only [sumQ_add] at bd
  rw [← swap] at bd
  have line (i) : sumQ xs (F i) = (1/2 : Rat)*(E i * sumQ xs (K i)) := by
    dsimp [F]
    rw [sumQ_scale]; grind
  simp only [line, sumQ_scale] at bd
  change _ ≤ sumQ xs (fun i => E i * sumQ xs (K i))
  grind

/-- L² removal from an L¹ mass and a pointwise cap. -/
theorem prime_power_second_moment {xs : List α} {w P : α → Rat} {cap mass : Rat}
    (hw : ∀ i ∈ xs, 0 ≤ w i) (hp : ∀ i ∈ xs, 0 ≤ P i ∧ P i ≤ cap)
    (hc : 0 ≤ cap) (h₁ : weighted xs w P ≤ mass) :
    weighted xs w (fun i => P i^2) ≤ cap*mass := by
  have bd := weighted_mono hw (f := fun i => P i^2) (g := fun i => cap*P i)
    (fun i hi => by
      have hm := Rat.mul_le_mul_of_nonneg_right (hp i hi).2 (hp i hi).1
      grind)
  rw [weighted_scale] at bd
  exact Rat.le_trans bd (Rat.mul_le_mul_of_nonneg_left h₁ hc)

/-- Square-root-free triangle inequality for two weighted L² bounds. -/
theorem combine_norms {xs : List α} {w f g : α → Rat} {a b : Rat}
    (hw : ∀ i ∈ xs, 0 ≤ w i) (ha : 0 < a) (hb : 0 < b)
    (hf : weighted xs w (fun i => f i^2) ≤ a^2)
    (hg : weighted xs w (fun i => g i^2) ≤ b^2) :
    weighted xs w (fun i => (f i+g i)^2) ≤ (a+b)^2 := by
  have hpt (i) : (a*b)*(f i+g i)^2 ≤ (b*(a+b))*f i^2 + (a*(a+b))*g i^2 := by
    have hsq := Lean.Grind.OrderedRing.sq_nonneg (a := b*f i-a*g i)
    grind
  have h := weighted_mono hw (fun i _ => hpt i)
  rw [weighted_scale, weighted_add, weighted_scale, weighted_scale] at h
  have hab : 0 ≤ a+b := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_left hf (Rat.mul_nonneg (Rat.le_of_lt hb) hab)
  have h₂ := Rat.mul_le_mul_of_nonneg_left hg (Rat.mul_nonneg (Rat.le_of_lt ha) hab)
  apply Rat.le_of_mul_le_mul_left (c := a*b) _ (Rat.mul_pos ha hb)
  grind

end ShortGap1Plus1RH
