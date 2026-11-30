import Sub38PubSub370RoughChowla1Plus1.Packing

namespace Sub38PubSub370RoughChowla1Plus1

set_option maxHeartbeats 4000000

def publicWindow (t : Rat) := min (2-3*t) ((2-(2+2*kappa)*t)/(3+kappa))
def v1Window (t : Rat) := min ((2-kappa-2*t)/3) ((2-(2+2*kappa)*t)/(3-4*kappa))

theorem public_floor_optimal {t : Rat} (h : 2*(2*t-1) ≤ publicWindow t) : t ≤ 27/49 := by
  unfold publicWindow kappa at h
  grind

theorem public_floor_exact : publicWindow (27/49) = 10/49 := by decide +kernel

theorem public_window_valid {n b t : Rat} (hn : 0 ≤ n) (hb : 0 ≤ b)
    (hroom : n+b ≤ t) (hfloor : 1/2 ≤ t) (lo : 2*t-1 ≤ b) (hi : b ≤ publicWindow t) :
    PublishedSplit n n b (t-n-b) := by
  unfold PublishedSplit kappa
  unfold publicWindow kappa at hi
  grind

theorem preprint_window_valid {n b t : Rat} (hn : 0 ≤ n) (hb : 0 ≤ b)
    (hroom : n+b ≤ t) (lo : 2*t-1 ≤ b) (hi : b ≤ v1Window t) :
    Disperses n n b (t-n-b) := by
  unfold Disperses kappa
  unfold v1Window kappa at hi
  grind

theorem published_uniform_upper {ps : List Rat} {n : Rat} (hn : 0 ≤ n) (hs : n ≤ 1/3)
    (ord : ps.Pairwise (fun a b => b ≤ a)) (cut : ∀ p ∈ ps, p ≤ 1/5)
    (sq : SquareTail (27/49) ps) :
    ∃ b, PublishedSplit n n b (27/49-n-b) ∧ Packs3 ps n b (27/49-n-b) := by
  obtain ⟨b,lower,upper,packed⟩ := base_packing (A := n) (V := 5/49) (U := 10/49)
    (by decide +kernel) (by decide +kernel) hn (by grind) (by decide +kernel) (by grind)
    ord cut sq
  exact ⟨b,public_window_valid hn (by grind) (by grind) (by decide +kernel) (by grind)
      (by rw [public_floor_exact]; exact upper),packed⟩

theorem empty_middle {n a c : Rat} (h : PublishedSplit n a 0 c) : a+c ≤ 1/2 := by
  unfold PublishedSplit at h
  grind

def directPublicLeft (t : Rat) := max (1/3) (max (((5+3*kappa)*t-2)/(3+kappa)) (4*t-2))

/-- The short-input restriction is replaced in the direct proof by a gap in
    the first Poisson length. The other two inequalities are for Lemma 14.5. -/
theorem published_direct_lengths {a t : Rat} (ht : 27/49 ≤ t) (hi : t ≤ 3/5)
    (la : directPublicLeft t ≤ a) (ra : a ≤ 1-t) :
    PublishedSplit a a (t-a) 0 ∧ t+a ≤ 1 ∧ t < 2/3 ∧ 2*t-a < (1-a)+1 ∧
    (2*t-1) ≤ t-a := by
  unfold directPublicLeft kappa at la
  unfold PublishedSplit kappa
  grind

theorem v1_large_pin_ceiling {n a b c q : Rat} (h : Disperses n a b c)
    (hq : 51/256 ≤ q) : a+b+c ≤ 3*q := by
  have := raw_ceiling h
  grind

/-- Exact loads of an ordered prefix in three named bins. -/
inductive Loads : List Rat → Rat → Rat → Rat → Prop where
  | nil : Loads [] 0 0 0
  | left {p ps a b c} : Loads ps a b c → Loads (p::ps) (a+p) b c
  | mid {p ps a b c} : Loads ps a b c → Loads (p::ps) a (b+p) c
  | right {p ps a b c} : Loads ps a b c → Loads (p::ps) a b (c+p)

theorem prepend_loads {xs ys : List Rat} {a b c A B C : Rat}
    (h : Loads xs a b c) (tail : Packs3 ys (A-a) (B-b) (C-c)) :
    Packs3 (xs++ys) A B C := by
  induction h generalizing A B C with
  | nil => simp only [List.nil_append]; grind
  | @left p ps a b c _ ih =>
    apply Packs3.first
    apply ih
    grind
  | @mid p ps a b c _ ih =>
    apply Packs3.middle
    apply ih
    grind
  | @right p ps a b c _ ih =>
    apply Packs3.last
    apply ih
    grind

private theorem peripheral {ps : List Rat} {a c : Rat} (h : Packs ps a c) : Packs3 ps a 0 c := by
  induction h with
  | nil ha hc => exact .nil ha (by decide) hc
  | left _ ih => exact .first ih
  | right _ ih => exact .last ih

/-- The frozen-mode leaf used by the interval certificate. -/
theorem frozen_prefix {xs ys : List Rat} {a b c A V U T : Rat}
    (loads : Loads xs a b c) (hb : V ≤ b ∧ b ≤ U)
    (hl : a ≤ A) (hr : A+b+c ≤ T) (sq : SquareTail (T-a-b-c) ys) :
    ∃ B, V ≤ B ∧ B ≤ U ∧ Packs3 (xs++ys) A B (T-A-B) := by
  have e : T-a-b-c = (A-a)+(T-A-b-c) := by grind
  obtain p := peripheral (pack_tail (by grind : 0 ≤ A-a)
     (by grind : 0 ≤ T-A-b-c) (e ▸ sq))
  exact ⟨b,hb.1,hb.2,prepend_loads loads (by grind)⟩

/-- The alternative leaf when every subsequent exponent is at most U-V. -/
theorem small_prefix {xs ys : List Rat} {a b c A V U T : Rat}
    (loads : Loads xs a b c) (hb : b ≤ V) (hu : V ≤ U)
    (hl : a ≤ A) (hr : c ≤ T-A-V) (sq : SquareTail (T-a-b-c) ys)
    (small : ∀ p ∈ ys, p ≤ U-V) :
    ∃ B, V ≤ B ∧ B ≤ U ∧ Packs3 (xs++ys) A B (T-A-B) := by
  obtain ⟨B,lo,hi,t⟩ := fill_until_freeze hl hb hr hu small sq
  exact ⟨B,lo,hi,prepend_loads loads t⟩

theorem merged_prefix {q r A T : Rat} {ps : List Rat}
    (hl : 0 ≤ A) (hr : A+q+r ≤ T) (sq : SquareTail (T-q-r) ps) :
    Packs3 (q::r::ps) A (q+r) (T-A-(q+r)) := by
  apply Packs3.middle
  apply Packs3.middle
  have e : T-q-r = A+(T-A-(q+r)) := by grind
  have p := peripheral (pack_tail hl (by grind : 0 ≤ T-A-(q+r)) (e ▸ sq))
  grind

end Sub38PubSub370RoughChowla1Plus1
