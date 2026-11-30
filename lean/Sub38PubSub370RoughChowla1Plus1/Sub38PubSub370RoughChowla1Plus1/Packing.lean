import Sub38PubSub370RoughChowla1Plus1.Geometry

namespace Sub38PubSub370RoughChowla1Plus1

/-- Each list entry goes to exactly one bin, reducing its remaining capacity. -/
inductive Packs3 : List Rat → Rat → Rat → Rat → Prop where
  | nil {a b c} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) : Packs3 [] a b c
  | first {p ps a b c} : Packs3 ps (a-p) b c → Packs3 (p::ps) a b c
  | middle {p ps a b c} : Packs3 ps a (b-p) c → Packs3 (p::ps) a b c
  | last {p ps a b c} : Packs3 ps a b (c-p) → Packs3 (p::ps) a b c

private theorem square_shift {l : List Rat} {a b : Rat} (h : SquareTail a l) (eq : a = b) :
    SquareTail b l := eq ▸ h

private theorem repack {l : List Rat} {a b c a' b' c' : Rat} (h : Packs3 l a b c)
    (ha : a = a') (hb : b = b') (hc : c = c') : Packs3 l a' b' c' := by
  subst a'; subst b'; subst c'; exact h

private theorem two_to_three {a c : Rat} {ps : List Rat} (h : Packs ps a c) :
    Packs3 ps a 0 c := by
  induction h with
  | nil ha hc => exact .nil ha (by decide) hc
  | left _ ih => exact .first ih
  | right _ ih => exact .last ih

/-- Fill three bins initially. After a middle-bin overflow, freeze its new
    contents and finish the tail by the prefix-square two-bin lemma. -/
theorem fill_until_freeze {ps : List Rat} {A V U T a b c : Rat}
    (ha : a ≤ A) (hb : b ≤ V) (hc : c ≤ T-A-V) (hvu : V ≤ U)
    (small : ∀ p ∈ ps, p ≤ U-V) (sq : SquareTail (T-a-b-c) ps) :
    ∃ B, V ≤ B ∧ B ≤ U ∧ Packs3 ps (A-a) (B-b) (T-A-B-c) := by
  induction ps generalizing a b c with
  | nil => exact ⟨V, Rat.le_refl, hvu, .nil (by grind) (by grind) (by grind)⟩
  | cons p ps ih =>
    change 2*p ≤ T-a-b-c ∧ SquareTail (T-a-b-c-p) ps at sq
    have tail : ∀ e ∈ ps, e ≤ U-V := fun e he => small e (List.mem_cons_of_mem p he)
    by_cases left : a+p ≤ A
    · have sq' : SquareTail (T-(a+p)-b-c) ps := square_shift sq.2 (by grind)
      obtain ⟨B,hB,hU,h⟩ := ih left hb hc tail sq'
      exact ⟨B,hB,hU,.first (repack h (by grind) (by grind) (by grind))⟩
    by_cases mid : b+p ≤ V
    · have sq' : SquareTail (T-a-(b+p)-c) ps := square_shift sq.2 (by grind)
      obtain ⟨B,hB,hU,h⟩ := ih ha mid hc tail sq'
      exact ⟨B,hB,hU,.middle (repack h (by grind) (by grind) (by grind))⟩
    have hp := small p (List.mem_cons_self)
    have sq' : SquareTail ((A-a)+(T-A-(b+p)-c)) ps := square_shift sq.2 (by grind)
    have fits := pack_tail (by grind : 0 ≤ A-a) (by grind : 0 ≤ T-A-(b+p)-c) sq'
    have done_ := two_to_three fits
    exact ⟨b+p,by grind,by grind,.middle (repack done_ (by grind) (by grind) (by grind))⟩

/-- A distinguished prime in either peripheral slot, with the middle bin frozen. -/
private theorem pin_and_tail {ps : List Rat} {T A B q : Rat}
    (ha : 0 ≤ A) (hc : 0 ≤ T-A-B) (hq : 2*q ≤ T-B)
    (sq : SquareTail (T-q-B) ps) : Packs3 (q::ps) A 0 (T-A-B) := by
  by_cases h : q ≤ A
  · apply Packs3.first
    apply two_to_three (pack_tail (by grind) hc _)
    exact square_shift sq (by grind)
  · apply Packs3.last
    apply two_to_three (pack_tail ha (by grind) _)
    exact square_shift sq (by grind)

private theorem exchange12 {s : List Rat} {a b c p q : Rat}
    (h : Packs3 (p::q::s) a b c) : Packs3 (q::p::s) a b c := by
  cases h with
  | first h =>
    cases h with
    | first h => exact .first (.first (repack h (by grind) (by grind) (by grind)))
    | middle h => exact .middle (.first h)
    | last h => exact .last (.first h)
  | middle h =>
    cases h with
    | first h => exact .first (.middle h)
    | middle h => exact .middle (.middle (repack h (by grind) (by grind) (by grind)))
    | last h => exact .last (.middle h)
  | last h =>
    cases h with
    | first h => exact .first (.last h)
    | middle h => exact .middle (.last h)
    | last h => exact .last (.last (repack h (by grind) (by grind) (by grind)))

private theorem seed_small_tail {p q A : Rat} {ps : List Rat}
    (_hp : 0 ≤ p) (hp' : p ≤ 267/2500) (hq : q ≤ 141/1000)
    (ha : 0 ≤ A) (ha' : A ≤ 1/3)
    (small : ∀ r ∈ ps, r ≤ 59/800) (sq : SquareTail (57/100-q-p) ps) :
    ∃ B, 7/50 ≤ B ∧ B ≤ 171/800 ∧ Packs3 (q::ps) A (B-p) (57/100-A-B) := by
  by_cases first : q ≤ A
  · have h := fill_until_freeze (A := A) (V := 7/50) (U := 171/800)
        (T := 57/100) (a := q) (b := p) (c := 0) first (by grind) (by grind)
        (by decide +kernel) (by intro e he; have := small e he; grind) (square_shift sq (by grind))
    obtain ⟨B,l,u,h⟩ := h
    exact ⟨B,l,u,.first (repack h (by grind) (by grind) (by grind))⟩
  · have h := fill_until_freeze (A := A) (V := 7/50) (U := 171/800)
        (T := 57/100) (a := 0) (b := p) (c := q) ha (by grind) (by grind)
        (by decide +kernel) (by intro e he; have := small e he; grind) (square_shift sq (by grind))
    obtain ⟨B,l,u,h⟩ := h
    exact ⟨B,l,u,.last (repack h (by grind) (by grind) (by grind))⟩

/-- Base upper or prefixed lower vector: either freeze its largest prime,
    or process the whole small vector using the middle-bin overflow rule. -/
theorem base_packing {T V U A cutoff : Rat} {ps : List Rat}
    (hv : 0 ≤ V) (hu : 2*V ≤ U) (ha : 0 ≤ A) (hc : A+V ≤ T)
    (hcut : cutoff ≤ U) (hroom : A+cutoff ≤ T)
    (ord : ps.Pairwise (fun a b => b ≤ a)) (cut : ∀ p ∈ ps, p ≤ cutoff)
    (sq : SquareTail T ps) :
    ∃ B, V ≤ B ∧ B ≤ U ∧ Packs3 ps A B (T-A-B) := by
  by_cases small : ∀ p ∈ ps, p ≤ U-V
  · have h := fill_until_freeze (a := 0) (b := 0) (c := 0) (A := A) (V := V)
        (U := U) (T := T) ha hv (by grind) (by grind) small (square_shift sq (by grind))
    obtain ⟨B,l,u,h⟩ := h
    exact ⟨B,l,u,repack h (by grind) (by grind) (by grind)⟩
  cases ps with
  | nil => simp at small
  | cons p ps =>
    have pmax := List.pairwise_cons.mp ord
    have hp := cut p List.mem_cons_self
    have large : V ≤ p := by
      apply Classical.byContradiction
      intro bad
      apply small
      intro x hx
      rcases List.mem_cons.mp hx with e | e
      · grind
      · have := pmax.1 x e; grind
    have tail : SquareTail (A+(T-A-p)) ps := square_shift sq.2 (by grind)
    have h := two_to_three (pack_tail ha (by grind : 0 ≤ T-A-p) tail)
    exact ⟨p,large,by grind,.middle (repack h (by grind) (by grind) (by grind))⟩

theorem published_base_packing {ps : List Rat} {n : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (ord : ps.Pairwise (fun a b => b ≤ a)) (cut : ∀ p ∈ ps, p ≤ 1/5)
    (sq : SquareTail (11/20) ps) :
    ∃ b, PublishedSplit n n b (11/20-n-b) ∧ Packs3 ps n b (11/20-n-b) := by
  obtain ⟨b,l,u,h⟩ := base_packing (A := n) (V := 1/10) (U := 1/5) (by decide +kernel)
    (by decide +kernel) hn (by grind) (by decide +kernel) (by grind) ord cut sq
  exact ⟨b,published_floor hn hn' l u,h⟩

private theorem pack_nonnegative_rooms {l : List Rat} {a b c : Rat} (h : Packs3 l a b c)
    (pos : ∀ p ∈ l, 0 ≤ p) : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c := by
  induction h with
  | nil ha hb hc => exact ⟨ha,hb,hc⟩
  | first h ih | middle h ih | last h ih =>
    have head := pos _ List.mem_cons_self
    have tail := ih fun p hp => pos p (List.mem_cons_of_mem _ hp)
    grind

theorem preprint_base_packing {ps : List Rat} {n : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (ord : ps.Pairwise (fun a b => b ≤ a)) (pos : ∀ p ∈ ps, 0 ≤ p) (cut : ∀ p ∈ ps, p ≤ 1/5)
    (sq : SquareTail (249/448) ps) :
    ∃ b, Disperses n n b (249/448-n-b) ∧ Packs3 ps n b (249/448-n-b) := by
  obtain ⟨b,l,u,h⟩ := base_packing (A := n) (V := 25/224) (U := 25/112) (by decide +kernel)
    (by decide +kernel) hn (by grind) (by decide +kernel) (by grind) ord cut sq
  have room := (pack_nonnegative_rooms h pos).2.2
  exact ⟨b,by unfold Disperses kappa; grind,h⟩

theorem mixed_full_range {n b t : Rat} (hn : 0 ≤ n) (hn' : n ≤ 1/3)
    (hb : 25/224 ≤ b) (hb' : b ≤ 1/5) (ht : 249/448 ≤ t) (hc : t ≤ mixedLevel b) :
    Disperses n n b (t-n-b) := by
  unfold Disperses kappa; unfold mixedLevel kappa at hc; grind

/-- Compare both squared spectral bounds with the square of the desired
    dispersion saving, before specialization to a particular sieve level. -/
theorem spectral_exponents {n a b c : Rat} (h : PublishedSplit n a b c) :
    let norm := n+a+4*c+6*b-2*(1-n)
    let goal := 4*n+4*c+6*b
    let frequency := max 0 (n+2*c+3*b-(1-n))
    norm+kappa*(1+frequency)+2*n+2*c+5*b ≤ goal ∧
      norm+3*n+3*c+4*b ≤ goal := by
  unfold PublishedSplit kappa at *
  grind

/-- The frozen-prime seed works for every decreasing quotient vector, of
    arbitrary length, on the complete cutoff interval used in the quadrature. -/
theorem seed_packing {q A : Rat} {ps : List Rat} (hq : q ≤ 141/1000)
    (ha : 0 ≤ A) (ha' : A ≤ 1/3)
    (ord : ps.Pairwise (fun a b => b ≤ a))
    (pos : ∀ p ∈ ps, 0 ≤ p)
    (cut : ∀ p ∈ ps, p ≤ 267/2500) (sq : SquareTail (57/100-q) ps) :
    ∃ B, 7/50 ≤ B ∧ B ≤ 171/800 ∧ Packs3 (q::ps) A B (57/100-A-B) := by
  cases ps with
  | nil =>
    obtain ⟨B,l,u,h⟩ := seed_small_tail (p := 0) (ps := []) (by decide) (by decide +kernel)
      hq ha ha' (by simp) trivial
    exact ⟨B,l,u,repack h (by grind) (by grind) (by grind)⟩
  | cons p ps =>
    have pm : p ∈ p::ps := List.mem_cons_self
    have ppos := pos p pm
    have pcut := cut p pm
    change 2*p ≤ 57/100-q ∧ SquareTail (57/100-q-p) ps at sq
    by_cases small : ∀ r ∈ ps, r ≤ 59/800
    · obtain ⟨B,l,u,h⟩ := seed_small_tail ppos pcut hq ha ha' small sq.2
      exact ⟨B,l,u,exchange12 (.middle h)⟩
    · cases ps with
      | nil => simp at small
      | cons r rs =>
        have hh := List.pairwise_cons.mp ord
        have hr := List.pairwise_cons.mp hh.2
        have pr := hh.1 r (List.mem_cons_self)
        have rcut := cut r (List.mem_cons_of_mem p (List.mem_cons_self))
        have rg : 59/800 < r := by
          apply Classical.byContradiction
          intro bad
          apply small
          intro x hx
          rcases List.mem_cons.mp hx with e | e
          · grind
          · have := hr.1 x e; grind
        have tail : SquareTail (57/100-q-(p+r)) rs := by
          exact square_shift sq.2.2 (by grind)
        have h := pin_and_tail (A := A) (B := p+r) ha (by grind) (by grind) tail
        have h' : Packs3 (r::q::rs) A ((p+r)-p) (57/100-A-(p+r)) :=
          .middle (repack h (by grind) (by grind) (by grind))
        exact ⟨p+r,by grind,by grind,exchange12 (.middle (exchange12 h'))⟩

end Sub38PubSub370RoughChowla1Plus1
