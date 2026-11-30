import SubFifthPowerSaving1Plus1.Schedule

namespace SubFifthPowerSaving1Plus1

/-- All logarithms in this module use the short prime scale as base.
p is the auxiliary modulus exponent. d is log |beta| and c is log q. -/
theorem minor_approximation {h p c d : Rat} (hc : c ≤ p) (upper : c+d ≤ -p)
    (lower : 4*p ≤ c+d+h) :
    3*p ≤ d+h ∧ c+d+p/2 ≤ -p/2 ∧ -(c+d+h) ≤ -4*p := by grind

theorem typeII {h p c d n : Rat} (hp : 0 < p) (upper : c+d ≤ -p)
    (lower : 4*p ≤ c+d+h) (lo : 2*p ≤ n) (hi : n ≤ h-2*p) :
    c+d+p/2 ≤ -p/2 ∧ -n ≤ -p/2 ∧ n-h+p/2 ≤ -p/2 ∧
      -(c+d+h) ≤ -p/2 := by grind

theorem smooth_pair {h p c d n : Rat} (hp : 0 < p) (hu : c+d ≤ -p)
    (small : n ≤ 2*p) (len : 5*p ≤ h) :
    c+d+p/2 ≤ -p/2 ∧ n-h+p/2 ≤ -p/2 := by grind

/-- The unpadded height has exponent 1+d+p/3. Jutila's full-height
estimate may then lose p/12 and still gives the target exponent. -/
theorem smooth_pair_jutila {h p c d n : Rat} (hp : 0 < p) (hu : c+d ≤ -p)
    (small : n ≤ 2*p) (len : 5*p ≤ h) :
    p/12+c+d+p/3 < -p/2 ∧ p/12+n-h+p/3 < -p/2 ∧ -2*p/3 < -p/2 := by grind

theorem diagonal {h p c d m v : Rat} (_hp : 0 < p) (lower : 4*p ≤ c+d+h)
    (large : h-2*p ≤ m) (height : v ≤ 1+d+p/2) :
    v-1-d-p ≤ -p/2 ∧ -p-c-d-m ≤ -3*p := by grind

/-- Stationary localization at width P^(-1/3), including the diagonal. -/
theorem sharp_local_budget {h p c d n m v : Rat}
    (hu : c+d ≤ -p) (hl : 4*p ≤ c+d+h)
    (nlo : 2*p ≤ n) (nhi : n ≤ h-2*p) (mlo : h-2*p ≤ m)
    (height : v ≤ 1+d+p/3) :
    c+v-1 ≤ -2*p/3 ∧ -n ≤ -2*p ∧ n+v-1-d-h ≤ -5*p/3 ∧
      -(c+d+h) ≤ -4*p ∧ v-1-d-p ≤ -2*p/3 ∧ -p-c-d-m ≤ -3*p := by grind

theorem localization_optimum (ρ p : Rat) :
    min (2*ρ) (p-ρ) ≤ 2*p/3 ∧ min (2*(p/3)) (p-p/3) = 2*p/3 := by
  simp only [Rat.min_def]
  split <;> split <;> grind

theorem normalized_range {b : Rat} (hb : boundary < b) (cap : b ≤ 1/4) :
    let h := b/shortScale
    let e := h-8/33
    0 < e ∧ h ≤ 41/132 ∧ e/1000000000000 =
      (b-boundary)/1000000000000/shortScale := by
  dsimp [boundary,shortScale] at *
  grind

theorem decomposition_ranges {h p : Rat} (base : 8/33 < h) (cap : h ≤ 41/132)
    (quality : p = (h-8/33)/1000000000000) :
    0 < p ∧ 1/5 < h-2*p ∧ 4*p < h-2*p ∧ 1 < 5*(h-2*p) ∧
      2/3 < 1-h ∧ 1 < 5*(h-3*p) ∧ 2/3 < 4*(h-3*p) ∧
      2*p < (1-h)/6 := by grind

/-- The second alternative is a smooth box. The induction stops at the
first product of tiny factors crossing 2p and never overshoots 4p. -/
theorem tiny_group (xs : List Rat) {p : Rat} (hp : 0 < p)
    (tiny : ∀ a ∈ xs, 0 ≤ a ∧ a < 2*p) :
    xs.sum < 2*p ∨ ∃ ys zs, xs = zs ++ ys ∧ 2*p ≤ ys.sum ∧ ys.sum < 4*p := by
  induction xs with
  | nil => left; simp; grind
  | cons x xs ih =>
    have prev := ih (fun a h => tiny a (List.mem_cons_of_mem _ h))
    have hx := tiny x (by simp)
    rcases prev with low | ⟨ys,zs,eq,h₁,h₂⟩
    · by_cases still : (x :: xs).sum < 2*p
      · exact Or.inl still
      · right
        exact ⟨x :: xs, [], rfl, by grind, by simp only [List.sum_cons]; grind⟩
    · exact Or.inr ⟨ys,x :: zs,by simp [eq],h₁,h₂⟩

private theorem filter_sum (xs : List Rat) (f : Rat → Bool) :
    (xs.filter f).sum + (xs.filter (fun n => !(f n))).sum = xs.sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    cases hx : f x <;> simp [hx, List.sum_cons] at * <;> grind

private theorem sum_floor (xs : List Rat) (c : Rat) (bound : ∀ n ∈ xs, c ≤ n) :
    (xs.length : Rat)*c ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have first := bound x (by simp)
    have tail := ih (fun n mem => bound n (List.mem_cons_of_mem _ mem))
    simp only [List.sum_cons, List.length_cons, Rat.natCast_add]
    grind

/-- Exhaustive classification after dyadic normalization. A single factor or
a product of tiny factors enters the bilinear range. In the last alternative
each long factor is smooth and their number is between one and four. -/
theorem classify_box (mob smooth : List Rat) {h p : Rat}
    (hp : 0 < p) (small : 2*p < 1) (many : 1 < 5*(h-2*p))
    (over : 4*p ≤ h-2*p)
    (norm : (mob++smooth).sum = 1) (pos : ∀ n ∈ mob++smooth, 0 ≤ n)
    (truncated : ∀ n ∈ mob, n ≤ 1/5) :
    let xs := mob++smooth
    let tiny := xs.filter (fun n => decide (n < 2*p))
    let large := xs.filter (fun n => !decide (n < 2*p))
    (∃ n ∈ xs, 2*p ≤ n ∧ n ≤ h-2*p) ∨
    (∃ ys zs, tiny = zs++ys ∧ 2*p ≤ ys.sum ∧ ys.sum ≤ h-2*p) ∨
    (tiny.sum < 2*p ∧ 0 < large.length ∧ large.length ≤ 4 ∧
      ∀ n ∈ large, n ∈ smooth ∧ h-2*p < n) := by
  dsimp only
  by_cases mid : ∃ n ∈ mob++smooth, 2*p ≤ n ∧ n ≤ h-2*p
  · exact Or.inl mid
  right
  let xs := mob++smooth
  let f : Rat → Bool := fun n => decide (n < 2*p)
  let tiny := xs.filter f
  let large := xs.filter (fun n => !(f n))
  have low : ∀ n ∈ tiny, 0 ≤ n ∧ n < 2*p := by
    intro n hn
    obtain ⟨mem,lt⟩ := List.mem_filter.mp hn
    exact ⟨pos n mem, of_decide_eq_true lt⟩
  rcases tiny_group tiny hp low with short | ⟨ys,zs,eq,lo,hi⟩
  · right
    have long : ∀ n ∈ large, n ∈ smooth ∧ h-2*p < n := by
      intro n hn
      obtain ⟨mem,mask⟩ := List.mem_filter.mp hn
      have nlo : 2*p ≤ n := by
        have neg : ¬n < 2*p := by simpa [f] using mask
        grind
      have nhi : h-2*p < n := by
        apply Classical.byContradiction
        intro bad
        exact mid ⟨n,mem,nlo,by grind⟩
      rcases List.mem_append.mp mem with hm | hs
      · have := truncated n hm
        grind
      · exact ⟨hs,nhi⟩
    have exactSum : tiny.sum+large.sum=1 := (filter_sum xs f).trans norm
    have tinyNonneg := sum_floor tiny 0 (fun n mem => (low n mem).1)
    have cost := sum_floor large (h-2*p) (fun n mem => Rat.le_of_lt (long n mem).2)
    refine ⟨short, ?_, ?_, long⟩
    · apply Classical.byContradiction
      intro empty
      change ¬0 < large.length at empty
      have hz : large = [] := List.length_eq_zero_iff.mp (by omega)
      rw [hz] at exactSum
      simp only [List.sum_nil] at exactSum
      grind
    · apply Classical.byContradiction
      intro excess
      change ¬large.length ≤ 4 at excess
      have count : (5 : Rat) ≤ (large.length : Rat) :=
        Rat.natCast_le_natCast.mpr (show 5 ≤ large.length by omega)
      have := Rat.mul_le_mul_of_nonneg_right count (show 0 ≤ h-2*p by grind)
      grind
  · exact Or.inl ⟨ys,zs,eq,lo,by grind⟩

/-- Sharp termwise tests from the discrete fourth moment. v is log T and
m is log M for the shortest of the three smooth factors. -/
theorem d3_budget {h p v m : Rat} (base : 8/33 < h) (cap : h ≤ 41/132)
    (quality : p = (h-8/33)/1000000000000) (lo : 1-h ≤ v)
    (hi : v ≤ 1) (shortest : m ≤ 1/3) :
    p+4*m-4*h-v/2 < -3*(h-8/33) ∧
    p+v/2+5*m/2-3*(h-3*p)/2-4*h < -3*(h-8/33) ∧
    11*p-3*(h-8/33)/4 < -p/2 ∧ 2*m < v := by grind

theorem d4_budget {h p v m : Rat} (base : 8/33 < h) (cap : h ≤ 41/132)
    (quality : p = (h-8/33)/1000000000000) (lo : 1-h ≤ v)
    (hi : v ≤ 1) (shortest : m ≤ 1/4) :
    5*p+(v-h+3*p)/14+5*m/7-h < -p/2 ∧ 2*m < v := by grind

theorem sharp_balanced_budget {h p : Rat} (base : 8/33 < h) (cap : h ≤ 41/132)
    (quality : p=(h-8/33)/1000000000000) :
    5*p+(1-h+3*p)/14+5/28-h < -1/200 ∧ -1/200 < -2*p/3 ∧
    11*p-3*(h-8/33)/4 < -2*p/3 := by grind

/-- S=min(M²/sqrt(L),TL/M) in the B-process. The feed-forward
bounds are linear in log M, log L, and log T. -/
theorem dual_length {m l v : Rat} (lo : 0 ≤ l) (hi : l ≤ m) (time : 2*m ≤ v) :
    let s := min (2*m-l/2) (v+l-m)
    m ≤ s ∧ s ≤ 2*m ∧ s ≤ v+l-m ∧
      v+2*l+2*m-s ≤ max (v+5*l/2) (l+3*m) ∧
      v+3*l+s-2*m ≤ v+5*l/2 := by
  dsimp only
  simp only [Rat.min_def,Rat.max_def]
  split <;> split <;> grind

theorem subquarter_threshold {b : Rat} :
    (∃ y : Rat, 1-b < y ∧ 8*y/33 < b) ↔ boundary < b := by
  unfold boundary
  constructor
  · rintro ⟨y,h₁,h₂⟩; grind
  · intro h; exact ⟨33/41, by grind, by grind⟩

/-- At q=1, |beta|=1/(2P), T asymptotic to Y/P, the explicit
upper-bound term fails to decay at h=8/33 even before moment losses. -/
theorem balanced_obstruction {h p : Rat} (hp : 0 < p) (bad : h ≤ 8/33) :
    0 < (1-p)/2+5*(1/3)/2-3*(h-3*p)/2-4*h := by grind

end SubFifthPowerSaving1Plus1
