import Sub320PowerSaving1Plus1.Schedule

namespace Sub320PowerSaving1Plus1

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

/-- Logarithms of the squared-polynomial level, relative to Y:
s = log_Y of the unnormalised level and m = log_Y of the factor length.
No product of two variable exponents occurs in these tests. -/
theorem low_gm_small {m t s : Rat} (low : t ≤ 49*m/20) (level : s ≤ 7*m/10) :
    t+2*s-m ≤ 57*m/20 := by grind

theorem low_gm_large {m t s u : Rat} (low : t ≤ 49*m/20)
    (level : 7*m/10 ≤ s) (point : s ≤ m-u) :
    m+2*s ≤ 3*m-2*u ∧ 21*m/5-2*s ≤ 14*m/5 ∧
    t+9*m/5-2*s ≤ 57*m/20 := by grind

theorem low_classical {m t s u : Rat} (low : t ≤ 49*m/20) (point : s ≤ m-u) :
    (s ≤ 3*m/4 → t+2*s-m ≤ 59*m/20) ∧
    (3*m/4 ≤ s → m+2*s ≤ 3*m-2*u ∧ t+5*m-6*s ≤ 59*m/20) := by grind

theorem smooth_pointwise {t m q : Rat} (time : 2/3 ≤ t) (top : t ≤ 1)
    (size : 1/5 ≤ m-q) :
    -(m-q)/128 < -1/2000 ∧ (t-8*(m-q))/254 < -1/2000 ∧ -t/128 < -1/2000 := by grind

/-- In the intermediate band each of the discrete fourth-moment terms
has at least four units of length slack before the auxiliary losses. -/
theorem triple_middle {m t h : Rat} (mhi : m ≤ 1/3)
    (lo : 49*m/20 ≤ t) (hi : t ≤ 11*cutoff-5*m) (hh : cutoff ≤ h) :
    4*m-4*h-t/2 ≤ -4*(h-cutoff) ∧
    t/2+5*m/2-11*h/2 ≤ -4*(h-cutoff) := by
  unfold cutoff at *
  grind

def excess (x : Rat) := max 0 x

theorem triple_high {m n r t h : Rat} (ord : m ≤ n) (ord' : n ≤ r)
    (box : m+n+r ≤ 1) (edge : 11*cutoff-5*m ≤ t) (hh : cutoff ≤ h) :
    let d := excess (3*n-t)+excess (3*r-t)
    4*m-t-3*h+d ≤ -3*(h-cutoff) ∧ 5*m/2-9*h/2+d ≤ -3*(h-cutoff) := by
  dsimp [cutoff,excess,Rat.max_def] at *
  split <;> split <;> grind

theorem quad_pointwise {m t h : Rat} (edge : t ≤ 15*cutoff-10*m) :
    (t-h)/14+5*m/7-h ≤ -15*(h-cutoff)/14 := by grind

theorem quad_high {m n r s t h : Rat} (mn : m ≤ n) (nr : n ≤ r) (rs : r ≤ s)
    (box : m+n+r+s ≤ 1) (edge : 15*cutoff-10*m ≤ t) (top : t ≤ 1)
    (hh : cutoff ≤ h) :
    let d := excess (4*n-t)+excess (4*r-t)+excess (4*s-t)
    4*m-t-3*h+d ≤ -1/4 ∧ 5*m/2-9*h/2+d ≤ -1/4 := by
  dsimp [cutoff,excess,Rat.max_def] at *
  split <;> split <;> split <;> grind

/-- The alternatives exhaust the whole length/height polytope, with faces shared. -/
theorem triple_cover (m t : Rat) :
    t ≤ 49*m/20 ∨ (49*m/20 ≤ t ∧ t ≤ 11*cutoff-5*m) ∨ 11*cutoff-5*m ≤ t := by grind

theorem quad_cover (m t : Rat) : t ≤ 15*cutoff-10*m ∨ 15*cutoff-10*m ≤ t := by grind

/-- Exponents after the d-dependent change of variable dt=(M/d) dz. -/
theorem continuous_moment {k m t l : Rat} (shift : l ≤ m-k) :
    m-l+(k+l+3*m) = k+4*m ∧
    m-l+(k+t+5*l/2) ≤ t+5*m/2-k/2 := by grind

theorem active_face {h : Rat} (bad : h ≤ cutoff) :
    let m : Rat := 1/3
    let t : Rat := 142/159
    49*m/20 < t ∧ 0 ≤ t/2+5*m/2-11*h/2 ∧
    0 ≤ 5*m/2-9*h/2+2*(3*m-t) := by
  dsimp [cutoff] at *
  grind

theorem exact_intersection :
    let m : Rat := 1/3
    let t : Rat := 142/159
    t/2+5*m/2-11*cutoff/2 = 0 ∧
    5*m/2-9*cutoff/2+2*(3*m-t) = 0 := by decide +kernel

/-- Homogeneous pointwise/discrete/continuous certificate. The low alternative
gives the sixth-moment height test simultaneously for all three factors. -/
theorem certified_triple {m n r t h : Rat} (mn : m ≤ n) (nr : n ≤ r)
    (box : m+n+r ≤ 1) (hh : cutoff ≤ h) :
    (t ≤ 49*m/20 ∧ t ≤ 49*n/20 ∧ t ≤ 49*r/20) ∨
    (4*m-4*h-t/2 ≤ -4*(h-cutoff) ∧ t/2+5*m/2-11*h/2 ≤ -4*(h-cutoff)) ∨
    (let d := excess (3*n-t)+excess (3*r-t)
     4*m-t-3*h+d ≤ -3*(h-cutoff) ∧ 5*m/2-9*h/2+d ≤ -3*(h-cutoff)) := by
  rcases triple_cover m t with low | ⟨lo,hi⟩ | high
  · left; grind
  · exact Or.inr (Or.inl (triple_middle (by grind) lo hi hh))
  · exact Or.inr (Or.inr (triple_high mn nr box high hh))

theorem certified_quad {m n r s t h : Rat} (mn : m ≤ n) (nr : n ≤ r) (rs : r ≤ s)
    (box : m+n+r+s ≤ 1) (top : t ≤ 1) (hh : cutoff ≤ h) :
    ((t-h)/14+5*m/7-h ≤ -15*(h-cutoff)/14) ∨
    (let d := excess (4*n-t)+excess (4*r-t)+excess (4*s-t)
     4*m-t-3*h+d ≤ -1/4 ∧ 5*m/2-9*h/2+d ≤ -1/4) := by
  rcases quad_cover m t with low | high
  · exact Or.inl (quad_pointwise low)
  · exact Or.inr (quad_high mn nr rs box high top hh)

theorem paid_losses {e p : Rat} (pos : 0 < p) (spare : 1000000*p < e) :
    -e+40*p < -p ∧ -3*e/4+40*p < -p ∧ -15*e/14+40*p < -p := by grind


/-- A moment-data witness, not an assertion about the distribution of
a Dirichlet polynomial. R is the support exponent and V the normalized level. -/
theorem eighth_moment_face :
    let m : Rat := 1/3
    let t : Rat := 142/159
    let R : Rat := 36/53
    let V : Rat := 17/318
    let s := V+m/2
    R+4*V=t ∧ R+6*V=3*m ∧ R+8*V<4*m ∧
    R+(16/3)*V=(t+6*m)/3 ∧ R ≤ t+24*m/5-8*s ∧
    R ≤ t+8*m-12*s ∧ s < 7*m/10 := by decide +kernel

section OrderedField
open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Three-factor budget for arbitrary logarithmic lengths. The two positive
parts are defined by the branch inequalities, so the shared faces are covered. -/
theorem field_triple_cover {m n r t h c dn dr : K}
    (hc : 159*c=37) (hh : c ≤ h) (order : m ≤ n) (order' : n ≤ r)
    (totalSize : m+n+r ≤ 1)
    (pn : (3*n ≤ t ∧ dn=0) ∨ (t ≤ 3*n ∧ dn=3*n-t))
    (pr : (3*r ≤ t ∧ dr=0) ∨ (t ≤ 3*r ∧ dr=3*r-t)) :
    (20*t ≤ 49*m ∧ 20*t ≤ 49*n ∧ 20*t ≤ 49*r) ∨
    (4*m-4*h-t/2 ≤ -4*(h-c) ∧ t/2+5*m/2-11*h/2 ≤ -4*(h-c)) ∨
    (4*m-t-3*h+dn+dr ≤ -3*(h-c) ∧ 5*m/2-9*h/2+dn+dr ≤ -3*(h-c)) := by
  by_cases low : 20*t ≤ 49*m
  · left; grind
  by_cases middle : t ≤ 11*c-5*m
  · right; left; grind
  · right; right
    rcases pn with hp | hp <;> rcases pr with hq | hq <;> grind

theorem field_quad_cover {m n r s t h c dn dr ds : K}
    (hc : 159*c=37) (hh : c ≤ h) (order : m ≤ n) (order' : n ≤ r)
    (order'' : r ≤ s) (totalSize : m+n+r+s ≤ 1) (height : t ≤ 1)
    (pn : (4*n ≤ t ∧ dn=0) ∨ (t ≤ 4*n ∧ dn=4*n-t))
    (pr : (4*r ≤ t ∧ dr=0) ∨ (t ≤ 4*r ∧ dr=4*r-t))
    (ps : (4*s ≤ t ∧ ds=0) ∨ (t ≤ 4*s ∧ ds=4*s-t)) :
    (t-h)/14+5*m/7-h ≤ -15*(h-c)/14 ∨
    (4*m-t-3*h+dn+dr+ds ≤ -1/4 ∧ 5*m/2-9*h/2+dn+dr+ds ≤ -1/4) := by
  by_cases low : t ≤ 15*c-10*m
  · left; grind
  · right
    rcases pn with hp | hp <;> rcases pr with hq | hq <;> rcases ps with hs | hs <;> grind

end OrderedField

end Sub320PowerSaving1Plus1
