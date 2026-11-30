import SubEighthPowerSaving1Plus1.Schedule
import Init.Grind.Ordered.Field

namespace SubEighthPowerSaving1Plus1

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

section FactorLists

open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast

theorem tiny_group (xs : List K) {p : K} (hp : 0 < p)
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

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem filter_sum (xs : List K) (f : K → Bool) :
    (xs.filter f).sum + (xs.filter (fun n => !(f n))).sum = xs.sum := by
  induction xs with
  | nil => simp; grind
  | cons x xs ih =>
    cases hx : f x <;> simp [hx, List.sum_cons] at * <;> grind

private theorem sum_floor (xs : List K) (c : K) (bound : ∀ n ∈ xs, c ≤ n) :
    (xs.length : K)*c ≤ xs.sum := by
  induction xs with
  | nil => simp [Semiring.natCast_zero, Semiring.zero_mul] <;> grind
  | cons x xs ih =>
    have first := bound x (by simp)
    have tail := ih (fun n mem => bound n (List.mem_cons_of_mem _ mem))
    simp only [List.sum_cons, List.length_cons, Semiring.natCast_succ]
    grind

/-- Exhaustive classification after dyadic normalization. A single factor or
a product of tiny factors enters the bilinear range. In the last alternative
each long factor is smooth and their number is between one and four. -/
theorem classify_box [DecidableLT K] (mob smooth : List K) {h p : K}
    (hp : 0 < p) (small : 2*p < (mob++smooth).sum) (many : (mob++smooth).sum < 5*(h-2*p))
    (over : 4*p ≤ h-2*p)
    (pos : ∀ n ∈ mob++smooth, 0 ≤ n)
    (truncated : ∀ n ∈ mob, n ≤ h-2*p) :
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
  let f : K → Bool := fun n => decide (n < 2*p)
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
    have exactSum : tiny.sum+large.sum=(mob++smooth).sum := filter_sum xs f
    have tinyNonneg := sum_floor tiny 0 (fun n mem => (low n mem).1)
    have cost := sum_floor large (h-2*p) (fun n mem => Std.le_of_lt (long n mem).2)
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
      have count : (5 : K) ≤ (large.length : K) :=
        by
          have hx := OrderedRing.natCast_le_natCast_of_le (R := K) 5 _ (show 5 ≤ large.length by omega)
          simpa only [← Semiring.ofNat_eq_natCast 5] using hx
      have := OrderedRing.mul_le_mul_of_nonneg_right count (show 0 ≤ h-2*p by grind)
      grind
  · exact Or.inl ⟨ys,zs,eq,lo,by grind⟩

end FactorLists

/-- After Fourier expansion, a reduced slope with denominator v contributes
O(B/v). There are O(v/B) off-diagonal numerators per denominator. -/
theorem reduced_ratio_square_budget (b v : Rat) :
    (v-b)+2*(b-v)=b-v := by grind

/-- Different reduced rationals have determinant of absolute value at least one.
This is the spacing input before passing to logarithms in a fixed compact interval. -/
theorem ratio_spacing {a b c d : Nat} (ne : a*d ≠ c*b) :
    1 ≤ a*d-c*b ∨ 1 ≤ c*b-a*d := by omega

theorem distinct_reduced_spacing {a b c d : Nat} (hb : 0 < b)
    (ab : b.Coprime a) (cd : d.Coprime c) (different : (a,b) ≠ (c,d)) :
    1 ≤ a*d-c*b ∨ 1 ≤ c*b-a*d := by
  apply ratio_spacing
  intro equal
  have bd : b ∣ d := ab.dvd_of_dvd_mul_left (equal ▸ Nat.dvd_mul_left b c)
  have db : d ∣ b := cd.dvd_of_dvd_mul_left (equal.symm ▸ Nat.dvd_mul_left d a)
  have denom := Nat.dvd_antisymm bd db
  subst d
  have numer := Nat.eq_of_mul_eq_mul_right hb equal
  exact different (by simp [numer])

section OrderedField

open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
/-- This identity permits both signed covariances to stay inside the same integral. -/
theorem window_covariance_identity (a c da dc : K) :
    a*c = da*c+dc*a-da*dc+(a-da)*(c-dc) := by grind

/-- Four covariance terms after expanding sqrt((T+M²)(T+N²)).
u = log_Y q, d = log_Y w, z = log_Y(MN), ell = log_Y max(M,N).
A p/30 allowance covers the divisor and spacing losses. -/
theorem covariance_terms {h p u d t z ell : K} (pos : 0 < p)
    (tiny : 100*p < h) (modulus : u ≤ p) (outer : 4*p ≤ u+d+h)
    (time : t ≤ 1+d+p/3) (productLen : z ≤ 1+p/100)
    (balanced : ell ≤ h+t/2-20*p) :
    u+t-1-d-h+p/30 ≤ -p ∧
    u+ell+t/2-1-d-h+p/30 ≤ -p ∧
    u+z-1-d-h+p/30 ≤ -p := by grind

theorem covariance_diagonals {h p u d t ell : K} (pos : 0 < p)
    (hcap : h ≤ 1/4) (modulus : u ≤ p)
    (inner : u+d ≤ -p) (time : t ≤ 1+d+p/3)
    (balanced : ell ≤ h+t/2-20*p) :
    u+t-1+p/30 ≤ -3*p/5 ∧ u+ell-1+p/30 ≤ -3*p/5 := by grind

/-- Four long factors split into two pairs. Attach the tiny factors to either pair. -/
theorem four_factor_pairs {h p t x₁ x₂ x₃ x₄ n : K}
    (p0 : 0 ≤ p) (margin : 1000000*p ≤ h-1/5) (time : 1-h ≤ t)
    (sum : n+x₁+x₂+x₃+x₄ ≤ 1+p/100) (small : 0 ≤ n)
    (a : h-2*p ≤ x₁) (b : h-2*p ≤ x₂)
    (c : h-2*p ≤ x₃) (d : h-2*p ≤ x₄) :
    n+x₁+x₂ ≤ h+t/2-20*p ∧ x₃+x₄ ≤ h+t/2-20*p := by grind

/-- In the low branch t is small, and the squared length of each single
factor exceeds T by at most Y^(42p). All comparisons include shared faces. -/
theorem triple_partition {h p t x₁ x₂ x₃ n : K} (p0 : 0 ≤ p)
    (margin : 1000000*p ≤ h-1/5) (time : 1-h ≤ t)
    (totalLo : 1-4*p ≤ x₁+x₂+x₃) (totalHi : n+x₁+x₂+x₃ ≤ 1+p/100)
    (small : 0 ≤ n) (o₁ : x₁ ≤ x₂) (o₂ : x₂ ≤ x₃) (first : h-2*p ≤ x₁) :
    (x₃ ≤ h+t/2-20*p ∧ n+x₁+x₂ ≤ h+t/2-20*p) ∨
    (t ≤ 4/3-2*h+45*p ∧ 2*x₁ ≤ t+42*p ∧ 2*x₂ ≤ t+42*p ∧ 2*x₃ ≤ t+42*p) := by
  by_cases high : 1+p-x₃ ≤ h+t/2-20*p
  · left; grind
  · right; grind

/-- Translation of an occupied time bin into the signed-window variance budget.
R is the logarithm of the measure, f the normalized level, F the sum of levels. -/
theorem occupied_bin {p h t f F R b m : K} (p0 : 0 ≤ p)
    (dense : 1-25*p ≤ R+2*F) (geom : h+t-1-p ≤ b)
    (moment : R+b+4*f ≤ t+81*p ∨ R+b+4*f ≤ 2*m+81*p) (sq : 2*m ≤ t+42*p) :
    h-155*p ≤ 2*F-4*f := by
  rcases moment with h | h <;> grind

/-- Eliminate the diagonal alternative in the classical large-values estimate
for the complementary product of two factors. -/
theorem complementary_reflection {p t m f F R n : K}
    (tiny : 27*p < 1/1500) (smooth : 1/1500 ≤ m-2*f)
    (dense : 1-25*p ≤ R+2*F) (len : n ≤ 1+p-m)
    (values : R ≤ n-2*(F-f)+p ∨ R ≤ t+n-6*(F-f)+p) :
    4*F-6*f ≤ t-m+27*p := by
  rcases values with h | h <;> grind

/-- A linear combination of all three variance and all three reflection
inequalities. The right side includes the modulus and window overheads. -/
theorem triple_elimination {p h t m₁ m₂ m₃ f₁ f₂ f₃ F : K}
    (sumF : F=f₁+f₂+f₃) (sumM : 1-4*p ≤ m₁+m₂+m₃)
    (height : t ≤ 4/3-2*h+45*p)
    (v₁ : h-155*p ≤ 2*F-4*f₁) (v₂ : h-155*p ≤ 2*F-4*f₂)
    (v₃ : h-155*p ≤ 2*F-4*f₃)
    (r₁ : 4*F-6*f₁ ≤ t-m₁+27*p) (r₂ : 4*F-6*f₂ ≤ t-m₂+27*p)
    (r₃ : 4*F-6*f₃ ≤ t-m₃+27*p) :
    15*h ≤ 3+1615*p := by grind

theorem triple_strict {h p : K} (p0 : 0 ≤ p) (slackP : 1000000*p < h-1/5) :
    3+1615*p < 15*h := by grind

/-- Input tests on one factor and its complementary product at a common level. -/
def LevelTests (p t B F R m f : K) : Prop :=
  1/1500 ≤ m-2*f ∧
  (R+B+4*f ≤ t+81*p ∨ R+B+4*f ≤ 2*m+81*p) ∧
  (R ≤ 1+2*p-m-2*(F-f) ∨ R ≤ t+1+2*p-m-6*(F-f))

/-- Every triple either admits the covariance splitting, or its common occupied
level has a strict saving. The input is shared by all three factor tests. -/
theorem complete_triple_cover {h p t n m₁ m₂ m₃ f₁ f₂ f₃ F R B : K}
    (pos : 0 < p) (slackP : 1000000*p < h-1/5) (tiny : 27*p < 1/1500)
    (height : 1-h ≤ t) (width : h+t-1-p ≤ B) (rem : 0 ≤ n)
    (totalLo : 1-4*p ≤ m₁+m₂+m₃) (totalHi : n+m₁+m₂+m₃ ≤ 1+p/100)
    (o₁ : m₁ ≤ m₂) (o₂ : m₂ ≤ m₃) (first : h-2*p ≤ m₁)
    (levels : F=f₁+f₂+f₃)
    (a : LevelTests p t B F R m₁ f₁) (b : LevelTests p t B F R m₂ f₂)
    (c : LevelTests p t B F R m₃ f₃) :
    (m₃ ≤ h+t/2-20*p ∧ n+m₁+m₂ ≤ h+t/2-20*p) ∨ R+2*F < 1-25*p := by
  have hp : 0 ≤ p := by grind
  obtain high | ⟨top,sq₁,sq₂,sq₃⟩ :=
    triple_partition hp (Std.le_of_lt slackP) height totalLo totalHi rem o₁ o₂ first
  · exact Or.inl high
  right
  apply Classical.byContradiction
  intro counter
  have dense : 1-25*p ≤ R+2*F := by grind
  have single {m f : K} (test : LevelTests p t B F R m f) (sq : 2*m ≤ t+42*p) :
      h-155*p ≤ 2*F-4*f ∧ 4*F-6*f ≤ t-m+27*p := by
    obtain ⟨cap,var,refl⟩ := test
    refine ⟨occupied_bin hp dense width var sq, ?_⟩
    apply complementary_reflection (n := 1+p-m) tiny cap dense (by grind)
    rcases refl with l | r
    · left; grind
    · right; grind
  obtain ⟨v₁,r₁⟩ := single a sq₁
  obtain ⟨v₂,r₂⟩ := single b sq₂
  obtain ⟨v₃,r₃⟩ := single c sq₃
  have bad := triple_elimination levels totalLo top v₁ v₂ v₃ r₁ r₂ r₃
  exact (Std.not_le_of_gt (triple_strict hp slackP)) bad

/-- The limiting closed failure polytope has just one point. -/
theorem closed_failure_point {h t m₁ m₂ m₃ f₁ f₂ f₃ F R : K}
    (base : 1/5 ≤ h) (sumM : m₁+m₂+m₃=1) (o₁ : m₁ ≤ m₂) (o₂ : m₂ ≤ m₃)
    (low : m₃+t/2+h ≤ 1) (sumF : F=f₁+f₂+f₃) (mass : 1 ≤ R+2*F)
    (v₁ : R+h-1+4*f₁ ≤ 0) (v₂ : R+h-1+4*f₂ ≤ 0) (v₃ : R+h-1+4*f₃ ≤ 0)
    (_r₁ : R ≤ t+1-m₁-6*(F-f₁)) (_r₂ : R ≤ t+1-m₂-6*(F-f₂))
    (r₃ : R ≤ t+1-m₃-6*(F-f₃)) :
    h=1/5 ∧ t=14/15 ∧ m₁=1/3 ∧ m₂=1/3 ∧ m₃=1/3 ∧
    f₁=1/10 ∧ f₂=1/10 ∧ f₃=1/10 ∧ R=2/5 := by
  repeat' apply And.intro
  all_goals apply Std.le_antisymm <;> grind

end OrderedField

theorem critical_witness :
    let h : Rat := 1/5
    let t : Rat := 14/15
    let m : Rat := 1/3
    let f : Rat := 1/10
    let R : Rat := 2/5
    R+6*f=1 ∧ 1-m=h+t/2 ∧ R+h+t-1+4*f=t ∧
    R=t+2*m-12*f ∧ h+t-1=2/15 ∧ 1-h<t ∧ t<1 := by decide +kernel

theorem old_triple_removed :
    (37/159+(142/159)/2-2/3 : Rat)=2/159 := by decide +kernel

theorem ordinary_dual_sixth {m t : Rat} (lo : 2*m ≤ t) :
    m ≤ 3*(t-m)-t := by grind

/-- Scaling all three positive inputs by L scales a triple mass by L³.
The square in the window estimate scales by L⁶. -/
theorem first_moment_scaling (k : Nat) (big : 1 < k) : k^3 < k^6 := by
  have h := Nat.pow_lt_pow_right big (show 3 < 6 by decide)
  exact h

end SubEighthPowerSaving1Plus1
