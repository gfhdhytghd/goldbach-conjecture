import SubEighthPowerSaving1Plus1.Schedule
import Init.Grind.Ordered.Field

namespace SubEighthPowerSaving1Plus1

open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- The two ends in the bilinear alternative are actual complementary lists. -/
def PhysicalCover (smooth : K → Prop) (xs : List K) : Prop :=
  (∃ x rest, xs = x :: rest ∧ 3 ≤ 5*x ∧ smooth x) ∨
  (∃ left right, xs = left ++ right ∧ 2 ≤ 5*left.sum ∧ 5*left.sum ≤ 3) ∨
  (∃ x z rest, xs = x :: z :: rest ∧ smooth x ∧ smooth z ∧
    z ≤ x ∧ 3 ≤ 5*(x+z) ∧ 5*rest.sum ≤ 2)

private theorem choose_prefix (xs : List K) (acc : K)
    (low : 5*acc < 2) (enough : 2 ≤ 5*(acc+xs.sum))
    (steps : ∀ x ∈ xs, 5*x ≤ 1) :
    ∃ left right, xs = left ++ right ∧
      2 ≤ 5*(acc+left.sum) ∧ 5*(acc+left.sum) ≤ 3 := by
  induction xs generalizing acc with
  | nil => simp only [List.sum_nil] at enough; grind
  | cons z zs ih =>
    have step := steps z (by simp)
    by_cases hit : 2 ≤ 5*(acc+z)
    · exact ⟨[z],zs,rfl,by simp only [List.sum_cons,List.sum_nil]; grind⟩
    · have more : 2 ≤ 5*(acc+z+zs.sum) := by simp only [List.sum_cons] at enough; grind
      obtain ⟨left,right,eq,lo,hi⟩ := ih (acc+z) (by grind) more
        (fun x hx => steps x (List.mem_cons_of_mem _ hx))
      exact ⟨z::left,right,by simp [eq],by simp only [List.sum_cons]; grind⟩

/-- Order-six Heath-Brown boxes in decreasing order. Only the cutoff on
non-smooth factors is used. Equal lengths and zero exponents are allowed. -/
theorem ordered_physical_cover (xs : List K) (smooth : K → Prop)
    (norm : xs.sum = 1) (ord : xs.Pairwise fun x z => z ≤ x)
    (cut : ∀ x ∈ xs, 1 ≤ 5*x → smooth x) : PhysicalCover smooth xs := by
  cases xs with
  | nil => simp only [List.sum_nil] at norm; grind
  | cons x tail =>
    by_cases big : 3 ≤ 5*x
    · exact Or.inl ⟨x,tail,rfl,big,cut x (by simp) (by grind)⟩
    by_cases mid : 2 ≤ 5*x
    · exact Or.inr (Or.inl ⟨[x],tail,rfl,by simp only [List.sum_cons,List.sum_nil]; grind⟩)
    cases tail with
    | nil => simp only [List.sum_cons,List.sum_nil] at norm; grind
    | cons z rest =>
      have xz := (List.pairwise_cons.mp ord).1 z (by simp)
      by_cases pair : 3 ≤ 5*(x+z)
      · have sx := cut x (by simp) (by grind)
        have sz := cut z (by simp) (by grind)
        simp only [List.sum_cons] at norm
        exact Or.inr (Or.inr ⟨x,z,rest,rfl,sx,sz,xz,pair,by grind⟩)
      by_cases enough : 2 ≤ 5*(x+z)
      · exact Or.inr (Or.inl ⟨[x,z],rest,rfl,by simp only [List.sum_cons,List.sum_nil]; grind⟩)
      have hz : 5*z ≤ 1 := by grind
      have more : 2 ≤ 5*(x+(z::rest).sum) := by simp only [List.sum_cons] at norm ⊢; grind
      obtain ⟨left,right,eq,lo,hi⟩ := choose_prefix (z::rest) x (by grind) more (by
        intro u hu
        rcases List.mem_cons.mp hu with rfl | mem
        · exact hz
        · have := (List.pairwise_cons.mp (List.pairwise_cons.mp ord).2).1 u mem
          grind)
      exact Or.inr (Or.inl ⟨x::left,right,by simp [eq],by simp only [List.sum_cons]; grind⟩)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem sum_permutation {xs ys : List K} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ left right => exact left.trans right

/-- The permutation and all factors chosen by the cover are produced from
the original Möbius and smooth factor lists. -/
theorem order_six_cover (mob sm : List K)
    (norm : (mob++sm).sum=1) (cut : ∀ x ∈ mob, 5*x < 1) :
    ∃ xs, xs.Perm (mob++sm) ∧ PhysicalCover (· ∈ sm) xs := by
  classical
  let cmp (x z : K) := decide (z ≤ x)
  let xs := (mob++sm).mergeSort cmp
  have perm : xs.Perm (mob++sm) := List.mergeSort_perm _ _
  have ordered : xs.Pairwise fun x z => z ≤ x := by
    have h := List.pairwise_mergeSort (le := cmp) (fun a b c => by simp [cmp]; grind)
      (fun a b => by simp [cmp]; grind) (mob++sm)
    simpa only [xs,cmp,decide_eq_true_eq] using h
  refine ⟨xs,perm,ordered_physical_cover xs _ ((sum_permutation perm).trans norm) ordered ?_⟩
  intro x hx long
  rcases List.mem_append.mp (perm.mem_iff.mp hx) with h | h
  · have := cut x h; grind
  · exact h

/-- x is the logarithm of the smaller of the two remaining smooth factors,
r the frozen complement. Q and L are logarithms of the unrounded MSTT
denominator scale and the progression length. -/
theorem hyperbola_dimensions {a y r x Q L : K} (pos : 0 ≤ a) (hy : 5*y=3+5*a)
    (hr : 5*r ≤ 2) (hq : 4*Q=4*x-(1+y-2*r)) (hlen : 4*L=3*y-1-2*r) :
    3*a ≤ 4*L ∧ L=y-r+Q-x ∧
    (Q ≤ 0 → 3*a ≤ 4*(y-r-x)) ∧
    (0 ≤ Q → x-(y-r) ≤ Q ∧ 4*Q=4*x-((1-r)+(y-r)) ∧
      4*(y-r)-((1-r)+(y-r))=4*L) := by grind

theorem physical_bilinear {a y m : K} (hy : 5*y=3+5*a)
    (large : 1 ≤ 2*m) (upper : 5*m ≤ 3) :
    a ≤ y-m ∧ 1+10*a ≤ 10*(y-(1-m)) ∧
    m+(1-m)+(y-m)+(y-(1-m))=2*y := by grind

/-- Congruence-restricted Poisson triangle, and the diagonal remaining
if Cauchy is taken after freezing a single smooth factor (q=1). -/
theorem poisson_budgets {m k y a : K} (small : 4*m+2*k ≤ 4*y-a)
    (height : a ≤ 2*k) :
    4*(m+k/2-y) ≤ -a ∧ 4*(-k/2) ≤ -a ∧
    2*(y-m-k/2)+2*m+(k+m-y)-2*y=m-y := by grind

/-- b is the logarithm of the slope denominator in a Farey sector. -/
theorem tangent_coefficient {x r y Q L b c η : K} (near : Q-η ≤ b) (top : b ≤ Q)
    (hq : 4*Q=4*x-(1+y-2*r)) (hl : 4*L=3*y-1-2*r)
    (hc : c=1-2*x+2*b+2*L-y) :
    c=2*(b-Q) ∧ -2*η ≤ c ∧ c ≤ 0 := by grind

/-- Exponents inside the three explicit derivative-test powers.
jL is the derivative order times the logarithmic progression length. -/
theorem derivative_numerators {a L jL f loss : K}
    (pos : 0 ≤ a) (cap : 100*a ≤ 1) (len : a ≤ 2*L) (jlen : 2 ≤ jL)
    (lo : 1 ≤ 32*f) (hi : f ≤ 1) (penalty : 100*loss ≤ a) :
    3*a ≤ 10*(L-loss) ∧ 9 ≤ 10*(jL-f-loss) ∧
    1 ≤ 40*(f-loss) := by grind

theorem short_bulk {a k l : Rat} (apos : 0 ≤ a) (cap : a ≤ 1/100)
    (tiny : l ≤ a/1000000) (capK : k ≤ (3/5+a)-(boundary+a)+8*l) :
    let y := 3/5+a
    2*y-2.01*(k+2*l) ≥ 1/25 ∧ 2*y-2.5*(k+2*l) ≥ a ∧
    y-k-2*l ≥ 1/25 ∧ 2.01*(k+2*l)<2 := by
  dsimp only [boundary] at *
  grind

/-- Middle-strip slope comparison without replacing the exponent by its
critical-line value. E is the long exponent including the curvature. -/
theorem low_middle {u t y k l a E : K} (lo : 1 ≤ 5*u) (cap : 100*(t+2*l) ≤ 47)
    (geometry : t=1-y+k) (hy : 5*y=3+5*a)
    (he : 2*(1+u)*E=6*(t+2*l)*u-2*(1+u)*u-k*(1+u)) :
    2*E ≤ -a+2*l := by
  have nonpos : 5*(t+2*l)-2-2*u ≤ 0 := by grind
  have prod := OrderedRing.mul_nonneg (show 0 ≤ 5*u-1 by grind)
    (show 0 ≤ 2+2*u-5*(t+2*l) by grind)
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos (show 0 < 1+u by grind) (show 0 < 2*E+a-2*l by grind)
  have corr := congrArg (fun v : K => v*(1+u)) hy
  rw [geometry] at *
  grind

theorem low_outer_strips {a y k t l u : Rat} (lo : 0 ≤ a)
    (hy : y=3/5+a) (bound : k ≤ 1/16) (ht : t=1-y+k)
    (tiny : l ≤ a/1000000) (upos : 0 ≤ u) :
    t+2*l ≤ 47/100 ∧ 2.01*(t+2*l)*u-u-k/2 ≤ -k/2 ∧
    (1/2 ≤ u → t+2*l-u-k/2 ≤ -1/16) := by
  have coef : 2.01*(t+2*l) ≤ 1 := by grind
  have := Rat.mul_le_mul_of_nonneg_right coef upos
  grind

/-- Exact obstruction to the low-offset shortcut with σ=1/5. -/
theorem low_offset_counterexample :
    (3*(3/5)*(1/3)/(1+1/3)-1/3-(1/5)/2 : Rat)=1/60 := by decide +kernel

/-- Each side of a physical bilinear grouping of five equal factors has a
whole number of fifths. At the boundary one side has size at least 3/5. -/
theorem quintuple_boundary (n : Nat) (hn : n ≤ 5) :
    3 ≤ n ∨ 3 ≤ 5-n := by omega

theorem quintuple_other_tests :
    (3/5-(1-1/5) : Rat) < 0 ∧ (3*(3/5)-1-2*(1-2/5) : Rat) < 0 ∧
    (3/5 : Rat) = 1-2/5 := by decide +kernel

theorem strict_low_offset_counterexample :
    (1-61/100+1/5 : Rat) < 61/100 ∧
    (3*(59/100)*(1/3)/(1+1/3)-1/3-(1/5)/2 : Rat)=11/1200 := by decide +kernel

/-- Elimination of the auxiliary physical scale works for real exponents
as well as for rational exponents. -/
theorem field_joint_threshold {b : K} :
    (∃ y : K, 3 < 5*y ∧ y < 5*b) ↔ 3 < 25*b := by
  constructor
  · rintro ⟨_,_,_⟩; grind
  · intro better
    exact ⟨3/5+(b-3/25), by grind, by grind⟩

/-- All high-offset branches, with actual disjoint factors and a positive
length for the coordinate or for the lattice progression. The logarithm
of the Poisson dual length before the progression restriction is k+m-y+log q. -/
theorem high_phase_cover (mob sm : List K) {a y k : K}
    (positive : 0 < a) (cap : 100*a ≤ 1) (offset : 1 ≤ 16*k)
    (hy : 5*y=3+5*a) (norm : (mob++sm).sum=1) (cut : ∀ x ∈ mob, 5*x < 1) :
    ∃ xs, xs.Perm (mob++sm) ∧ (
      (∃ x rest, xs=x::rest ∧ x ∈ sm ∧
        ((4*(rest.sum+k/2-y) ≤ -a ∧ 4*(-k/2) ≤ -a) ∨ 1+5*a ≤ 5*(y-rest.sum))) ∨
      (∃ left right, xs=left++right ∧
        a ≤ y-left.sum ∧ a ≤ y-right.sum) ∨
      (∃ x z rest, xs=x::z::rest ∧ x ∈ sm ∧ z ∈ sm ∧ z ≤ x ∧
        let r := rest.sum
        let Q := z-(1+y-2*r)/4
        let L := (3*y-1-2*r)/4
        (Q ≤ 0 ∧ 3*a ≤ 4*(y-r-z)) ∨
        (0 ≤ Q ∧ z-(y-r) ≤ Q ∧ 3*a ≤ 4*L ∧ L=y-r+Q-z))) := by
  obtain ⟨xs,perm,case1 | case2 | case3⟩ := order_six_cover mob sm norm cut
  · obtain ⟨x,rest,eq,big,hs⟩ := case1
    have total := (sum_permutation perm).trans norm
    rw [eq,List.sum_cons] at total
    refine ⟨xs,perm,Or.inl ⟨x,rest,eq,hs,?_⟩⟩
    by_cases triangle : 4*(rest.sum+k/2-y) ≤ -a
    · left; grind
    · right; grind
  · obtain ⟨ls,rs,eq,lo,hi⟩ := case2
    have total := (sum_permutation perm).trans norm
    have appendSum (l r : List K) : (l++r).sum=l.sum+r.sum := by
      induction l with
      | nil => simp only [List.nil_append,List.sum_nil]; grind
      | cons _ _ ih => simp only [List.cons_append,List.sum_cons,ih]; grind
    rw [eq,appendSum] at total
    exact ⟨xs,perm,Or.inr (Or.inl ⟨ls,rs,eq,by grind⟩)⟩
  · obtain ⟨x,z,rest,eq,hx,hz,ord,_,hr⟩ := case3
    refine ⟨xs,perm,Or.inr (Or.inr ⟨x,z,rest,eq,hx,hz,ord,?_⟩)⟩
    dsimp only
    by_cases small : z-(1+y-2*rest.sum)/4 ≤ 0
    · left; grind
    · right; grind

/-- In a dyadic bin of slope denominators there are X^b denominator
choices. Multiplying by the number of numerators, progressions, and the
length recovers the physical point budget with gain Q-b. -/
theorem tangent_count {x r y Q L b η : K} (scale : L=y-r+Q-x) :
    b+(1-r-2*x+b)+(3*x-(1-r)-2*Q-b)+L=y-r+(b-Q) ∧
    (b ≤ Q-η → b+(1-r-2*x+b)+(3*x-(1-r)-2*Q-b)+L ≤ y-r-η) := by grind

theorem balanced_triple_tangent :
    ((3*(3/5)-1-2*(1/3))/4 : Rat)=1/30 ∧
    (1/3-(1+3/5-2*(1/3))/4 : Rat)=1/10 ∧ (2/3-3/5 : Rat)=1/15 := by decide +kernel

/-- Multiplying the derivative losses by 2^j clears the exponentially small
saving. The input ds denotes 2^j times the scheduled physical saving. -/
theorem cleared_derivative_rate {a j ds : K} (jpos : 0 ≤ j) (dspos : 0 < ds)
    (cap : 100*a ≤ 1) (scale : 1000000000000*(j+1)*ds=a) :
    100*ds < 6*a/10 ∧ 100*ds < 9/10 ∧ 100*ds < 2/40 := by
  have := OrderedRing.mul_nonneg jpos (show 0 ≤ ds by grind)
  grind

/-- Denominator-one central middle-strip limiting calculation using the
fixed-modulus slope 30/13. A positive margin pays the small modulus loss. -/
theorem central_character_slope (y : Rat) :
    1-30/13*(1-y)=(30*y-17)/13 ∧
    (0 < 1-30/13*(1-y) ↔ 17/30 < y) := by grind

theorem outer_bulk_margin {a v u : Rat} (lo : 0 < a) (tiny : v ≤ a)
    (middle : 1/5 ≤ u) : v/25 < a*u := by
  have := Rat.mul_le_mul_of_nonneg_left middle (Rat.le_of_lt lo)
  grind

private theorem loss_prod_unit (xs : List Rat) (bounds : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ xs.prod ∧ xs.prod ≤ 1 := by
  induction xs with
  | nil => simp <;> decide
  | cons x xs ih =>
    obtain ⟨lo,hi⟩ := bounds x (by simp)
    obtain ⟨plo,phi⟩ := ih fun u hu => bounds u (List.mem_cons_of_mem _ hu)
    have := Rat.mul_le_mul_of_nonneg_right hi plo
    simpa only [List.prod_cons] using
      And.intro (Rat.mul_nonneg lo plo) (show x*xs.prod ≤ 1 by grind)

theorem chord_factor (xs : List Rat) {v : Rat} (hv : v ∈ xs)
    (bounds : ∀ x ∈ xs, 0 ≤ x ∧ x ≤ 1) : xs.prod ≤ v := by
  induction xs with
  | nil => simp at hv
  | cons x xs ih =>
    obtain ⟨lo,hi⟩ := bounds x (by simp)
    have tail := fun u (hu : u ∈ xs) => bounds u (List.mem_cons_of_mem _ hu)
    obtain ⟨plo,phi⟩ := loss_prod_unit xs tail
    simp only [List.prod_cons]
    rcases List.mem_cons.mp hv with eq | mem
    · have := Rat.mul_le_mul_of_nonneg_left phi lo
      grind
    · have := ih mem tail
      have := Rat.mul_le_mul_of_nonneg_right hi plo
      grind

/-- At the midpoint of a multiplicative lattice chord the normalized
endpoint product has a factor 1-z² in each coordinate. -/
theorem chord_coordinate (z : Rat) : (1-z)*(1+z)=1-z*z := by grind

theorem chord_width {delta z : Rat} (comparison : (1-delta)*(1-delta) ≤ 1-z*z) :
    z*z ≤ 2*delta := by
  have hd : 0 ≤ delta*delta := by
    by_cases sign : 0 ≤ delta
    · exact Rat.mul_nonneg sign sign
    · have := Rat.mul_nonneg (by grind : 0 ≤ -delta) (by grind : 0 ≤ -delta)
      grind
  grind

end SubEighthPowerSaving1Plus1
