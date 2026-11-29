import AsymmetricHarmanShort1Plus1.Primes
import AsymmetricHarmanShort1Plus1.ArcBounds

namespace AsymmetricHarmanShort1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def energy (xs : List Nat) (f : Nat → K) := total xs fun n => (f n)^2

/-- In the centered application the real part is the minor coefficient (symmetric arcs).
The localized case takes absolute transforms on the minor set and the smoothed kernel inequality. -/
inductive MinorControl (xs : List Nat) (h : Nat) (r : Nat → K) (cap : K) : Shape → Prop
  | centered {T : Type} (s : FourierSpace K) (v : s.V) (m : PositiveIntegral T K)
      (f2 g2 : T → K) (peak mass : K)
      (valid_f : m.valid f2) (valid_g : m.valid g2)
      (coordinates : ∀ n ∈ xs, r n = reCoeff s v n)
      (prod : s.inner v v = m.sum (fun t => g2 t * f2 t))
      (nonneg : ∀ t, 0 ≤ f2 t) (sup : ∀ t, g2 t ≤ peak^2)
      (parseval : m.sum f2 ≤ mass) (bound : peak^2 * mass ≤ cap) :
      MinorControl xs h r cap .centered
  | localized (y : Nat) {T : Type} (m : PositiveIntegral T K) (near : T → PositiveIntegral T K)
      (f g : T → K) (bf bg jf k : K) (hf : m.valid f) (hg : m.valid g)
      (compatible : ∀ t u, m.valid u → (near t).valid u)
      (valid_near : m.valid (fun t => (near t).sum (fun u => f u*g u)))
      (pbf : 0 < bf) (pbg : 0 < bg) (pjf : 0 < jf)
      (pk : 0 ≤ k*(h : K)) (pf : ∀ t, 0 ≤ f t) (pg : ∀ t, 0 ≤ g t)
      (global_f : m.sum (fun t => (f t)^2) ≤ bf^2)
      (global_g : m.sum (fun t => (g t)^2) ≤ bg^2)
      (subset : ∀ t, (near t).sum (fun u => (g u)^2) ≤ m.sum (fun u => (g u)^2))
      (local_f : ∀ t, (near t).sum (fun u => (f u)^2) ≤ jf^2)
      (kernel : energy xs r ≤ k*(h : K)*m.sum (fun t => f t*g t*(near t).sum (fun u => f u*g u)))
      (bound : k*(h : K)*(bf*bg)*(jf*bg) ≤ cap) :
      MinorControl xs h r cap (.dyadic y)

theorem minor_energy {xs : List Nat} {h : Nat} {r : Nat → K} {cap : K} {kind : Shape}
    (nd : xs.Nodup) (hc : MinorControl xs h r cap kind) : energy xs r ≤ cap := by
  cases hc with
  | centered s v m f2 g2 peak mass hf hg coords prod pos sup parseval bound =>
    have each (i : Nat) (hi : i ∈ xs) : (r i)^2 ≤ (reCoeff s v i)^2+(imCoeff s v i)^2 := by
      rw [coords i hi]
      have := OrderedRing.sq_nonneg (a := imCoeff s v i)
      grind
    exact Std.le_trans (total_le each) (Std.le_trans
      (asymmetric_bessel_parseval s v m xs nd f2 g2 peak mass hf hg prod pos sup parseval) bound)
  | localized y m near f g bf bg jf k hf hg compat vn pbf pbg pjf pk pf pg gf gg sub lf ker bound =>
    exact Std.le_trans (localized_asymmetric_bound m near f g hf hg compat vn pbf pbg pjf pk pf pg gf gg sub lf ker) bound

/-- Integer logarithmic loss. This is comparable to (log x)^a at fixed a. -/
def logPower (x a : Nat) := (x.log2+1)^a

/-- Concrete arithmetic inputs on one block. The minor coefficient is forced to be
the mixed convolution minus the stated major coefficient. -/
structure BlockBounds (log : Nat → K) (kind : Shape) (x h a C : Nat) where
  rho : Nat → K
  main : Nat → K
  major : Nat → K
  d : K
  cap : K
  lower : ∀ i, rho i ≤ cutWeight (rightMask kind x h) log i
  positive : 0 < d
  main_floor : ∀ n ∈ window x h, 2*d < main n
  power_cost : ∀ n ∈ window x h, powerBudget log n ≤ d
  minor : MinorControl (window x h) h
    (fun n => conv (cutWeight (leftMask kind x h) log) rho n - major n) cap kind
  major_saving : energy (window x h) (fun n => major n-main n)*(logPower x a : K)
      ≤ (C : K)*(h : K)*d^2
  minor_saving : cap*(logPower x a : K) ≤ (C : K)*(h : K)*d^2

theorem count_true_primes (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) {kind : Shape} {x h a C : Nat}
    (b : BlockBounds log kind x h a C) :
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length * logPower x a ≤ 4*C*h ∧
      ∀ n ∈ window x h, n ∉ E → representation kind n h := by
  classical
  let xs := window x h
  let F := cutWeight (leftMask kind x h) log
  let delta := fun n => conv F b.rho n - b.main n
  let r := fun n => conv F b.rho n - b.major n
  let majorErr := fun n => b.major n - b.main n
  let E := outliers xs delta b.d
  have hc : energy xs r ≤ b.cap := minor_energy (window_nodup _ _) b.minor
  have each (n : Nat) : (delta n)^2 ≤ 2*((majorErr n)^2+(r n)^2) := by
    have := OrderedRing.sq_nonneg (a := majorErr n-r n)
    have eq : delta n = majorErr n + r n := by dsimp [delta, majorErr, r]; grind
    rw [eq]
    grind
  have square := total_le (xs := xs) (fun n _ => each n)
  rw [total_split] at square
  have charge := Std.le_trans (outlier_charge xs delta (Std.le_of_lt b.positive)) square
  let L : K := (logPower x a : K)
  have scaled := OrderedRing.mul_le_mul_of_nonneg_right charge
    (OrderedRing.natCast_nonneg (R := K) (a := logPower x a))
  have scaledMinor := OrderedRing.mul_le_mul_of_nonneg_right hc
    (OrderedRing.natCast_nonneg (R := K) (a := logPower x a))
  change (E.length : K)*b.d^2*L ≤ 2*(energy xs majorErr + energy xs r)*L at scaled
  change energy xs r*L ≤ b.cap*L at scaledMinor
  have maj : energy xs majorErr * L ≤ (C : K)*(h : K)*b.d^2 := b.major_saving
  have mi : b.cap*L ≤ (C : K)*(h : K)*b.d^2 := b.minor_saving
  have scalar : (E.length : K)*L ≤ 4*(C : K)*(h : K) := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right
      (show 0 < b.d^2 by have := OrderedRing.mul_pos b.positive b.positive; grind)).mp
    grind
  have count : E.length * logPower x a ≤ 4*C*h := by
    apply Classical.byContradiction
    intro no
    have cast := OrderedRing.natCast_lt_natCast_of_lt (R := K) _ _ (Nat.lt_of_not_ge no)
    simp only [Semiring.natCast_mul] at cast
    change _ * _ * _ < (E.length : K)*L at cast
    have four : ((4 : Nat) : K) = 4 := by grind
    grind
  refine ⟨E, List.filter_sublist.subset, List.Pairwise.filter _ (window_nodup _ _), count, ?_⟩
  intro n hn good
  obtain ⟨hx,_,h4,_⟩ := mem_window.mp hn
  have close : ¬(delta n < -b.d ∨ b.d < delta n) := by
    intro bad
    exact good (List.mem_filter.mpr ⟨hn, decide_eq_true bad⟩)
  have mass := prime_mass_from_minorant kind log pos mono (by omega : 0 < n) b.lower
  have floor := b.main_floor n hn
  have cost := b.power_cost n hn
  change conv F b.rho n - powerBudget log n ≤ primeConvolution kind log x h n at mass
  dsimp only [delta] at close
  apply prime_pair_of_positive kind log hx
  grind

/-- Bracket an arbitrary fixed real exponent by two positive rationals using integer powers. -/
def WindowBracket (lo hi : Rat) (x h : Nat) : Prop :=
  x^lo.num.toNat ≤ h^lo.den ∧ h^hi.den ≤ x^hi.num.toNat

def FloorPower (y : Rat) (x Y : Nat) : Prop :=
  Y^y.den ≤ x^y.num.toNat ∧ x^y.num.toNat < (Y+1)^y.den

/-- An estimate at every precision and every sufficiently large integer start.
The same support is used for the entire window. -/
def AnalyticEstimates (log : Nat → K) (lo hi : Rat) (region : Nat → Shape → Prop) : Prop :=
  ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h : Nat, x₀ ≤ x → WindowBracket lo hi x h →
    ∃ kind, region x kind ∧ Nonempty (BlockBounds log kind x h a C)

def WindowGoldbach (lo hi : Rat) (region : Nat → Shape → Prop) : Prop :=
  ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h : Nat, x₀ ≤ x → WindowBracket lo hi x h →
    ∃ kind, region x kind ∧ ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧
      E.length * logPower x a ≤ C*h ∧ ∀ n ∈ window x h, n ∉ E → representation kind n h

theorem goldbach_of_estimates (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) {lo hi : Rat} {region : Nat → Shape → Prop}
    (est : AnalyticEstimates log lo hi region) : WindowGoldbach lo hi region := by
  intro a
  obtain ⟨C,x₀,blocks⟩ := est a
  refine ⟨4*C,x₀,fun x h hx bracket => ?_⟩
  obtain ⟨kind,reg,⟨b⟩⟩ := blocks x h hx bracket
  exact ⟨kind,reg,count_true_primes log pos mono b⟩

def centeredRegion (_ : Nat) (s : Shape) := s = .centered

def dyadicRegion (y : Rat) (x : Nat) (s : Shape) := ∃ Y, FloorPower y x Y ∧ s = .dyadic Y

def CenteredInput (log : Nat → K) (threshold : Rat) : Prop :=
  ∀ lo hi : Rat, threshold < lo → lo ≤ hi → hi < 1 → AnalyticEstimates log lo hi centeredRegion

def LocalizedInput (log : Nat → K) : Prop :=
  ∀ lo hi y : Rat, 21/40 < y → y < 1 → lo ≤ hi → hi < y → (8/33)*y < lo →
    AnalyticEstimates log lo hi (dyadicRegion y)

/-- This implication at 17/30 leaves the Fourier-uniform centered minorant as an input. -/
theorem centered_17_30_of_arc_estimates (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) (est : CenteredInput log (17/30))
    {lo hi : Rat} (lower : 17/30 < lo) (ord : lo ≤ hi) (short : hi < 1) :
    WindowGoldbach lo hi centeredRegion :=
  goldbach_of_estimates log pos mono (est lo hi lower ord short)

/-- Choose a single dyadic-summand exponent with strict margins for this bracket. -/
theorem choose_dyadic_scale {lo hi : Rat} (lower : 7/55 < lo) (short : hi < 1)
    (narrow : (8/33)*hi < lo) :
    ∃ y : Rat, 21/40 < y ∧ hi < y ∧ y < 1 ∧ (8/33)*y < lo := by
  let left := max (21/40 : Rat) hi
  let right := min (1 : Rat) (33/8*lo)
  refine ⟨(left+right)/2, ?_⟩
  dsimp [left,right]
  grind

/-- Published analytic inputs are stated explicitly. The conclusion includes a
true prime in the specified dyadic interval. -/
theorem restricted_7_55_of_arc_estimates (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) (est : LocalizedInput log)
    {lo hi : Rat} (lower : 7/55 < lo) (ord : lo ≤ hi) (short : hi < 1)
    (narrow : (8/33)*hi < lo) : ∃ y : Rat, 21/40 < y ∧ hi < y ∧ y < 1 ∧
      (8/33)*y < lo ∧ WindowGoldbach lo hi (dyadicRegion y) := by
  obtain ⟨y,hy,hy',h1,saving⟩ := choose_dyadic_scale lower short narrow
  exact ⟨y,hy,hy',h1,saving,goldbach_of_estimates log pos mono (est lo hi y hy h1 ord hy' saving)⟩

def UnrestrictedGoldbach (lo hi : Rat) : Prop :=
  ∀ a : Nat, ∃ C x₀ : Nat, ∀ x h : Nat, x₀ ≤ x → WindowBracket lo hi x h →
    ∃ E : List Nat, E ⊆ window x h ∧ E.Nodup ∧ E.length*logPower x a ≤ C*h ∧
      ∀ n ∈ window x h, n ∉ E → ∃ p q, Prime p ∧ Prime q ∧ n = p+q

theorem unrestricted_7_55_of_arc_estimates (log : Nat → K) (pos : ∀ n, 0 ≤ log n)
    (mono : ∀ i j, i ≤ j → log i ≤ log j) (est : LocalizedInput log)
    {lo hi : Rat} (lower : 7/55 < lo) (ord : lo ≤ hi) (short : hi < 1)
    (narrow : (8/33)*hi < lo) : UnrestrictedGoldbach lo hi := by
  obtain ⟨_,_,_,_,_,result⟩ := restricted_7_55_of_arc_estimates log pos mono est lower ord short narrow
  intro a
  obtain ⟨C,x₀,blocks⟩ := result a
  refine ⟨C,x₀,fun x h hx bracket => ?_⟩
  obtain ⟨_,_,E,sub,nd,count,good⟩ := blocks x h hx bracket
  refine ⟨E,sub,nd,count,fun n hn he => ?_⟩
  obtain ⟨p,q,hp,hq,add,_⟩ := good n hn he
  exact ⟨p,q,hp,hq,add⟩

/-- A three-prime factorization region of a *sieve coefficient* in BH §3.
These six subproducts exhaust the nonempty proper groupings of its three factors. -/
theorem bh_factor_range_obstruction :
    (17/30 : Rat) < 71/125 ∧ (71/125 : Rat) < 4/7 ∧
    (43/100 : Rat) + 30/100 + 27/100 = 1 ∧
    (3/7 : Rat) < 43/100 ∧ (2/7 : Rat) < 30/100 ∧
    (4 : Rat)*(43/100) + 30/100 < 16/7 ∧ (4/7 : Rat) < 30/100 + 2*(27/100) ∧
    ([43/100, 30/100, 27/100, 43/100+30/100, 43/100+27/100, 30/100+27/100] : List Rat).all
      (fun t => decide (t < 1-71/125 ∨ 71/125 < t)) = true := by decide +kernel

/-- In the full limiting exponent region of BH (3.20), every smaller width
misses an open patch. The original auxiliary margins can be taken sufficiently
small for any one patch. A changed weight can discard it. -/
theorem bh_limiting_type_II_range (t : Rat) (ht : 1/2 ≤ t) (ht' : t < 4/7) :
    ∃ a b c : Rat, a+b+c = 1 ∧ 1/7 < c ∧ c < b ∧ b < a ∧ a < 2*c ∧
      3/7 < a ∧ a < 4/7 ∧ 2/7 < b ∧ 4*a+b < 16/7 ∧ 4/7 < b+2*c ∧
      ∀ e ∈ [a,b,c,a+b,a+c,b+c], e < 1-t ∨ t < e := by
  let a := (3/7 : Rat) + (4/7-t)/2
  refine ⟨a, 3/10, 1-a-3/10, ?_⟩
  dsimp [a]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  repeat' apply And.intro
  all_goals first
    | (intro e he; rcases he with h|h|h|h|h|h <;> subst e <;> grind)
    | grind

theorem exponent_certificates :
    (21/40 : Rat)*(8/33) = 7/55 ∧ (17/30 : Rat)*(8/33) = 68/495 ∧
    (7/55 : Rat) < 68/495 ∧ (68/495 : Rat) < 17/90 ∧ (17/90 : Rat) < 7/36 ∧
    (11/20 : Rat) < 17/30 ∧ (17/30 : Rat) < 4/7 ∧ (4/7 : Rat) < 7/12 ∧
    (7/12 : Rat) < 3/5 ∧ (7/120 : Rat) < 11/90 := by decide +kernel

/-- At length exponent 11/90, MRT's scale condition forces y below 121/240. -/
theorem no_mrt_dyadic_scale_at_11_90 (y : Rat) (largeSide : 21/40 ≤ y) :
    ¬ (8/33)*y < 11/90 := by grind

end AsymmetricHarmanShort1Plus1
