import ShortGap1Plus1RH.Certificates

namespace ShortGap1Plus1RH

abbrev Site := Nat × Nat

def sites (r : Nat) : List Site :=
  cells.flatMap (fun i => (List.range (r+1)).map (fun j => (i,j)))

def siteWeight (r : Nat) (ij : Site) : Rat :=
  (cellUnits 4 ij.1 : Rat)/1280000 / ((r+1 : Nat) : Rat)

def position (n r : Nat) (ij : Site) : Rat :=
  (n : Rat)/128 * (ij.1 + (ij.2 + 1/2 : Rat)/((r+1 : Nat) : Rat))

theorem siteWeight_nonneg (r : Nat) (ij : Site) : 0 ≤ siteWeight r ij := by
  have hr := (Rat.inv_pos (a := ((r+1 : Nat) : Rat))).mpr (Rat.natCast_pos.mpr (by omega))
  unfold siteWeight
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide +kernel)) (Rat.le_of_lt hr)

theorem exact_half_mass (r : Nat) :
    weighted (sites r) (siteWeight r) (fun _ => 1) = (211017/1280000 : Rat) := by
  have hn : ((r+1 : Nat) : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr (by omega))
  simp only [weighted, Rat.mul_one, sites, sumQ_flatMap, sumQ_map, siteWeight, sumQ_const,
    List.length_range]
  calc
    _ = sumQ cells (fun i => (cellUnits 4 i : Rat)/1280000) := by
      apply sumQ_congr
      intro i _
      rw [Rat.mul_comm, Rat.div_mul_cancel hn]
    _ = _ := by decide +kernel

def delta (n : Nat) : Rat := (width n : Rat)/n

def trapezoid (s : Rat) : Rat :=
  (128/127 : Rat) * max 0 (min 1 (min (128*s) (128*(1-s))))

theorem trapezoid_ramps (s : Rat) :
    eta*(1-eta)*trapezoid s =
    max 0 (1-s) - max 0 (1-eta-s) - max 0 (eta-s) + max 0 (-s) := by
  unfold eta trapezoid
  grind (splits := 24)

theorem trapezoid_support (s : Rat) :
    0 < trapezoid s ↔ 0 < s ∧ s < 1 := by
  unfold trapezoid
  grind

theorem trapezoid_cap (s : Rat) : 0 ≤ trapezoid s ∧ trapezoid s ≤ 128/127 := by
  unfold trapezoid
  grind

/-- Rational lower partial sums for log(p) by range reduction to [1,2]. -/
def primeLog (m p : Nat) : Rat :=
  let k := p.log2
  let s : Rat := ((2^k : Nat) : Rat)
  k * logSeries m (1/3) + logSeries m (((p : Rat)-s)/(p+s))

def InPrimeWindow (p : Nat) (y h : Rat) : Prop :=
  IsPrime p ∧ p%2 = 1 ∧ y < (p : Rat) ∧ (p : Rat) ≤ y+h

instance (p : Nat) (y h : Rat) : Decidable (InPrimeWindow p y h) :=
  inferInstanceAs (Decidable (IsPrime p ∧ p%2 = 1 ∧ y < (p : Rat) ∧ (p : Rat) ≤ y+h))

/-- Only integers satisfying the divisor definition of an odd prime contribute. -/
def score (n m : Nat) (y : Rat) : Rat := by
  let h := delta n*y
  exact sumQ (List.range (n+1)) (fun p =>
    if InPrimeWindow p y h then primeLog m p * trapezoid (((p : Rat)-y)/h) else 0) / h

theorem score_hit {n m : Nat} {y : Rat} (hs : score n m y ≠ 0) :
    OddHit y (delta n*y) := by
  classical
  apply Classical.byContradiction
  intro hn
  have none (p : Nat) : ¬ InPrimeWindow p y (delta n*y) := fun h => hn ⟨p,h⟩
  apply hs
  simp [score, none, sumQ_const, Rat.div_def]

theorem relative_hits {n : Nat} {y : Rat} (hn : n ≠ 0)
    (ha : OddHit y (delta n*y)) (hb : OddHit (n-y) (delta n*(n-y))) :
    ∃ g, Goldbach g ∧ n < g ∧ g ≤ n + width n := by
  obtain ⟨g, hg, hlo, hhi⟩ := add_hits ha hb
  have hd : delta n*(n : Rat) = (width n : Rat) := Rat.div_mul_cancel (by simpa using hn)
  have hub : (g : Rat) ≤ (n : Rat) + (width n : Rat) := by grind
  rw [← Rat.natCast_add] at hub
  exact ⟨g, hg, Rat.natCast_lt_natCast.mp hlo, Rat.natCast_le_natCast.mp hub⟩

def first (xs : List α) (w a b : α → Rat) := weighted xs w (fun i => a i + b i)
def variance (xs : List α) (w a b : α → Rat) :=
  weighted xs w (fun i => (a i-1)^2 + (b i-1)^2)

theorem empty_moments {xs : List α} {w a b : α → Rat}
    (hw : ∀ i ∈ xs, 0 ≤ w i)
    (empty : ∀ i ∈ xs, a i = 0 ∨ b i = 0) :
    2*first xs w a b - 2*weighted xs w (fun _ => 1) ≤ variance xs w a b := by
  have pt (i) (hi : i ∈ xs) : 2*(a i+b i) + (-2)*1 ≤ (a i-1)^2 + (b i-1)^2 := by
    have := empty_pair_deficit _ _ (empty i hi)
    grind
  have h := weighted_mono hw pt
  rw [weighted_add, weighted_scale, weighted_scale] at h
  unfold first variance
  grind

/-- A concrete, finite moment condition at an integer, with no Goldbach witness
    in its statement. The manuscript obtains these slack bounds by Riemann sums. -/
def FinitePrimeMoments (n : Nat) : Prop :=
  ∃ r m : Nat,
    let a := fun ij => score n m (position n r ij)
    let b := fun ij => score n m (n-position n r ij)
    211017/640000 - 1/100000 ≤ first (sites r) (siteWeight r) a b ∧
    variance (sites r) (siteWeight r) a b ≤ 329/1000

theorem integer_goldbach_of_moments {n : Nat} (hn : 2 ≤ n) (hm : FinitePrimeMoments n) :
    ∃ g, Goldbach g ∧ n < g ∧ g ≤ n + width n := by
  classical
  obtain ⟨r, m, hfirst, hvar⟩ := hm
  apply Classical.byContradiction
  intro hno
  have hempty (ij : Site) :
      score n m (position n r ij) = 0 ∨ score n m (n-position n r ij) = 0 := by
    by_cases ha : score n m (position n r ij) = 0
    · exact Or.inl ha
    · right
      apply Classical.byContradiction
      intro hb
      exact hno (relative_hits (by omega) (score_hit ha) (score_hit hb))
  have lower := empty_moments (xs := sites r) (fun i _ => siteWeight_nonneg r i)
    (fun i _ => hempty i)
  rw [exact_half_mass] at lower
  grind

theorem integer_short_interval_of_moments (verified : VerifiedThrough limit)
    (analytic : ∀ n, analyticStart ≤ n → FinitePrimeMoments n) {n : Nat} (hn : 2 ≤ n) :
    ∃ g, Goldbach g ∧ n < g ∧ g ≤ n + width n := by
  by_cases h : analyticStart ≤ n
  · exact integer_goldbach_of_moments hn (analytic n h)
  · have hb : analyticStart+2 ≤ limit := by decide +kernel
    obtain ⟨g, hg, hlo, hhi⟩ := small_bridge hn (by omega) verified
    have := width_two hn
    exact ⟨g, hg, hlo, by omega⟩

theorem every_short_interval_contains_1plus1_goldbach_of_moments (verified : VerifiedThrough limit)
    (analytic : ∀ n, analyticStart ≤ n → FinitePrimeMoments n)
    (x : RealPoint) (hx : 2 ≤ x.floor) :
    ∃ g, Goldbach g ∧ x.upper g ∧ WithinSharpWidth x g := by
  obtain ⟨g, hg, hlo, hhi⟩ := integer_short_interval_of_moments verified analytic hx
  exact ⟨g, hg, floor_transfer hx hlo hhi⟩

/-- Sharp among all nonnegative rational multipliers of log₂(x)². The
    necessity direction is unconditional and uses the single input x=2. -/
theorem sharp_scaled_iff_of_moments (verified : VerifiedThrough limit)
    (analytic : ∀ n, analyticStart ≤ n → FinitePrimeMoments n)
    (num den : Nat) (_ : 0 < den) :
    (∀ x : RealPoint, 2 ≤ x.floor →
      ∃ g, Goldbach g ∧ x.upper g ∧ WithinScaledWidth x g num den) ↔ 2*den ≤ num := by
  refine ⟨scaled_necessary, ?_⟩
  intro hc x hx
  obtain ⟨g, hg, hlo, hhi⟩ :=
    every_short_interval_contains_1plus1_goldbach_of_moments verified analytic x hx
  exact ⟨g, hg, hlo, scaled_monotone hhi hc⟩

end ShortGap1Plus1RH
