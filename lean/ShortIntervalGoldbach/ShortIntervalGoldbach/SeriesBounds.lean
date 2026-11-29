import ShortIntervalGoldbach.Witness

/-! Partial-sum arguments adapted from Track K, specialized to the shorter
logarithm and Machin polynomials of the moving-window certificate. -/
namespace ShortIntervalGoldbach.Series
open Std Lean.Grind Field.NormNum Witness

def sumN (n : Nat) (f : Nat → Rat) := ((List.range n).map f).sum

private theorem sumN_succ (f : Nat → Rat) (n : Nat) :
    sumN (n+1) f = sumN n f + f n := by
  simp [sumN, List.range_succ, List.map_append, List.sum_append, Rat.add_zero]

private theorem positive_series {f : Nat → Rat} {t : Rat} {N : Nat}
    (pos : ∀ k, 0 ≤ f k) (ht : t < 1)
    (step : ∀ k, N ≤ k → f (k+1) ≤ t*f k) (n : Nat) (hn : N ≤ n) :
    sumN N f ≤ sumN n f ∧ sumN n f ≤ sumN N f + f N/(1-t) := by
  have bound (j : Nat) : sumN N f ≤ sumN (N+j) f ∧
      sumN (N+j) f*(1-t)+f (N+j) ≤ sumN N f*(1-t)+f N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.add_succ, sumN_succ]
      have := step (N+j) (by omega)
      have := pos (N+j)
      grind
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨h₁,h₂⟩ := bound j
  refine ⟨h₁, Rat.le_of_mul_le_mul_right (c := 1-t) ?_ (by grind)⟩
  have := Rat.div_mul_cancel (a := f N) (b := 1-t) (by grind)
  have := pos (N+j)
  grind

def oddTerm (t : Rat) (k : Nat) : Rat := t^(2*k+1)/(2*k+1:Nat)

private theorem odd_pos {t : Rat} (ht : 0 ≤ t) (k : Nat) : 0 ≤ oddTerm t k := by
  have hn : (0:Rat) < ((2*k+1:Nat):Rat) := OrderedRing.pos_natCast_of_pos _ (by omega)
  exact OrderedRing.mul_nonneg (Rat.pow_nonneg ht) (Preorder.le_of_lt (Rat.inv_pos.mpr hn))

private theorem odd_step {t : Rat} (ht : 0 ≤ t) (k : Nat) :
    oddTerm t (k+1) ≤ t^2*oddTerm t k := by
  let n := 2*k+1
  have hn : (0:Rat) < (n:Rat) := OrderedRing.pos_natCast_of_pos _ (by dsimp [n]; omega)
  have hn' : (0:Rat) < ((n+2:Nat):Rat) := OrderedRing.pos_natCast_of_pos _ (by omega)
  have e : 2*(k+1)+1 = n+2 := by dsimp [n]; omega
  have h := Rat.div_mul_cancel (a := t^n) (Preorder.ne_of_gt hn)
  have h' := Rat.div_mul_cancel (a := t^(n+2)) (Preorder.ne_of_gt hn')
  have pos := OrderedRing.mul_nonneg (Rat.pow_nonneg (n := 2) ht) (odd_pos ht k)
  have larger := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.natCast_le_natCast_of_le (R := Rat) n (n+2) (by omega)) pos
  apply Rat.le_of_mul_le_mul_right (c := ((n+2:Nat):Rat)) _ hn'
  simp only [oddTerm, e] at *
  change t^(n+2)/(↑(n+2:Nat):Rat)*↑(n+2:Nat) ≤ t^2*(t^n/(n:Rat))*↑(n+2:Nat)
  rw [Semiring.pow_add] at h'
  grind


def logSeq (t : Rat) (n : Nat) := 2*sumN n (oddTerm t)

theorem log_partial {t : Rat} (ht : 0 ≤ t) (small : t < 1) {n : Nat} (hn : 2 ≤ n) :
    logLo t ≤ logSeq t n ∧ logSeq t n ≤ logHi t := by
  have prod := OrderedRing.mul_pos (a := 1-t) (b := 1+t) (by grind) (by grind)
  have bounds := positive_series (t := t^2) (fun k => odd_pos ht k) (by grind)
    (fun k _ => odd_step ht k) n hn
  have first : (2:Rat)*sumN 2 (oddTerm t) = logLo t := by
    change 2*(t^1/1+(t^3/3+0)) = 2*(t+t^3/3)
    grind
  have next : 2*(oddTerm t 2/(1-t^2)) = 2*t^5/(5*(1-t^2)) := by
    change 2*((t^5/5)/(1-t^2)) = _
    simp only [Rat.div_def, Rat.inv_mul_rev]
    simp only [Rat.mul_assoc, Rat.mul_comm, CommSemiring.mul_left_comm]
  unfold logSeq logHi
  grind

/-- Each even arctangent partial sum is a sum of nonnegative pairs. -/
def atanSeq (t : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => atanSeq t k + (oddTerm t (2*k) - oddTerm t (2*k+1))

private theorem atan_sandwich {t : Rat} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {N n : Nat} (hn : N ≤ n) : atanSeq t N ≤ atanSeq t n ∧
      atanSeq t n + oddTerm t (2*n) ≤ atanSeq t N + oddTerm t (2*N) := by
  have sq := sq_mono ht ht1
  have dec (k : Nat) : oddTerm t (k+1) ≤ oddTerm t k := by
    have := odd_step ht k
    have := OrderedRing.mul_le_mul_of_nonneg_right sq (odd_pos ht k)
    grind
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ, atanSeq]
    have := dec (2*(N+j))
    have := dec (2*(N+j)+1)
    have eqn : 2*((N+j)+1) = 2*(N+j)+1+1 := by omega
    rw [eqn]
    grind


def machinSeq (n : Nat) := 16*atanSeq (1/5) n-4*atanSeq (1/239) n

theorem pi_partial {n : Nat} (hn : 2 ≤ n) : piLo ≤ machinSeq n ∧ machinSeq n ≤ piHi := by
  have five := atan_sandwich (t := 1/5) (by decide +kernel) (by decide +kernel) hn
  have fiveUpper := (atan_sandwich (t := 1/5) (by decide +kernel) (by decide +kernel)
    (N := 1) (n := n) (by omega)).2
  have big := atan_sandwich (t := 1/239) (by decide +kernel) (by decide +kernel)
    (N := 1) (n := n) (by omega)
  have bigUpper := (atan_sandwich (t := 1/239) (by decide +kernel) (by decide +kernel)
    (N := 0) (n := n) (by omega)).2
  have := odd_pos (t := 1/5) (by decide +kernel) (2*n)
  have := odd_pos (t := 1/239) (by decide +kernel) (2*n)
  have lo : piLo ≤ 16*atanSeq (1/5) 2-4*(atanSeq (1/239) 0+oddTerm (1/239) 0) := by decide +kernel
  have hi : 16*(atanSeq (1/5) 1+oddTerm (1/5) 2)-4*atanSeq (1/239) 1 ≤ piHi := by decide +kernel
  unfold machinSeq
  grind

/-- A series value is specified by convergence of rational partial sums.
The enclosure theorem only needs this characterization of the real function. -/
def IsSeriesValue {R : Type} [Field R] [LE R] [LT R] (seq : Nat → Rat) (value : R) : Prop :=
  ∀ e : R, 0 < e → ∃ N : Nat, ∀ n ≥ N,
    value-e < ofRat (seq n) ∧ ofRat (seq n) < value+e

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem limit_upper {f : Nat → Rat} {v : R} (hv : IsSeriesValue f v)
    {u : Rat} (N : Nat) (hu : ∀ n ≥ N, f n ≤ u) : v ≤ ofRat u := by
  apply Classical.byContradiction
  intro h
  obtain ⟨j,hj⟩ := hv (v-ofRat u) (by grind)
  let n := max j N
  have h₁ := (hj n (Nat.le_max_left ..)).1
  have h₂ := rat_le (R := R) (hu n (Nat.le_max_right ..))
  grind

private theorem limit_lower {f : Nat → Rat} {v : R} (hv : IsSeriesValue f v)
    {l : Rat} (N : Nat) (hl : ∀ n ≥ N, l ≤ f n) : ofRat l ≤ v := by
  apply Classical.byContradiction
  intro h
  obtain ⟨j,hj⟩ := hv (ofRat l-v) (by grind)
  let n := max j N
  have h₁ := (hj n (Nat.le_max_left ..)).2
  have h₂ := rat_le (R := R) (hl n (Nat.le_max_right ..))
  grind


theorem pi_bounds {value : R} (h : IsSeriesValue machinSeq value) :
    ofRat piLo ≤ value ∧ value ≤ ofRat piHi :=
  ⟨limit_lower h 2 fun _ hn => (pi_partial hn).1, limit_upper h 2 fun _ hn => (pi_partial hn).2⟩

theorem log_bounds {t : Rat} (ht : 0 ≤ t) (hs : t < 1)
    {value : R} (h : IsSeriesValue (logSeq t) value) :
    ofRat (logLo t) ≤ value ∧ value ≤ ofRat (logHi t) :=
  ⟨limit_lower h 2 fun _ hn => (log_partial ht hs hn).1,
   limit_upper h 2 fun _ hn => (log_partial ht hs hn).2⟩

/-- Omitted odd-prime increments are bounded by the square tail starting at 16. -/
def squareTail : Nat → Rat
  | 0 => 0
  | n+1 => squareTail n + 1/(4*(16+(n:Rat))^2)

theorem square_tail (n : Nat) : squareTail n ≤ 1/60-1/(4*(15+(n:Rat))) := by
  induction n with
  | zero => decide +kernel
  | succ n ih =>
    let z : Rat := 15+(n:Rat)
    have hz : 0 < z := by have := OrderedRing.natCast_nonneg (R := Rat) (a := n); dsimp [z]; grind
    have hz1 : 0 < z+1 := by grind
    have step : 1/(4*(z+1)^2) ≤ 1/(4*z)-1/(4*(z+1)) := by
      have pos := OrderedRing.mul_pos hz (OrderedRing.mul_pos hz1 hz1)
      apply Rat.le_of_mul_le_mul_right (c := 4*z*(z+1)^2) _ (by grind)
      have a := Rat.div_mul_cancel (a := 1) (b := 4*z) (by grind)
      have b := Rat.div_mul_cancel (a := 1) (b := 4*(z+1)) (by grind)
      have c := Rat.div_mul_cancel (a := 1) (b := 4*(z+1)^2) (by grind)
      have ar : 1/(4*z)*(4*z*(z+1)^2) = (z+1)^2 := by
        rw [← Rat.mul_assoc,a,Rat.one_mul]
      have br : 1/(4*(z+1))*(4*z*(z+1)^2) = z*(z+1) := by
        calc
          _ = (1/(4*(z+1))*(4*(z+1)))*(z*(z+1)) := by grind only
          _ = _ := by rw [b,Rat.one_mul]
      have cr : 1/(4*(z+1)^2)*(4*z*(z+1)^2) = z := by
        calc
          _ = (1/(4*(z+1)^2)*(4*(z+1)^2))*z := by grind only
          _ = _ := by rw [c,Rat.one_mul]
      have dist (a b c : Rat) : (a-b)*c = a*c-b*c := by grind only
      rw [dist,ar,br,cr]
      grind
    change squareTail n ≤ 1/60-1/(4*z) at ih
    rw [squareTail, Semiring.natCast_succ]
    have eqn : 16+(n:Rat)=z+1 := by dsimp [z]; grind
    have eqn' : 15+((n:Rat)+1)=z+1 := by dsimp [z]; grind
    rw [eqn,eqn']
    grind

/-- Finite products used to bracket both Euler-product tails. -/
theorem product_bounds (xs : List Rat) (pos : ∀ t ∈ xs, 0 ≤ t) (small : xs.sum ≤ 1) :
    1-xs.sum ≤ (xs.map (fun t => 1-t)).prod ∧
    (1-xs.sum)*(xs.map (fun t => 1+t)).prod ≤ 1 ∧ 0 ≤ (xs.map (fun t => 1+t)).prod := by
  have sumPos (ys : List Rat) (hy : ∀ t ∈ ys, 0 ≤ t) : 0 ≤ ys.sum := by
    induction ys with
    | nil => decide +kernel
    | cons t ts ih =>
      have := hy t (by simp)
      have := ih (fun y yy => hy y (by simp [yy]))
      simp only [List.sum_cons]
      grind
  induction xs with
  | nil => decide +kernel
  | cons x xs ih =>
    have p := pos x (by simp)
    have rest := fun t (ht : t ∈ xs) => pos t (by simp [ht])
    have sp := sumPos xs rest
    simp only [List.sum_cons] at small
    obtain ⟨lo,hi,pp⟩ := ih rest (by grind)
    have h₁ := OrderedRing.mul_le_mul_of_nonneg_left lo (by grind : 0 ≤ 1-x)
    have h₂ := OrderedRing.mul_nonneg p sp
    have sq := OrderedRing.sq_nonneg (a := x)
    have h₃ := OrderedRing.mul_le_mul_of_nonneg_right
      (by grind : (1-(x+xs.sum))*(1+x) ≤ 1-xs.sum) pp
    have h₄ := OrderedRing.mul_nonneg (by grind : 0 ≤ 1+x) pp
    simp only [List.sum_cons,List.map_cons,List.prod_cons]
    grind

end ShortIntervalGoldbach.Series
