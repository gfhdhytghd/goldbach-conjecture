import ExceptionalSetGRH.RationalBounds
import ExceptionalSetGRH.ScalarBounds

/-! Soundness of the finite tails: the enclosures hold for every later
partial sum, hence for its limit in any ordered-field model of the reals. -/
namespace ExceptionalSetGRH.Bounds
open Std Lean.Grind Field.NormNum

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

def logUnitSeq (x : Rat) (n : Nat) : Rat := 2*sumN n (oddTerm ((x-1)/(x+1)))

theorem log_unit_sound {x : Rat} (hx : 1 ≤ x) {n : Nat} (hn : 12 ≤ n) :
    (logUnit x).lo ≤ logUnitSeq x n ∧ logUnitSeq x n ≤ (logUnit x).hi := by
  let t := (x-1)/(x+1)
  have den : 0 < x+1 := by grind
  have eqn : t*(x+1) = x-1 := Rat.div_mul_cancel (Preorder.ne_of_gt den)
  have ht : 0 ≤ t := by
    apply Rat.le_of_mul_le_mul_right (c := x+1) _ den
    grind
  have small : t < 1 := by
    apply Rat.lt_of_mul_lt_mul_right (c := x+1) _ (Preorder.le_of_lt den)
    grind
  have prod := OrderedRing.mul_pos (a := 1-t) (b := 1+t) (by grind) (by grind)
  have bound := positive_series (t := t^2) (fun k => odd_pos ht k) (by grind)
    (fun k _ => odd_step ht k) n hn
  have tailEq : 2*(oddTerm t 12/(1-t^2)) = 2*t^25/(25*(1-t^2)) := by
    change 2*((t^25/25)/(1-t^2)) = _
    simp only [Rat.div_def, Rat.inv_mul_rev]
    simp only [Rat.mul_assoc, Rat.mul_comm, CommSemiring.mul_left_comm]
  change 2*sumN 12 (oddTerm t) ≤ 2*sumN n (oddTerm t) ∧
    2*sumN n (oddTerm t) ≤ 2*sumN 12 (oddTerm t) + 2*t^25/(25*(1-t^2))
  grind

/-- Each even arctangent partial sum is a sum of nonnegative pairs. -/
def atanSeq (t : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => atanSeq t k + (oddTerm t (2*k) - oddTerm t (2*k+1))

private theorem atan_sandwich {t : Rat} (ht : 0 ≤ t) (ht1 : t ≤ 1)
    {N n : Nat} (hn : N ≤ n) : atanSeq t N ≤ atanSeq t n ∧
      atanSeq t n + oddTerm t (2*n) ≤ atanSeq t N + oddTerm t (2*N) := by
  have sq := square_mono ht ht1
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

def piSeq (n : Nat) : Rat := 16*atanSeq (1/5) n - 4*atanSeq (1/239) n

theorem pi_series_sound {n : Nat} (hn : 4 ≤ n) : piBox.lo ≤ piSeq n ∧ piSeq n ≤ piBox.hi := by
  obtain ⟨a,b⟩ := atan_sandwich (t := 1/5) (by decide +kernel) (by decide +kernel) hn
  obtain ⟨c,d⟩ := atan_sandwich (t := 1/239) (N := 1) (by decide +kernel) (by decide +kernel) (n := n) (by omega)
  have := odd_pos (t := 1/5) (by decide +kernel) (2*n)
  have := odd_pos (t := 1/239) (by decide +kernel) (2*n)
  have lo : piBox.lo = 16*atanSeq (1/5) 4 - 4*(atanSeq (1/239) 1 + oddTerm (1/239) 2) := by decide +kernel
  have hi : piBox.hi = 16*(atanSeq (1/5) 4 + oddTerm (1/5) 8) - 4*atanSeq (1/239) 1 := by decide +kernel
  unfold piSeq
  rw [lo, hi]
  grind

def expTerm (x : Rat) : Nat → Rat
  | 0 => 1
  | k+1 => expTerm x k*x/(k+1:Nat)

private theorem exp_pos {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ expTerm x k := by
  induction k with
  | zero => change (0:Rat) ≤ 1; decide +kernel
  | succ k ih =>
    have den := OrderedRing.pos_natCast_of_pos (R := Rat) (k+1) (by omega)
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ih hx) (Preorder.le_of_lt (Rat.inv_pos.mpr den))

private theorem exp_formula (x : Rat) (k : Nat) : expTerm x k = x^k/(fact k : Rat) := by
  induction k with
  | zero => simp [expTerm, fact]; decide +kernel
  | succ k ih =>
    rw [expTerm, ih, Rat.pow_succ, fact, Rat.natCast_mul]
    simp only [Rat.div_def, Rat.inv_mul_rev]
    simp only [Rat.mul_assoc, Rat.mul_comm, CommSemiring.mul_left_comm]

theorem exp_series_sound {x : Rat} (hx : 0 ≤ x) (hx' : x ≤ 3) {n : Nat} (hn : 16 ≤ n) :
    sumN n (expTerm x) ≤ expUpper x := by
  have step (k : Nat) (hk : 16 ≤ k) : expTerm x (k+1) ≤ x/17*expTerm x k := by
    have h := OrderedRing.natCast_le_natCast_of_le (R := Rat) 17 (k+1) (by omega)
    have den := OrderedRing.pos_natCast_of_pos (R := Rat) (k+1) (by omega)
    have rpos : 0 ≤ x/17 := OrderedRing.mul_nonneg hx (by decide +kernel : (0:Rat) ≤ (17:Rat)⁻¹)
    have prod := OrderedRing.mul_nonneg rpos (exp_pos hx k)
    have := OrderedRing.mul_le_mul_of_nonneg_left h prod
    have eqn := Rat.div_mul_cancel (a := expTerm x k*x) (Preorder.ne_of_gt den)
    apply Rat.le_of_mul_le_mul_right _ den
    change (expTerm x k*x/↑(k+1:Nat))*_ ≤ _
    rw [eqn]
    grind
  have bound := (positive_series (fun k => exp_pos hx k) (by grind : x/17 < 1) step n hn).2
  have terms : expTerm x = fun j => x^j/(fact j : Rat) := funext (exp_formula x)
  simpa only [expUpper, terms] using bound

def logSeq (x : Rat) (n : Nat) : Rat :=
  let k := x.floor.toNat.log2
  k*logUnitSeq 2 n+logUnitSeq (x/(2:Rat)^k) n

private theorem rounding (x : Rat) :
    ((x*10^10).floor : Rat)/10^10 ≤ x ∧ x ≤ ((x*10^10).ceil : Rat)/10^10 := by
  have := Rat.floor_le (x*10^10)
  have := Rat.le_ceil (x := x*10^10)
  grind

theorem log_series_sound {x : Rat} (hx : 1 ≤ x) {n : Nat} (hn : 12 ≤ n) :
    (logBox x).lo ≤ logSeq x n ∧ logSeq x n ≤ (logBox x).hi := by
  let k := x.floor.toNat.log2
  have floorPos : (1:Int) ≤ x.floor := Rat.le_floor_iff.mpr hx
  have twoPow := Nat.log2_self_le (n := x.floor.toNat) (by omega)
  have lifted := Rat.natCast_le_natCast.mpr twoPow
  rw [Rat.natCast_pow] at lifted
  have castFloor : ((x.floor.toNat : Nat) : Rat) = (x.floor : Rat) := by
    exact congrArg (fun z : Int => (z:Rat)) (Int.toNat_of_nonneg (by omega : 0 ≤ x.floor))
  have hpow : (2:Rat)^k ≤ x := Std.le_trans (castFloor ▸ lifted) (Rat.floor_le x)
  have pos : 0 < (2:Rat)^k := Rat.pow_pos (by decide +kernel)
  have u := log_unit_sound (x := x/2^k) (by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (Preorder.ne_of_gt pos), Rat.one_mul]
    exact hpow) hn
  have two := log_unit_sound (x := 2) (by decide +kernel) hn
  have lower := OrderedRing.mul_le_mul_of_nonneg_left two.1 (OrderedRing.natCast_nonneg (R := Rat) (a := k))
  have upper := OrderedRing.mul_le_mul_of_nonneg_left two.2 (OrderedRing.natCast_nonneg (R := Rat) (a := k))
  let left := (k:Rat)*(logUnit 2).lo+(logUnit (x/2^k)).lo
  let right := (k:Rat)*(logUnit 2).hi+(logUnit (x/2^k)).hi
  exact ⟨Std.le_trans (rounding left).1 (OrderedAdd.add_le_add lower u.1),
         Std.le_trans (OrderedAdd.add_le_add upper u.2) (rounding right).2⟩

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

theorem pi_bounds {pi : R} (value : IsSeriesValue piSeq pi) :
    ofRat piLo < pi ∧ pi < ofRat piHi := by
  have lo := limit_lower value 4 fun _ h => (pi_series_sound h).1
  have hi := limit_upper value 4 fun _ h => (pi_series_sound h).2
  exact ⟨Std.lt_of_lt_of_le (rat_lt transcendental_bounds.1) lo,
         Std.lt_of_le_of_lt hi (rat_lt transcendental_bounds.2.1)⟩

theorem log_bounds {x : Rat} (hx : 1 ≤ x) {v : R} (value : IsSeriesValue (logSeq x) v) :
    ofRat (logBox x).lo ≤ v ∧ v ≤ ofRat (logBox x).hi :=
  ⟨limit_lower value 12 fun _ h => (log_series_sound hx h).1,
   limit_upper value 12 fun _ h => (log_series_sound hx h).2⟩

theorem exp_bounds {x : Rat} (hx : 0 ≤ x) (hx' : x ≤ 3) {v : R}
    (value : IsSeriesValue (fun n => sumN n (expTerm x)) v) : v ≤ ofRat (expUpper x) :=
  limit_upper value 16 fun _ h => exp_series_sound hx hx' h

end ExceptionalSetGRH.Bounds
