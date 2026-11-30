import WideArcPowerSaving1Plus1.Fourier

namespace WideArcPowerSaving1Plus1
open Lean.Grind Std
attribute [local instance] Semiring.natCast

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Right endpoint of the sliding sum. Each i contributes at i,...,i+h-1. -/
def sliding (s : List Nat) (h : Nat) (a : Nat → K) (t : Nat) :=
  total s fun i => if i ≤ t ∧ t < i+h then a i else 0

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem window_push (rows : List Nat) (nd : rows.Nodup) (n h : Nat)
    (inside : ∀ j < h, n+j ∈ rows) (g : Nat → K) :
    total rows (fun t => if n ≤ t ∧ t < n+h then g t else 0) =
      total (List.range h) (fun j => g (n+j)) := by
  induction h with
  | zero =>
    simp only [Nat.add_zero, List.range_zero, total_nil, show ∀ t, ¬(n ≤ t ∧ t < n) by omega, ite_false, total_zero]
  | succ h ih =>
    have old := ih (fun j hj => inside j (by omega))
    rw [List.range_succ]
    have addTail (us : List Nat) (f : Nat → K) : total (us++[h]) f = total us f+f h := by
      induction us <;> simp [*] <;> grind
    rw [addTail]
    rw [← old, ← ite_eq_left (inside h (by omega)) (t := g (n+h)) (e := 0),
      ← total_point rows nd (n+h) g, ← total_add]
    apply total_congr
    intro t _
    by_cases eq : n+h=t
    · subst t; grind
    · by_cases hit : n ≤ t ∧ t < n+h <;> grind

-- Fourier transform of the actual moving sum, with a general row function.
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem sliding_transform (rows s : List Nat) (nd : rows.Nodup) (h : Nat)
    (inside : ∀ n ∈ s, ∀ j < h, n+j ∈ rows) (a g : Nat → K) :
    total rows (fun t => sliding s h a t * g t) =
      total s (fun n => a n * total (List.range h) (fun j => g (n+j))) := by
  calc
    _ = total rows (fun t => total s (fun n => if n ≤ t ∧ t < n+h then a n*g t else 0)) := by
      apply total_congr
      intro t _
      unfold sliding
      rw [CommSemiring.mul_comm, ← total_mul]
      apply total_congr
      intro n _
      split <;> grind
    _ = _ := by
      rw [total_swap]
      apply total_congr
      intro n hn
      rw [window_push rows nd n h (inside n hn), total_mul]

/-- Addition of angles and real character orthogonality on the full grid.
Weights can include the factor 1/N. -/
structure FourierGrid (rows support : List Nat) (w : Nat → K) (c t : Nat → Nat → K) : Prop where
  cosAdd : ∀ k i j, c k (i+j) = c k i*c k j-t k i*t k j
  sinAdd : ∀ k i j, t k (i+j) = c k i*t k j+t k i*c k j
  weight : ∀ k ∈ rows, 0 ≤ w k
  orth : ∀ i ∈ support, ∀ j ∈ support, gram rows w c t i j = if i=j then 1 else 0

def kernelSq (h : Nat) (c t : Nat → Nat → K) (k : Nat) :=
  (total (List.range h) (c k))^2 + (total (List.range h) (t k))^2

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem sliding_multiplier (freq row s : List Nat) (nd : row.Nodup)
    (h : Nat) (inside : ∀ n ∈ s, ∀ j < h, n+j ∈ row) (a w : Nat → K) (c t : Nat → Nat → K)
    (grid : FourierGrid freq row w c t) (k : Nat) :
    sqCoeff row (sliding s h a) c t k = sqCoeff s a c t k * kernelSq h c t k := by
  let offsets := List.range h
  have cosine : coord row (sliding s h a) c k =
      coord s a c k * total offsets (c k) - coord s a t k * total offsets (t k) := by
    unfold coord
    rw [sliding_transform row s nd h inside]
    have inner (n : Nat) : total offsets (fun j => c k (n+j)) =
        c k n*total offsets (c k) + (-t k n)*total offsets (t k) := by
      rw [← total_mul, ← total_mul, ← total_add]
      exact total_congr (fun j _ => by rw [grid.cosAdd]; grind)
    calc
      _ = total s (fun n => total offsets (c k)*(a n*c k n) +
               (-total offsets (t k))*(a n*t k n)) := by
        apply total_congr
        intro n _
        change a n*total offsets _ = _
        rw [inner]; grind
      _ = _ := by rw [total_add, total_mul, total_mul]; grind
  have sine : coord row (sliding s h a) t k =
      coord s a c k * total offsets (t k) + coord s a t k * total offsets (c k) := by
    unfold coord
    rw [sliding_transform row s nd h inside]
    have inner (n : Nat) : total offsets (fun j => t k (n+j)) =
        c k n*total offsets (t k) + t k n*total offsets (c k) := by
      rw [← total_mul, ← total_mul, ← total_add]
      exact total_congr (fun j _ => grid.sinAdd k n j)
    calc
      _ = total s (fun n => total offsets (t k)*(a n*c k n) +
               total offsets (c k)*(a n*t k n)) := by
        apply total_congr
        intro n _
        change a n*total offsets _ = _
        rw [inner]; grind
      _ = _ := by rw [total_add, total_mul, total_mul]; grind
  unfold sqCoeff kernelSq
  rw [cosine, sine]
  change (_ * total offsets (c k) - _ * total offsets (t k))^2 + _ = _
  dsimp [offsets] at *
  grind

omit [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem sliding_parseval (freq row s : List Nat) (nd : row.Nodup)
    (h : Nat) (inside : ∀ n ∈ s, ∀ j < h, n+j ∈ row) (a w : Nat → K) (c t : Nat → Nat → K)
    (grid : FourierGrid freq row w c t) :
    total freq (fun k => w k * (sqCoeff s a c t k * kernelSq h c t k)) =
      total row (fun x => (sliding s h a x)^2) := by
  rw [← finite_parseval freq row nd w (sliding s h a) c t grid.orth]
  exact total_congr (fun k _ => by rw [sliding_multiplier freq row s nd h inside a w c t grid])

private theorem total_sub {s b : List Nat} (incl : b.Sublist s) (f : Nat → K)
    (nn : ∀ k ∈ s, 0 ≤ f k) : total b f ≤ total s f := by
  induction incl with
  | slnil => simp
  | cons k _ ih =>
    have := ih (fun j hj => nn j (List.mem_cons_of_mem _ hj))
    have := nn k (by simp)
    simp only [total_cons]; grind
  | cons_cons k _ ih =>
    have := ih (fun j hj => nn j (List.mem_cons_of_mem _ hj))
    simp only [total_cons]; grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem total_one (s : List Nat) : total s (fun _ => (1 : K)) = (s.length : K) := by
  induction s <;> simp [*, Semiring.natCast_succ, Semiring.natCast_zero] <;> grind

/-- A rotated unit phase is in the closed right half-plane on the whole
window and has real part at least 1/2 on its middle half. This includes
the Fourier frequencies |β| ≤ 1/(2h) for h=4L. -/
def LocalBand (L k : Nat) (c t : Nat → Nat → K) : Prop :=
  ∃ u v : K, u^2+v^2=1 ∧
    (∀ j < 4*L, 0 ≤ u*c k j+v*t k j) ∧
    (∀ j ∈ List.range' L (2*L), 1 ≤ 2*(u*c k j+v*t k j))

private theorem box_product {x y e : K} (xlo : -1 ≤ x) (xhi : x ≤ 1)
    (ylo : -e ≤ y) (yhi : y ≤ e) : -e ≤ x*y ∧ x*y ≤ e := by
  have a : 0 ≤ 1+x := by grind
  have b : 0 ≤ 1-x := by grind
  have h : 0 ≤ e+y := by grind
  have j : 0 ≤ e-y := by grind
  have := OrderedRing.mul_nonneg a h
  have := OrderedRing.mul_nonneg b j
  have := OrderedRing.mul_nonneg a j
  have := OrderedRing.mul_nonneg b h
  grind

/-- A checkable near-zero frequency neighborhood from a single grid step.
For ordinary angles, the two component errors are bounded by 2π times the
frequency distance. The rotated-band criterion also covers the wider band. -/
theorem localBand_of_small_step {freq row : List Nat} {w : Nat → K}
    {c t : Nat → Nat → K} (grid : FourierGrid freq row w c t) {k L : Nat} {e : K}
    (origin : c k 0 = 1) (bounds : ∀ j, -1 ≤ c k j ∧ c k j ≤ 1 ∧
      -1 ≤ t k j ∧ t k j ≤ 1)
    (re : -e ≤ c k 1-1 ∧ c k 1-1 ≤ e) (im : -e ≤ t k 1 ∧ t k 1 ≤ e)
    (room : 16*(L : K)*e ≤ 1) : LocalBand L k c t := by
  have pos : 0 ≤ e := by grind
  have step (j : Nat) : 1-2*(j : K)*e ≤ c k j := by
    induction j with
    | zero => simp only [Semiring.natCast_zero, origin]; grind
    | succ j ih =>
      have B := bounds j
      have R := box_product B.1 B.2.1 re.1 re.2
      have I := box_product B.2.2.1 B.2.2.2 im.1 im.2
      rw [Semiring.natCast_succ, grid.cosAdd]
      grind
  have middle (j : Nat) (lt : j < 4*L) : 1 ≤ 2*c k j := by
    have inc := OrderedRing.natCast_le_natCast_of_le (R := K) j (4*L) (by omega)
    simp only [Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 4] at inc
    have := OrderedRing.mul_le_mul_of_nonneg_right inc pos
    have := step j
    grind
  refine ⟨1,0,by grind,?_,?_⟩
  · intro j hj
    have := middle j hj
    grind
  · intro j hj
    have mem := List.mem_range'_1.mp hj
    have := middle j (by omega)
    grind

private theorem band_gain {L k : Nat} {c t : Nat → Nat → K} (hit : LocalBand L k c t) :
    (L : K)^2 ≤ kernelSq (4*L) c t k := by
  obtain ⟨u,v,unit,half,mid⟩ := hit
  let all := List.range (4*L)
  let middle := List.range' L (2*L)
  let proj := fun j => u*c k j+v*t k j
  have sub : middle.Sublist all := by
    change (List.range' L (2*L)).Sublist (List.range (4*L))
    rw [List.range_eq_range', show 4*L = (L+2*L)+L by omega,
      ← List.range'_append_1, ← List.range'_append_1]
    simp only [Nat.zero_add]
    exact (List.sublist_append_right ..).trans (List.sublist_append_left ..)
  have smaller : total middle (fun _ => (1 : K)) ≤ total middle (fun j => 2*proj j) := total_le mid
  have larger := total_sub sub proj (fun j hj => half j (List.mem_range.mp hj))
  rw [total_one, total_mul] at smaller
  change (((List.range' L (2*L)).length : Nat) : K) ≤ _ at smaller
  simp only [List.length_range', Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2] at smaller
  have expand : total all proj = u*total all (c k)+v*total all (t k) := by
    unfold proj; rw [total_add, total_mul, total_mul]
  have ge : (L : K) ≤ u*total all (c k)+v*total all (t k) := by grind
  have lp := OrderedRing.natCast_nonneg (R := K) (a := L)
  have prod := OrderedRing.mul_nonneg (a := u*total all (c k)+v*total all (t k)-(L : K))
    (b := u*total all (c k)+v*total all (t k)+(L : K)) (by grind) (by grind)
  have perp := OrderedRing.sq_nonneg (a := v*total all (c k)-u*total all (t k))
  have scaled := congrArg (fun z : K => z*((total all (c k))^2+(total all (t k))^2)) unit
  change (L : K)^2 ≤ (total all (c k))^2+(total all (t k))^2
  grind

private theorem two_squares (u v : K) : 0 ≤ u^2+v^2 := by
  have := OrderedRing.sq_nonneg (a := u)
  have := OrderedRing.sq_nonneg (a := v)
  grind

/-- The two real sequences are the components of the modulated input
a_n e(αn). The right-hand side consists of actual sliding-window sums. -/
theorem finite_gallagher (freq band row s : List Nat) (sub : band.Sublist freq)
    (nd : row.Nodup) (L : Nat) (inside : ∀ n ∈ s, ∀ j < 4*L, n+j ∈ row)
    (a b w : Nat → K) (c t : Nat → Nat → K) (grid : FourierGrid freq row w c t)
    (localBand : ∀ k ∈ band, LocalBand L k c t) :
    (L : K)^2 * total band (fun k => w k *
      ((coord s a c k-coord s b t k)^2+(coord s a t k+coord s b c k)^2)) ≤
    2 * total row (fun x => (sliding s (4*L) a x)^2+(sliding s (4*L) b x)^2) := by
  let en := fun k => w k * (sqCoeff s a c t k * kernelSq (4*L) c t k) +
    w k * (sqCoeff s b c t k * kernelSq (4*L) c t k)
  have bound := total_le (s := band) (g := fun k => 2*en k) (f := fun k => (L : K)^2 *
      (w k * ((coord s a c k-coord s b t k)^2+(coord s a t k+coord s b c k)^2))) (by
    intro k hk
    have gain := band_gain (localBand k hk)
    have nn := grid.weight k (sub.subset hk)
    have re := OrderedRing.sq_nonneg (a := coord s a c k+coord s b t k)
    have im := OrderedRing.sq_nonneg (a := coord s a t k-coord s b c k)
    have four : 0 ≤ sqCoeff s a c t k + sqCoeff s b c t k := by
      have := two_squares (coord s a c k) (coord s a t k); have := two_squares (coord s b c k) (coord s b t k); unfold sqCoeff; grind
    have x := OrderedRing.mul_le_mul_of_nonneg_right gain four
    have y := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := (L : K)))
      (show 0 ≤ (coord s a c k+coord s b t k)^2+(coord s a t k-coord s b c k)^2 by grind)
    have z₁ := OrderedRing.mul_le_mul_of_nonneg_left x nn
    have z₂ := OrderedRing.mul_nonneg nn y
    dsimp [en, sqCoeff] at *
    grind)
  rw [total_mul, total_mul] at bound
  have full := total_sub sub en (by
    intro k hk
    have nn := grid.weight k hk
    have ker : 0 ≤ kernelSq (4*L) c t k := by
      exact two_squares ..
    have pos (f : Nat → K) : 0 ≤ w k*(sqCoeff s f c t k*kernelSq (4*L) c t k) :=
      OrderedRing.mul_nonneg nn (OrderedRing.mul_nonneg
        (show 0 ≤ sqCoeff s f c t k by exact two_squares ..) ker)
    dsimp [en]; have := pos a; have := pos b; grind)
  dsimp [en] at full
  rw [total_add freq, sliding_parseval freq row s nd _ inside a w c t grid,
    sliding_parseval freq row s nd _ inside b w c t grid, ← total_add] at full
  change total band en ≤ _ at full
  grind

end WideArcPowerSaving1Plus1
