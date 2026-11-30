import Std

namespace Shrinking.Fredholm
open Std Lean.Grind

variable {F R : Type} [Field F] [Field R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R]

/-- Magnitude of a real or complex number, with values in an ordered field.
Only the reverse triangle bound at 1 is needed for the tail proof. -/
structure Magnitude (F R : Type) [Field F] [Field R] [LE R] where
  norm : F → R
  nonneg : ∀ x, 0 ≤ norm x
  zero : norm 0 = 0
  one : norm 1 = 1
  separates : ∀ x, norm x = 0 → x = 0
  mul : ∀ x y, norm (x*y) = norm x * norm y
  reverse : ∀ x, 1-norm x ≤ norm (1-x)

def product (u : Nat→F) (k : Nat) : Nat→F
  | 0 => 1
  | n+1 => product u k n * (1-u (k+n))

def mass (v : Nat→R) (k : Nat) : Nat→R
  | 0 => 0
  | n+1 => mass v k n + v (k+n)

theorem split_product (u : Nat→F) (k n : Nat) :
    product u 0 (k+n) = product u 0 k * product u k n := by
  induction n with
  | zero => simp [product, Semiring.mul_one]
  | succ n ih => simp only [product, Nat.zero_add]; grind only

theorem finite_zero (u : Nat→F) (k n : Nat) :
    product u k n = 0 ↔ ∃ j, j<n ∧ u (k+j)=1 := by
  induction n with
  | zero => simp [product]; exact Ne.symm Field.zero_ne_one
  | succ n ih =>
    constructor
    · intro h
      rcases Field.of_mul_eq_zero (show product u k n*(1-u (k+n))=0 from h) with h | h
      · obtain ⟨j,hj,eq⟩ := ih.mp h
        exact ⟨j,by omega,eq⟩
      · exact ⟨n,by omega,by grind only⟩
    · rintro ⟨j,hj,eq⟩
      by_cases last : j=n
      · subst j; simp only [product, eq]; grind only
      · have := ih.mpr ⟨j,by omega,eq⟩
        simp only [product,this]; grind only

/-- A quantitative lower bound for every finite partial tail.
No infinite-product zero criterion appears among the assumptions. -/
theorem tail_lower (v : Magnitude F R) (u : Nat→F) (k n : Nat) :
    1-mass (fun i => v.norm (u i)) k n ≤ v.norm (product u k n) := by
  induction n with
  | zero => simp only [mass,product,v.one]; grind only
  | succ n ih =>
    let b := v.norm (u (k+n))
    let s := mass (fun i => v.norm (u i)) k n
    have hs0 : ∀ m, 0 ≤ mass (fun i => v.norm (u i)) k m := by
      intro m
      induction m with
      | zero => simp [mass]
      | succ m h => simp only [mass]; have := v.nonneg (u (k+m)); grind only
    have s0 : 0≤s := hs0 n
    have b0 : 0≤b := v.nonneg _
    have rev : 1-b ≤ v.norm (1-u (k+n)) := v.reverse _
    change 1-(s+b) ≤ v.norm (product u k n*(1-u (k+n)))
    rw [v.mul]
    by_cases large : 1≤s+b
    · have := OrderedRing.mul_nonneg (v.nonneg (product u k n)) (v.nonneg (1-u (k+n)))
      grind only
    · have ih' : 1-s ≤ v.norm (product u k n) := ih
      have h1 := OrderedRing.mul_nonneg
        (show 0≤v.norm (product u k n)-(1-s) by grind only) (v.nonneg (1-u (k+n)))
      have h2 := OrderedRing.mul_nonneg (show 0≤1-s by grind only)
        (show 0≤v.norm (1-u (k+n))-(1-b) by grind only)
      have h3 := OrderedRing.mul_nonneg s0 b0
      grind only

/-- The limit of the magnitudes of partial determinants. This holds for
the magnitude of the Fredholm product by continuity of the norm. -/
def Tends (x : Nat→R) (a : R) := ∀ e, 0<e → ∃ n, ∀ m, n≤m → a-e < x m ∧ x m < a+e

theorem infinite_zero (v : Magnitude F R) (u : Nat→F) (det : F)
    (limit : Tends (fun n => v.norm (product u 0 n)) (v.norm det))
    (small_tail : ∃ k, ∀ n, mass (fun i => v.norm (u i)) k n ≤ 1/2) :
    det=0 ↔ ∃ j, u j=1 := by
  constructor
  · intro null
    apply Classical.byContradiction
    intro none
    obtain ⟨k, bound⟩ := small_tail
    have head : product u 0 k ≠ 0 := by
      intro h
      obtain ⟨j,_,eq⟩ := (finite_zero u 0 k).mp h
      exact none ⟨j,by simpa using eq⟩
    let c := v.norm (product u 0 k)
    have hc : 0 < c := by
      have hn := v.nonneg (product u 0 k)
      have ne : c≠0 := fun h => head (v.separates _ h)
      change 0 < v.norm (product u 0 k)
      exact Std.lt_of_le_of_ne hn (Ne.symm ne)
    obtain ⟨n, incl⟩ := limit (c/4) (by grind)
    have upper := (incl (k+n) (by omega)).2
    change v.norm (product u 0 (k+n)) < v.norm det + c/4 at upper
    rw [null,v.zero, split_product, v.mul] at upper
    have tl := tail_lower v u k n
    have low : 1/2 ≤ v.norm (product u k n) := by have := bound n; grind
    have := OrderedRing.mul_nonneg (Std.le_of_lt hc) (show 0≤v.norm (product u k n)-1/2 by grind)
    change c*v.norm (product u k n) < 0+c/4 at upper
    grind
  · rintro ⟨j,eq⟩
    apply v.separates
    apply Classical.byContradiction
    intro ne
    have hpos := Std.lt_of_le_of_ne (v.nonneg det) (Ne.symm ne)
    obtain ⟨n, incl⟩ := limit (v.norm det/2) (by grind)
    let m := n+j+1
    have lower := (incl m (by dsimp [m]; omega)).1
    have hz := (finite_zero u 0 m).mpr ⟨j,by dsimp [m]; omega,by simpa using eq⟩
    change v.norm det - v.norm det / 2 < v.norm (product u 0 m) at lower
    rw [hz,v.zero] at lower
    grind

/-- Endpoint criterion for a positive top bounded by a. The compact
spectral theorem supplies attainment if the top reaches a. -/
theorem segment_iff {a t : R} (ha : 0<a) (cap : t≤a) (lam : Nat→R)
    (upper : ∀ j, lam j≤t) (attained : t=a → ∃ j, lam j=a)
    (isZero : R→Prop) (zeros : ∀ z, isZero z ↔ ∃ j, z*lam j=1) :
    (∀ z, 0≤z → z*a≤1 → ¬isZero z) ↔ t<a := by
  constructor
  · intro free
    apply Classical.byContradiction
    intro bad
    obtain ⟨j,eq⟩ := attained (by grind)
    have pos := Field.IsOrdered.inv_pos_iff.mpr ha
    exact free (1/a) (by grind) (by grind) ((zeros _).mpr ⟨j,by rw [eq]; grind⟩)
  · intro strict z hz capz zero
    obtain ⟨j,one⟩ := (zeros z).mp zero
    have sz : 0<z := by grind
    have := OrderedRing.mul_lt_mul_of_pos_left (show lam j<a by have := upper j; grind only) sz
    grind only


theorem disc_free (v : Magnitude F R) (eigen : Nat→F) (z det : F) {r c : R}
    (radius : v.norm z≤r) (cap : ∀ j, v.norm (eigen j)≤c) (inside : r*c<1)
    (limit : Tends (fun n => v.norm (product (fun j => z*eigen j) 0 n)) (v.norm det))
    (traceTail : ∃ k, ∀ n, mass (fun i => v.norm (z*eigen i)) k n ≤ 1/2) : det≠0 := by
  intro zero
  obtain ⟨j,eq⟩ := (infinite_zero v _ det limit traceTail).mp zero
  have eqn := congrArg v.norm eq
  change v.norm (z*eigen j) = v.norm 1 at eqn
  rw [v.mul,v.one] at eqn
  have r0 : 0≤r := Std.le_trans (v.nonneg _) radius
  have a := OrderedRing.mul_le_mul_of_nonneg_right radius (v.nonneg (eigen j))
  have b := OrderedRing.mul_le_mul_of_nonneg_left (cap j) r0
  grind only

/-- The prime-only ground-state test. In the physical operator the two
implications follow from simple ground eigenvalue and positivity of the
profile at each retained arithmetic atom. -/
theorem atom_segment {a t : R} (ha : 0<a) (cap : t≤a) (lam : Nat→R)
    (upper : ∀ j, lam j≤t) (attained : t=a → ∃ j, lam j=a)
    (isZero : R→Prop) (zeros : ∀ z, isZero z ↔ ∃ j, z*lam j=1)
    (hasPair : Prop) (groundEquality : t=a ↔ ¬hasPair) :
    (∀ z, 0≤z → z*a≤1 → ¬isZero z) ↔ hasPair := by
  rw [segment_iff ha cap lam upper attained isZero zeros]
  grind only

/-- The ground-state loss comparison used in place of an atom equivalence:
gap*mass ≤ (gap+normB)*loss and loss ≤ mass. -/
theorem ground_equality {a t g d m : R} (cap : t≤a) (gap : 0<g)
    (mass0 : 0≤m) (below : g*m≤(g+d)*(a-t)) (above : a-t≤m) :
    t=a ↔ m=0 := by
  constructor
  · intro eq
    have bound : g*m≤0 := by rw [eq] at below; grind only
    apply Classical.byContradiction
    intro ne
    have pos := OrderedRing.mul_pos gap (Std.lt_of_le_of_ne mass0 (Ne.symm ne))
    grind only
  · intro eq
    grind only

/-- A one-sided spectral gap alone gives no complex disc bound. -/
theorem one_sided_counterexample :
    (0:Rat) < 1 ∧ (1-(-1/3:Rat)*0)*(1-(-1/3:Rat)*(-3)) = 0 := by decide +kernel

/-- Absolute error of a finite partial tail, from absolute eigenvalue mass.
Together with completeness this is the Cauchy estimate for constructing the
infinite product before applying its zero criterion. -/
theorem tail_error (v : Magnitude F R)
    (tri : ∀ x y, v.norm (x+y) ≤ v.norm x + v.norm y)
    (neg : ∀ x, v.norm (-x)=v.norm x) (u : Nat→F) (k n : Nat)
    (small : ∀ j, mass (fun i => v.norm (u i)) k j ≤ 1/2) :
    v.norm (product u k n - 1) ≤ 2*mass (fun i => v.norm (u i)) k n := by
  induction n with
  | zero =>
    have ident : (1:F)-1=0 := by grind only
    simp only [product,mass,ident,v.zero]; grind only
  | succ n ih =>
    let P := product u k n
    let b := u (k+n)
    let s := mass (fun i => v.norm (u i)) k n
    have prev : v.norm (P-1) ≤ 2*s := ih
    have h1 := tri (P-1) 1
    rw [show P-1+1=P by grind only,v.one] at h1
    have cut : s≤1/2 := small n
    have ub : v.norm P≤2 := by grind
    have ab := OrderedRing.mul_le_mul_of_nonneg_right ub (v.nonneg b)
    have err := tri (P-1) (-(P*b))
    rw [neg,v.mul] at err
    change v.norm (P*(1-b)-1) ≤ 2*(s+v.norm b)
    rw [show P*(1-b)-1=P-1+ -(P*b) by grind only]
    grind only

omit [LT R] [LawfulOrderLT R] [OrderedRing R] in
/-- The minimum over all tail vectors preserves the lower bound; evaluating
at the zero tail supplies the head upper bound. -/
theorem schur_enclosure {U V : Type} (pencil : U→V→R) (schur norm : U→R)
    (atMin : U→V) (zero : V) {l h : R}
    (lower : ∀ x y, l*norm x ≤ pencil x y)
    (upper : ∀ x, pencil x zero ≤ h*norm x)
    (attain : ∀ x, pencil x (atMin x)=schur x)
    (minimal : ∀ x y, schur x≤pencil x y) (x : U) :
    l*norm x≤schur x ∧ schur x≤h*norm x :=
  ⟨attain x ▸ lower x (atMin x), Std.le_trans (minimal x zero) (upper x)⟩

end Shrinking.Fredholm
