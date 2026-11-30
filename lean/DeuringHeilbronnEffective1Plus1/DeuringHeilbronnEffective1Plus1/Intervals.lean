import Std
import Init.Grind.Ordered.Field

namespace DeuringHeilbronnEffective1Plus1.Intervals

structure Box where
  lo : Rat
  hi : Rat
  ok : Bool := true
  deriving Repr

abbrev grid : Rat := 1000000000000000
def point (x : Rat) : Box := ⟨x,x,true⟩
def snap (a b : Rat) (ok : Bool := true) : Box :=
  ⟨((a*grid).floor : Rat)/grid, ((b*grid).ceil : Rat)/grid, ok⟩
def plus (a b : Box) : Box := snap (a.lo+b.lo) (a.hi+b.hi) (a.ok && b.ok)
def neg (a : Box) : Box := ⟨-a.hi,-a.lo,a.ok⟩
def sub (a b : Box) := plus a (neg b)
def times (a b : Box) : Box :=
  let p := a.lo*b.lo
  let q := a.hi*b.lo
  let r := a.lo*b.hi
  let s := a.hi*b.hi
  snap (min (min p q) (min r s)) (max (max p q) (max r s)) (a.ok && b.ok)
def inv (a : Box) : Box := snap (1/a.hi) (1/a.lo) (a.ok && decide (0 < a.lo))
def quot (a b : Box) := times a (inv b)

def Box.holds (a : Box) (x : Rat) := a.lo ≤ x ∧ x ≤ a.hi

theorem snap_holds {a b v : Rat} {h : Bool} (lo : a ≤ v) (hi : v ≤ b) : (snap a b h).holds v := by
  have l := Rat.floor_le (a*grid)
  have r := Rat.le_ceil (x := b*grid)
  simp only [snap,Box.holds]; grind only

theorem plus_holds {a b : Box} {x y : Rat} (hx : a.holds x) (hy : b.holds y) :
    (plus a b).holds (x+y) := by
  apply snap_holds <;> unfold Box.holds at hx hy <;> grind only

theorem neg_holds {a : Box} {x : Rat} (hx : a.holds x) : (neg a).holds (-x) := by
  unfold Box.holds neg at *; grind only

private theorem mul_range {l x h : Rat} (left : l ≤ x) (right : x ≤ h) (r : Rat) :
    min (l*r) (h*r) ≤ x*r ∧ x*r ≤ max (l*r) (h*r) := by
  have ll := Std.min_le_left (a := l*r) (b := h*r)
  have lr := Std.min_le_right (a := l*r) (b := h*r)
  have rl := Std.left_le_max (a := l*r) (b := h*r)
  have rr := Std.right_le_max (a := l*r) (b := h*r)
  by_cases hrs : 0 ≤ r
  · have a := Rat.mul_le_mul_of_nonneg_right left hrs
    have b := Rat.mul_le_mul_of_nonneg_right right hrs
    grind only
  · have a := Rat.mul_le_mul_of_nonneg_right left (show 0 ≤ -r by grind only)
    have b := Rat.mul_le_mul_of_nonneg_right right (show 0 ≤ -r by grind only)
    grind only

theorem times_holds {a b : Box} {x y : Rat} (hx : a.holds x) (hy : b.holds y) :
    (times a b).holds (x*y) := by
  obtain ⟨i,j⟩ := mul_range hx.1 hx.2 b.lo
  obtain ⟨k,l⟩ := mul_range hx.1 hx.2 b.hi
  have yb := mul_range hy.1 hy.2 x
  rw [Rat.mul_comm b.lo x,Rat.mul_comm b.hi x,Rat.mul_comm y x] at yb
  apply snap_holds
  · exact Std.le_trans (Std.le_min_iff.mpr ⟨Std.le_trans (Std.min_le_left ..) i,
      Std.le_trans (Std.min_le_right ..) k⟩) yb.1
  · exact Std.le_trans yb.2 (Std.max_le_iff.mpr ⟨Std.le_trans j (Std.left_le_max ..),
      Std.le_trans l (Std.right_le_max ..)⟩)

theorem inv_holds {a : Box} {x : Rat} (hx : a.holds x) (p : 0 < a.lo) :
    (inv a).holds (1/x) := by
  have xp := Std.lt_of_lt_of_le p hx.1
  have hp := Std.lt_of_lt_of_le xp hx.2
  apply snap_holds
  · have i := Rat.mul_le_mul_of_nonneg_right hx.2 (Std.le_of_lt (Rat.inv_pos.mpr xp))
    have j := Rat.mul_le_mul_of_nonneg_right i (Std.le_of_lt (Rat.inv_pos.mpr hp))
    have h₁ := Rat.mul_inv_cancel x (by grind only)
    have h₂ := Rat.mul_inv_cancel a.hi (by grind only)
    grind only
  · have i := Rat.mul_le_mul_of_nonneg_right hx.1 (Std.le_of_lt (Rat.inv_pos.mpr p))
    have j := Rat.mul_le_mul_of_nonneg_right i (Std.le_of_lt (Rat.inv_pos.mpr xp))
    have h₁ := Rat.mul_inv_cancel x (by grind only)
    have h₂ := Rat.mul_inv_cancel a.lo (by grind only)
    grind only

/-- Terms of exp(-v) in magnitude. The two-step nesting below encloses every
later even and odd partial sum, so it also encloses their common real limit. -/
def mag (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => mag x n * (x/(n+1 : Nat))

def evenTaylor (x : Rat) : Nat → Rat
  | 0 => 1
  | n+1 => evenTaylor x n - mag x (2*n+1) + mag x (2*n+2)

def oddTaylor (x : Rat) (n : Nat) := evenTaylor x n - mag x (2*n+1)

private theorem mag_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ mag x n := by
  induction n with
  | zero => change (0 : Rat) ≤ 1; decide
  | succ n ih =>
    apply Rat.mul_nonneg ih
    rw [Rat.div_def]; exact Rat.mul_nonneg hx (Std.le_of_lt (Rat.inv_pos.mpr (by grind)))

private theorem mag_decreases {x : Rat} (hx : 0 ≤ x) (h1 : x ≤ 1) (n : Nat) :
    mag x (n+1) ≤ mag x n := by
  have c : (1 : Rat) ≤ (↑(n+1) : Rat) := by grind
  have pos : (0 : Rat) < (↑(n+1) : Rat) := by grind only
  have r : x/(n+1 : Nat) ≤ 1 := by
    apply Rat.le_of_mul_le_mul_right _ pos
    rw [Rat.div_mul_cancel (by grind only)]
    grind only
  have := Rat.mul_le_mul_of_nonneg_left r (mag_nonneg hx n)
  simpa only [mag, Rat.mul_one] using this

theorem alternating_enclosure {x : Rat} (hx : 0 ≤ x) (h1 : x ≤ 1) (n m : Nat) :
    oddTaylor x n ≤ oddTaylor x (n+m) ∧ evenTaylor x (n+m) ≤ evenTaylor x n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have a := mag_decreases hx h1 (2*(n+m)+1)
    have b := mag_decreases hx h1 (2*(n+m)+2)
    change oddTaylor x n ≤ oddTaylor x ((n+m)+1) ∧ evenTaylor x ((n+m)+1) ≤ evenTaylor x n
    simp only [oddTaylor,evenTaylor] at ih ⊢
    rw [show 2*(n+m+1)+1 = (2*(n+m)+2)+1 by omega]
    grind only

/-- The endpoints before snapping are the degree-13 and degree-14 sums at x/16.
The nonnegative sixteenth power restores the original argument. -/
def decay (x : Rat) : Box :=
  let y := x/16
  let a := oddTaylor y 6
  let b := evenTaylor y 7
  snap (a^16) (b^16) (decide (0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ a ∧ a ≤ b))

/-- The j-th moment divided by 2^j, bounded above by the mass of g. -/
def normalizedMoment (j : Nat) : Rat := 64/((j+1)*(j+3)*(j+4)*(j+6) : Nat)

def moment (j : Nat) : Rat := 2^j * normalizedMoment j

def fact : Nat → Nat
  | 0 => 1
  | j+1 => (j+1)*fact j

def gterm (z : Rat) (j : Nat) := normalizedMoment j * mag (-2*z) j

def transform (z : Rat) : Box :=
  let v := ((List.range 25).map (gterm z)).sum
  let radius := (8/9 : Rat)*81*mag (2*max z (-z)) 25
  snap (v-radius) (v+radius) (decide (-2 ≤ z ∧ z ≤ 2))


private theorem power_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) : a^n ≤ b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have l := Rat.mul_le_mul_of_nonneg_right ih ha
    have r := Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (n := n) (Std.le_trans ha hab))
    simpa only [Rat.pow_succ] using Std.le_trans l r

/-- Every even Taylor partial sum of degree at least 14, rescaled back
to x by a sixteenth power, is inside the actual certificate interval. -/
theorem decay_encloses_tail {x : Rat} (good : (decay x).ok = true) (m : Nat) :
    (decay x).holds ((evenTaylor (x/16) (7+m))^16) := by
  simp only [decay,snap,decide_eq_true_eq] at good
  obtain ⟨h0,h1,hpos,_⟩ := good
  have low := (alternating_enclosure h0 h1 6 (m+1)).1
  rw [show 6+(m+1) = 7+m by omega] at low
  have term := mag_nonneg h0 (2*(7+m)+1)
  unfold oddTaylor at low
  have le : oddTaylor (x/16) 6 ≤ evenTaylor (x/16) (7+m) := by
    unfold oddTaylor; grind only
  apply snap_holds (power_mono hpos le 16)
  exact power_mono (Std.le_trans hpos le) (alternating_enclosure h0 h1 7 m).2 16

/-- The kernel moment is exactly the integral of each monomial term of
(32-40u²+20u³-u⁵)/30. Here y stands for 2^j. -/
theorem integrated_moment (v y : Rat) :
    2*y*((16/15)*(v+3)*(v+4)*(v+6)-(16/3)*(v+1)*(v+4)*(v+6)
        +(16/3)*(v+1)*(v+3)*(v+6)-(16/15)*(v+1)*(v+3)*(v+4)) = 64*y := by
  grind only

theorem mag_closed (z : Rat) (j : Nat) : mag z j * (fact j : Rat) = z^j := by
  induction j with
  | zero => simp [mag,fact,Rat.pow_zero]
  | succ j ih =>
    have nz : (↑(j+1) : Rat) ≠ 0 := by grind
    have quot := Rat.div_mul_cancel (a := z) nz
    simp only [mag,fact,Rat.natCast_mul,Rat.pow_succ]
    grind only

theorem gterm_closed (z : Rat) (j : Nat) :
    gterm z j * (fact j : Rat) = moment j * (-z)^j := by
  have h := mag_closed (-2*z) j
  have p : (-2*z)^j = (2 : Rat)^j * (-z)^j := by
    rw [← Lean.Grind.CommSemiring.mul_pow]; congr 1; grind only
  unfold gterm moment
  grind only

private theorem normalizedMoment_bounds (j : Nat) : 0 ≤ normalizedMoment j ∧ normalizedMoment j ≤ 8/9 := by
  let d := (j+1)*(j+3)*(j+4)*(j+6)
  have bound : 72 ≤ d := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (show 1 ≤ j+1 by omega) (show 3 ≤ j+3 by omega)) (show 4 ≤ j+4 by omega)) (show 6 ≤ j+6 by omega)
  have hd : (72 : Rat) ≤ (d : Rat) := Rat.natCast_le_natCast.mpr bound
  have p : 0 < (d : Rat) := by grind only
  change 0 ≤ 64/(d : Rat) ∧ 64/(d : Rat) ≤ 8/9
  constructor
  · rw [Rat.div_def]; exact Rat.mul_nonneg (by decide) (Std.le_of_lt (Rat.inv_pos.mpr p))
  · apply Rat.le_of_mul_le_mul_right _ p
    rw [Rat.div_mul_cancel (by grind only)]
    grind only

private theorem signed_mag {b v : Rat} (lo : -b ≤ v) (hi : v ≤ b) (j : Nat) :
    -mag b j ≤ mag v j ∧ mag v j ≤ mag b j := by
  induction j with
  | zero => change -(1 : Rat) ≤ 1 ∧ (1 : Rat) ≤ 1; decide
  | succ j ih =>
    obtain ⟨l,r⟩ := ih
    have a : 0 ≤ mag b j+mag v j := by grind only
    have c : 0 ≤ mag b j-mag v j := by grind only
    have u : 0 ≤ b+v := by grind only
    have w : 0 ≤ b-v := by grind only
    have left : -(mag b j*b) ≤ mag v j*v := by
      have := Rat.mul_nonneg a u; have := Rat.mul_nonneg c w; grind only
    have right : mag v j*v ≤ mag b j*b := by
      have := Rat.mul_nonneg a w; have := Rat.mul_nonneg c u; grind only
    have inv := Std.le_of_lt (Rat.inv_pos.mpr (show 0 < (↑(j+1) : Rat) by grind))
    have i := Rat.mul_le_mul_of_nonneg_right left inv
    have k := Rat.mul_le_mul_of_nonneg_right right inv
    simp only [mag,Rat.div_def]; grind only

private theorem gterm_bounds (z : Rat) (j : Nat) :
    let b := 2*max z (-z);
    -(8/9*mag b j) ≤ gterm z j ∧ gterm z j ≤ 8/9*mag b j := by
  let b := 2*max z (-z)
  have l := Std.left_le_max (a := z) (b := -z)
  have r := Std.right_le_max (a := z) (b := -z)
  have b0 : 0 ≤ b := by unfold b; grind only
  obtain ⟨x,y⟩ := signed_mag (b := b) (v := -2*z) (by unfold b; grind only) (by unfold b; grind only) j
  obtain ⟨p,q⟩ := normalizedMoment_bounds j
  have h := Rat.mul_le_mul_of_nonneg_right q (mag_nonneg b0 j)
  have i := Rat.mul_le_mul_of_nonneg_left x p
  have k := Rat.mul_le_mul_of_nonneg_left y p
  change -(8/9*mag b j) ≤ normalizedMoment j * mag (-2*z) j ∧ _ ≤ 8/9*mag b j
  grind only [gterm]

def transformTail (z : Rat) (j : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => gterm z j + transformTail z (j+1) n

private theorem tail_bounds {z : Rat} (lo : -2 ≤ z) (hi : z ≤ 2) (n j : Nat) (hj : 25 ≤ j) :
    let b := 2*max z (-z);
    -2*(8/9*mag b j) ≤ transformTail z j n ∧ transformTail z j n ≤ 2*(8/9*mag b j) := by
  let b := 2*max z (-z)
  have l := Std.left_le_max (a := z) (b := -z)
  have r := Std.right_le_max (a := z) (b := -z)
  have b0 : 0 ≤ b := by unfold b; grind only
  have b4 : b ≤ 4 := by
    have := Std.max_le_iff.mpr (And.intro hi (show -z ≤ 2 by grind only))
    unfold b; grind only
  induction n generalizing j with
  | zero => have := mag_nonneg b0 j; change -2*(8/9*mag b j) ≤ 0 ∧ 0 ≤ 2*(8/9*mag b j); grind only
  | succ n ih =>
    have inner := ih (j+1) (by omega)
    have term := gterm_bounds z j
    have d : (26 : Rat) ≤ (↑(j+1) : Rat) := Rat.natCast_le_natCast.mpr (show (26 : Nat) ≤ j+1 by omega)
    have p : 0 < (↑(j+1) : Rat) := by grind only
    have half : b/(j+1 : Nat) ≤ 1/2 := by
      apply Rat.le_of_mul_le_mul_right _ p
      rw [Rat.div_mul_cancel (by grind only)]; grind only
    have step := Rat.mul_le_mul_of_nonneg_left half (mag_nonneg b0 j)
    change -2*(8/9*mag b (j+1)) ≤ _ ∧ _ ≤ 2*(8/9*mag b (j+1)) at inner
    change -(8/9*mag b j) ≤ _ ∧ _ ≤ 8/9*mag b j at term
    change -2*(8/9*mag b j) ≤ gterm z j+transformTail z (j+1) n ∧
      gterm z j+transformTail z (j+1) n ≤ 2*(8/9*mag b j)
    simp only [mag] at inner
    grind only

/-- Every subsequent rational Taylor partial sum of the integrated kernel
is enclosed by the computed transform box. Both signs of z are allowed. -/
theorem transform_encloses_tail {z : Rat} (good : (transform z).ok = true) (n : Nat) :
    (transform z).holds (((List.range 25).map (gterm z)).sum + transformTail z 25 n) := by
  simp only [transform,snap,decide_eq_true_eq] at good
  have bounds := tail_bounds good.1 good.2 n 25 (by decide)
  have h := Std.left_le_max (a := z) (b := -z)
  have k := Std.right_le_max (a := z) (b := -z)
  have p := mag_nonneg (show 0 ≤ 2*max z (-z) by grind only) 25
  apply snap_holds
  all_goals dsimp only at bounds; grind only

end DeuringHeilbronnEffective1Plus1.Intervals
