import SubUnitAndKPPExplicitGRH1Plus1.EulerProduct

namespace SubUnitAndKPPExplicitGRH1Plus1.Budget
open Std Lean.Grind

theorem term_step (x : Rat) (n : Nat) :
    (expStage x (n+1)).1 = (expStage x n).1*x/(n+1:Nat) := by simp [expStage]

theorem sum_step (x : Rat) (n : Nat) :
    (expStage x (n+1)).2 = (expStage x n).2+(expStage x (n+1)).1 := by simp [expStage]

private theorem term_nonneg {x : Rat} (hx : 0 ≤ x) (n : Nat) : 0 ≤ (expStage x n).1 := by
  induction n with
  | zero => change (0:Rat) ≤ 1; decide +kernel
  | succ n ih =>
    rw [term_step]
    have hd := OrderedRing.pos_natCast_of_pos (R := Rat) (n+1) (by omega)
    exact OrderedRing.mul_nonneg (OrderedRing.mul_nonneg ih hx) (Preorder.le_of_lt (Rat.inv_pos.mpr hd))

private theorem term_ratio {x : Rat} (hx : 0 ≤ x) {n k : Nat} (hk : n+1 ≤ k) :
    (expStage x (k+1)).1 ≤ (x/(n+2:Nat))*(expStage x k).1 := by
  have t := term_nonneg hx k
  have hd := OrderedRing.pos_natCast_of_pos (R := Rat) (n+2) (by omega)
  have hd' := OrderedRing.pos_natCast_of_pos (R := Rat) (k+1) (by omega)
  have d := OrderedRing.natCast_le_natCast_of_le (R := Rat) (n+2) (k+1) (by omega)
  have rc := Rat.div_mul_cancel (a := x) (Preorder.ne_of_gt hd)
  have rpos : 0 ≤ x/(n+2:Nat) := OrderedRing.mul_nonneg hx (Preorder.le_of_lt (Rat.inv_pos.mpr hd))
  have p := OrderedRing.mul_nonneg rpos t
  have ub := OrderedRing.mul_le_mul_of_nonneg_left d p
  rw [term_step]
  apply Rat.le_of_mul_le_mul_right (c := ((k+1:Nat):Rat)) _ hd'
  rw [Rat.div_mul_cancel (Preorder.ne_of_gt hd')]
  grind only

/-- The very same pair evaluated by the certificate encloses *every*
later exponential partial sum, with no finite sampling assumption. -/
theorem exp_encloses_partials {x : Rat} (hx : 0 ≤ x) (n k : Nat)
    (small : x < (n+2:Nat)) (late : n ≤ k) :
    (expPair x n).1 ≤ (expStage x k).2 ∧ (expStage x k).2 ≤ (expPair x n).2 := by
  let r := x/(n+2:Nat)
  have hd := OrderedRing.pos_natCast_of_pos (R := Rat) (n+2) (by omega)
  have heq : r*(n+2:Nat) = x := Rat.div_mul_cancel (Preorder.ne_of_gt hd)
  have hr : r < 1 := by
    apply Rat.lt_of_mul_lt_mul_right (c := ((n+2:Nat):Rat)) _ (Preorder.le_of_lt hd)
    grind only
  have inv (j : Nat) :
      (expStage x n).2 ≤ (expStage x (n+j)).2 ∧
      ((expStage x (n+j)).2-(expStage x n).2)*(1-r)+(expStage x (n+j+1)).1 ≤ (expStage x (n+1)).1 := by
    induction j with
    | zero => simp only [Nat.add_zero]; grind only
    | succ j ih =>
      have up := term_ratio hx (n := n) (k := n+j+1) (by omega)
      change _ ≤ r*_ at up
      have pos := term_nonneg hx (n+j+1)
      rw [Nat.add_succ, sum_step]
      grind only
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le late
  obtain ⟨l,u⟩ := inv j
  have p := term_nonneg hx (n+j+1)
  change (expStage x n).2 ≤ _ ∧ _ ≤ (expStage x n).2+(expStage x n).1*x/(n+1:Nat)/(1-r)
  rw [← term_step]
  refine ⟨l, Rat.le_of_mul_le_mul_right (c := 1-r) ?_ (by grind only)⟩
  have e := Rat.div_mul_cancel (a := (expStage x (n+1)).1) (b := 1-r) (by grind only)
  grind only

private theorem term_sign (x : Rat) (n : Nat) :
    (expStage (-x) n).1 = (-1:Rat)^n*(expStage x n).1 := by
  induction n with
  | zero => simp [expStage]
  | succ n ih => rw [term_step, term_step, ih, Semiring.pow_succ]; simp only [Rat.div_def]; grind only

/-- The lower ordinate used at the fifteen cutoffs bounds every sufficiently
late partial sum of exp(-t), including between consecutive paired sums. -/
theorem neg_exp_encloses_partials {x : Rat} (hx : 0 ≤ x) (hx' : x ≤ 2) {k : Nat} (hk : 9 ≤ k) :
    expNegLow x ≤ (expStage (-x) k).2 := by
  have pair (j : Nat) : expNegLow x ≤ (expStage (-x) (9+2*j)).2 ∧
      (-1:Rat)^(9+2*j) = -1 := by
    induction j with
    | zero => simp [expNegLow]; decide
    | succ j ih =>
      let n := 9+2*j
      have p := term_nonneg hx (n+1)
      have d := OrderedRing.pos_natCast_of_pos (R := Rat) (n+2) (by omega)
      have up : (expStage x (n+2)).1 ≤ (expStage x (n+1)).1 := by
        rw [term_step]
        apply Rat.le_of_mul_le_mul_right (c := ((n+2:Nat):Rat)) _ d
        rw [Rat.div_mul_cancel (Preorder.ne_of_gt d)]
        have dn := OrderedRing.natCast_le_natCast_of_le (R := Rat) 2 (n+2) (by omega)
        exact OrderedRing.mul_le_mul_of_nonneg_left (by grind only) p
      have sign : (-1:Rat)^n = -1 := ih.2
      have a := term_sign x (n+1)
      have b := term_sign x (n+2)
      rw [show 9+2*(j+1) = n+2 by dsimp [n]; omega, sum_step, sum_step]
      simp only [Semiring.pow_succ, sign] at a b ⊢
      have low : expNegLow x ≤ (expStage (-x) n).2 := ih.1
      grind only
  let j := (k-9)/2
  have hj : k = 9+2*j ∨ k = (9+2*j)+1 := by dsimp [j]; omega
  obtain ⟨a,b⟩ := pair j
  rcases hj with h | h
  · simpa only [h] using a
  · rw [h, sum_step]
    have v := term_sign x ((9+2*j)+1)
    rw [Semiring.pow_succ,b] at v
    have := term_nonneg hx ((9+2*j)+1)
    grind only

private theorem atanTerm_nonnegative {x : Rat} (hx : 0 ≤ x) (k : Nat) : 0 ≤ atanTerm x k := by
  have hd := OrderedRing.pos_natCast_of_pos (R := Rat) (2*k+1) (by omega)
  exact OrderedRing.mul_nonneg (Rat.pow_nonneg hx) (Preorder.le_of_lt (Rat.inv_pos.mpr hd))

private theorem atanTerm_decreases {x : Rat} (hx : 0 ≤ x) (h1 : x ≤ 1) (k : Nat) :
    atanTerm x (k+1) ≤ atanTerm x k := by
  let n := 2*k+1
  have hd := OrderedRing.pos_natCast_of_pos (R := Rat) n (by dsimp [n]; omega)
  have hd' := OrderedRing.pos_natCast_of_pos (R := Rat) (n+2) (by omega)
  have x2 := OrderedRing.mul_nonneg (a := 1-x) (b := 1+x) (by grind only) (by grind only)
  have num := OrderedRing.mul_le_mul_of_nonneg_left (by grind only : x^2 ≤ 1) (Rat.pow_nonneg (n := n) hx)
  have t := Rat.div_mul_cancel (a := x^n) (Preorder.ne_of_gt hd)
  have slope := OrderedRing.mul_le_mul_of_nonneg_left
    (OrderedRing.natCast_le_natCast_of_le (R := Rat) n (n+2) (by omega)) (atanTerm_nonnegative hx k)
  change (x^n/(n:Rat))*(n:Rat) ≤ _ at slope
  change (x^n/(n:Rat))*(n:Rat) ≤ (x^n/(n:Rat))*((n+2:Nat):Rat) at slope
  unfold atanTerm
  rw [show 2*(k+1)+1=n+2 by dsimp [n]; omega, Semiring.pow_add]
  apply Rat.le_of_mul_le_mul_right (c := ((n+2:Nat):Rat)) _ hd'
  rw [Rat.div_mul_cancel (Preorder.ne_of_gt hd')]
  change x^n*x^2 ≤ (x^n/(n:Rat))*((n+2:Nat):Rat)
  grind only

/-- All later even and odd arctangent sums stay in the Machin enclosure.
The upper endpoint at stage m includes its first omitted positive term. -/
theorem atan_encloses_partials {x : Rat} (hx : 0 ≤ x) (h1 : x ≤ 1) (j : Nat) :
    (atanPair x).1 ≤ atanPaired x (4+j) ∧
    atanPaired x (4+j) ≤ atanPaired x (4+j)+atanTerm x (2*(4+j)) ∧
    atanPaired x (4+j)+atanTerm x (2*(4+j)) ≤ (atanPair x).2 := by
  induction j with
  | zero =>
    have p := atanTerm_nonnegative hx 8
    change atanPaired x 4 ≤ atanPaired x 4 ∧ atanPaired x 4 ≤ atanPaired x 4+atanTerm x 8 ∧
      atanPaired x 4+atanTerm x 8 ≤ atanPaired x 4+atanTerm x 8
    grind only
  | succ j ih =>
    let m := 4+j
    have a := atanTerm_decreases hx h1 (2*m)
    have b := atanTerm_decreases hx h1 (2*m+1)
    have p := atanTerm_nonnegative hx (2*m+2)
    change _ ≤ atanPaired x m ∧ _ ≤ atanPaired x m+atanTerm x (2*m) ∧
      atanPaired x m+atanTerm x (2*m) ≤ _ at ih
    rw [show 4+(j+1)=m+1 by rfl, atanPaired, show 2*(m+1)=2*m+2 by omega]
    grind only

end SubUnitAndKPPExplicitGRH1Plus1.Budget
