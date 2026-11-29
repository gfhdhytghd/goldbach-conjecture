import ChenSubTenGRH.Distribution

namespace ChenSubTenGRH

theorem inverse_square_le {x t : Rat} (hx : 0 < x) (h : x ≤ t) (c : Rat) (hc : 0 ≤ c) :
    c/t^2 ≤ c/x^2 := by
  have m := SieveRun.pow_mono (Rat.le_of_lt hx) h 2
  have p := Rat.pow_pos (n := 2) (show 0 < t by grind)
  have cmp := Rat.mul_le_mul_of_nonneg_left m
    (Rat.mul_nonneg hc (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n := 2) hx))))
  have eq := Rat.div_mul_cancel (a := c) (show x^2 ≠ 0 by have := Rat.pow_pos (n := 2) hx; grind)
  exact div_le_of p (by grind)

/-- The square-factor, unit and missing complementary-prime charge starts
    from an absolute count. A single sixth-degree term prices it uniformly. -/
theorem normalized_exceptional {n t X T loss : Rat} (hx : 10777 ≤ X) (ht : X ≤ t)
    (hT : 0 < T) (normal : 8*n ≤ T*t^2)
    (raw : loss*expTerm (aCut*t) 6 ≤ 4*n) : loss ≤ T*(200/X^2) := by
  let v := expTerm (aCut*t) 6
  have pos : 0 < t := by grind
  have pos₂ := Rat.pow_pos (n := 2) pos
  have hv : 0 < v := Rat.mul_pos (Rat.pow_pos (Rat.mul_pos (by decide +kernel) pos))
    (Rat.inv_pos.mpr (fac_pos _))
  have eq : v=(aCut^6/fac 6)*(t^4*t^2) := by
    dsimp only [v,expTerm]
    rw [pow_mul_nat, show t^6=t^4*t^2 from pow_add_nat t 4 2]
    grind
  have grow := SieveRun.pow_mono (show (0:Rat) ≤ 10777 by decide) (Rat.le_trans hx ht) 2
  have comparison := Rat.mul_le_mul_of_nonneg_left grow (show 0 ≤ 400*aCut^6/fac 6 by decide +kernel)
  have initial : 1 ≤ (400*aCut^6/fac 6)*(10777:Rat)^2 := by decide +kernel
  have decay := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans initial comparison)
    (Rat.pow_nonneg (n := 4) (Rat.le_of_lt pos))
  have bound : t^4 ≤ 400*v := by grind
  have scaled := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_of_lt hT)
  have raw' : 2*loss*v ≤ T*t^2 := by change loss*v ≤ 4*n at raw; grind
  have price := Rat.mul_le_mul_of_nonneg_right raw' (Rat.le_of_lt pos₂)
  have cancel : loss*t^2 ≤ 200*T := Rat.le_of_mul_le_mul_right
    (show (loss*t^2)*v ≤ (200*T)*v by grind) hv
  have localBound := le_div_of pos₂ cancel
  have cmp := Rat.mul_le_mul_of_nonneg_left (inverse_square_le (by grind) ht 200 (by decide))
    (Rat.le_of_lt hT)
  grind

/-- From unweighted base variations and half-weighted medium variations. The
    proxy t is floor(log N); it is shared with the finite BJS recentering. -/
theorem normalized_ordinary {n t X T e m : Rat} (hx : 0 < X) (ht : X ≤ t) (hT : 0 < T)
    (normal : 8*n ≤ T*t^2) (base : e*t^5 ≤ 3*n) (medium : m*t^5 ≤ (3/2)*n) :
    10*t*(3*e+m) ≤ T*(14/X^2) := by
  have pos : 0 < t^2 := Rat.pow_pos (by grind)
  have raw : (10*t*(3*e+m))*t^2 ≤ 14*T := by
    apply Rat.le_of_mul_le_mul_right (c := t^2) _ pos
    have p := Rat.mul_nonneg (Rat.le_of_lt hT) (Rat.le_of_lt pos)
    grind
  have bounded := le_div_of pos raw
  have cmp := Rat.mul_le_mul_of_nonneg_left (inverse_square_le hx ht 14 (by decide))
    (Rat.le_of_lt hT)
  grind

private theorem total_le_length (xs : List α) (f : α → Rat) (c : Rat) (h : ∀ x ∈ xs, f x ≤ c) :
    total xs f ≤ (xs.length : Rat)*c := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun u hu => h u (by simp [hu]))
    simp only [total,List.length_cons,Rat.natCast_add,Rat.natCast_ofNat]
    grind

private theorem cancel_six {t : Rat} (ht : 0 < t) : t^4*(t^6)⁻¹ = (t^2)⁻¹ := by
  have p : 0 < t^6 := Rat.pow_pos ht
  have e := Rat.div_mul_cancel (a := 1) (show t^6 ≠ 0 by grind)
  have f := Rat.div_mul_cancel (a := 1) (show t^2 ≠ 0 by have := Rat.pow_pos (n := 2) ht; grind)
  have q := congrArg (· * t^4) f
  have r := congrArg (· * t^4) e
  apply Rat.le_antisymm
  all_goals apply Rat.le_of_mul_le_mul_right (c := t^6) _ p; grind

/-- The imprimitive cofactor s contributes its reciprocal Euler weight. -/
def cofactorWeight (s : Nat) : Rat :=
  let phi := ((List.range s).filter (fun r => Nat.gcd s r == 1)).length
  1/((s : Rat)*(phi : Rat))

private theorem cofactor_nonneg (s : Nat) : 0 ≤ cofactorWeight s := by
  let phi := ((List.range s).filter (fun r => Nat.gcd s r == 1)).length
  let d : Rat := (s : Rat)*(phi : Rat)
  have nn : 0 ≤ d := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  change 0 ≤ 1/d
  by_cases hd : d=0
  · rw [hd]; decide +kernel
  · exact Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr (show 0 < d by grind)))

private theorem relative_dyads (k : Nat) : forwardDyads (1/(2:Rat)^k) k ≤ 2 := by
  have p := Rat.pow_pos (n := k) (show (0:Rat) < 2 by decide)
  have eq := Rat.div_mul_cancel (a := 1) (show (2:Rat)^k ≠ 0 by grind)
  have h := imprimitive_cutoff (R := 1/(2:Rat)^k) (s := 1) (H := 1) k
    (Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr p))) (by decide) (by grind)
  exact Rat.le_trans h (by decide +kernel)

/-- For each cofactor the dyadic conductor R is at most 2^(i-k) times
    its own cutoff H/s. The remaining character contributions have already
    been bounded using the prime estimates and the multiplicative large sieve. -/
structure CharacterRemainders (n t variation : Rat) where
  cofactors : List Nat
  lastIndex : Nat → Nat
  eulerMass : total cofactors cofactorWeight ≤ 4
  characterBound : variation ≤
    n*(33*t/expTerm (aCut*t/8) 48) + (3*n/t^6) *
      total cofactors (fun s => cofactorWeight s *
        forwardDyads (1/(2:Rat)^(lastIndex s)) (lastIndex s))

/-- Keep H/s inside each character group before summing over cofactors. -/
theorem conductor_row_bound {n t variation : Rat} (h : CharacterRemainders n t variation)
    (hn : 0 ≤ n) (ht : 0 < t) :
    variation ≤ n*(33*t/expTerm (aCut*t/8) 48+24/t^6) := by
  have term (s : Nat) (_ : s ∈ h.cofactors) :
      cofactorWeight s * forwardDyads (1/(2:Rat)^(h.lastIndex s)) (h.lastIndex s) ≤
        2*cofactorWeight s := by
    have := Rat.mul_le_mul_of_nonneg_left (relative_dyads (h.lastIndex s)) (cofactor_nonneg s)
    grind
  have grouped := total_mono h.cofactors term
  rw [total_scale] at grouped
  have mass := h.eulerMass
  have cap := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans grouped (show 2*total h.cofactors cofactorWeight ≤ 8 by grind))
    (Rat.mul_nonneg (show 0 ≤ 3*n by grind) (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n := 6) ht))))
  have raw := h.characterBound
  grind

/-- Each member of xs is one half-weighted rectangle. The hypotheses for the
    count and variation precede division by the main term. -/
theorem normalized_rectangles (xs : List α) (f : α → Rat) {n t X T v expCap : Rat}
    (hn : 0 ≤ n) (hx : 0 < X) (ht : X ≤ t) (hT : 0 < T) (hv : 0 < v)
    (normal : 8*n ≤ T*t^2) (count : (xs.length : Rat) ≤ 240*t)
    (row : ∀ s ∈ xs, f s ≤ n*(33*t/v+24/t^6)) (exponential : 10080*t^5 ≤ expCap*v) :
    10*t*total xs f ≤ T*(7200/X^2+expCap) := by
  have p : 0 < t := by grind
  let g := 33*t/v+24/t^6
  have a := Rat.mul_nonneg (show 0 ≤ 33*t by grind) (Rat.le_of_lt (Rat.inv_pos.mpr hv))
  have b := Rat.mul_nonneg (show (0:Rat) ≤ 24 by decide)
    (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (n := 6) p)))
  have gpos : 0 ≤ g := by dsimp [g]; grind
  have cnt := Rat.mul_le_mul_of_nonneg_right count (Rat.mul_nonneg hn gpos)
  have raw := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (total_le_length xs f (n*g) row) cnt)
    (show 0 ≤ 10*t by grind)
  have scaled := Rat.mul_le_mul_of_nonneg_left normal
    (Rat.mul_nonneg (Rat.mul_nonneg (show (0:Rat) ≤ 300 by decide)
      (Rat.pow_nonneg (n := 2) (Rat.le_of_lt p))) gpos)
  have cancel := congrArg (fun z : Rat => 7200*T*z) (cancel_six p)
  have reduced : 10*t*total xs f ≤ T*(9900*t^5/v+7200/t^2) := by
    dsimp only [g] at scaled raw
    grind
  have ex := div_le_of hv (show 9900*t^5 ≤ expCap*v by
    have := Rat.pow_nonneg (n := 5) (Rat.le_of_lt p); grind)
  have poly := inverse_square_le hx ht 7200 (by decide)
  have bound := Rat.mul_le_mul_of_nonneg_left
    (show 9900*t^5/v+7200/t^2 ≤ 7200/X^2+expCap by grind) (Rat.le_of_lt hT)
  exact Rat.le_trans reduced bound

end ChenSubTenGRH
