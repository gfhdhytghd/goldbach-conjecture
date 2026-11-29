import ChenSubTenGRH.Domain

namespace ChenSubTenGRH

theorem pow_add_nat (x : Rat) (i j : Nat) : x^(i+j)=x^i*x^j := by
  induction j with
  | zero => simp
  | succ j ih => simp only [Nat.add_succ,Rat.pow_succ,ih]; grind

theorem pow_mul_nat (x y : Rat) (n : Nat) : (x*y)^n=x^n*y^n := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Rat.pow_succ,ih]; grind

private def expTailSix (x : Rat) (n : Nat) := partialSeries (fun k => x^k/fac (6+k)) n

private theorem expTail_mono {x y : Rat} (hx : 0 ≤ x) (h : x ≤ y) (n : Nat) :
    expTailSix x n ≤ expTailSix y n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have step := Rat.mul_le_mul_of_nonneg_right (SieveRun.pow_mono hx h n)
      (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos (6+n))))
    change expTailSix x n+x^n/fac (6+n) ≤ expTailSix y n+y^n/fac (6+n)
    grind

private theorem expTail_append (x : Rat) (n : Nat) :
    expSum x (6+n) = expSum x 6 + x^6*expTailSix x n := by
  induction n with
  | zero => simp [expTailSix,partialSeries,Rat.add_zero]
  | succ n ih =>
    change expSum x (6+n)+x^(6+n)/fac (6+n) =
      expSum x 6+x^6*(expTailSix x n+x^n/fac (6+n))
    rw [ih,pow_add_nat]
    grind

/-- An exponential level test on every rational t≥X_j. Its 156-term prefix
    makes the full primorial-times-order test independent of identities for log. -/
theorem modulus_level (j : Nat) (t : Rat) (ht : blockStart j ≤ t) :
    (tinyPrimes.tail.prod : Rat)*t^6 <
      expSum ((1/2-theta)*t-ell*(order j : Rat)) 156 := by
  let c : Rat := (1/2-theta)-ell*8/10777
  let x₀ := c*10777
  let x := (1/2-theta)*t-ell*(order j : Rat)
  have ct : 0 < c := by decide +kernel
  have base := block_min j
  have growth := block_growth j
  have hscale : c*t ≤ x := by
    dsimp [c,x,theta,ell,order]
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  have hstart := Rat.mul_le_mul_of_nonneg_left (show (10777 : Rat) ≤ t by grind) (Rat.le_of_lt ct)
  have hx : x₀ ≤ x := by change c*10777 ≤ x; grind
  have coef : (tinyPrimes.tail.prod : Rat) < c^6*expTailSix x₀ 150 := by decide +kernel
  have tpos : 0 < t := by grind
  have a := Rat.mul_lt_mul_of_pos_right coef (Rat.pow_pos (n := 6) tpos)
  have mon := expTail_mono (x := x₀) (by decide +kernel) hx 150
  have b := Rat.mul_le_mul_of_nonneg_right (SieveRun.pow_mono
    (Rat.mul_nonneg (Rat.le_of_lt ct) (Rat.le_of_lt tpos)) hscale 6)
    (show 0 ≤ expTailSix x₀ 150 by decide +kernel)
  have xnonneg := Rat.le_trans (show 0 ≤ x₀ by decide +kernel) hx
  have d := Rat.mul_le_mul_of_nonneg_left mon (Rat.pow_nonneg (n := 6) xnonneg)
  have series := expTail_append x 150
  have zero := exp_lower (x := x) xnonneg (show 0 ≤ 6 by decide)
  change 0 ≤ expSum x 6 at zero
  rw [pow_mul_nat] at b
  change (tinyPrimes.tail.prod : Rat)*t^6 < expSum x (6+150)
  grind

/-- These sums start with R and successively double the conductor. For a fixed
    imprimitive cofactor s, the last conductor is at most H/s. -/
def forwardDyads (R : Rat) : Nat → Rat
  | 0 => R
  | k+1 => R + forwardDyads (2*R) k

theorem dyadic_conductors (R : Rat) (k : Nat) :
    forwardDyads R k + R = 2*(R*2^k) := by
  induction k generalizing R with
  | zero => simp [forwardDyads]; grind
  | succ k ih =>
    have h := ih (2*R)
    simp only [forwardDyads,Rat.pow_succ]
    grind

theorem imprimitive_cutoff {R s H : Rat} (k : Nat) (hr : 0 ≤ R) (hs : 0 < s)
    (h : (R*2^k)*s ≤ H) : forwardDyads R k ≤ (2*H)/s := by
  have e := congrArg (· * s) (dyadic_conductors R k)
  have hp := Rat.mul_nonneg hr (Rat.le_of_lt hs)
  apply le_div_of hs
  grind

def reciprocalDyads (R : Rat) : Nat → Rat
  | 0 => 1/R
  | k+1 => 1/R + reciprocalDyads (2*R) k

theorem reciprocal_dyadic_conductors {R : Rat} (hr : 0 < R) (k : Nat) :
    reciprocalDyads R k ≤ 2/R := by
  induction k generalizing R with
  | zero =>
    exact Rat.mul_le_mul_of_nonneg_right (show (1:Rat) ≤ 2 by decide)
      (Rat.le_of_lt (Rat.inv_pos.mpr hr))
  | succ k ih =>
    have p : 0 < 2*R := by grind
    have cmp := ih p
    have eq : 2/(2*R) = 1/R := by
      have a := Rat.div_mul_cancel (a := 2) (show 2*R ≠ 0 by grind)
      have b := Rat.div_mul_cancel (a := 1) (show R ≠ 0 by grind)
      apply Rat.le_antisymm
      all_goals apply Rat.le_of_mul_le_mul_right (c := R) _ hr; grind
    rw [eq] at cmp
    simp only [reciprocalDyads]
    grind

def expCharge := 10080*(10777:Rat)^5/expTerm (aCut*10777/8) 48

/-- The same exponential majorant is valid even at interior points of a block. -/
theorem exponential_distribution (t : Rat) (ht : 10777 ≤ t) :
    10080*t^5 ≤ expCharge*expTerm (aCut*t/8) 48 := by
  let c := aCut/8
  have eq (v : Rat) : expTerm (aCut*v/8) 48 = c^48/fac 48 * (v^5*v^43) := by
    have e : aCut*v/8=c*v := by dsimp [c]; grind
    rw [expTerm,e,pow_mul_nat,show v^48=v^5*v^43 from pow_add_nat v 5 43]
    grind
  have init : 10080 ≤ expCharge*(c^48/fac 48)*(10777:Rat)^43 := by decide +kernel
  have step := SieveRun.pow_mono (show (0:Rat) ≤ 10777 by decide) ht 43
  have cmp := Rat.mul_le_mul_of_nonneg_left step
    (show 0 ≤ expCharge*(c^48/fac 48) by decide +kernel)
  have h := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans init cmp)
    (Rat.pow_nonneg (n := 5) (show 0 ≤ t by grind))
  rw [eq]
  grind

theorem loglog_enclosure :
    (∀ k, expSum (92851695125968317/10^16) k ≤ 10777-1/10^14) ∧
    10777 < expSum (92851695125968318/10^16) 75 := by
  constructor
  · intro k
    exact Rat.le_trans (exp_taylor (x := 92851695125968317/10^16) (by decide +kernel)
      75 (by decide +kernel) k) (by decide +kernel)
  · decide +kernel

/-- Failure of the preceding integer for this particular modulus budget. -/
theorem previous_level_fails (k : Nat) :
    expSum ((1/2-theta)*10776-ell*8) k < (tinyPrimes.tail.prod : Rat)*10776^6-1 := by
  let x := (1/2-theta)*10776-ell*8
  have upper := exp_taylor (x := x) (by decide +kernel) 180 (by decide +kernel) k
  have cap : expSum x 180+2*expTerm x 180 < (tinyPrimes.tail.prod : Rat)*10776^6-1 := by decide +kernel
  change expSum x k < _
  grind

/-- The analytic consumer receives both the Taylor form of the modulus inequality
    and the uniform bound for every point in its block. -/
structure CheckedBlock (j : Nat) : Prop extends SieveGates j where
  proxyNormalization : 64*aCut*(1+1/10777)^2 < 7
  proxyRectangles : (bCut-aCut)*(2+eta)/(2*eta)*(1+1/10777)+1/10777 < 240
  modulus : ∀ t : Rat, blockStart j ≤ t → (tinyPrimes.tail.prod : Rat)*t^6 <
    expSum ((1/2-theta)*t-ell*(order j : Rat)) 156
  exponential : ∀ t : Rat, blockStart j ≤ t → 10080*t^5 ≤ expCharge*expTerm (aCut*t/8) 48

theorem checked_block (j : Nat) : CheckedBlock j :=
  { certified_gates j with
    proxyNormalization := by decide +kernel
    proxyRectangles := by decide +kernel
    modulus := modulus_level j
    exponential := fun t ht => exponential_distribution t (Rat.le_trans (block_min j) ht) }

end ChenSubTenGRH
