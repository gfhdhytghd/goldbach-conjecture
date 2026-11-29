import ChenBonferroniGRH.ChenWeights
import ChenBonferroniGRH.Midpoint
import ChenBonferroniGRH.SieveRun

namespace ChenBonferroniGRH

def theta : Rat := 2411/5000
def penalty : Rat := 101/50000
def massBound : Rat := 3363/1000
def mertensUpper := logUpper 22 50 8 + 27/100 + 1/(2*22^2)
def order (j : Nat) := 36+2*j
def blockStart (j : Nat) : Rat := 50000*2^j
def delta (j : Nat) := massBound^(order j)/fac (order j)
def expArgument := 94/(24*expSum 11 30)+3/(expSum 22 65-2)
def epsTable : Rat := 6545/100000000

/-- Supremum of the nonnegative Taylor prefixes of exp(x) is at most N. -/
def ExpLE (x : Rat) (N : Nat) := ∀ k, expSum x k ≤ (N : Rat)
def InBlock (N j : Nat) := ExpLE (blockStart j) N ∧ ¬ExpLE (blockStart (j+1)) N
/-- For lambda≥0 this is N≥exp(exp(lambda)), using only rational comparisons. -/
def AboveLogLog (N : Nat) (lambda : Rat) :=
  ∀ q : Rat, 0 ≤ q → (∃ k, q ≤ expSum lambda k) → ExpLE q N

private theorem block_step (j : Nat) : blockStart (j+1) = 2*blockStart j := by
  simp only [blockStart,Rat.pow_succ]
  grind

private theorem block_growth (j : Nat) : 50000*((j : Rat)+1) ≤ blockStart j := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have : 0 ≤ (j : Rat) := Rat.natCast_nonneg
    rw [block_step]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    grind

private theorem block_min (j : Nat) : 50000 ≤ blockStart j := by
  have := block_growth j
  have : 0 ≤ (j : Rat) := Rat.natCast_nonneg
  grind

private theorem locate_block {N : Nat} (h : ExpLE 50000 N) : ∃ j, InBlock N j := by
  apply Classical.byContradiction
  intro hn
  have allBlocks (j : Nat) : ExpLE (blockStart j) N := by
    induction j with
    | zero => simpa [blockStart] using h
    | succ j ih => exact Classical.byContradiction fun bad => hn ⟨j,ih,bad⟩
  have bad := allBlocks N 2
  have linear (x : Rat) : expSum x 2 = 1+x := by
    simp [expSum,partialSeries,expTerm,fac]
    grind
  rw [linear] at bad
  have := block_growth N
  have : 0 ≤ (N : Rat) := Rat.natCast_nonneg
  grind

private theorem delta_nonneg (j : Nat) : 0 ≤ delta j :=
  Rat.mul_nonneg (Rat.pow_nonneg (show 0 ≤ massBound by decide +kernel))
    (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos _)))

private theorem delta_decrease (j : Nat) : 32*delta (j+1) ≤ delta j := by
  let m := order j
  have hstep : order (j+1) = m+2 := by dsimp [m,order]; omega
  have hprod : fac (m+2) = ((m : Rat)+2)*((m : Rat)+1)*fac m := by
    simp only [fac,Rat.natCast_add,Rat.natCast_ofNat]
    grind
  have den0 := fac_pos m
  have den1 := fac_pos (m+2)
  have e₀ : delta j*fac m = massBound^m := Rat.div_mul_cancel (by grind)
  have e₁ : delta (j+1)*fac (m+2) = massBound^m*massBound^2 := by
    rw [delta,hstep,Rat.div_mul_cancel (by grind),Rat.pow_succ,Rat.pow_succ]
    grind
  have hm : 36 ≤ (m : Rat) := Rat.natCast_le_natCast.mpr (show 36 ≤ order j by dsimp [order]; omega)
  have hl := Rat.mul_le_mul_of_nonneg_left (show 37 ≤ (m : Rat)+1 by grind)
    (show 0 ≤ (m : Rat)+2 by grind)
  have hg : 32*massBound^2 < 37*38 := by decide +kernel
  have co := Rat.mul_le_mul_of_nonneg_left
    (show 32*massBound^2 ≤ ((m : Rat)+2)*((m : Rat)+1) by grind) (delta_nonneg j)
  have pos := Rat.mul_pos (show 0 < (m : Rat)+2 by grind) (show 0 < (m : Rat)+1 by grind)
  have ee : delta (j+1)*(((m : Rat)+2)*((m : Rat)+1)) = delta j*massBound^2 := by
    rw [hprod] at e₁
    have eq := congrArg (· * massBound^2) e₀
    apply Rat.le_antisymm
    all_goals apply Rat.le_of_mul_le_mul_right (c := fac m) _ den0; grind
  apply Rat.le_of_mul_le_mul_right _ pos
  have mult := congrArg (32 * ·) ee
  grind

private theorem squared_gate (j : Nat) : (2*blockStart j)^9*(delta j)^2 < 1 := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have hp := delta_nonneg (j+1)
    have hq := SieveRun.pow_mono (Rat.mul_nonneg (show (0 : Rat) ≤ 32 by decide) hp)
      (delta_decrease j) 2
    have hbase : 0 ≤ (2*blockStart j)^9 := Rat.pow_nonneg (by have := block_min j; grind)
    have h := Rat.mul_le_mul_of_nonneg_left hq hbase
    have hn := Rat.mul_nonneg hbase (Rat.pow_nonneg (n := 2) hp)
    rw [block_step]
    grind

def truncCharge (j : Nat) := 120*(2*blockStart j)^3*delta j

private theorem trunc_uniform (j : Nat) : truncCharge j ≤ truncCharge 0 := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have h := delta_decrease j
    have hpos := delta_nonneg (j+1)
    have q := Rat.mul_le_mul_of_nonneg_left (show 8*delta (j+1) ≤ delta j by grind)
      (Rat.pow_nonneg (n := 3) (show 0 ≤ blockStart j by have := block_min j; grind))
    simp only [truncCharge,block_step] at ih ⊢
    grind

/-- Applicability conditions for the explicit external estimates. All entries are
    proved here. The BJS row is applied to a strict rational upper bound on epsilon. -/
structure SieveGates (j : Nat) : Prop where
  orderGate : (2*blockStart j)^9*(delta j)^2 < 1
  levelGate : ∀ t : Rat, blockStart j ≤ t →
    22*((order j : Nat) : Rat) + 9*(541/50+(7/10)*(j : Rat)+(t-blockStart j)/50000)
      ≤ (1/2-theta)*t
  logStart : 50000 < expSum (541/50) 30
  logTwo : ∀ k, logSum 2 k ≤ 7/10
  mertens : ∀ k, logSum 22 k + 27/100 + 1/(2*22^2) ≤ mertensUpper
  mass : mertensUpper ≤ massBound
  epsilon : ∀ k, expSum expArgument k - 1 < epsTable
  table : epsTable < 1/10000 ∧ 108*epsTable/(7/2) ≤ penalty
  gamma : ∀ j k, 14/25 < gammaSum (32+j) k
  gammaUpper : ∀ j k, gammaSum (32+j) (4+k) < 3/5
  eulerNormalization : 7/4 < expSum (14/25) 6
  eulerUpper : ∀ k, expSum (3/5) k < 2
  logShape : ∀ x : Rat, 1 ≤ x → ∀ k,
    2*(x-1)/(x+1) ≤ logSum x (k+1) ∧ logSum x (k+1) ≤ (x-1)*(x+1)/(2*x)
  bjsNumerator : ∀ (ws : List Rat), (∀ w ∈ ws, 0 ≤ w) → ∀ k,
    leftSum (fun u => logSum (1+u) (k+1)/(2+u)) 0 ws ≤
      (total ws id)^2/(2*(2+total ws id))
  bjsDecay : 32/3 < expSum (5/2) 8 ∧ 8/3 < expSum 1 5
  sieveRange : (9/2)*aCut ≤ theta ∧ aCut ≤ theta-bCut ∧
    theta-aCut ≤ 5*aCut ∧ bCut ≤ theta ∧ theta ≤ 2*bCut

theorem certified_gates (j : Nat) : SieveGates j := by
  constructor
  · exact squared_gate j
  · intro t ht
    have hb := block_growth j
    have hmax := block_min j
    dsimp [theta,order]
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · decide +kernel
  · intro k
    exact Rat.le_trans (log_taylor (x := 2) (C := 2) (by decide +kernel) (by decide)
      (by decide +kernel) 5 k) (by decide +kernel)
  · intro k
    have h := log_taylor (x := 22) (C := 8) (by decide +kernel) (by decide)
      (by decide +kernel) 50 k
    unfold mertensUpper
    grind
  · decide +kernel
  · intro k
    have h := exp_taylor (x := expArgument) (by decide +kernel) 2 (by decide +kernel) k
    have u : expSum expArgument 2+2*expTerm expArgument 2-1 < epsTable := by decide +kernel
    grind
  · decide +kernel
  · intro i k
    have hm := (gamma_tail 32 i k).1
    have hl := gamma_lower 32 4 k
    have hu : 14/25 < gammaLow 32 4 := by decide +kernel
    grind
  · intro i k
    have upper := (gamma_enclosure 32 4 i k).2
    have cap : gammaSum 32 4 + harmonicX 32 < 3/5 := by decide +kernel
    grind
  · decide +kernel
  · intro k
    have h := exp_taylor (x := 3/5) (by decide +kernel) 6 (by decide +kernel) k
    have cap : expSum (3/5) 6 + 2*expTerm (3/5) 6 < 2 := by decide +kernel
    grind
  · exact fun _ hx => log_reciprocal_bounds hx
  · intro ws hw k
    have h := bjs_riemann_upper ws 0 (by decide) hw k
    have eq : bjsCorrection 0=0 := by decide +kernel
    rw [Rat.zero_add,eq,bjs_correction_formula (total_nonneg ws id hw)] at h
    grind
  · decide +kernel
  · decide +kernel

def lowerMain (k : Nat) := logSum (7/2) k / (9/2) - penalty/16

def mediumSplit := theta-3*aCut
def mediumArgs : Nat → Rat
  | 0 => mediumSplit/aCut
  | 1 => (theta-aCut)/(theta-mediumSplit)
  | 2 => (theta-2*aCut)/(theta-aCut-mediumSplit)
  | 3 => bCut/mediumSplit
  | _ => (theta-mediumSplit)/(theta-bCut)

def mediumExpression (v : Nat → Rat) :=
  let p := 7*aCut/(2*theta)
  let q := 2*aCut/(theta-aCut)
  ((1/2-p+q+3*penalty/8)*v 0 - p*v 1 + q*v 2 +
    (aCut/theta+penalty)*v 3 + (aCut/theta)*v 4)/2

/-- Same Taylor prefix for each true logarithm. Its limit is the antiderivative. -/
def mediumSample (k : Nat) := mediumExpression (fun i => logSum (mediumArgs i) k)

/-- Outward enclosure. The coefficient of the second logarithm is negative. -/
def mediumMain (k : Nat) := mediumExpression (fun i =>
  if i=1 then logSum (mediumArgs i) k else logUpper (mediumArgs i) k)

theorem medium_log_enclosure (n k : Nat) (hk : n ≤ k) : mediumSample k ≤ mediumMain n := by
  let p := 7*aCut/(2*theta)
  let q := 2*aCut/(theta-aCut)
  have upper (i : Nat) (hz : 0 ≤ logZ (mediumArgs i)) (hc : 2*(logZ (mediumArgs i))^2 ≤ 1) :=
    log_taylor (x := mediumArgs i) (C := 2) hz (by decide) (show _ ≤ 2-1 by grind) n k
  have u₀ := Rat.mul_le_mul_of_nonneg_left (upper 0 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ 1/2-p+q+3*penalty/8 by decide +kernel)
  have u₁ := Rat.mul_le_mul_of_nonneg_left (log_lower (x := mediumArgs 1) (by decide +kernel) hk)
    (show 0 ≤ p by decide +kernel)
  have u₂ := Rat.mul_le_mul_of_nonneg_left (upper 2 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ q by decide +kernel)
  have u₃ := Rat.mul_le_mul_of_nonneg_left (upper 3 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ aCut/theta+penalty by decide +kernel)
  have u₄ := Rat.mul_le_mul_of_nonneg_left (upper 4 (by decide +kernel) (by decide +kernel))
    (show 0 ≤ aCut/theta by decide +kernel)
  change ( _ - p*_ + q*_ + _ + _)/2 ≤ ( _ - p*_ + q*_ + _ + _)/2
  simp only [ite_true,ite_false,reduceCtorEq]
  grind

def switchMain (c : Rat) := (5006/10000)*aCut*(1/theta+penalty/bCut)*(c+1/10^8)
def expCharge := 10^9*(50000:Rat)^6/expTerm (aCut*50000/8) 48
def distribution (j : Nat) := 10^9/(blockStart j)^3 + expCharge + 1/10^24
def reserve (j : Nat) := 200/(blockStart j)^2
def slack : Rat := 1/10^23

theorem numerical_margin :
    14/100000 < lowerMain 18 - mediumMain 18 - switchMain volumeCap -
      truncCharge 0 - distribution 0 - reserve 0 - 4*slack := by decide +kernel

/-- Nonnegative approximation errors due solely to replacing real multipliers
    by outward rational multipliers have a separate, displayed allowance. -/
structure RunFamily where
  base : SieveRun
  medium : List SieveRun
  switched : List SieveRun

def RunFamily.allSum (F : RunFamily) (g : SieveRun → Rat) :=
  g F.base + total F.medium g + total F.switched g

private theorem total_cost (xs : List SieveRun) (m : Nat) (L d : Rat) :
    total xs (fun s => s.cost m L d) =
    10*L*(total xs SieveRun.modelMass*d+total xs (fun s => s.errorSum m)) := by
  induction xs with
  | nil => simp [total]; grind
  | cons s xs ih => simp only [total,SieveRun.cost] at *; grind

private theorem all_cost (F : RunFamily) (m : Nat) (L d : Rat) :
    F.allSum (fun s => s.cost m L d) =
    (10*L*F.allSum SieveRun.modelMass)*d + 10*L*F.allSum (fun s => s.errorSum m) := by
  unfold RunFamily.allSum
  rw [total_cost,total_cost]
  unfold SieveRun.cost
  grind

/-- External analytic interface. The BJS inequalities concern counts *before*
    replacing the observed centre by its independent model. Other fields are
    distribution, prime-measure, or main-term estimates, never a Chen count or
    a positive final bracket. Section 6 of the accompanying derivation maps
    each field to its mathematical input. -/
structure AnalyticEstimates (N j : Nat) where
  family : RunFamily
  L : Rat
  scale : Rat
  missed : Rat
  level : 2 ≤ L
  scale_pos : 0 < scale
  base_valid : family.base.Valid L mertensUpper
  upper_valid : ∀ s ∈ family.medium ++ family.switched, s.Valid L mertensUpper
  bjs_lower : family.base.Lower
  bjs_upper : ∀ s ∈ family.medium ++ family.switched, s.Upper
  lower_counts : family.base.sifted ≤ total (List.range N) (roughWeight N)
  medium_counts : total (List.range N) (mediumWeight N) ≤ total family.medium SieveRun.sifted
  triple_counts : total (List.range N) (tripleWeight N) ≤ total family.switched SieveRun.sifted + missed
  base_model : ∀ lo, (∃ n, ∀ k, n ≤ k → lo ≤ lowerMain k) →
    scale*(lo-slack) ≤ family.base.mainTerm
  medium_model : ∀ hi, (∃ n, ∀ k, n ≤ k → mediumSample k ≤ hi) →
    total family.medium SieveRun.mainTerm ≤ scale*(hi+slack)
  switch_model : ∀ c : Rat, (∀ i, switchSample i ≤ c) →
    total family.switched SieveRun.mainTerm ≤ scale*(switchMain c+slack)
  trunc_mass : 10*L*family.allSum SieveRun.modelMass ≤ scale*(120*(2*blockStart j)^3)
  raw_variation : 10*L*family.allSum (fun s => s.errorSum (order j)) ≤ scale*distribution j
  elementary_losses : missed + total (List.range N) (defectWeight N) ≤ scale*(reserve j+slack)

structure ExplicitGRHSieveInputs : Prop where
  estimates : ∀ N j, 2 ∣ N → InBlock N j → SieveGates j → Nonempty (AnalyticEstimates N j)

private theorem reciprocal_power {x y : Rat} (hy : 0 < y) (h : y ≤ x)
    (c : Rat) (hc : 0 ≤ c) (k : Nat) : c/x^k ≤ c/y^k := by
  have hp := SieveRun.pow_mono (Rat.le_of_lt hy) h k
  have h₁ := Rat.pow_pos (n := k) hy
  have h₂ := Rat.pow_pos (n := k) (show 0 < x by grind)
  have h₃ := Rat.mul_nonneg hc (Rat.le_of_lt (Rat.inv_pos.mpr h₁))
  have h₄ := Rat.mul_le_mul_of_nonneg_left hp (show 0 ≤ c/y^k from h₃)
  have he := Rat.div_mul_cancel (a := c) (show y^k ≠ 0 by grind)
  exact div_le_of h₂ (by grind)

private theorem uniform_distribution (j : Nat) : distribution j ≤ distribution 0 ∧ reserve j ≤ reserve 0 := by
  have a := reciprocal_power (y := 50000) (by decide) (block_min j) (10^9) (by decide +kernel) 3
  have b := reciprocal_power (y := 50000) (by decide) (block_min j) 200 (by decide) 2
  have h : blockStart 0 = 50000 := by decide +kernel
  simp only [distribution,reserve,h]
  grind

theorem chen_block_lower {N j : Nat} (A : AnalyticEstimates N j) (gate : SieveGates j) :
    A.scale*(14/100000) < (chenCount N : Rat) := by
  let F := A.family
  let cost := fun s : SieveRun => s.cost (order j) A.L (delta j)
  have tr (s : SieveRun) (ok : s.Valid A.L mertensUpper) :
      (s.Lower → s.mainTerm-cost s ≤ s.sifted) ∧ (s.Upper → s.sifted ≤ s.mainTerm+cost s) := by
    have v : s.Valid A.L massBound := {ok with smallMass := Rat.le_trans ok.smallMass gate.mass}
    have h := s.apply_transfer (17+j) A.L massBound A.level v
    have eq : 2*(17+j)+2 = order j := by unfold order; omega
    simpa only [eq,cost,delta] using h
  have lower := (tr F.base A.base_valid).1 A.bjs_lower
  have up (xs : List SieveRun) (hs : ∀ s ∈ xs, s ∈ F.medium ++ F.switched) :
      total xs SieveRun.sifted ≤ total xs SieveRun.mainTerm + total xs cost := by
    rw [← total_add]
    exact total_mono xs fun s h => (tr s (A.upper_valid s (hs s h))).2 (A.bjs_upper s (hs s h))
  have hm := up F.medium (fun _ h => List.mem_append_left _ h)
  have hs := up F.switched (fun _ h => List.mem_append_right _ h)
  have c₁ := A.lower_counts
  have c₂ := A.medium_counts
  have c₃ := A.triple_counts
  have w := chen_weights N
  have sumWeight : F.base.mainTerm - total F.medium SieveRun.mainTerm -
      total F.switched SieveRun.mainTerm - F.allSum cost - A.missed -
      total (List.range N) (defectWeight N) ≤ (chenCount N : Rat) := by
    unfold RunFamily.allSum
    change F.base.sifted ≤ _ at c₁
    change _ ≤ total F.medium SieveRun.sifted at c₂
    change _ ≤ total F.switched SieveRun.sifted+A.missed at c₃
    grind
  have mass := Rat.mul_le_mul_of_nonneg_right A.trunc_mass (delta_nonneg j)
  have raw := A.raw_variation
  have costBd : F.allSum cost ≤ A.scale*(truncCharge j+distribution j) := by
    dsimp only [cost]; rw [all_cost]
    change _ ≤ A.scale*(_+_)
    unfold truncCharge
    dsimp only [F]
    grind
  have lower₁ := A.base_model (lowerMain 18) ⟨18,fun k hk => by
    have h := log_lower (x := 7/2) (by decide +kernel) hk
    unfold lowerMain
    grind⟩
  have medium₁ := A.medium_model (mediumMain 18) ⟨18,medium_log_enclosure 18⟩
  have switch₁ := A.switch_model volumeCap switch_midpoint_upper
  have losses := A.elementary_losses
  have totalBd : A.scale*(lowerMain 18-mediumMain 18-switchMain volumeCap-
      truncCharge j-distribution j-reserve j-4*slack) ≤ (chenCount N : Rat) := by
    dsimp only [F] at costBd sumWeight
    grind
  obtain ⟨ub,ur⟩ := uniform_distribution j
  have trunc := trunc_uniform j
  have margin := numerical_margin
  have product := Rat.mul_lt_mul_of_pos_left (show 14/100000 < lowerMain 18-mediumMain 18-
    switchMain volumeCap-truncCharge j-distribution j-reserve j-4*slack by grind) A.scale_pos
  grind

/-- Exact threshold log N≥50000. The count is of primes p<N for which N-p is
    a prime or a product of two primes, counted with multiplicity. -/
theorem chen_theorem_above_log_threshold (inputs : ExplicitGRHSieveInputs)
    (N : Nat) (even : 2 ∣ N) (large : ExpLE 50000 N) : 0 < chenCount N := by
  obtain ⟨j,hj⟩ := locate_block large
  have gate := certified_gates j
  obtain ⟨A⟩ := inputs.estimates N j even hj gate
  have lower := chen_block_lower A gate
  have pos := Rat.mul_pos A.scale_pos (show (0 : Rat) < 14/100000 by decide +kernel)
  exact Rat.natCast_pos.mp (show 0 < (chenCount N : Rat) by grind)

/-- Both stated decimal thresholds. No rounding is performed in the statement. -/
theorem chen_theorem_above_threshold (inputs : ExplicitGRHSieveInputs) (N : Nat) (even : 2 ∣ N)
    (large : AboveLogLog N (541/50) ∨ AboveLogLog N (11177135/1000000)) : 0 < chenCount N := by
  apply chen_theorem_above_log_threshold inputs N even
  rcases large with h | h
  · exact h 50000 (by decide) ⟨30,by decide +kernel⟩
  · exact h 50000 (by decide) ⟨30,by decide +kernel⟩

end ChenBonferroniGRH
