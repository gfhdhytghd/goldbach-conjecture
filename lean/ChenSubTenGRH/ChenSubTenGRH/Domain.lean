import ChenSubTenGRH.TailProduct
import ChenSubTenGRH.Midpoint
import ChenSubTenGRH.ChenWeights

namespace ChenSubTenGRH

def theta : Rat := 1204291/2500000
def ell : Rat := 29/2
def penalty : Rat := 59887/20000000
def massBound : Rat := 44159/31250
def invFloor : Rat := 2153391/500000
def tinyPrimes : List Nat := [2,3,5,7,11,13,17,19,23,29,31]
def tinyRecip := total tinyPrimes fun p => 1/(p : Rat)
def mertensUpper := logUpper ell 100 8 + 27/100 + 1/(2*ell^2) - tinyRecip + 1/31
def logPrimorial : Rat := 5066247/200000
def lambda : Rat := 928517/100000
def eta : Rat := 1/1000
def order (j : Nat) := 8+2*j
def blockStart (j : Nat) : Rat := 10777*2^j
def delta (j : Nat) := massBound^(order j)/fac (order j)
def tau (j : Nat) := invFloor*delta j
def expArgument := (39/20)/(ell*expSum (ell/2) 50) + 166/(24*expSum 20 80) +
  3/(expSum ell 65-2)
def epsTable : Rat := 97039/1000000000

/-- Supremum of the nonnegative Taylor prefixes of exp(x) is at most N. -/
def ExpLE (x : Rat) (N : Nat) := ∀ k, expSum x k ≤ (N : Rat)
def InBlock (N j : Nat) := ExpLE (blockStart j) N ∧ ¬ExpLE (blockStart (j+1)) N
/-- For lambda≥0 this is N≥exp(exp(lambda)), using only rational comparisons. -/
def AboveLogLog (N : Nat) (lambda : Rat) :=
  ∀ q : Rat, 0 ≤ q → (∃ k, q ≤ expSum lambda k) → ExpLE q N

private theorem block_step (j : Nat) : blockStart (j+1) = 2*blockStart j := by
  simp only [blockStart,Rat.pow_succ]
  grind

theorem block_growth (j : Nat) : 10777*((j : Rat)+1) ≤ blockStart j := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have : 0 ≤ (j : Rat) := Rat.natCast_nonneg
    rw [block_step]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    grind

theorem block_min (j : Nat) : 10777 ≤ blockStart j := by
  have := block_growth j
  have : 0 ≤ (j : Rat) := Rat.natCast_nonneg
  grind

theorem locate_block {N : Nat} (h : ExpLE 10777 N) : ∃ j, InBlock N j := by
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

theorem delta_nonneg (j : Nat) : 0 ≤ delta j :=
  Rat.mul_nonneg (Rat.pow_nonneg (show 0 ≤ massBound by decide +kernel))
    (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos _)))

theorem delta_decrease (j : Nat) : 32*delta (j+1) ≤ delta j := by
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
  have hm : 8 ≤ (m : Rat) := Rat.natCast_le_natCast.mpr (show 8 ≤ order j by dsimp [order]; omega)
  have hl := Rat.mul_le_mul_of_nonneg_left (show 9 ≤ (m : Rat)+1 by grind)
    (show 0 ≤ (m : Rat)+2 by grind)
  have hg : 32*massBound^2 < 9*10 := by decide +kernel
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

theorem tau_nonneg (j : Nat) : 0 ≤ tau j :=
  Rat.mul_nonneg (show 0 ≤ invFloor by decide +kernel) (delta_nonneg j)

theorem tau_uniform (j : Nat) : tau j ≤ tau 0 := by
  induction j with
  | zero => exact Rat.le_refl
  | succ j ih =>
    have cmp := delta_decrease j
    have q := Rat.mul_le_mul_of_nonneg_left
      (show delta (j+1) ≤ delta j by have := delta_nonneg (j+1); grind)
      (show 0 ≤ invFloor by decide +kernel)
    exact Rat.le_trans q ih

private def trial (p : Nat) :=
  decide (2 ≤ p) && (List.range (p+1)).all (fun d => decide (d ∣ p → d=1 ∨ d=p))

theorem tiny_prime_list (p : Nat) (h : p ≤ 31) : Prime p ↔ p ∈ tinyPrimes := by
  have mem : p ∈ List.range 32 := List.mem_range.mpr (by omega)
  have cert : (List.range 32).all (fun n => trial n == tinyPrimes.contains n) := by decide +kernel
  have test := List.all_eq_true.mp cert p mem
  have iff' : trial p = true ↔ Prime p := by
    simp only [trial,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
    constructor
    · rintro ⟨hp,hd⟩
      exact ⟨hp,fun d hdiv => hd d (by have := Nat.le_of_dvd (by omega : 0 < p) hdiv; omega) hdiv⟩
    · rintro ⟨hp,hd⟩
      exact ⟨hp,fun d _ => hd d⟩
  simp only [← iff',beq_iff_eq.mp test,List.contains_iff_mem]

/-- Polynomial minorant for the inner integral in f(5). Both factors use
    rational tangent bounds. The antiderivatives below are evaluated exactly. -/
def innerPoly (x : Rat) := (56-32*x)/125
def outerPoly (r : Rat) := 8/25-16*r/225
def baseCorrection : Rat :=
  (8/25)*(28/375-8/375)-(16/225)*(7/125-32/1875)

theorem lower_tangents (x r : Rat) (hx : Inside 0 1 x) (hr : Inside 0 1 r) (k : Nat) :
    0 ≤ x*innerPoly x ∧ x*innerPoly x ≤ logSum (1+x) (k+1)/(2+x) ∧
    0 ≤ outerPoly r ∧ outerPoly r ≤ 1/(3+r) := by
  have sq (q : Rat) : 0 ≤ q^2 := by
    rcases (show 0 ≤ q ∨ q ≤ 0 from Rat.le_total) with h | h
    · exact Rat.pow_nonneg h
    · have := Rat.mul_nonneg (show 0 ≤ -q by grind) (show 0 ≤ -q by grind)
      grind
  have xs := sq (2*x-1)
  have rs := sq (4*r-3)
  have pos := Rat.mul_nonneg xs (show 0 ≤ 8*x+26 by have := hx.1; grind)
  have l := (log_reciprocal_bounds (x := 1+x) (by have := hx.1; grind) k).1
  have b : 0 < 2+x := by have := hx.1; grind
  have h := Rat.div_mul_cancel (a := 2*((1+x)-1)) (show (1+x)+1 ≠ 0 by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_right l (show 0 ≤ (1+x)+1 by grind)
  have mult := Rat.mul_le_mul_of_nonneg_left (show innerPoly x*(2+x)^2 ≤ 2 by
    unfold innerPoly; grind) hx.1
  have p₁ := Rat.mul_nonneg hx.1 (show 0 ≤ innerPoly x by have := hx.2; unfold innerPoly; grind)
  refine ⟨p₁,le_div_of b ?_,?_,le_div_of (by have := hr.1; grind) ?_⟩
  · apply Rat.le_of_mul_le_mul_right (c := 2+x) _ b
    grind
  · unfold outerPoly; have := hr.2; grind
  · unfold outerPoly; grind

structure SieveGates (j : Nat) : Prop where
  factorial : 32*delta (j+1) ≤ delta j
  relative : tau j ≤ tau 0
  levelGate : ∀ t : Rat, blockStart j ≤ t →
    logPrimorial+ell*(order j : Rat)+6*(lambda+(7/10)*(j : Rat)+(t-blockStart j)/10777)
      ≤ (1/2-theta)*t
  primorial : tinyPrimes.tail.prod = 100280245065 ∧
    (tinyPrimes.tail.prod : Rat) < expSum logPrimorial 85
  logStart : 10777 < expSum lambda 50
  subTen : lambda < 10
  logTwo : ∀ k, logSum 2 k ≤ 7/10
  mertens : ∀ k, logSum ell k + 27/100 + 1/(2*ell^2) - tinyRecip + 1/31 ≤ mertensUpper
  mass : mertensUpper ≤ massBound
  inverseTail : ∀ k, expSum ((31/30)*massBound) k ≤ invFloor
  epsilon : ∀ k, expSum expArgument k - 1 < epsTable
  table : epsTable < 1/10000 ∧ 108*epsTable/(7/2) ≤ penalty ∧ 1/3+penalty < 17/50
  gamma : ∀ i k, 14/25 < gammaSum (32+i) k
  gammaUpper : ∀ i k, gammaSum (32+i) (4+k) < 3/5
  eulerNormalization : 7/4 < expSum (14/25) 6
  eulerUpper : ∀ k, expSum (3/5) k < 2
  logShape : ∀ x : Rat, 1 ≤ x → ∀ k,
    2*(x-1)/(x+1) ≤ logSum x (k+1) ∧ logSum x (k+1) ≤ (x-1)*(x+1)/(2*x)
  bjsNumerator : ∀ (ws : List Rat), (∀ w ∈ ws, 0 ≤ w) → ∀ k,
    leftSum (fun u => logSum (1+u) (k+1)/(2+u)) 0 ws ≤
      (total ws id)^2/(2*(2+total ws id))
  bjsDecay : 96/5 < expSum 3 12 ∧ 8/3 < expSum 1 5
  sieveRange : 5*aCut ≤ theta ∧ aCut ≤ theta-bCut ∧ theta-aCut ≤ 5*aCut ∧
    bCut ≤ theta ∧ theta ≤ 2*bCut ∧ aCut < theta-3*aCut ∧ theta-3*aCut < bCut
  primeEndpoints : 1423 < expSum ell 16 ∧ (4*10^18 : Rat) < expSum 43 75 ∧
    43 < aCut*blockStart j ∧ ell < aCut*blockStart j ∧ 8*aCut/7 < 1/8
  butheTop : ∀ k, expSum 40 k < 10^19
  rectangles : (bCut-aCut)*(2+eta)/(2*eta)+1/10777 < 240
  normalization : 1/3+penalty < 17/50 ∧ 5 < aCut*10777/8
  tinyPrimeMeasure : (4*aCut*10777+6)/(24*expTerm (aCut*10777/2) 48) < 1/10^30 ∧
    1/(aCut*expTerm (aCut*10777) 48) < 1/10^30

theorem certified_gates (j : Nat) : SieveGates j := by
  constructor
  · exact delta_decrease j
  · exact tau_uniform j
  · intro t ht
    have hb := block_growth j
    have hmax := block_min j
    dsimp [theta,order,lambda,logPrimorial,ell]
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat]
    grind
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · intro k
    exact Rat.le_trans (log_taylor (x := 2) (C := 2) (by decide +kernel) (by decide)
      (by decide +kernel) 5 k) (by decide +kernel)
  · intro k
    have h := log_taylor (x := ell) (C := 8) (by decide +kernel) (by decide)
      (by decide +kernel) 100 k
    unfold mertensUpper
    grind
  · decide +kernel
  · intro k
    exact Rat.le_trans (exp_taylor (x := (31/30)*massBound) (by decide +kernel) 20
      (by decide +kernel) k) (by decide +kernel)
  · intro k
    have h := exp_taylor (x := expArgument) (by decide +kernel) 4 (by decide +kernel) k
    have u : expSum expArgument 4+2*expTerm expArgument 4-1 < epsTable := by decide +kernel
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

  · have h := block_min j
    have cap : 1000 < aCut*10777 := by decide +kernel
    have p := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ aCut by decide +kernel)
    exact ⟨by decide +kernel, by decide +kernel, by grind, by unfold ell; grind, by decide +kernel⟩
  · intro k
    have h := exp_taylor (x := 40) (by decide) 85 (by decide +kernel) k
    have u : expSum 40 85+2*expTerm 40 85 < 10^19 := by decide +kernel
    grind
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem run_inverse_floor {s : SieveRun} {L : Rat}
    (valid : s.Valid L mertensUpper) (small : ∀ p ∈ s.small, s.dens p ≤ 1/31)
    (j : Nat) (gate : SieveGates j) : 1 ≤ invFloor*avoid s.dens s.small := by
  apply tail_product_floor _ _ (31/30) massBound invFloor (by decide +kernel) valid.smallUnit
    _ (Rat.le_trans valid.smallMass gate.mass) gate.inverseTail
  intro p hp
  have v := valid.smallUnit p hp
  have h := Rat.mul_nonneg v.1 (show 0 ≤ 1/30-(31/30)*s.dens p by have := small p hp; grind)
  grind

end ChenSubTenGRH
