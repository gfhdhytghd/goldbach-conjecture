import ShortIntervalGoldbach.DivisorMass
import ShortIntervalGoldbach.Parameters

namespace ShortIntervalGoldbach
open Std Lean.Grind Field.NormNum Witness
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]
local notation "ι" => (ofRat (α := R))

private theorem cast_tail_weight : ι weightTail = 100/17 := by
  rw [show weightTail = (100/17:Rat) from by decide +kernel]
  exact cast_frac 100 17

/-- Absolute error of the finite singular series. -/
noncomputable def truncationError (a b : R) : R := by
  classical
  exact if a ≤ b then b-a else a-b

private theorem truncation_error_spec (a b : R) :
    0 ≤ truncationError a b ∧ a-truncationError a b ≤ b := by
  unfold truncationError
  split <;> grind

/-- Block data at the midpoint (a+b)/2. Fourier coefficients are divided
by h. Squared amplitudes use h sqrt(X) log(X)^2 and masses use h log(X).
Indices n refer to Fourier frequency 2n. -/
structure AnalyticBlock (s : RealScale R) (X h t a b : R) where
  S : Nat → Coefficient R
  M : Nat → Coefficient R
  singular : Nat → R
  truncated : Nat → R
  overlap : Nat → R
  zOutside : R
  zCore : R
  outsideMass : R
  coreS : R
  coreM : R
  outsideNonneg : 0 ≤ zOutside
  coreNonneg : 0 ≤ zCore
  outsideMassNonneg : 0 ≤ outsideMass
  poissonOutside : zOutside^2 ≤ ι (K*Q)
  poissonCore : zCore^2 ≤ ι (K*Qc)
  parseval : outsideMass+coreS^2 ≤ ι massS
  plancherel : coreM^2 ≤ ι massM
  bessel : energy (midpoints s a b) S M ≤
    ((zOutside+ι eo)^2*outsideMass + (zCore+ι ec)^2*(coreS+coreM)^2)*
      (s.sqrt X*(s.log X)^3)
  eulerProduct : ∀ n ∈ midpoints s a b, ι singularLower ≤ singular n
  eulerTail : ∀ n ∈ midpoints s a b,
    truncationError (singular n) (truncated n) ≤ tailPrice s t*(divisorCount (2*n):R)
  plateau : ∀ n ∈ midpoints s a b, 1 ≤ overlap n
  extension : ∀ n ∈ midpoints s a b, overlap n*truncated n-ι arc ≤ (M n).re
  properPowers : ∀ n ∈ midpoints s a b, ¬ PrimePair ((a+b)/2) h n → (S n).re ≤ ι D

/-- The explicit analytic estimates proved in the manuscript under
Dirichlet GRH. Each field concerns one analytic object or one block.
No exception cardinality occurs among the hypotheses. -/
structure ShortIntervalGRHInputs (s : RealScale R) : Prop where
  block : ∀ X h a b, 4000000000000000000 ≤ X →
    s.sqrt X*(s.log X)^3 ≤ 2*h → 8*h ≤ X → BlockInterval X h a b →
    Nonempty (AnalyticBlock s X h (denominator s X h : R) a b)

private theorem round_amplitude {z e u p : R} (hz : 0 ≤ z) (he : 0 ≤ e)
    (room : 0 ≤ u-e) (power : z^2 ≤ p) (cap : p ≤ (u-e)^2) :
    (z+e)^2 ≤ u^2 := by
  have := le_of_square room (Std.le_trans power cap)
  apply sq_mono <;> grind

private theorem split_core {o c m p q : R} (sep : c < o) (cal : (o-c)*m=o*c) :
    c*(p+q)^2 ≤ o*p^2+m*q^2 := by
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left (c := o-c) (by grind)).mp
  have := OrderedRing.sq_nonneg (a := (o-c)*p-c*q)
  have := congrArg (· * q^2) cal
  grind

theorem AnalyticBlock.energy_estimate {s : RealScale R} {X h t a b : R}
    (B : AnalyticBlock s X h t a b) (norm : 0 ≤ s.sqrt X*(s.log X)^3) :
    energy (midpoints s a b) B.S B.M ≤ ι energyCap*(s.sqrt X*(s.log X)^3) := by
  have room₁ := rat_nonneg (R := R) budget.outerRoom
  have room₂ := rat_nonneg (R := R) budget.coreRoom
  have cap₁ := rat_le (R := R) budget.outside
  have cap₂ := rat_le (R := R) budget.inside
  rw [ofRat_npow, ofRat_sub] at cap₁ cap₂
  rw [ofRat_sub] at room₁ room₂
  have ho := round_amplitude B.outsideNonneg (rat_nonneg budget.outerResidual) room₁ B.poissonOutside cap₁
  have hc := round_amplitude B.coreNonneg (rat_nonneg budget.coreResidual) room₂ B.poissonCore cap₂
  have main := OrderedRing.mul_le_mul_of_nonneg_right ho B.outsideMassNonneg
  have inside := OrderedRing.mul_le_mul_of_nonneg_right hc (OrderedRing.sq_nonneg (a := B.coreS+B.coreM))
  have sep := rat_le (R := R) budget.strictSep
  rw [show ι (1/100:Rat) = 1/100 from cast_frac 1 100, ofRat_sub, ofRat_npow, ofRat_npow] at sep
  have eqn := congrArg (ofRat (α := R)) budget.splitEq
  simp only [ofRat_mul, ofRat_sub, ofRat_npow] at eqn
  have split := split_core (p := B.coreS) (q := B.coreM) (by grind : (ι core)^2 < (ι outer)^2) eqn
  have ms := OrderedRing.mul_le_mul_of_nonneg_left B.parseval (OrderedRing.sq_nonneg (a := ι outer))
  have mm := OrderedRing.mul_le_mul_of_nonneg_left B.plancherel (rat_nonneg budget.multiplier)
  have hz : (B.zOutside+ι eo)^2*B.outsideMass + (B.zCore+ι ec)^2*(B.coreS+B.coreM)^2 ≤
      ι energyCap := by
    simp only [energyCap, ofRat_add, ofRat_mul, ofRat_npow]
    grind
  exact Std.le_trans B.bessel (OrderedRing.mul_le_mul_of_nonneg_right hz norm)

theorem AnalyticBlock.exception_alternative {s : RealScale R} {X h H t a b : R}
    (B : AnalyticBlock s X h t a b) (I : BlockInterval X h a b) (ha : 0 ≤ a)
    (width : 5*h/4 ≤ H) {n : Nat} (hn : n ∈ midpoints s a b) (he : exceptional H n = true) :
    ι delta ≤ truncationError (B.singular n) (B.truncated n) ∨ ι gap ≤ (B.M n).re-(B.S n).re := by
  by_cases ht : ι delta ≤ truncationError (B.singular n) (B.truncated n)
  · exact Or.inl ht
  apply Or.inr
  have near := I.centered ((midpoint_mem s ha I.ordered n).mp hn)
  have hs := B.properPowers n hn (no_local_pair near width he)
  have sing := B.eulerProduct n hn
  have tr := (truncation_error_spec (B.singular n) (B.truncated n)).2
  have conv := B.plateau n hn
  have hm := B.extension n hn
  have pos := rat_le (R := R) budget.positiveMain
  rw [show ι (1:Rat) = 1 from (ofNat_eq (α := R) 1).symm, ofRat_sub] at pos
  have lower : 0 ≤ B.truncated n := by grind
  have := OrderedRing.mul_le_mul_of_nonneg_right conv lower
  have num := rat_le (R := R) budget.gapBudget
  simp only [ofRat_add] at num
  grind

private theorem norm_positive {s : RealScale R} {X h t : R} (P : ParameterBounds s X h t) :
    0 ≤ s.sqrt X*(s.log X)^3 := by
  have hL := P.logMin
  have := cube_mono (a := (42:R)) (by grind) hL
  exact OrderedRing.mul_nonneg (Preorder.le_of_lt P.rootPos) (by grind)

theorem AnalyticBlock.truncation_mass {s : RealScale R} {X h t a b : R}
    (B : AnalyticBlock s X h t a b) (P : ParameterBounds s X h t) (I : BlockInterval X h a b) :
    total (midpoints s a b) (fun n => truncationError (B.singular n) (B.truncated n)) ≤
      tailPrice s t*(ι divMass*h*s.log X) := by
  have bound := total_mono (midpoints s a b) B.eulerTail
  rw [total_scale] at bound
  rw [show ι divMass = (21/20:R) from cast_frac 21 20]
  exact Std.le_trans bound (OrderedRing.mul_le_mul_of_nonneg_left
    (block_divisor_mass s P.cutoff P.lowerWidth I) P.pricePos)

theorem AnalyticBlock.count_estimate {s : RealScale R} {X H h t a b : R}
    (B : AnalyticBlock s X h t a b) (P : ParameterBounds s X h t)
    (I : BlockInterval X h a b) (ha : 0 ≤ a) (width : 5*h/4 ≤ H) :
    ((midpoints s a b).countP (exceptional H) : R) ≤
      (807/100:R)*(s.sqrt X*(s.log X)^3) +
      (100/17:R)*(21/20:R)*tailPrice s t*h*s.log X := by
  let K₀ := midpoints s a b
  let err := fun n => truncationError (B.singular n) (B.truncated n)
  have tailUnit := rat_le (R := R) budget.tailUnit
  have energyUnit := rat_le (R := R) budget.energyUnit
  have one : ι (1:Rat) = 1 := (ofNat_eq (α := R) 1).symm
  rw [one, ofRat_mul] at tailUnit
  rw [one, ofRat_mul, ofRat_npow] at energyUnit
  have cnt := two_budget_count K₀ (exceptional H) err B.S B.M
    (rat_nonneg (R := R) budget.tailPos) (rat_nonneg (R := R) budget.energyPos)
    (rat_nonneg (R := R) budget.gapPos) tailUnit energyUnit
    (fun n _ => (truncation_error_spec (B.singular n) (B.truncated n)).1)
    (fun _ hn he => B.exception_alternative I ha width hn he)
  have mult := rat_nonneg (R := R) budget.tailPos
  have divBudget := OrderedRing.mul_le_mul_of_nonneg_left (B.truncation_mass P I) mult
  have mass := OrderedRing.mul_le_mul_of_nonneg_left (B.energy_estimate (norm_positive P))
    (rat_nonneg (R := R) budget.energyPos)
  have goodCap := rat_le (R := R) budget.goodBudget
  rw [ofRat_mul] at goodCap
  have goodBound := OrderedRing.mul_le_mul_of_nonneg_right goodCap (norm_positive P)
  have ht : ι weightTail = 100/17 := cast_tail_weight
  have hd : ι divMass = 21/20 := cast_frac 21 20
  have hg : ι good = 807/100 := cast_frac 807 100
  change ((midpoints s a b).countP (exceptional H) : R) ≤
    ι weightTail * total (midpoints s a b) (fun n => truncationError (B.singular n) (B.truncated n)) +
    ι weightEnergy * energy (midpoints s a b) B.S B.M at cnt
  rw [← Semiring.mul_assoc] at mass
  have eg := Std.le_trans mass goodBound
  rw [hg] at eg
  rw [ht, hd] at divBudget
  rw [ht] at cnt
  exact Std.le_trans cnt (by
    have sumBound := OrderedAdd.add_le_add divBudget eg
    grind only)

/-- Sum both kinds of exceptions before absorbing the tail into the first term. -/
theorem raw_global (s : RealScale R) (inputs : ShortIntervalGRHInputs s) {X H : R}
    (hx : 4000000000000000000 ≤ X) (low : s.sqrt X*(s.log X)^3 ≤ H) (high : H ≤ X/4) :
    let h := H/2
    let t : R := (denominator s X h : R)
    (shortCount s X H : R)*H ≤ (9/4:R)*X*
      ((807/100:R)*(s.sqrt X*(s.log X)^3)+(100/17:R)*(21/20:R)*tailPrice s t*h*s.log X) := by
  let h := H/2
  let t : R := (denominator s X h : R)
  have hlo : s.sqrt X*(s.log X)^3 ≤ 2*h := by dsimp [h]; grind
  have hhi : 8*h ≤ X := by dsimp [h]; grind
  have P := window_parameters s hx hlo hhi
  have hh := P.widthPos
  have widen : 5*h/4 ≤ H := by dsimp [h] at hh ⊢; grind
  let per := (807/100:R)*(s.sqrt X*(s.log X)^3)+(100/17:R)*(21/20:R)*tailPrice s t*h*s.log X
  have w := norm_positive P
  have hn := P.pricePos
  have hL := P.logMin
  have positive : 0 ≤ per := by
    have ht := OrderedRing.mul_nonneg hn (Preorder.le_of_lt hh)
    have := OrderedRing.mul_nonneg ht (by grind : 0 ≤ s.log X)
    dsimp [per,t]
    grind
  have cnt := cover_aggregate s (H := H) (by grind : 0 < X) hh positive (fun a b I => by
    obtain ⟨B⟩ := inputs.block X h a b hx hlo hhi I
    have ha := I.left
    exact B.count_estimate P I (by grind) widen)
  have bound := OrderedRing.mul_le_mul_of_nonneg_right (by grind : X+h ≤ 9/8*X) positive
  change (shortCount s X H : R)*H ≤ (9/4:R)*X*per
  have heq : H = 2*h := by dsimp [h]; grind
  grind

private theorem absorb_tail {s : RealScale R} {X h t : R} (P : ParameterBounds s X h t) :
    (100/17:R)*(21/20:R)*tailPrice s t*h*s.log X ≤ (273/100:R)*(s.sqrt X*(s.log X)^3) := by
  let L := s.log X
  let r := s.sqrt X
  have hL : 42 ≤ L := P.logMin
  have hr : 0 < r := P.rootPos
  have ht : 0 < t := by have := P.tMin; grind
  have h1 := OrderedRing.mul_le_mul_of_nonneg_right P.priceLog
    (OrderedRing.mul_nonneg (Preorder.le_of_lt P.widthPos) (by grind : 0 ≤ L))
  have arith := rat_le (R := R) budget.badBudget
  simp only [ofRat_mul] at arith
  have cfrac : ι cmin = (27/100-2/42^3:R) := by
    rw [cmin, ofRat_sub, show ι c = (27/100:R) from cast_frac 27 100,
      show ι (2/42^3:Rat) = (2/42^3:R) from by
        rw [ofRat_div, ofRat_npow, show ι (2:Rat) = 2 from (ofNat_eq _).symm,
          show ι (42:Rat) = 42 from (ofNat_eq _).symm]]
  rw [cast_tail_weight,
      show ι (5:Rat) = 5 from (ofNat_eq _).symm, show ι divMass = (21/20:R) from cast_frac 21 20,
      show ι bad = (273/100:R) from cast_frac 273 100,
      show ι (42:Rat) = 42 from (ofNat_eq _).symm, cfrac] at arith
  have L2 := OrderedRing.sq_nonneg (a := L)
  have h2 := OrderedRing.mul_le_mul_of_nonneg_right arith
    (OrderedRing.mul_nonneg (Preorder.le_of_lt P.widthPos) L2)
  have h3 := OrderedRing.mul_le_mul_of_nonneg_right P.floorLoss L2
  have h4 := OrderedRing.mul_le_mul_of_nonneg_right hL
    (OrderedRing.mul_nonneg (OrderedRing.mul_nonneg (Preorder.le_of_lt ht) (Preorder.le_of_lt hr)) L2)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right ht).mp
  change (100/17:R)*(21/20:R)*tailPrice s t*h*L*t ≤ (273/100:R)*(r*L^3)*t
  change (tailPrice s t*t)*(h*L) ≤ (5*L)*(h*L) at h1
  change _ ≤ (t*r)*L^2 at h3
  grind

/-- The explicit bound for the actual count on (X,2X], with real endpoints. -/
theorem short_goldbach_explicit (s : RealScale R) (inputs : ShortIntervalGRHInputs s) (X H : R)
    (hx : 4000000000000000000 ≤ X) (low : s.sqrt X*(s.log X)^3 ≤ H) (high : H ≤ X/4) :
    (shortCount s X H : R) ≤ (243/10:R)*X*s.sqrt X*(s.log X)^3/H := by
  let h := H/2
  have P := window_parameters s (h := h) hx (by dsimp [h]; grind) (by dsimp [h]; grind)
  have w := s.sqrt_pos (x := X) (by grind)
  have hH : 0 < H := by have := P.widthPos; dsimp [h] at this; grind
  have cnt := raw_global s inputs hx low high
  have tb := absorb_tail P
  have extended := OrderedRing.mul_le_mul_of_nonneg_left tb (by grind : (0:R) ≤ 9/4*X)
  apply le_div_pos hH
  dsimp only [h] at extended
  grind

theorem short_goldbach_two_terms (s : RealScale R) (inputs : ShortIntervalGRHInputs s) (X H : R)
    (hx : 4000000000000000000 ≤ X) (low : s.sqrt X*(s.log X)^3 ≤ H) (high : H ≤ X/4) :
    let T : R := (denominator s X (H/2) : R)
    (shortCount s X H : R) ≤ 19*X*s.sqrt X*(s.log X)^3/H + 8*X*s.log X/s.sqrt T := by
  let h := H/2
  let t : R := (denominator s X h : R)
  let v := s.sqrt t
  let w := s.sqrt X*(s.log X)^3
  have P := window_parameters s (h := h) hx (by dsimp [h]; grind) (by dsimp [h]; grind)
  have hH : 0 < H := by have := P.widthPos; dsimp [h] at this; grind
  have hv : 0 < v := s.sqrt_pos (by have := P.tMin; change 10000 ≤ t at this; grind)
  have cnt := raw_global s inputs hx low high
  change (shortCount s X H : R)*H ≤ 9/4*X*(807/100*w+100/17*(21/20)*tailPrice s t*h*s.log X) at cnt
  have cntV := OrderedRing.mul_le_mul_of_nonneg_right cnt (Preorder.le_of_lt hv)
  have posL := P.logMin
  have XH := OrderedRing.mul_nonneg (by grind : 0 ≤ X) (Preorder.le_of_lt hH)
  have XHL := OrderedRing.mul_nonneg XH (by grind : 0 ≤ s.log X)
  have price := P.priceRoot
  change tailPrice s t*v ≤ 107/100 at price
  have tail := OrderedRing.mul_le_mul_of_nonneg_right price XHL
  have Xw := OrderedRing.mul_nonneg (by grind : 0 ≤ X) (norm_positive P)
  have good0 := OrderedRing.mul_nonneg Xw (Preorder.le_of_lt hv)
  change 0 ≤ X*w*v at good0
  have eqh : h = H/2 := rfl
  have main : (shortCount s X H : R)*H*v ≤ 19*X*w*v+8*X*s.log X*H := by grind
  have mcancel := Field.div_mul_cancel (x := 19*X*w) (Preorder.ne_of_gt hH)
  have tcancel := Field.div_mul_cancel (x := 8*X*s.log X) (Preorder.ne_of_gt hv)
  change (shortCount s X H : R) ≤ 19*X*s.sqrt X*(s.log X)^3/H + 8*X*s.log X/v
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hH).mp
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hv).mp
  dsimp only [w] at main mcancel
  grind

end ShortIntervalGoldbach
