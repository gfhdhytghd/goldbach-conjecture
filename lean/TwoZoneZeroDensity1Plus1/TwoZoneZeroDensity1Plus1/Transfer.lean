import TwoZoneZeroDensity1Plus1.DivisorCount
import TwoZoneZeroDensity1Plus1.PrimePowerStripping

namespace TwoZoneZeroDensity1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

inductive Zone where | low | middle | nearOne deriving DecidableEq

/-- One entry per zero, with repetitions for multiplicity. The extracted zero
is removed from the supplied list before applying the partition. -/
structure ZeroTerm (R : Type) where
  conductor : Nat
  ordinate : R
  realPart : R
  weight : R

noncomputable def zoneOf {R : Type} [Field R] [LE R] (σ : R) : Zone := by
  classical
  exact if 5*σ ≤ 4 then .low else if 10*σ ≤ 9 then .middle else .nearOne

noncomputable def zoneMass {R : Type} [Field R] [LE R] (zeros : List (ZeroTerm R)) (z : Zone) : R :=
  ((zeros.filter (fun t => decide (zoneOf t.realPart = z))).map ZeroTerm.weight).sum

theorem zero_mass_partition (zeros : List (ZeroTerm R)) :
    (zeros.map ZeroTerm.weight).sum =
      zoneMass zeros .low + zoneMass zeros .middle + zoneMass zeros .nearOne := by
  induction zeros with
  | nil => simp [zoneMass]; grind
  | cons t ts ih =>
    cases hz : zoneOf t.realPart <;> simp [zoneMass, hz] at ih ⊢ <;> grind only

/-- Normalized Plancherel norms. The three weighted zero sums and the omitted
tail are analytic inputs. The near sum excludes the extracted real zero. -/
structure TwoZoneZeroDensity (R : Type) [Field R] [LE R] (g : R) where
  retained : List (ZeroTerm R)
  admissible : ∀ z ∈ retained, 0 < z.conductor ∧ 0 ≤ z.realPart ∧ z.realPart ≤ 1 ∧ 0 ≤ z.weight
  tail : R
  residual : R
  nonneg : 0 ≤ residual
  bulk : 33554432*(zoneMass retained .low+zoneMass retained .middle) ≤ g
  near : 16777216*zoneMass retained .nearOne ≤ g
  high : 131072*tail ≤ g
  mellin : residual ≤ 8*(retained.map ZeroTerm.weight).sum + tail

theorem residual_small {g : R} (z : TwoZoneZeroDensity R g) (hg : 0 < g) :
    65536*z.residual ≤ g := by
  have := z.bulk
  have := z.near
  have := z.high
  have := z.mellin
  have := zero_mass_partition z.retained
  grind only

/-- 16 from the Gauss coefficient sum, another 16 from J ≥ X/16. -/
theorem regular_relative {g : R} (z : TwoZoneZeroDensity R g) (hg : 0 < g) (cap : g ≤ 1) :
    32*(256*(4*z.residual + z.residual^2)) ≤ g := by
  have small := residual_small z hg
  have nonneg := z.nonneg
  have := OrderedRing.mul_le_mul_of_nonneg_right
    (show z.residual ≤ 1 by grind) nonneg
  grind only

structure CircleBlock (R : Type) [Field R] [LE R] [LT R] (x H : Nat) where
  height : R
  positive : 0 < height
  weight : Nat → R
  major : Nat → R
  minor : Nat → R
  support : ∀ n, weight n ≠ 0 → Prime n ∨ ProperPrimePower n
  fourier : ∀ n ∈ block x, convolution n weight = major n + minor n
  stripping : ∀ n ∈ block x, powerMass n weight * (H:R) ≤ height

structure VaughanMinorArcMeanSquare {x H : Nat} (b : CircleBlock R x H) (M C : Nat) : Prop where
  energy : total (block x) (fun n => (b.minor n)^2) * (M:R) ≤ ((C*x : Nat):R)*b.height^2

/-- The effective real-character bound after scaling g = min(1,(1-beta) log X).
L absorbs fixed constants and logarithms. -/
def PageEffectiveSiegelBound (L : Nat) (c : Conductor) (g : R) : Prop :=
  1 ≤ g^2*(c.r:R)*(L:R)^2

/-- The ineffective bound obtained by choosing the exponent in Siegel's theorem
after fixing the desired loss, uniformly in r ≤ P. -/
def SiegelBound (L : Nat) (_ : Conductor) (g : R) : Prop := 1 ≤ g*(L:R)

theorem page_small_gap {U H L : Nat} {c : Conductor} {g : R} (hg : 0 < g)
    (page : PageEffectiveSiegelBound L c g) (small : c.r ≤ U) (cost : U*L^2 ≤ H^2) :
    1 ≤ g*(H:R) := by
  have hn := OrderedRing.natCast_le_natCast_of_le (R := R) _ _
    (Nat.le_trans (Nat.mul_le_mul_right (L^2) small) cost)
  simp only [Semiring.natCast_mul, Semiring.natCast_pow] at hn
  have sq := OrderedRing.mul_le_mul_of_nonneg_left hn (OrderedRing.sq_nonneg (a := g))
  have hn0 := (show (0:R) ≤ (H:R) by grind)
  have gg := OrderedRing.mul_nonneg (show 0 ≤ g by grind) hn0
  unfold PageEffectiveSiegelBound at page
  by_cases goal : 1 ≤ g*(H:R)
  · exact goal
  · have opp := OrderedRing.mul_pos (show 0 < 1-g*(H:R) by grind)
        (show 0 < 1+g*(H:R) by grind)
    grind only

structure NoZero {x H : Nat} (b : CircleBlock R x H) where
  density : TwoZoneZeroDensity R 1
  pole : Nat → R
  main : ∀ n ∈ block x, 2 ∣ n → 8*b.height ≤ pole n
  expansion : ∀ n ∈ block x, 2 ∣ n →
    32*(pole n - b.major n) ≤ (32*256*(4*density.residual+density.residual^2) + 2)*pole n

structure ExtractedZero {x H : Nat} (b : CircleBlock R x H) (U : Nat) (c : Conductor) (g : R) where
  gap_pos : 0 < g
  capped : g ≤ 1
  density : TwoZoneZeroDensity R g
  pole : Nat → R
  squareLoss : Nat → R
  mixedLoss : Nat → R
  main : ∀ n ∈ block x, 2 ∣ n → 8*b.height ≤ pole n
  singular : ∀ n ∈ block x, 2 ∣ n →
    squareLoss n*(ratioDen n c.factors:R) ≤ (ratioNum c n:R)*pole n
  archimedean : ∀ n ∈ block x, 2 ∣ n → 2*squareLoss n ≤ (2-g)*pole n
  mixed : ∀ n ∈ block x, 2 ∣ n → mixedLoss n ≤ 0 ∨ 3*(mixedLoss n+squareLoss n) ≤ pole n
  expansion : ∀ n ∈ block x, 2 ∣ n → n.gcd c.r ≤ U →
    32*(pole n-squareLoss n-mixedLoss n-b.major n) ≤
      (32*256*(4*density.residual+density.residual^2) + 2*(if c.r ≤ U then g else 1))*pole n

inductive MajorArcs {x H : Nat} (b : CircleBlock R x H) (U L C : Nat)
    (gapRule : Conductor → R → Prop) : Type where
  | ordinary (model : NoZero b)
  | exceptionalZero (c : Conductor) (g : R) (model : ExtractedZero b U c g)
      (gap : gapRule c g) (divisors_le : (divisors c.r).length ≤ C*L)

private theorem aux_den_pos (c : Conductor) (n : Nat) : 0 < ratioDen n c.factors := by
  have h := c.large
  generalize c.factors = ps at h ⊢
  induction ps with
  | nil => simp [ratioDen]
  | cons p ps ih =>
    have hp := h p (by simp)
    apply Nat.mul_pos _ (ih (fun q hq => h q (by simp [hq])))
    split <;> omega

theorem two_thirds {A B M : R} {u v : Nat} (hv : 0 < v) (hA : 0 ≤ A)
    (ratio : 3*u ≤ v) (loss : B*(v:R) ≤ (u:R)*A)
    (mixed : M ≤ 0 ∨ 3*(M+B) ≤ A) : 2*A ≤ 3*(A-B-M) := by
  rcases mixed with hm | hm
  · have den := OrderedRing.natCast_lt_natCast_of_lt (R := R) _ _ hv
    have hr := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ ratio
    simp only [Semiring.natCast_mul] at hr
    have cross := OrderedRing.mul_le_mul_of_nonneg_right hr hA
    have bv : 3*B ≤ A := (Field.IsOrdered.mul_le_mul_iff_of_pos_right
      (show 0 < (v:R) by grind)).mp (by grind)
    grind
  · grind

/-- The finite Chebyshev inequality. Energy includes all frequencies in the block. -/
theorem besselMinorArcCounting (xs : List Nat) (active : Nat → Bool) (v : Nat → R) {H s : R}
    (hH : 0 ≤ H) (gap : ∀ n ∈ xs, active n = true → H ≤ -v n*s) :
    (xs.countP active : R)*H^2 ≤ total xs (fun n => (v n)^2) * s^2 := by
  induction xs with
  | nil => simp [total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons n xs ih =>
    have ht := ih (fun m hm => gap m (by simp [hm]))
    by_cases ha : active n = true
    · have hh := sq_mono hH (gap n (by simp) ha)
      simp only [total, List.map_cons, List.sum_cons] at ht ⊢
      simp [ha, Semiring.natCast_succ]
      grind
    · have hh := OrderedRing.sq_nonneg (a := v n*s)
      simp only [total, List.map_cons, List.sum_cons] at ht ⊢
      simp [ha]
      grind

theorem construct_discard {x H U L S C : Nat} (hH : 1 ≤ H) (hL : 1 ≤ L)
    (discard : S*L ≤ U) (b : CircleBlock R x H) {rule : Conductor → R → Prop}
    (major : MajorArcs b U L C rule)
    (gap : ∀ c g, 0 < g → rule c g → c.r ≤ U → 1 ≤ g*(H:R)) :
    ∃ bad : Nat → Bool, (block x).countP bad * S ≤ (2*C+24)*x ∧
      ∀ n ∈ block x, 2 ∣ n → bad n = false → 2*b.height ≤ b.major n*(H:R) := by
  have pos := b.positive
  have scale := OrderedRing.natCast_le_natCast_of_le (R := R) 1 H hH
  have stretch {a : R} (ha : 2*b.height ≤ a) : 2*b.height ≤ a*(H:R) := by
    have := OrderedRing.mul_le_mul_of_nonneg_left scale (show 0 ≤ a by grind)
    grind
  have bounds (n : Nat) (hn : n ∈ block x) : 0 < n ∧ n ≤ 2*x := by
    have := mem_block.mp hn
    omega
  cases major with
  | ordinary model =>
    refine ⟨fun _ => false, by simp, fun n hn he _ => stretch ?_⟩
    have m := model.main n hn he
    have er := model.expansion n hn he
    have reg := regular_relative model.density (by grind) (by grind)
    have := OrderedRing.mul_le_mul_of_nonneg_right reg (show 0 ≤ model.pole n by grind)
    grind only
  | exceptionalZero c g model cond divs =>
    have hg := model.gap_pos
    have cap := model.capped
    have reg := regular_relative model.density hg cap
    by_cases small : c.r ≤ U
    · refine ⟨fun _ => false, by simp, fun n hn he _ => ?_⟩
      have m := model.main n hn he
      have er := model.expansion n hn he (Nat.le_trans (Nat.gcd_le_right n (conductor_positive c)) small)
      simp only [ite_eq_left small] at er
      have pp : 0 ≤ model.pole n := by grind
      have coefficient : 32*256*(4*model.density.residual+model.density.residual^2)+2*g ≤ 3*g := by grind only
      have clean := Std.le_trans er (OrderedRing.mul_le_mul_of_nonneg_right coefficient pp)
      have ag := model.archimedean n hn he
      have gp := OrderedRing.mul_le_mul_of_nonneg_right cap pp
      have gh := OrderedRing.mul_le_mul_of_nonneg_left m (show 0 ≤ g by grind)
      have positiveProduct := OrderedRing.mul_pos pos hg
      have keep : 2*b.height*g ≤ b.major n := by
        rcases model.mixed n hn he with mix | mix <;> grind only
      have one := gap c g hg cond small
      have := OrderedRing.mul_le_mul_of_nonneg_left one (show 0 ≤ 2*b.height by grind)
      have := OrderedRing.mul_le_mul_of_nonneg_right keep (show (0:R) ≤ (H:R) by grind)
      grind only
    · let f := fun n : Nat => decide (U < n.gcd c.r)
      let m := fun n : Nat => decide (2 ∣ n ∧ c.star ∣ n)
      have gc := large_gcd_count (block x) (r := c.r) (u := U) (conductor_positive c) (block_nodup x) bounds
      have gCost : (block x).countP f * S ≤ 2*C*x := by
        apply Nat.le_of_mul_le_mul_right (c := L) _ (by omega)
        calc
          _ = (block x).countP f * (S*L) := Nat.mul_assoc ..
          _ ≤ (block x).countP f * U := Nat.mul_le_mul_left _ discard
          _ ≤ (divisors c.r).length*(2*x) := gc
          _ ≤ (C*L)*(2*x) := Nat.mul_le_mul_right _ divs
          _ = _ := by ac_rfl
      have mc := (Nat.le_div_iff_mul_le (conductor_positive c)).mp
        (count_even_multiples c (block x) (2*x) (block_nodup x) bounds)
      have s0 : S ≤ S*L := by simpa using Nat.mul_le_mul_left S hL
      have mCost : (block x).countP m * S ≤ 24*x :=
        Nat.le_trans (Nat.mul_le_mul_left _ (show S ≤ c.r by omega)) (by
          change (block x).countP m * c.r ≤ 12*(2*x) at mc
          omega)
      refine ⟨fun n => f n || m n, ?_, fun n hn he ok => stretch ?_⟩
      · have both := Nat.mul_le_mul_right S (count_union (block x) f m)
        rw [Nat.add_mul] at both ⊢
        omega
      · have keep : n.gcd c.r ≤ U ∧ ¬c.star ∣ n := by simpa [f,m,he] using ok
        have main := model.main n hn he
        have pp : 0 ≤ model.pole n := by grind
        have er := model.expansion n hn he keep.1
        simp only [ite_eq_right small] at er
        have rr := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_trans reg cap) pp
        have marg := two_thirds (aux_den_pos c n) pp
          (singularSeriesRatio c n (Or.inl keep.2)) (model.singular n hn he) (model.mixed n hn he)
        grind only

theorem block_transfer {x H U L S M C : Nat} (hH : 1 ≤ H) (hL : 1 ≤ L)
    (discard : S*L ≤ U) (charge : S*H^2 ≤ M) (b : CircleBlock R x H)
    {rule : Conductor → R → Prop} (major : MajorArcs b U L C rule)
    (gap : ∀ c g, 0 < g → rule c g → c.r ≤ U → 1 ≤ g*(H:R))
    (minor : VaughanMinorArcMeanSquare b M C) :
    (block x).countP exceptional * S ≤ (3*C+24)*x := by
  obtain ⟨bad,bc,mg⟩ := construct_discard hH hL discard b major gap
  let active := fun n => exceptional n && !bad n
  have pos := b.positive
  have sq := besselMinorArcCounting (block x) active b.minor (H := b.height) (s := (H:R))
    (by grind) (by
      intro n hn ha
      obtain ⟨ex,good⟩ : exceptional n = true ∧ bad n = false := by simpa [active] using ha
      obtain ⟨_,even,missing⟩ := (exceptional_iff n).mp ex
      have ma := mg n hn (Nat.dvd_of_mod_eq_zero even) good
      have eqn := b.fourier n hn
      rw [convolution_eq_powerMass b.support missing] at eqn
      have pp := b.stripping n hn
      rw [eqn] at pp
      grind only)
  have energy0 : 0 ≤ total (block x) (fun n => (b.minor n)^2) := by
    generalize block x = xs
    induction xs with
    | nil => simp [total]
    | cons n xs ih =>
      have := OrderedRing.sq_nonneg (a := b.minor n)
      simp [total] at ih ⊢
      grind
  have cost := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ charge
  simp only [Semiring.natCast_mul, Semiring.natCast_pow] at cost
  have e := OrderedRing.mul_le_mul_of_nonneg_left cost energy0
  have counted := OrderedRing.mul_le_mul_of_nonneg_right sq (show (0:R) ≤ (S:R) by grind)
  have budget := minor.energy
  have act : (block x).countP active * S ≤ C*x := by
    apply OrderedRing.le_of_natCast_le_natCast (R := R)
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right
      (show 0 < b.height^2 by have := OrderedRing.mul_pos pos pos; grind)).mp
    simp only [Semiring.natCast_mul] at *
    grind only
  have cover := count_imp (block x) exceptional (fun n => bad n || active n)
    (by intro n _ he; cases hb : bad n <;> simp [active,hb,he])
  have both := Nat.mul_le_mul_right S (Nat.le_trans cover (count_union (block x) bad active))
  rw [Nat.add_mul] at both ⊢
  grind only

end TwoZoneZeroDensity1Plus1
