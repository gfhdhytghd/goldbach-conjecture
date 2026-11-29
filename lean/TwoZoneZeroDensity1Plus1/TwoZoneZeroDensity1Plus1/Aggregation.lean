import TwoZoneZeroDensity1Plus1.Transfer

namespace TwoZoneZeroDensity1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast

def E (X : Nat) := (List.range' 1 X).countP exceptional

theorem E_mono {X Y : Nat} (h : X ≤ Y) : E X ≤ E Y :=
  (List.range'_sublist_right (s := 1) (step := 1) |>.mpr h).countP_le

theorem E_double (x : Nat) : E (2*x) = E x + (block x).countP exceptional := by
  unfold E block
  rw [show 2*x = x+x by omega, ← List.range'_append_1, List.countP_append, Nat.add_comm 1 x]

theorem four_is_represented : hasPrimePair 4 = true ∧ E 4 = 0 := by decide

inductive Regime where | page | siegel

structure Schedule (regime : Regime) where
  period : Nat
  width : Nat
  split : Nat
  loss : Nat
  minor : Nat
  saving : Nat
  proper : saving < period
  discard : saving+1 ≤ split
  energy : saving+2*loss ≤ minor
  logSlack : minor < width
  truncation : split+loss < width
  gapCost : match regime with
    | .page => split+2 ≤ 2*loss
    | .siegel => 1 ≤ loss

/-- x = 2^k, t = 2^(k/period rounded down), P comparable to t^width. -/
def scale (d k : Nat) := 2^(k/d)

def pageSchedule (a b : Nat) (ha : 2 ≤ a) (hb : a < b) : Schedule .page where
  period := 4*b
  width := 4*a
  split := 2*a
  loss := a+1
  minor := 4*a-1
  saving := 2*a-3
  proper := by omega
  discard := by omega
  energy := by omega
  logSlack := by omega
  truncation := by omega
  gapCost := by omega

def siegelSchedule (a b : Nat) (ha : 2 ≤ a) (hb : a < b) : Schedule .siegel where
  period := 4*b
  width := 4*a
  split := 4*a-2
  loss := 1
  minor := 4*a-1
  saving := 4*a-3
  proper := by omega
  discard := by omega
  energy := by omega
  logSlack := by omega
  truncation := by omega
  gapCost := by change 1 ≤ 1; decide

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def gapRule (r : Regime) (t : Nat) : Conductor → R → Prop :=
  match r with
  | .page => PageEffectiveSiegelBound t
  | .siegel => SiegelBound t

structure AnalyticInputs (R : Type) [Field R] [LE R] [LT R] [LawfulOrderLT R]
    [IsLinearOrder R] [OrderedRing R] {r : Regime} (p : Schedule r) where
  start : Nat
  constant : Nat
  circle : ∀ k ≥ start, CircleBlock R (2^k) ((scale p.period k)^p.loss)
  major : ∀ k hk, let t := scale p.period k
    MajorArcs (circle k hk) (t^p.split) t constant (gapRule r t)
  minor : ∀ k hk, VaughanMinorArcMeanSquare (circle k hk) ((scale p.period k)^p.minor) constant

def blockConstant {r : Regime} (p : Schedule r) (C start : Nat) :=
  3*C+24+(2^start)^p.saving

theorem aligned_block {r : Regime} {p : Schedule r} (h : AnalyticInputs R p) (k : Nat) :
    (block (2^k)).countP exceptional * (scale p.period k)^p.saving ≤
      blockConstant p h.constant h.start * 2^k := by
  let t := scale p.period k
  have tp : 0 < t := Nat.pow_pos (by decide)
  by_cases hk : h.start ≤ k
  · have d : t^p.saving*t ≤ t^p.split := by
      rw [← Nat.pow_succ]
      exact Nat.pow_le_pow_right tp p.discard
    have e : t^p.saving*(t^p.loss)^2 ≤ t^p.minor := by
      rw [← Nat.pow_mul, ← Nat.pow_add]
      apply Nat.pow_le_pow_right tp
      have := p.energy
      omega
    have cond (c : Conductor) (g : R) (hg : 0 < g) (hr : gapRule r t c g) (sm : c.r ≤ t^p.split) :
        1 ≤ g*((t^p.loss : Nat):R) := by
      cases r with
      | page =>
        apply page_small_gap hg hr sm
        rw [← Nat.pow_add, ← Nat.pow_mul]
        apply Nat.pow_le_pow_right tp
        have hcost : p.split+2 ≤ 2*p.loss := p.gapCost
        omega
      | siegel =>
        have hcost : 1 ≤ p.loss := p.gapCost
        have n := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (Nat.pow_le_pow_right tp hcost)
        rw [Nat.pow_one] at n
        exact Std.le_trans hr (OrderedRing.mul_le_mul_of_nonneg_left n (show 0 ≤ g by grind))
    have count := block_transfer (Nat.pow_pos tp) tp d e (h.circle k hk) (h.major k hk) cond (h.minor k hk)
    exact Nat.le_trans count (Nat.mul_le_mul_right _ (Nat.le_add_right ..))
  · have sz := List.countP_le_length (p := exceptional) (l := block (2^k))
    simp only [block, List.length_range'] at sz
    have off : k/p.period ≤ h.start := Nat.le_trans (Nat.div_le_self ..) (by omega)
    have cost := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) off) p.saving
    have B : (2^h.start)^p.saving ≤ blockConstant p h.constant h.start := Nat.le_add_left ..
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul (Nat.le_trans cost B) sz

/-- Aggregate complete groups of d dyadic blocks, and cover the final partial
group by monotonicity. The constant is intentionally elementary. -/
theorem dyadic_aggregation {d s K : Nat} (hs : s < d)
    (blockBound : ∀ k, (block (2^k)).countP exceptional*(scale d k)^s ≤ K*2^k)
    (Y : Nat) (hy : 4 ≤ Y) :
    (E Y)^d ≤ (d*K*2^d*2^(d-s))^d * Y^(d-s) := by
  have hd : 0 < d := by omega
  have chunk (j : Nat) (i : Nat) (hi : i ≤ d) :
      E (2^(d*j+i)) ≤ E (2^(d*j)) + i*(K*2^d*2^((d-s)*j)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hc := blockBound (d*j+i)
      have prev := ih (by omega)
      have div : j ≤ (d*j+i)/d := (Nat.le_div_iff_mul_le hd).mpr (by rw [Nat.mul_comm j d]; omega)
      have lower := Nat.pow_le_pow_left (Nat.pow_le_pow_right (by decide : 0 < 2) div) s
      have expEq : d*j = (d-s)*j + j*s := by
        have add : d-s+s = d := by omega
        simpa only [Nat.add_mul, Nat.mul_comm s j] using (congrArg (· * j) add).symm
      have ub : 2^(d*j+i) ≤ 2^d * 2^((d-s)*j) * (2^j)^s := by
        rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_add]
        apply Nat.pow_le_pow_right (by decide)
        omega
      have cost : (block (2^(d*j+i))).countP exceptional ≤ K*2^d*2^((d-s)*j) := by
        apply Nat.le_of_mul_le_mul_right (c := (2^j)^s) _ (Nat.pow_pos (Nat.pow_pos (by decide)))
        exact Nat.le_trans (Nat.mul_le_mul_left _ lower) (Nat.le_trans hc
          (Nat.le_trans (Nat.mul_le_mul_left K ub) (Nat.le_of_eq (by ac_rfl))))
      rw [show d*j+(i+1) = (d*j+i)+1 by omega, Nat.pow_succ, Nat.mul_comm _ 2, E_double]
      rw [Nat.succ_mul]
      omega
  have grouped (j : Nat) : E (2^(d*j)) ≤ d*K*2^d*2^((d-s)*j) := by
    induction j with
    | zero => simp; change E 1 ≤ _; rw [show E 1 = 0 by decide]; omega
    | succ j ih =>
      have c := chunk j d (Nat.le_refl d)
      rw [Nat.mul_succ, Nat.mul_succ (d-s), Nat.pow_add 2 ((d-s)*j) (d-s)]
      have unit : 2 ≤ 2^(d-s) := Nat.le_trans (by decide : 2 ≤ 2^1)
        (Nat.pow_le_pow_right (by decide) (by omega))
      have inc := Nat.mul_le_mul_left (d*K*2^d*2^((d-s)*j)) unit
      have eq : d*(K*2^d*2^((d-s)*j)) = d*K*2^d*2^((d-s)*j) := by ac_rfl
      rw [eq] at c
      rw [← Nat.mul_assoc]
      omega
  let j := Y.log2/d
  have low : d*j ≤ Y.log2 := by simpa [j, Nat.mul_comm] using Nat.div_mul_le_self Y.log2 d
  have high : Y.log2 < d*(j+1) := by
    have split := Nat.mod_add_div Y.log2 d
    have rem := Nat.mod_lt Y.log2 hd
    change Y.log2 < d*(Y.log2/d+1)
    rw [Nat.mul_succ]
    omega
  have lo := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) low)
      (Nat.log2_self_le (by omega : Y ≠ 0))
  have up := Nat.le_trans (Nat.le_of_lt (Nat.lt_log2_self (n := Y)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (show Y.log2+1 ≤ d*(j+1) by omega))
  have bound := Nat.le_trans (E_mono up) (grouped (j+1))
  have expanded : d*K*2^d*2^((d-s)*(j+1)) = (d*K*2^d*2^(d-s))*2^((d-s)*j) := by
    rw [Nat.mul_succ, Nat.pow_add]
    ac_rfl
  rw [expanded] at bound
  have id : (2^((d-s)*j))^d = (2^(d*j))^(d-s) := by
    rw [← Nat.pow_mul, ← Nat.pow_mul]
    congr 1
    ac_rfl
  have power := Nat.pow_le_pow_left bound d
  rw [Nat.mul_pow, id] at power
  exact Nat.le_trans power (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lo _))

def globalConstant {r : Regime} (p : Schedule r) (C start : Nat) :=
  p.period*blockConstant p C start*2^p.period*2^(p.period-p.saving)

theorem all_cutoffs {r : Regime} {p : Schedule r} (h : AnalyticInputs R p) (X : Nat) (hx : 4 ≤ X) :
    (E X)^p.period ≤ (globalConstant p h.constant h.start)^p.period * X^(p.period-p.saving) :=
  dyadic_aggregation p.proper (aligned_block h) X hx

/-- A floor witness identifies exactly the same natural numbers at a field cutoff. -/
theorem floor_coverage {Y : R} {n : Nat} (lower : (n:R) ≤ Y)
    (upper : Y < ((n+1 : Nat):R)) (m : Nat) : (m:R) ≤ Y ↔ m ≤ n := by
  constructor
  · intro h
    have strict := Std.lt_of_le_of_lt h upper
    have := OrderedRing.lt_of_natCast_lt_natCast _ _ strict
    omega
  · intro h
    exact Std.le_trans (OrderedRing.natCast_le_natCast_of_le (R := R) _ _ h) lower

private theorem floor_power {Y : R} {n : Nat} (h : (n:R) ≤ Y) (k : Nat) :
    ((n^k : Nat):R) ≤ Y^k := by
  induction k with
  | zero => simp [Semiring.natCast_one, Semiring.pow_zero]
  | succ k ih =>
    have left := OrderedRing.mul_le_mul_of_nonneg_right ih (show (0:R) ≤ (n:R) by grind)
    have pos := Std.le_trans (OrderedRing.natCast_nonneg (R := R) (a := n^k)) ih
    have right := OrderedRing.mul_le_mul_of_nonneg_left h pos
    simpa only [Nat.pow_succ, Semiring.natCast_mul, Semiring.pow_succ] using Std.le_trans left right

/-- For real cutoffs take n = floor(Y). Only the defining floor inequalities enter. -/
theorem all_field_cutoffs {r : Regime} {p : Schedule r} (h : AnalyticInputs R p)
    (Y : R) (hy : 4 ≤ Y) (n : Nat) (lo : (n:R) ≤ Y) (hi : Y < ((n+1 : Nat):R)) :
    ((E n ^ p.period : Nat):R) ≤
      (((globalConstant p h.constant h.start)^p.period : Nat):R) * Y^(p.period-p.saving) := by
  have hn := (floor_coverage lo hi 4).mp (by simpa only [Semiring.natCast_eq_ofNat] using hy)
  have integer := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (all_cutoffs h n hn)
  rw [Semiring.natCast_mul] at integer
  exact Std.le_trans integer (OrderedRing.mul_le_mul_of_nonneg_left (floor_power lo _)
    (OrderedRing.natCast_nonneg (R := R) (a := (globalConstant p h.constant h.start)^p.period)))

end TwoZoneZeroDensity1Plus1
