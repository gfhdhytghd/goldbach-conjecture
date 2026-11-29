import MixedTermFordGRH.NaturalLog
import MixedTermFordGRH.CauchyReal

namespace MixedTermFordGRH
open Lean.Grind Std Log
attribute [local instance] Semiring.natCast

namespace Ford
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Outward rounding after each squaring. The upper branch deliberately adds
    one lattice unit even when the unrounded square lies on the lattice. -/
private def rounded (D m bump : Nat) : Nat → Nat
  | 0 => m
  | n+1 => let a := rounded D m bump n; a*a/D + bump

private def squares (x : R) : Nat → R
  | 0 => x
  | n+1 => let a := squares x n; a*a

private def val (D m : Nat) : R := (m : R)/(D : R)

private theorem cast_pos {a : Nat} (ha : 0 < a) : (0:R) < a := by
  simpa only [Semiring.natCast_zero] using OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 a ha

private theorem val_mono {D a b : Nat} (hd : 0 < D) (h : a ≤ b) : val D a ≤ (val D b : R) := by
  have hp : (0:R) < D := cast_pos hd
  apply mul_cancel_le (c := (D:R)) hp
  simp only [val,div_times hp]
  exact OrderedRing.natCast_le_natCast_of_le _ _ h

private theorem square_step (D m : Nat) (hd : 0 < D) :
    val D (m*m/D) ≤ (val D m : R)*(val D m) ∧ val D m*val D m ≤ (val D (m*m/D+1) : R) := by
  have dp : (0:R) < D := cast_pos hd
  have lo := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (Nat.div_mul_le_self (m*m) D)
  have hi := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (Nat.le_of_lt (Nat.lt_mul_div_succ (m*m) hd))
  simp only [Semiring.natCast_mul] at lo hi
  have ea (a : Nat) : (val D a : R)*(D:R) = a := div_times dp
  have e (a : Nat) : (val D a : R)*((D:R)*(D:R)) = (a:R)*(D:R) := by
    rw [← Semiring.mul_assoc,ea]
  have sq : ((val D m : R)*val D m)*((D:R)*(D:R)) = (m:R)*(m:R) := by
    calc
      _ = ((val D m : R)*(D:R))*((val D m : R)*(D:R)) := by grind
      _ = _ := by rw [ea]
  constructor <;> apply mul_cancel_le (OrderedRing.mul_pos dp dp)
  · rw [e,sq]; exact lo
  · rw [e,sq]; grind

private theorem sq_mono {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) : a*a ≤ b*b := by
  have := OrderedRing.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ b+a by grind)
  grind

private theorem val_nonneg {D m : Nat} (hd : 0 < D) : 0 ≤ (val D m : R) := by
  rw [val,Field.div_eq_mul_inv]
  exact OrderedRing.mul_nonneg OrderedRing.natCast_nonneg
    (Preorder.le_of_lt (Field.IsOrdered.inv_pos_iff.mpr (cast_pos hd)))

private theorem squares_enclosed (D m k : Nat) (hd : 0 < D) :
    (val D (rounded D m 0 k) : R) ≤ squares (val D m) k ∧
      squares (val D m) k ≤ (val D (rounded D m 1 k) : R) := by
  induction k with
  | zero => exact ⟨Std.le_refl _,Std.le_refl _⟩
  | succ k ih =>
    have lo := (square_step (R := R) D (rounded D m 0 k) hd).1
    have hi := (square_step (R := R) D (rounded D m 1 k) hd).2
    have nn := val_nonneg (R := R) (m := rounded D m 0 k) hd
    exact ⟨Std.le_trans lo (sq_mono nn ih.1),
      Std.le_trans (sq_mono (Std.le_trans nn ih.1) ih.2) hi⟩

variable [DedekindComplete R]

private theorem squares_log {x : R} (hx : 0 < x) (k : Nat) :
    0 < squares x k ∧ ln (squares x k) = (((2^k : Nat) : R))*ln x := by
  induction k with
  | zero => simp [squares,Semiring.natCast_one,Semiring.one_mul,hx]
  | succ k ih =>
    constructor
    · exact OrderedRing.mul_pos ih.1 ih.1
    · rw [squares,ln_mul ih.1 ih.1,ih.2,Nat.pow_succ,Semiring.natCast_mul]
      grind [Semiring.natCast_eq_ofNat]

/-- A range reduction certificate. The final near-one bounds are the degree-one
    Taylor bounds with rational quadratic remainder from log_taylor. -/
private theorem bracket {x : R} (D lo hi m n k : Nat) (hd : 0 < D) (hm : 0 < m) (hn : 0 < n)
    (l : rounded D m 1 k ≤ lo) (u : hi ≤ rounded D n 0 k)
    (hx : val D lo ≤ x) (hy : x ≤ val D hi) :
    (((2^k : Nat) : R))*(1-(val D m : R)⁻¹) ≤ ln x ∧
      ln x ≤ (((2^k : Nat) : R))*(val D n-1) := by
  have pm : 0 < (val D m : R) := div_positive (cast_pos hm) (cast_pos hd)
  have pn : 0 < (val D n : R) := div_positive (cast_pos hn) (cast_pos hd)
  have low := squares_log pm k
  have high := squares_log pn k
  have lx := Std.le_trans (squares_enclosed (R := R) D m k hd).2 (Std.le_trans (val_mono hd l) hx)
  have xu := Std.le_trans hy (Std.le_trans (val_mono hd u) (squares_enclosed (R := R) D n k hd).1)
  have lower := ln_mono low.1 lx
  have upper := ln_mono (Std.lt_of_lt_of_le low.1 lx) xu
  rw [low.2] at lower
  rw [high.2] at upper
  have near {v : R} (hv : 0 < v) : 1-v⁻¹ ≤ ln v ∧ ln v ≤ v-1 := by
    have ep : 1+(v-1) = v := by grind
    have t := log_taylor (t := v-1) (by rwa [ep])
    rw [ep,Field.div_eq_mul_inv] at t
    have ei := Field.mul_inv_cancel (Preorder.ne_of_gt hv)
    have er : (v-1)^2*v⁻¹ = v-2+v⁻¹ := calc
      _ = (v-2)*(v*v⁻¹)+v⁻¹ := by grind only
      _ = _ := by rw [ei]; grind only
    rw [er] at t
    grind only
  exact ⟨Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left (near pm).1 OrderedRing.natCast_nonneg) lower,
    Std.le_trans upper (OrderedRing.mul_le_mul_of_nonneg_left (near pn).2 OrderedRing.natCast_nonneg)⟩

private abbrev D := 100000000000000000000000000
set_option maxRecDepth 4096 in
theorem ln_two_bounds :
    6931471804/10000000000 < ln (2:R) ∧ ln (2:R) < 6931471807/10000000000 := by
  have h := bracket (R := R) (x := 2) D (2*D) (2*D)
    100000000016138590420965972 100000000016138590420965980 32
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [val,Semiring.natCast_eq_ofNat]; grind)
    (by simp only [val,Semiring.natCast_eq_ofNat]; grind)
  simp only [val,D,show (2:Nat)^32=4294967296 by decide,Semiring.natCast_eq_ofNat] at h
  change (4294967296:R)*(1-(100000000016138590420965972/100000000000000000000000000:R)⁻¹) ≤ _ ∧
      _ ≤ 4294967296*(100000000016138590420965980/100000000000000000000000000-1) at h
  grind

set_option maxRecDepth 4096 in
theorem ln_ln_two_bounds :
    -366512921/1000000000 < ln (ln (2:R)) ∧ ln (ln (2:R)) < -366512920/1000000000 := by
  obtain ⟨a,b⟩ := ln_two_bounds (R := R)
  have h := bracket (R := R) (x := ln 2) D 69314718040000000000000000 69314718070000000000000000
    99999999991466456074342631 99999999991466456084419747 32
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp only [val,D,Semiring.natCast_eq_ofNat]; grind)
    (by simp only [val,D,Semiring.natCast_eq_ofNat]; grind)
  simp only [val,D,show (2:Nat)^32=4294967296 by decide,Semiring.natCast_eq_ofNat] at h
  change (4294967296:R)*(1-(99999999991466456074342631/100000000000000000000000000:R)⁻¹) ≤ _ ∧
      _ ≤ 4294967296*(99999999991466456084419747/100000000000000000000000000-1) at h
  grind

noncomputable def delta : R := 1-(1+ln (ln (2:R)))/ln 2

theorem ford_exponent_bracket :
    860713/10000000 < (delta : R) ∧ (delta : R) < 860714/10000000 := by
  obtain ⟨a,b⟩ := ln_two_bounds (R := R)
  obtain ⟨c,d⟩ := ln_ln_two_bounds (R := R)
  have hp : 0 < ln (2:R) := by grind
  have e := div_times (x := 1+ln (ln (2:R))) hp
  unfold delta
  constructor
  · apply Classical.byContradiction; intro h
    have bad := OrderedRing.mul_le_mul_of_nonneg_right
      (show 1-(1+ln (ln (2:R)))/ln 2 ≤ 860713/10000000 by grind) (Preorder.le_of_lt hp)
    grind
  · apply Classical.byContradiction; intro h
    have bad := OrderedRing.mul_le_mul_of_nonneg_right
      (show 860714/10000000 ≤ 1-(1+ln (ln (2:R)))/ln 2 by grind) (Preorder.le_of_lt hp)
    grind

noncomputable def star : R := 1/ln (2:R)
noncomputable def halfStar : R := (star : R)/2
noncomputable def low (α r : R) := 2*r-α*ln r
noncomputable def high (α u v : R) := 1/2+u/2+v-(α/2)*ln (u*v)
noncomputable def objective (α r u v : R) : R := by
  classical
  exact if low α r ≤ high α u v then high α u v else low α r

private theorem objective_bounds (α r u v : R) :
    low α r ≤ objective α r u v ∧ high α u v ≤ objective α r u v := by
  classical
  unfold objective; split <;> grind

theorem star_feasible :
    (0:R) < star ∧ 0 < (halfStar:R) ∧ (halfStar:R) < 1 ∧ 1 < (star : R)*halfStar := by
  obtain ⟨hl,hu⟩ := ln_two_bounds (R := R)
  have p : 0 < ln (2:R) := by grind
  have e : (star : R)*ln 2 = 1 := div_times p
  have ap : 0 < (star:R) := div_positive (by grind) p
  have er : (halfStar:R)*2 = star := div_times (by grind)
  have h₁ := OrderedRing.mul_lt_mul_of_pos_left (show (1:R)/2 < ln 2 by grind) ap
  have h₂ := OrderedRing.mul_lt_mul_of_pos_left (show ln (2:R) < 7/10 by grind) ap
  have a : 0 < (star:R)-10/7 := by grind
  have s := OrderedRing.mul_pos a (show 0 < (star:R)+10/7 by grind)
  have eqsq : (star:R)*halfStar*2 = (star:R)*star := by rw [Semiring.mul_assoc,er]
  have gt : 100/49 < (star:R)*star := by grind
  exact ⟨ap,by grind,by grind,by grind⟩

theorem saddle_values :
    low (star:R) halfStar = 2-delta ∧ high (star:R) star halfStar = 2-delta := by
  have ap := (star_feasible (R := R)).1
  have rp := (star_feasible (R := R)).2.1
  have lp : 0 < ln (2:R) := by have := ln_two_bounds (R := R); grind
  have logA : ln (star:R) = -ln (ln 2) := by
    rw [star,ln_div (by grind) lp,ln_one]; grind
  have logR : ln (halfStar:R) = -ln (ln 2)-ln 2 := by
    rw [halfStar,ln_div ap (by grind),logA]
  have er : (halfStar:R)*2 = star := div_times (by grind)
  have ea : (star:R)*ln 2 = 1 := div_times lp
  have cost : (1+ln (ln (2:R)))/ln 2 = (star:R)*(1+ln (ln 2)) := by
    unfold star; simp only [Field.div_eq_mul_inv]; grind
  unfold low high delta
  rw [ln_mul ap rp,logR,logA,cost]
  grind

private noncomputable def gap (t s : R) := t-s-s*(ln t-ln s)

private theorem gap_spec {t s : R} (pt : 0 < t) (ps : 0 < s) :
    0 ≤ gap t s ∧ (gap t s = 0 ↔ t = s) := by
  have p := div_positive pt ps
  have eq := div_times (x := t) ps
  have logEq := ln_div pt ps
  have form : gap t s = s*((t/s)-1-ln (t/s)) := by
    unfold gap; rw [logEq]; grind
  have hv := (tangent p).2
  constructor
  · rw [form]
    exact OrderedRing.mul_nonneg (Preorder.le_of_lt ps) (by grind)
  · constructor
    · intro z
      apply Classical.byContradiction
      intro hn
      have ne : t/s ≠ 1 := by intro e; rw [e] at eq; grind
      have hs := tangent_strict p ne
      have := OrderedRing.mul_pos ps (show 0 < t/s-1-ln (t/s) by grind)
      grind
    · rintro rfl; unfold gap; grind

private theorem tangent_branches {r u v : R} (pr : 0 < r) (pu : 0 < u) (pv : 0 < v) :
    (2-delta ≤ low (star:R) r ∧ (low (star:R) r = 2-delta ↔ r = halfStar)) ∧
    (2-delta ≤ high (star:R) u v ∧ (high (star:R) u v = 2-delta ↔ u = star ∧ v = halfStar)) := by
  obtain ⟨pa,ps,_,_⟩ := star_feasible (R := R)
  obtain ⟨a,b⟩ := saddle_values (R := R)
  have er : (halfStar:R)*2 = star := div_times (by grind)
  have e₁ : low star r-low star halfStar = 2*gap r halfStar := by
    unfold low gap; grind
  have e₂ : high star u v-high star star halfStar = gap u star/2+gap v halfStar := by
    unfold high gap; rw [ln_mul pu pv,ln_mul pa ps]; grind
  rw [a] at e₁
  rw [b] at e₂
  obtain ⟨r₁,r₂⟩ := gap_spec pr ps
  obtain ⟨u₁,u₂⟩ := gap_spec pu pa
  obtain ⟨v₁,v₂⟩ := gap_spec pv ps
  have twice : 2*(high star u v-(2-delta)) = gap u star+2*gap v halfStar := by rw [e₂]; grind
  refine ⟨⟨by grind,?_⟩,⟨by grind,?_⟩⟩
  · exact ⟨fun h => r₂.mp (by grind),fun h => h ▸ a⟩
  · constructor
    · intro he
      exact ⟨u₂.mp (by grind),v₂.mp (by grind)⟩
    · rintro ⟨rfl,rfl⟩; exact b

private theorem branch_motion {α r u v : R} (pr : 0 < r) (hr : r ≤ 1)
    (huv : 1 ≤ u*v) :
    (star ≤ α → low star r ≤ low α r) ∧ (α ≤ star → high star u v ≤ high α u v) := by
  have lr := ln_mono pr hr
  have luv := ln_mono (R := R) (by grind : (0:R)<1) huv
  rw [ln_one] at lr luv
  constructor
  · intro da
    have := OrderedRing.mul_nonneg (show 0 ≤ α-star by grind) (show 0 ≤ -ln r by grind)
    unfold low; grind
  · intro da
    have := OrderedRing.mul_nonneg (show 0 ≤ star-α by grind) luv
    unfold high; grind

/-- The feasibility constraint v*u≥1 is essential away from the crossing.
    This proof works for every real α, hence also for all positive thresholds. -/
theorem saddle_lower {α r u v : R} (pr : 0 < r) (hr : r ≤ 1)
    (pu : 0 < u) (pv : 0 < v) (huv : 1 ≤ u*v) : 2-delta ≤ objective α r u v := by
  obtain ⟨l,h⟩ := tangent_branches pr pu pv
  obtain ⟨lo,hi⟩ := objective_bounds α r u v
  obtain ⟨ml,mh⟩ := branch_motion (α := α) pr hr huv
  by_cases ha : star ≤ α
  · exact Std.le_trans l.1 (Std.le_trans (ml ha) lo)
  · exact Std.le_trans h.1 (Std.le_trans (mh (by grind)) hi)

theorem saddle_equality_iff {α r u v : R} (pr : 0 < r) (hr : r ≤ 1)
    (pu : 0 < u) (pv : 0 < v) (huv : 1 ≤ u*v) :
    objective α r u v = 2-delta ↔ α = star ∧ r = halfStar ∧ u = star ∧ v = halfStar := by
  constructor
  · intro eq
    obtain ⟨l,h⟩ := tangent_branches pr pu pv
    obtain ⟨lo,hi⟩ := objective_bounds α r u v
    obtain ⟨ml,mh⟩ := branch_motion (α := α) pr hr huv
    obtain ⟨ap,rp,rs,hs⟩ := star_feasible (R := R)
    have alphaEq : α = star := by
      by_cases da : star ≤ α
      · have m := ml da
        have re := l.2.mp (by grind)
        have lr := ln_strict_mono rp rs
        rw [ln_one,← re] at lr
        have p : (α-star)*ln r = 0 := by unfold low at *; grind only
        rcases Field.of_mul_eq_zero p with z|z <;> grind only
      · have m := mh (by grind)
        obtain ⟨ue,ve⟩ := h.2.mp (by grind)
        have lv := ln_strict_mono (by grind : (0:R)<1) hs
        rw [ln_one,← ue,← ve] at lv
        have p : (α-star)*ln (u*v) = 0 := by unfold high at *; grind only
        rcases Field.of_mul_eq_zero p with z|z <;> grind only
    rw [alphaEq] at lo hi
    exact ⟨alphaEq,l.2.mp (by grind),h.2.mp (by grind)⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    classical
    obtain ⟨l,h⟩ := saddle_values (R := R)
    simp [objective,l,h]

theorem halfStar_eq : (halfStar:R) = 1/(2*ln (2:R)) := by
  unfold halfStar star
  simp only [Field.div_eq_mul_inv,Field.inv_mul]
  grind only

open Completion in
theorem real_delta0_numeric :
    860713/10000000 < 1-(1+ln (ln (2:Real)))/ln 2 ∧
    1-(1+ln (ln (2:Real)))/ln 2 < 860714/10000000 := ford_exponent_bracket

open Completion in
/-- Concrete completion of the rationals, with neither a model parameter nor
    assumptions about the existence or properties of a real logarithm. -/
theorem real_saddle (α r u v : Real) (pr : 0 < r) (hr : r ≤ 1) (pu : 0 < u)
    (pv : 0 < v) (huv : 1 ≤ u*v) :
    2-delta ≤ objective α r u v ∧
      (objective α r u v = 2-delta ↔
      α = 1/ln 2 ∧ r = 1/(2*ln 2) ∧ u = 1/ln 2 ∧ v = 1/(2*ln 2)) := by
  exact ⟨saddle_lower pr hr pu pv huv,by
    simpa only [halfStar_eq,star] using saddle_equality_iff (α := α) pr hr pu pv huv⟩

open Completion in
theorem real_attainment :
    (0:Real) < halfStar ∧ (halfStar:Real) ≤ 1 ∧ (0:Real) < star ∧
    1 ≤ (star:Real)*halfStar ∧ objective (star:Real) halfStar star halfStar = 2-delta := by
  obtain ⟨p,q,r,s⟩ := star_feasible (R := Real)
  exact ⟨q,Preorder.le_of_lt r,p,Preorder.le_of_lt s,
    (saddle_equality_iff q (Preorder.le_of_lt r) p q (Preorder.le_of_lt s)).mpr ⟨rfl,rfl,rfl,rfl⟩⟩

end Ford
end MixedTermFordGRH
