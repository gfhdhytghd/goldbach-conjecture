import Std
import Init.Grind.Ordered.Field

namespace MixedTermFordGRH
open Lean.Grind Std
attribute [local instance] Semiring.natCast

/-- The defining completeness property of the real ordered field.
    No logarithm, analytic estimates or transcendental constants are inputs. -/
class DedekindComplete (R : Type) [LE R] : Prop where
  lub (P : R → Prop) : (∃ s, P s) → (∃ B, ∀ s, P s → s ≤ B) →
    ∃ L, (∀ s, P s → s ≤ L) ∧ ∀ B, (∀ s, P s → s ≤ B) → L ≤ B

namespace Log
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

omit [IsLinearOrder R] [OrderedRing R] in
theorem div_times {x y : R} (hy : 0 < y) : x/y*y = x := by
  rw [Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel (Preorder.ne_of_gt hy),
    Semiring.mul_one]

theorem div_positive {x y : R} (hx : 0 < x) (hy : 0 < y) : 0 < x/y := by
  rw [Field.div_eq_mul_inv]
  exact OrderedRing.mul_pos hx (Field.IsOrdered.inv_pos_iff.mpr hy)

theorem mul_cancel_le {a b c : R} (hc : 0 < c) (h : a*c ≤ b*c) : a ≤ b := by
  apply Classical.byContradiction
  intro hn
  have := OrderedRing.mul_lt_mul_of_pos_right (show b < a by grind) hc
  grind

private theorem inv_laws {t : R} (ht : 1 ≤ t) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 ∧ t*t⁻¹ = 1 := by
  have pt : 0 < t := by grind
  have e := Field.mul_inv_cancel (Preorder.ne_of_gt pt)
  have pi := Field.IsOrdered.inv_pos_iff.mpr pt
  have := OrderedRing.mul_le_mul_of_nonneg_right ht (Preorder.le_of_lt pi)
  exact ⟨pi,by grind,e⟩

/-- Right-endpoint Darboux sums for ∫₁ˣ dt/t. A partition is given by its
    successive endpoint ratios t≥1, and its elementary increment is 1−1/t. -/
inductive Lower : R → R → Prop
  | one : Lower 1 0
  | step {x s : R} (t : R) : 1 ≤ t → Lower x s → Lower (t*x) (1-t⁻¹+s)

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem single {x : R} (h : 1 ≤ x) : Lower x (1-x⁻¹) := by
  simpa only [Semiring.mul_one,AddCommMonoid.add_zero] using Lower.step x h Lower.one

private theorem lower_bounds {x s : R} (h : Lower x s) : 1 ≤ x ∧ s ≤ x-1 := by
  induction h with
  | one => constructor <;> grind
  | @step x s t ht _ ih =>
    obtain ⟨_,hi,ei⟩ := inv_laws ht
    obtain ⟨hx,hs⟩ := ih
    have cross := OrderedRing.mul_nonneg (show 0 ≤ t-1 by grind) (show 0 ≤ x-1 by grind)
    have slack := OrderedRing.mul_nonneg (show 0 ≤ t-1 by grind) (show 0 ≤ 1-t⁻¹ by grind)
    constructor <;> grind

omit [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem concat {x y s v : R} (h : Lower x s) (k : Lower y v) : Lower (x*y) (s+v) := by
  induction h with
  | one => simpa only [Semiring.one_mul,AddCommMonoid.zero_add]
  | step t ht _ ih =>
    simpa only [Semiring.mul_assoc,AddCommMonoid.add_assoc] using Lower.step t ht ih

/-- Inserting a partition point can only increase a lower sum. -/
private theorem split_at (h : Lower x s) {a b : R} (ha : 1 ≤ a) (hb : 1 ≤ b) (e : x = a*b) :
    ∃ u v, Lower a u ∧ Lower b v ∧ s ≤ u+v := by
  induction h generalizing a b with
  | one =>
    have cross := OrderedRing.mul_nonneg (show 0 ≤ a-1 by grind) (show 0 ≤ b-1 by grind)
    have ea : a = 1 := by grind
    have eb : b = 1 := by grind
    subst a; subst b
    exact ⟨0,0,.one,.one,by grind⟩
  | @step x s t ht h ih =>
    have pa : 0 < a := by grind
    have pt : 0 < t := by grind
    by_cases cut : a ≤ t
    · let c := t/a
      have ec : c*a = t := div_times pa
      have hc : 1 ≤ c := mul_cancel_le (c := a) pa (by grind)
      have bc : c*x = b := by
        have test : (c*x)*a = b*a := by calc
          _ = (c*a)*x := by grind
          _ = b*a := by rw [ec,e]; grind
        have inv := Field.mul_inv_cancel (Preorder.ne_of_gt pa)
        have := congrArg (· * a⁻¹) test
        grind
      have ie : t⁻¹ = a⁻¹*c⁻¹ := by rw [← ec,Field.inv_mul]; grind
      have slack := OrderedRing.mul_nonneg (show 0 ≤ 1-a⁻¹ by have := (inv_laws ha).2.1; grind)
        (show 0 ≤ 1-c⁻¹ by have := (inv_laws hc).2.1; grind)
      exact ⟨_,_,single ha,bc ▸ (Lower.step c hc h),by grind⟩
    · let c := a/t
      have ec : c*t = a := div_times pt
      have hc : 1 ≤ c := mul_cancel_le (c := t) pt (by grind)
      have eq : x = c*b := by
        have ee : x*t = (c*b)*t := calc
          _ = a*b := by grind
          _ = (c*b)*t := by rw [← ec]; grind
        have inv := Field.mul_inv_cancel (Preorder.ne_of_gt pt)
        have := congrArg (· * t⁻¹) ee
        grind
      obtain ⟨u,v,hu,hv,le⟩ := ih hc hb eq
      have tc : t*c = a := by grind
      exact ⟨_,_,tc ▸ Lower.step t ht hu,hv,by grind⟩

variable [DedekindComplete R]

private theorem lub_exists {x : R} (hx : 1 ≤ x) :
    ∃ L, (∀ s, Lower x s → s ≤ L) ∧ ∀ B, (∀ s, Lower x s → s ≤ B) → L ≤ B :=
  DedekindComplete.lub (Lower x) ⟨_,single hx⟩ ⟨_,fun _ h => (lower_bounds h).2⟩

private noncomputable def up (x : R) : R := by
  classical
  exact if h : 1 ≤ x then Classical.choose (lub_exists h) else 0

private theorem lub_spec {x : R} (hx : 1 ≤ x) :
    (∀ s, Lower x s → s ≤ up x) ∧ ∀ B, (∀ s, Lower x s → s ≤ B) → up x ≤ B := by
  classical
  simpa [up,hx] using Classical.choose_spec (lub_exists hx)

private theorem up_bounds {x : R} (hx : 1 ≤ x) : 1-x⁻¹ ≤ up x ∧ up x ≤ x-1 :=
  ⟨(lub_spec hx).1 _ (single hx), (lub_spec hx).2 _ (fun _ h => (lower_bounds h).2)⟩

private theorem up_one : up (1 : R) = 0 := by
  have h := up_bounds (R := R) (x := 1) (by grind)
  rw [Field.inv_one] at h
  grind

private theorem up_mul {a b : R} (ha : 1 ≤ a) (hb : 1 ≤ b) : up (a*b) = up a+up b := by
  have hab : 1 ≤ a*b := by
    have := OrderedRing.mul_le_mul_of_nonneg_right ha (show 0 ≤ b by grind)
    grind
  apply Std.le_antisymm
  · apply (lub_spec hab).2
    intro s h
    obtain ⟨u,v,hu,hv,he⟩ := split_at h ha hb rfl
    have := (lub_spec ha).1 _ hu
    have := (lub_spec hb).1 _ hv
    grind
  · have ea : up a ≤ up (a*b)-up b := by
      apply (lub_spec ha).2
      intro u hu
      have eb : up b ≤ up (a*b)-u := by
        apply (lub_spec hb).2
        intro v hv
        have := (lub_spec hab).1 _ (concat hu hv)
        grind
      grind
    grind

/-- Natural logarithm as the Darboux integral, extended below one by reflection. -/
noncomputable def ln (x : R) : R := by
  classical
  exact if 1 ≤ x then up x else -up x⁻¹

theorem ln_one : ln (1 : R) = 0 := by
  classical
  simp [ln,Std.le_refl,up_one]

private theorem bridge {x a b : R} (hx : 0 < x) (ha : 1 ≤ a) (hb : 1 ≤ b) (e : x*b = a) :
    ln x = up a-up b := by
  classical
  unfold ln
  split
  · rename_i hu
    have := up_mul hu hb
    rw [e] at this; grind
  · have ei := Field.mul_inv_cancel (Preorder.ne_of_gt hx)
    have pi := Field.IsOrdered.inv_pos_iff.mpr hx
    have ge : 1 ≤ x⁻¹ := mul_cancel_le (c := x) hx (by grind)
    have eq : x⁻¹*a = b := by rw [← e]; grind
    have := up_mul ge ha
    rw [eq] at this; grind

omit [DedekindComplete R] in
private theorem fraction {x : R} (hx : 0 < x) : ∃ a b : R, 1 ≤ a ∧ 1 ≤ b ∧ x*b = a := by
  by_cases h : 1 ≤ x
  · exact ⟨x,1,h,by grind,by grind⟩
  · have e := Field.mul_inv_cancel (Preorder.ne_of_gt hx)
    exact ⟨1,x⁻¹,by grind,mul_cancel_le hx (by grind),e⟩

theorem ln_mul {x y : R} (hx : 0 < x) (hy : 0 < y) : ln (x*y) = ln x+ln y := by
  obtain ⟨a,b,ha,hb,ex⟩ := fraction hx
  obtain ⟨c,d,hc,hd,ey⟩ := fraction hy
  have prod {i j : R} (hi : 1 ≤ i) (hj : 1 ≤ j) : 1 ≤ i*j := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hi (show 0 ≤ j by grind)
    grind
  have eq : (x*y)*(b*d) = a*c := by rw [← ex,← ey]; grind
  rw [bridge (OrderedRing.mul_pos hx hy) (prod ha hc) (prod hb hd) eq,up_mul ha hc,up_mul hb hd,
    bridge hx ha hb ex,bridge hy hc hd ey]
  grind

theorem ln_inv {x : R} (hx : 0 < x) : ln x⁻¹ = -ln x := by
  have e := ln_mul hx (Field.IsOrdered.inv_pos_iff.mpr hx)
  rw [Field.mul_inv_cancel (Preorder.ne_of_gt hx),ln_one] at e
  grind

theorem ln_div {a b : R} (ha : 0 < a) (hb : 0 < b) : ln (a/b) = ln a-ln b := by
  rw [Field.div_eq_mul_inv,ln_mul ha (Field.IsOrdered.inv_pos_iff.mpr hb),ln_inv hb]
  grind

theorem tangent {x : R} (hx : 0 < x) : 1-x⁻¹ ≤ ln x ∧ ln x ≤ x-1 := by
  classical
  by_cases h : 1 ≤ x
  · simpa [ln,h] using up_bounds h
  · have ei := Field.mul_inv_cancel (Preorder.ne_of_gt hx)
    have ge : 1 ≤ x⁻¹ := mul_cancel_le hx (by grind)
    have bounds := up_bounds ge
    rw [Field.inv_inv] at bounds
    simp only [ln,ite_eq_right h]; grind

/-- Range-reduced first-order Taylor estimate, valid also for -1<t<0. -/
theorem log_taylor {t : R} (h : 0 < 1+t) :
    0 ≤ t-ln (1+t) ∧ t-ln (1+t) ≤ t^2/(1+t) := by
  have H := tangent h
  have inv := Field.mul_inv_cancel (Preorder.ne_of_gt h)
  have e : t^2/(1+t) = t-1+(1+t)⁻¹ := by
    rw [Field.div_eq_mul_inv]; grind
  rw [e]; grind

theorem ln_strict_mono {x y : R} (hx : 0 < x) (h : x < y) : ln x < ln y := by
  have hy : 0 < y := by grind
  have pd := div_positive hy hx
  have eq := div_times (x := y) hx
  have gt : 1 < y/x := by
    apply Classical.byContradiction; intro hn
    have := OrderedRing.mul_le_mul_of_nonneg_right (show y/x ≤ 1 by grind) (Preorder.le_of_lt hx)
    grind
  have ei := Field.mul_inv_cancel (Preorder.ne_of_gt pd)
  have pi := Field.IsOrdered.inv_pos_iff.mpr pd
  have := OrderedRing.mul_lt_mul_of_pos_right gt pi
  have tl := (tangent pd).1
  rw [ln_div hy hx] at tl
  grind

theorem ln_mono {x y : R} (hx : 0 < x) (h : x ≤ y) : ln x ≤ ln y := by
  by_cases e : x = y
  · rw [e]; apply Std.le_refl
  · exact Preorder.le_of_lt (ln_strict_mono hx (by grind))

theorem tangent_strict {x : R} (hx : 0 < x) (h : x ≠ 1) : ln x < x-1 := by
  let a := (1+x)/2
  have ea : a*2 = 1+x := div_times (by grind)
  have pa : 0 < a := by grind
  let b := x/a
  have eb : b*a = x := div_times pa
  have pb : 0 < b := div_positive hx pa
  have eq := ln_mul pb pa
  rw [eb] at eq
  have u := (tangent pa).2
  have v := (tangent pb).2
  by_cases hg : 1 < x
  · have ga : 1 < a := by grind
    have gb : 1 < b := by
      apply Classical.byContradiction; intro hn
      have := OrderedRing.mul_le_mul_of_nonneg_right (show b ≤ 1 by grind) (Preorder.le_of_lt pa)
      grind
    have := OrderedRing.mul_pos (show 0 < a-1 by grind) (show 0 < b-1 by grind)
    grind
  · have ga : a < 1 := by grind
    have gb : b < 1 := by
      apply Classical.byContradiction; intro hn
      have := OrderedRing.mul_le_mul_of_nonneg_right (show 1 ≤ b by grind) (Preorder.le_of_lt pa)
      grind
    have := OrderedRing.mul_pos (show 0 < 1-a by grind) (show 0 < 1-b by grind)
    grind

end Log
end MixedTermFordGRH
