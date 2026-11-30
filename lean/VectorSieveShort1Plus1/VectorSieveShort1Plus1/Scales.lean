import Std
import Init.Grind.Ordered.Field

namespace VectorSieveShort1Plus1
open Std Lean.Grind

theorem exponent_audit :
    (21/40 : Rat)*(8/33) = 7/55 ∧ (11/20 : Rat)/9 = 11/180 ∧
    (21/40 : Rat)/9 = 7/120 ∧ (13/25 : Rat)/9 = 13/225 ∧
    (7/120 : Rat) - 13/225 = 1/1800 ∧ (7/120 : Rat) < 7/55 ∧
    (7/120 : Rat)/(53/100) = 35/318 ∧ (7/120 : Rat)/(17/30) = 7/68 := by decide +kernel

/-- Pick an independent exponent for the small prime and a strict short-side margin. -/
theorem choose_dyadic_scale {base theta : Rat} (hb' : base < 1)
    (h : base/9 < theta) :
    ∃ y eps : Rat, base < y ∧ y < 1 ∧ 0 < eps ∧ eps < 1/100 ∧ y*(1/9+2*eps) < theta := by
  let y := (base + min 1 (9*theta))/2
  have hy : base < y ∧ y < 1 ∧ y/9 < theta := by dsimp [y]; grind
  let eps := min (1/200 : Rat) ((theta-y/9)/4)
  have hgap := hy.2.2
  have small : (0 : Rat) < 1/200 ∧ (1 : Rat)/200 < 1/100 := by decide +kernel
  have he : 0 < eps ∧ eps < 1/100 ∧ 4*eps ≤ theta-y/9 := by
    dsimp only [eps]
    rw [Rat.min_def]
    split <;> grind
  have step := OrderedRing.mul_le_mul_of_nonneg_right (Std.le_of_lt hy.2.1)
    (show 0 ≤ 2*eps by grind)
  exact ⟨y,eps,hy.1,hy.2.1,he.1,he.2.1,by grind⟩

theorem scale_barrier {base y sigma : Rat} (hb : 0 < base) (hy : base ≤ y) (hs : 1/9 ≤ sigma) :
    base/9 ≤ y*sigma := by
  have := OrderedRing.mul_le_mul_of_nonneg_left hs (show 0 ≤ y by grind)
  grind

def edge : Rat := 99999/200000

/-- The minimum denominator on the sole semiprime Buchstab integration cell. -/
theorem buchstab_rectangle (t : Rat) (h : edge ≤ t) (h' : t ≤ 1/2) :
    edge*(1-edge) ≤ t*(1-t) := by
  have he : edge < 1/2 := by decide +kernel
  have := OrderedRing.mul_nonneg (a := t-edge) (b := 1-t-edge) (by grind) (by grind)
  grind

theorem rectangle_area : (1/2-edge)/(edge*(1-edge)) < 1/49000 := by decide +kernel

theorem buchstab_vector_margin {l u b : Rat} (hl : 1/1000 ≤ l) (hu : u ≤ 10)
    (hb : 0 ≤ b) (hb' : b ≤ 1/49000) :
    29/49000 ≤ l*(1+b)-u*(2*b) := by
  have := OrderedRing.mul_nonneg (a := l) (b := b) (by grind) hb
  have := OrderedRing.mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*b by grind)
  grind

/-- Cleared denominators permit real coefficients in any linearly ordered field. -/
theorem buchstab_margin_ordered_field {K : Type} [Field K] [LE K] [LT K]
    [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] {l u b : K}
    (hl : 1 ≤ 1000*l) (hu : u ≤ 10) (hb : 0 ≤ b) (hb' : 49000*b ≤ 1) :
    29 ≤ 49000*(l*(1+b)-u*(2*b)) := by
  have := OrderedRing.mul_nonneg (a := l) (b := b) (by grind) hb
  have := OrderedRing.mul_le_mul_of_nonneg_right hu (show 0 ≤ 2*b by grind)
  grind

section TaggedSums
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- A width and a sampled reciprocal on the single Buchstab integration band. -/
structure BuchstabCell (K : Type) where
  width : K
  tag : K
  height : K

def BuchstabCell.valid (c : BuchstabCell K) : Prop :=
  0 ≤ c.width ∧ 99999 ≤ 200000*c.tag ∧ 2*c.tag ≤ 1 ∧ 0 ≤ c.height ∧
    c.height*c.tag*(1-c.tag) = 1

def meshWidth (cells : List (BuchstabCell K)) : K := (cells.map BuchstabCell.width).sum
def meshMass (cells : List (BuchstabCell K)) : K := (cells.map fun c => c.width*c.height).sum

/-- The same two rational margins apply to every partition and every legal tag,
including tags and heights in a real ordered field. -/
theorem buchstab_mesh_bounds (cells : List (BuchstabCell K))
    (ok : ∀ c ∈ cells, c.valid) :
    0 ≤ meshMass cells ∧ 9999999999*meshMass cells ≤ 40000000000*meshWidth cells := by
  induction cells with
  | nil => simp [meshMass, meshWidth, Semiring.mul_zero]
  | cons c cs ih =>
    obtain ⟨pw,left,right,pv,height⟩ := ok c (by simp)
    obtain ⟨nonneg,rest⟩ := ih (fun d hd => ok d (List.mem_cons_of_mem _ hd))
    have curve := OrderedRing.mul_nonneg (a := 200000*c.tag-99999) (b := 100001-200000*c.tag)
      (by grind) (by grind)
    have denominator : (9999999999 : K) ≤ 40000000000*c.tag*(1-c.tag) := by grind
    have heightBound := OrderedRing.mul_le_mul_of_nonneg_right denominator pv
    have hcap : 9999999999*c.height ≤ 40000000000 := by grind
    have weighted := OrderedRing.mul_le_mul_of_nonneg_left hcap pw
    have pcell := OrderedRing.mul_nonneg pw pv
    change 0 ≤ c.width*c.height + meshMass cs ∧
      9999999999*(c.width*c.height+meshMass cs) ≤ 40000000000*(c.width+meshWidth cs)
    grind

theorem buchstab_tagged_sum (cells : List (BuchstabCell K)) (ok : ∀ c ∈ cells, c.valid)
    (length : 200000 * meshWidth cells = 1) : 0 ≤ meshMass cells ∧ 49000*meshMass cells ≤ 1 := by
  obtain ⟨nonneg,upper⟩ := buchstab_mesh_bounds cells ok
  exact ⟨nonneg,by grind⟩

/-- Open-interval approximation by tagged sums. An ordinary Riemann integral
has this property, even when all sufficiently fine partitions are required. -/
def ApproximatedByBuchstabSums (b : K) : Prop :=
  ∀ lo hi : K, lo < 49000*b → 49000*b < hi → ∃ cells : List (BuchstabCell K),
    (∀ c ∈ cells, c.valid) ∧ 200000*meshWidth cells = 1 ∧
    lo < 49000*meshMass cells ∧ 49000*meshMass cells < hi

theorem buchstab_density_of_tagged_sums {l u b : K} (hl : 1 ≤ 1000*l) (hu : u ≤ 10)
    (limit : ApproximatedByBuchstabSums b) : 29 ≤ 49000*(l*(1+b)-u*(2*b)) := by
  have lower : 0 ≤ b := by
    apply Classical.byContradiction
    intro denied
    obtain ⟨cs,ok,len,_,negative⟩ := limit (49000*b-1) 0 (by grind) (by grind)
    have := (buchstab_tagged_sum cs ok len).1
    grind
  have upper : 49000*b ≤ 1 := by
    apply Classical.byContradiction
    intro denied
    obtain ⟨cs,ok,len,large,_⟩ := limit 1 (49000*b+1) (by grind) (by grind)
    have := (buchstab_tagged_sum cs ok len).2
    grind
  exact buchstab_margin_ordered_field hl hu lower upper
end TaggedSums

theorem grimmelt_product_margin {w v : Rat} (hw : 9/100 < w) (hv : 1/20 < v) :
    9/2000 < w*v := by
  have := OrderedRing.mul_lt_mul_of_pos_right hw (show 0 < v by grind)
  grind

theorem density_difference_not_implied :
    (9/100 : Rat) < 1/10 ∧ (1/20 : Rat) < 2-19/10 ∧
    (1/10 : Rat)*2-2*(19/10) < 0 := by decide +kernel

theorem coupled_density_margin {a e s v : Rat} (ha : 1/1000 ≤ a) (hv : 1/25 ≤ v)
    (hs : s ≤ 145) (he : 0 ≤ e) (he' : e ≤ 1/20000000) :
    51/2000000 ≤ (a-e)*s-(a+e)*(s-v) := by
  have av := OrderedRing.mul_le_mul_of_nonneg_right ha (show 0 ≤ v by grind)
  have es := OrderedRing.mul_le_mul_of_nonneg_left hs he
  have ev := OrderedRing.mul_nonneg he (show 0 ≤ v by grind)
  grind

theorem cardiff_corner :
    (99/100 : Rat)*(22/10)+(101/100)*(5/100)-(101/100)*(22/10) = 13/2000 := by
  decide +kernel

/-- BHP's four aggregated Buchstab losses at exponent 0.525, p. 562. -/
theorem bhp_reported_losses :
    (1 : Rat)-(30/100)-(6/100)-(21/100)-(34/100) = 9/100 := by decide +kernel

/-- Rounded loss aggregation in Li v8, Table 1, first column (units of 1/1000). -/
theorem li_table_arithmetic :
    ([210,0,15,50,1,1,1,220,0,0,0,15,1] : List Nat).sum = 514 ∧
    (1 : Rat)-2*(241/1000)-514/1000 = 1/250 := by decide +kernel

theorem wheel_moment_parameters :
    let z : Rat := 2^18
    let eta := 1/(1000*z^2)
    4*z*eta < 1 ∧ 64*z^2*eta < 1 ∧ 2*3*10*1000/z < 1/4 := by decide +kernel

theorem density_ratio_iff {l u s t : Rat} (hu : 0 < u) (hs : 0 < s) :
    0 < l*s-u*t ↔ 1 < l/u+(s-t)/s := by
  have hp := OrderedRing.mul_pos hu hs
  have h₁ : l/u*u = l := by
    have nz : u ≠ 0 := by grind
    grind
  have h₂ : (s-t)/s*s = s-t := by
    have nz : s ≠ 0 := by grind
    grind
  have eq : (l/u+(s-t)/s)*(u*s) = l*s + (s-t)*u := by grind
  have cmp := Field.IsOrdered.mul_lt_mul_iff_of_pos_right (a := (1 : Rat))
    (b := l/u+(s-t)/s) hp
  grind

end VectorSieveShort1Plus1
