import SubSevenTenthsEffective1Plus1.Bands
import SubSevenTenthsEffective1Plus1.PrimePairs

namespace SubSevenTenthsEffective1Plus1.Rectangle
open Detectors

structure Atom where
  mass : Rat
  globalPrice : Rat
  localPrice : Rat

def dominated (v : Atom) := 0≤v.mass ∧ 0≤v.globalPrice ∧ 0≤v.localPrice ∧
  v.mass^2≤v.globalPrice*v.localPrice

def sumBy {α} (v : List α) (f : α → Rat) := (v.map f).sum

theorem sum_nonnegative {α} (v : List α) (f : α → Rat) (pos : ∀ i∈v, 0≤f i) :
    0≤sumBy v f := by
  induction v with
  | nil => simp [sumBy] <;> decide
  | cons i v ih =>
    have a := pos i (by simp)
    have b := ih (fun j hj => pos j (by simp [hj]))
    simp only [sumBy,List.map_cons,List.sum_cons] at *; grind only

/-- The cross term follows from two scalar product bounds without taking irrational square roots. -/
theorem product_cross {s a b t c d : Rat} (hs : 0≤s) (ht : 0≤t)
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (hd : 0≤d)
    (p : s^2≤a*b) (q : t^2≤c*d) : 2*s*t≤a*d+b*c := by
  have f := Rat.mul_le_mul_of_nonneg_right p (Rat.pow_nonneg (n := 2) ht)
  have g := Rat.mul_le_mul_of_nonneg_left q (Rat.mul_nonneg ha hb)
  have h := Lean.Grind.OrderedRing.sq_nonneg (a := a*d-b*c)
  have hst := Rat.mul_nonneg hs ht
  have ad := Rat.mul_nonneg ha hd
  have bc := Rat.mul_nonneg hb hc
  by_cases bad : 2*s*t≤a*d+b*c
  · exact bad
  exfalso
  have plus : 0 < 2*s*t+(a*d+b*c) := by grind only
  have diff : 0 < 2*s*t-(a*d+b*c) := by grind only
  have z := Rat.mul_pos plus diff
  grind only

theorem weighted_cauchy (v : List Atom) (h : ∀ i∈v, dominated i) :
    (sumBy v Atom.mass)^2 ≤ sumBy v Atom.globalPrice * sumBy v Atom.localPrice := by
  induction v with
  | nil => simp [sumBy] <;> decide
  | cons i v ih =>
    have tail : ∀ j∈v, dominated j := fun j hj => h j (by simp [hj])
    obtain ⟨m,a,b,prod⟩ := h i (by simp)
    have hm := sum_nonnegative v _ (fun j hj => (tail j hj).1)
    have ha := sum_nonnegative v _ (fun j hj => (tail j hj).2.1)
    have hb := sum_nonnegative v _ (fun j hj => (tail j hj).2.2.1)
    have old := ih tail
    have cross := product_cross m hm a b ha hb prod old
    simp only [sumBy,List.map_cons,List.sum_cons] at *; grind only

/-- Geometric-mean interpolation transports the paired endpoint prices along a chord. -/
theorem paired_chord {s a b t c d u v : Rat} (p : dominated ⟨s,a,b⟩)
    (q : dominated ⟨t,c,d⟩) (hu : 0≤u) (hv : 0≤v) :
    (u*s+v*t)^2 ≤ (u*a+v*c)*(u*b+v*d) := by
  obtain ⟨hs,ha,hb,h⟩ := p
  obtain ⟨ht,hc,hd,k⟩ := q
  change 0≤s at hs
  change 0≤t at ht
  change s^2≤a*b at h
  change t^2≤c*d at k
  have cross := product_cross hs ht ha hb hc hd h k
  have i := Rat.mul_le_mul_of_nonneg_left cross (Rat.mul_nonneg hu hv)
  have j := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg hu hu)
  have l := Rat.mul_le_mul_of_nonneg_left k (Rat.mul_nonneg hv hv)
  grind only

structure Family (c : Case) where
  cosets : List (List Atom)
  cover : ∀ xs∈cosets, ∀ i∈xs, dominated i
  each : ∀ xs∈cosets, sumBy xs Atom.localPrice ≤ c.localP.budget
  whole : sumBy cosets (fun xs => sumBy xs Atom.globalPrice) ≤ c.globalP.budget

def energy (xs : List (List Atom)) := sumBy xs (fun vs => (sumBy vs Atom.mass)^2)

theorem Family.bound {c : Case} (f : Family c) : energy f.cosets≤highCost c := by
  let L := c.localP.budget
  have lp : 0≤L := by
    have np := Rat.natCast_le_natCast.mpr (Nat.zero_le (10001*(c.localP.terms.map Term.units).sum))
    dsimp [L,Detectors.Profile.budget]; grind only
  have aux (vs : List (List Atom)) (inside : ∀ v∈vs, v∈f.cosets) :
      energy vs ≤ sumBy vs (fun xs => sumBy xs Atom.globalPrice)*L := by
    induction vs with
    | nil => simp [energy,sumBy]
    | cons v vs ih =>
      have hv := inside v (by simp)
      have cauchy := weighted_cauchy v (f.cover v hv)
      have mono := Rat.mul_le_mul_of_nonneg_left (f.each v hv)
        (sum_nonnegative v _ (fun i hi => (f.cover v hv i hi).2.1))
      have tail := ih (fun w hw => inside w (by simp [hw]))
      dsimp [L,energy,sumBy] at *; simp only [List.map_cons,List.sum_cons] at *; grind only
  have sum := aux f.cosets (fun _ h => h)
  exact Std.le_trans sum (Rat.mul_le_mul_of_nonneg_right f.whole lp)

/-- Each constructor records an actual partition of up to three early slots. -/
inductive Occupancy : List Rat → Rat → Prop where
  | empty {v} : Occupancy v 0
  | single {l ls x} (p : 0≤x) (h : x≤l) : Occupancy (l::ls) (x^2)
  | double {l m ls x} (p : 0≤x) (h : x≤m) : Occupancy (l::m::ls) (x^2)
  | apart {l m ls x y} (p : 0≤x) (q : 0≤y) (h : x≤l) (t : y≤l) :
      Occupancy (l::m::ls) (x^2+y^2)
  | triple {l m n x} (p : 0≤x) (h : x≤n) : Occupancy [l,m,n] (x^2)
  | mixed {l m n x y} (p : 0≤x) (q : 0≤y) (h : x≤m) (t : y≤l) :
      Occupancy [l,m,n] (x^2+y^2)
  | separate {l m n x y z} (p : 0≤x) (q : 0≤y) (r : 0≤z)
      (h : x≤l) (t : y≤l) (u : z≤l) : Occupancy [l,m,n] (x^2+y^2+z^2)

theorem charges {v : List Rat} {w : Rat} (len : v.length≤3) (occ : Occupancy v w) :
    w≤earlyCost v := by
  have sq (x : Rat) : 0≤x^2 := Lean.Grind.OrderedRing.sq_nonneg
  cases occ with
  | @empty v =>
    match v with
    | [] | [_] | [_,_] | [_,_,_] => simp only [earlyCost]; grind only [Rat.max_def]
    | _::_::_::_::_ => simp at len
  | @single l ls x p h =>
    have a := sq_mono p h
    match ls with
    | [] | [_] | [_,_] => simp only [earlyCost]; grind only [Rat.max_def]
    | _::_::_::_ => simp at len
  | @double l m ls x p h =>
    have a := sq_mono p h
    match ls with
    | [] | [_] => simp only [earlyCost]; grind only [Rat.max_def]
    | _::_::_ => simp at len
  | @apart l m ls x y p q h t =>
    have a := sq_mono p h
    have b := sq_mono q t
    match ls with
    | [] | [_] => simp only [earlyCost]; grind only [Rat.max_def]
    | _::_::_ => simp at len
  | triple p h =>
    have a := sq_mono p h
    simp only [earlyCost]; grind only [Rat.max_def]
  | mixed p q h t =>
    have a := sq_mono p h
    have b := sq_mono q t
    simp only [earlyCost]; grind only [Rat.max_def]
  | separate p q r h t u =>
    have a := sq_mono p h
    have b := sq_mono q t
    have c := sq_mono r u
    simp only [earlyCost]; grind only [Rat.max_def]

theorem row_ceiling {b : Band} {c : Case} (member : c∈(row b).plans)
    (f : Family c) {w : Rat} (occ : Occupancy (c.early.map Detectors.Profile.budget) w) :
    energy f.cosets+w ≤ ((row b).ppm : Rat)/1000000 := by
  have size (b : Band) : (row b).plans.all (fun v => decide (v.early.length≤3)) = true := by
    cases b <;> decide +kernel
  have len : c.early.length ≤ 3 := of_decide_eq_true (List.all_eq_true.mp (size b) c member)
  have low := charges (v := c.early.map Detectors.Profile.budget) (by simpa using len) occ
  have top := f.bound
  have budget := of_decide_eq_true (List.all_eq_true.mp (rows_valid b).2.2.1 c member)
  dsimp [Case.budget] at budget; grind only

theorem count_kernel_moments :
    0 < Intervals.moment 1 ∧ 9 * Intervals.moment 2 = 7 * Intervals.moment 1 := by
  decide +kernel

/-- Clearing the positive denominators in the derivative of the tilted moment ratio. -/
theorem count_kernel_curvature {m₁ m₂ scale : Rat}
    (first : 0 ≤ m₁) (tilted : 9*m₂ ≤ 7*m₁) (width : 7 ≤ 9*scale) :
    m₂-scale*m₁ ≤ 0 := by
  have h := Rat.mul_le_mul_of_nonneg_right width first
  grind only

theorem tiny_values :
    let (k,C) := coefficient (int 0) (rat 39 10) ⟨35,85,50,110000000000000000⟩ false
    C.ok ∧ C.hi≤110*unit ∧
    (1 : Rat)<(27/25)*(13/4-(2*(2/3+3*35/1000+85/1000+50/1000))) ∧
    (2 : Rat)<(27/25)*(13/4-(2*(1/3+3*35/1000+85/1000+50/1000))) ∧
    (decay (rat 65 18)).lo*100>unit ∧ (decay (rat 13 200)).ok ∧
    (decay (rat 13 200)).hi*100≤94*unit ∧
    (decay (rat 13 200)).hi*1000000+(220*100+12100)*unit < 990000*unit ∧ k.ok := by decide +kernel

/-- The exponential is bounded by the chord from one to its certified
endpoint upper bound 94/100. The two tail terms fit along that whole chord. -/
theorem tiny_chord {x e w : Rat} (xp : 0≤x) (xcap : x≤1/100)
    (exponential : e≤1-6*x) (tails : w≤e+220*x^2+12100*x^3) : w≤1-x := by
  have quad := Rat.mul_le_mul_of_nonneg_left xcap xp
  have cub := Rat.mul_le_mul_of_nonneg_right quad xp
  have next := Rat.mul_le_mul_of_nonneg_right quad (show (0 : Rat)≤1/100 by decide +kernel)
  grind only

theorem all_first_defects {x d w : Rat} (hx : 0<d ∧ d≤x)
    (tiny : x≤1/100 → ∃ e : Rat, e≤1-6*x ∧ w≤e+220*x^2+12100*x^3)
    (large : ∀ b, active b x → ∃ c∈(row b).plans, ∃ f : Family c, ∃ v,
      Occupancy (c.early.map Detectors.Profile.budget) v ∧ w≤energy f.cosets+v) :
    w ≤ 1-min d (1/200) := by
  by_cases h : x≤1/100
  · obtain ⟨e,exponential,tails⟩ := tiny h
    have a := tiny_chord (Std.le_trans (Std.le_of_lt hx.1) hx.2) h exponential tails
    have b := Std.min_le_left (a := d) (b := (1/200 : Rat)); grind only
  · obtain ⟨b,ok⟩ := coverage (by grind only : 1/100≤x)
    obtain ⟨c,hc,f,v,occ,cost⟩ := large b ok
    have z := row_ceiling hc f occ
    have m := Rat.natCast_le_natCast.mpr (rows_valid b).2.2.2
    have l := Std.min_le_right (a := d) (b := (1/200 : Rat)); grind only

/-- Each exponential price continues to cover its share beyond the final knot
when the damping is reduced to 1303/401. Cutoffs and slopes are checked on
the actual list, including the single-coset and occupied-coset profiles. -/
def supportsLighterTail (p : Profile) : Bool :=
  p.terms.all fun term => match term.detector with
    | .exp b v => decide (b ≤ 4400 ∧
        2*401*(1000*(if p.spec.group then 1 else 2)+3*(3*v.x+v.y+v.z)) ≤ 1303*3000)
    | .count _ x => decide (2*401*1000 ≤ 1303*x)
    | _ => true

theorem every_lighter_tail (b : Band) :
    (row b).plans.all (fun c => (c.globalP::c.localP::c.early).all supportsLighterTail) = true := by
  cases b <;> decide +kernel

abbrev inflation : Rat := 361/360

theorem damping_comparison :
    (13/4 : Rat)-1303/401=1/1604 ∧ (1/1604 : Rat)*(22/5)=11/4010 ∧
    (decay (rat 11 4010)).ok ∧ (decay (rat 11 4010)).lo*361 ≥ 360*unit ∧
    (994017/1000000 : Rat)*inflation^2 ≤ 999547/1000000 ∧
    (999547/1000000 : Rat) < 1-1/2500 ∧
    (1 : Rat)<(27/25)*(1303/401-2*(2/3+3*35/1000+85/1000+50/1000)) ∧
    (2 : Rat)<(27/25)*(1303/401-2*(1/3+3*35/1000+85/1000+50/1000)) ∧
    (decay (rat 1303 20050)).ok ∧ (decay (rat 1303 20050)).hi*100 ≤ 94*unit := by
  decide +kernel

/-- The atoms and the early-slot charges are normalized by the common
inflation. This statement returns the squared mass in its original units. -/
theorem lighter_all_first_defects {x d w : Rat} (hx : 0<d ∧ d≤x)
    (tiny : x≤1/100 → ∃ e : Rat, e≤1-6*x ∧ w≤e+220*x^2+12100*x^3)
    (large : ∀ b, active b x → ∃ c∈(row b).plans, ∃ f : Family c, ∃ v,
      Occupancy (c.early.map Detectors.Profile.budget) v ∧ w≤inflation^2*(energy f.cosets+v)) :
    w ≤ 1-min d (1/2500) := by
  by_cases h : x≤1/100
  · obtain ⟨e,h₁,h₂⟩ := tiny h
    have a := tiny_chord (Std.le_trans (Std.le_of_lt hx.1) hx.2) h h₁ h₂
    have b := Std.min_le_left (a := d) (b := (1/2500 : Rat))
    grind only
  · obtain ⟨b,hb⟩ := coverage (by grind only : 1/100≤x)
    obtain ⟨c,hc,f,v,occ,cost⟩ := large b hb
    have z := row_ceiling hc f occ
    have cap := Rat.natCast_le_natCast.mpr (rows_valid b).2.2.2
    have bound : energy f.cosets+v ≤ 994017/1000000 := by grind only
    have scaled := Rat.mul_le_mul_of_nonneg_left bound (Rat.pow_nonneg (n := 2)
      (show (0 : Rat)≤inflation by decide +kernel))
    have numeric : inflation^2*(994017/1000000) < 1-1/2500 := by decide +kernel
    have m := Std.min_le_right (a := d) (b := (1/2500 : Rat))
    grind only

/-- Convert the lighter rectangle into a positive major-arc coefficient
after an error of at most half the available fraction of the pole. -/
theorem major_from_rectangle {x d w pole error main : Rat} (hx : 0<d ∧ d≤x)
    (tiny : x≤1/100 → ∃ e : Rat, e≤1-6*x ∧ w≤e+220*x^2+12100*x^3)
    (large : ∀ b, active b x → ∃ c∈(row b).plans, ∃ f : Family c, ∃ v,
      Occupancy (c.early.map Detectors.Profile.budget) v ∧ w≤inflation^2*(energy f.cosets+v))
    (hp : 0 < pole) (remaining : error ≤ pole*min d (1/2500)/2)
    (formula : pole*(1-w)-error ≤ main) :
    0 < pole*min d (1/2500)/2 ∧ pole*min d (1/2500)/2 ≤ main := by
  have rect := lighter_all_first_defects hx tiny large
  have price := Rat.mul_le_mul_of_nonneg_left rect (Std.le_of_lt hp)
  have pos : 0 < min d (1/2500 : Rat) := Std.lt_min_iff.mpr ⟨hx.1,by decide +kernel⟩
  have height := Rat.mul_pos hp pos
  grind only

end SubSevenTenthsEffective1Plus1.Rectangle
