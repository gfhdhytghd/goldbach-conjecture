import SubThreeQuartersEffective1Plus1.Intervals
import SubThreeQuartersEffective1Plus1.PrimePairs

namespace SubThreeQuartersEffective1Plus1.Rectangle

open Intervals
local infixl:65 " +~ " => plus
local infixl:65 " -~ " => sub
local infixl:70 " *~ " => times
local infixl:70 " /~ " => quot

abbrev M : Rat := 92/25
abbrev eps : Rat := 1/1000000

def weight (phi t l a : Rat) : Box :=
  let u := decay (2*(l+a)*t)
  let v := decay (l*t)
  (point 1 -~ u) /~ point (2*(l+a)/phi) +~
    (point 1 -~ v) /~ point (l*(l+a)) +~
    (u -~ v) /~ point ((l+a)*(l+2*a))

/-- Squared form of Zhao (3.4), including the bounded-quotient alternative. -/
def clippedSq (phi damping x y z a l : Rat) (group undamped : Bool) : Box :=
  let k := 2*((if group then phi else 2*phi)+3*x+y+z)
  let c := (1+eps)*(1/2+(phi+x)/y)/(x*z)
  let sq := weight phi (phi+x+y) l a *~ weight phi z l a *~ point (c*c)
  let e := decay ((damping-k)*l)
  let result := if undamped then sq else sq *~ e *~ e
  { result with ok := result.ok && decide (0 < phi ∧ 0 < x ∧ 0 < y ∧ 0 < z ∧ k < damping) }

structure Row where
  first : Rat
  cut : Rat
  scale : Rat
  next : Rat
  slots : Nat
  headCap : Rat
  tailCap : Rat

def headAt (phi damping : Rat) (r : Row) : Box := Id.run do
  let a := r.first
  let l := r.cut
  let x := r.scale
  if x == 0 then return decay (damping*a)
  let s := r.next
  let norm := transform (-a/x)
  let psi (v : Rat) := transform ((v-a)/x) /~ norm
  let excess (v : Rat) := decay (damping*v) -~ decay (damping*l)
  let xi := point (16*x*phi/30) /~ norm
  let diff := psi l -~ xi
  let rStar := excess s /~ (psi s -~ psi l)
  let fee := excess a -~ rStar *~ (psi a -~ psi l)
  let highFee : Box := ⟨max 0 fee.lo,max 0 fee.hi,fee.ok⟩
  let h := rStar *~ (point 1 -~ xi) /~ (point 2 *~ diff) +~ point r.slots *~ highFee
  return { h with ok := h.ok && decide (0 < x ∧ 2/x < damping ∧ a/x ≤ 5/4 ∧
    (l-a)/x < 13 ∧ a ≤ s ∧ s < l ∧ 0 ≤ rStar.lo ∧ eps < diff.lo ∧
    xi.hi < (diff.lo-eps)^2 ∧ xi.hi+eps < diff.lo^2) }

inductive Band where | early | tenth | fifth | third | twoFifths | eleven25 | last deriving DecidableEq

def row : Band → Row
  | .early => ⟨1/40,77/25,0,77/25,1,912108/1000000,671979/1000000⟩
  | .tenth => ⟨1/10,79/50,0,79/50,1,692120/1000000,4064238/1000000⟩
  | .fifth => ⟨1/5,79/50,0,79/50,1,479029/1000000,3962220/1000000⟩
  | .third => ⟨3/10,129/100,0,129/100,1,331545/1000000,5542718/1000000⟩
  | .twoFifths => ⟨2/5,59/50,0,59/50,1,229469/1000000,6198018/1000000⟩
  | .eleven25 => ⟨11/25,32/25,19/25,23/25,2,580679/1000000,5415015/1000000⟩
  | .last => ⟨3/5,133/100,17/20,351/500,2,535396/1000000,4891835/1000000⟩

def groupCap : Band → Rat
  | .early => 42165/1000000
  | .tenth => 66842/1000000
  | .fifth => 61753/1000000
  | .third => 107967/1000000
  | .twoFifths => 140752/1000000
  | .eleven25 => 99391/1000000
  | .last => 87092/1000000

def inBand (i : Band) (x : Rat) := (row i).first ≤ x ∧ match i with
  | .early => x ≤ 1/10
  | .tenth => x ≤ 1/5
  | .fifth => x ≤ 3/10
  | .third => x ≤ 2/5
  | .twoFifths => x ≤ 11/25
  | .eleven25 => x ≤ 3/5
  | .last => True

theorem cover {x : Rat} (h : 1/40 ≤ x) : ∃ i, inBand i x := by
  by_cases t0 : x ≤ 1/10
  · exact ⟨.early,by change 1/40 ≤ x; grind only,t0⟩
  by_cases t1 : x ≤ 1/5
  · exact ⟨.tenth,by change 1/10 ≤ x; grind only,t1⟩
  by_cases t2 : x ≤ 3/10
  · exact ⟨.fifth,by change 1/5 ≤ x; grind only,t2⟩
  by_cases t3 : x ≤ 2/5
  · exact ⟨.third,by change 3/10 ≤ x; grind only,t3⟩
  by_cases t4 : x ≤ 11/25
  · exact ⟨.twoFifths,by change 2/5 ≤ x; grind only,t4⟩
  by_cases t5 : x ≤ 3/5
  · exact ⟨.eleven25,by change 11/25 ≤ x; grind only,t5⟩
  exact ⟨.last,by change 3/5 ≤ x; grind only,trivial⟩

def countAt (a b x : Rat) : Box :=
  let diff := (transform ((b-a)/x) -~ point (16*x/90)) /~ transform (-a/x)
  let v := inv (diff *~ diff -~ point eps)
  { v with ok := v.ok && decide (0 < diff.lo ∧ eps < diff.lo^2 ∧ 4*a/5 ≤ x) }

/-- A zero count is an integer. Round its certified upper bound down. -/
def clippedLayer (a l b x : Rat) :=
  let n := countAt a b x
  let res := point (n.hi.floor : Rat) *~ (decay (M*l) -~ decay (M*b))
  { res with ok := res.ok && n.ok && decide (l < b ∧ 0 < n.lo) }

def layers : Band → List (Rat × Rat)
  | .early => []
  | .tenth => [(193/100,38/25),(66/25,39/25),(96/25,187/100)]
  | .fifth => [(193/100,38/25),(66/25,39/25),(96/25,91/50)]
  | .third => [(38/25,73/50),(193/100,38/25),(66/25,39/25),(96/25,177/100)]
  | .twoFifths => [(38/25,73/50),(193/100,38/25),(66/25,39/25),(96/25,43/25)]
  | .eleven25 => [(38/25,73/50),(193/100,38/25),(66/25,39/25),(96/25,17/10)]
  | .last => [(38/25,73/50),(193/100,38/25),(66/25,39/25),(96/25,17/10)]

def layerFrom (a p : Rat) : List (Rat × Rat) → Box
  | [] => point 0
  | (b,x)::rest => clippedLayer a p b x +~ layerFrom a b rest

def layer (i : Band) := layerFrom (row i).first (row i).cut (layers i)

def head (i : Band) := headAt (1/3) M (row i)
def whole (i : Band) := clippedSq (1/3) M (1/10) (6/25) (9/50) (row i).first (row i).cut false false
def rest (i : Band) := clippedSq (1/3) M (39/1000) (108/1000) (72/1000) (row i).first
  (if i == .early then (row i).cut else 96/25) true false

def checks (i : Band) : Prop :=
  let r := row i
  let l := layer i
  (head i).ok ∧ (whole i).ok ∧ (rest i).ok ∧ l.ok ∧
    (head i).hi ≤ r.headCap ∧ (whole i).hi ≤ r.tailCap^2 ∧ 0 < r.tailCap ∧
    (rest i).hi ≤ (groupCap i-l.hi)^2 ∧ 0 < groupCap i-l.hi ∧
    0 < groupCap i ∧ r.headCap^2 + groupCap i*(2*r.headCap+r.tailCap) < 199/200

instance (i : Band) : Decidable (checks i) := by unfold checks; infer_instance

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem seven_rows (i : Band) : checks i := by cases i <;> decide +kernel

theorem small_first :
    let sq := clippedSq (1/3) M (35/1000) (85/1000) (1/20) 0 (39/10) false true
    sq.ok ∧ sq.hi < 110^2 ∧ (27/25 : Rat)*(M-2*(2/3+3*(35/1000)+85/1000+1/20)) > 2 ∧
    (decay (M/40)).ok ∧ (decay (M/40)).hi+110/40^2 < 1-1/80 := by decide +kernel

theorem tiny_cut : (decay ((39/10 : Rat)*25/27)).ok ∧ 1/40 < (decay ((39/10 : Rat)*25/27)).lo := by decide +kernel

theorem small_first_gap {v h t : Rat} (lo : 0 ≤ v) (hi : v ≤ 1/40)
    (chord : h ≤ 1-40*v+40*v*(decay (M/40)).hi) (tail : t ≤ 110*v^2) :
    h+t ≤ 1-v/2 := by
  have endpt := small_first.2.2.2.2
  have p := Rat.mul_le_mul_of_nonneg_left (Std.le_of_lt endpt) (show 0 ≤ 40*v by grind only)
  have q := Rat.mul_nonneg lo (show 0 ≤ 1/40-v by grind only)
  grind only

private theorem root_bound {x c : Rat} (hc : 0 < c) (sq : x^2 ≤ c^2) : x ≤ c := by
  apply Classical.byContradiction
  intro no
  have := Rat.mul_pos (a := x-c) (b := x+c) (by grind only) (by grind only)
  grind only

private theorem majorize {ι : Type} (xs : List ι) (h t : ι → Rat) (cap : Rat)
    (pos : ∀ i ∈ xs, 0 ≤ h i ∧ 0 ≤ t i ∧ t i ≤ cap) :
    0 ≤ total xs h ∧ total xs (fun i => (h i+t i)^2) ≤
      (total xs h)^2+cap*(2*total xs h+total xs t) := by
  induction xs with
  | nil => simp [total]; grind only
  | cons x xs ih =>
    obtain ⟨nonneg,tail⟩ := ih (fun i hi => pos i (by simp [hi]))
    obtain ⟨hx,tx,le⟩ := pos x (by simp)
    have cross := Rat.mul_nonneg hx nonneg
    have ht := Rat.mul_nonneg hx (show 0 ≤ cap-t x by grind only)
    have tt := Rat.mul_nonneg tx (show 0 ≤ cap-t x by grind only)
    simp only [total,List.map_cons,List.sum_cons] at *
    grind only

/-- Analytic inputs are the head, the global clipped square and the per-coset clipped
square at the last cutoff. The checked count differences pay the intervening layers. -/
theorem coset_rectangle {ι : Type} (i : Band) (xs : List ι) (h t endTail : ι → Rat)
    (positive : ∀ j ∈ xs, 0 ≤ h j ∧ 0 ≤ t j)
    (hh : total xs h ≤ (head i).hi) (ht : (total xs t)^2 ≤ (whole i).hi)
    (clip : ∀ j ∈ xs, t j ≤ (layer i).hi + endTail j ∧ (endTail j)^2 ≤ (rest i).hi) :
    total xs (fun j => (h j+t j)^2) < 199/200 := by
  obtain ⟨_,_,_,_,hc,tc,tpos,rc,rpos,gpos,paid⟩ := seven_rows i
  have tbound := root_bound tpos (Std.le_trans ht tc)
  have pos (j) (hj : j ∈ xs) : 0 ≤ h j ∧ 0 ≤ t j ∧ t j ≤ groupCap i := by
    obtain ⟨h1,h2⟩ := positive j hj
    obtain ⟨h3,h4⟩ := clip j hj
    have e := root_bound rpos (Std.le_trans h4 rc)
    exact ⟨h1,h2,by grind only⟩
  obtain ⟨hn,major⟩ := majorize xs h t (groupCap i) pos
  have hbound := Std.le_trans hh hc
  have sq := sq_mono hn hbound
  have mult := Rat.mul_le_mul_of_nonneg_left (show 2*total xs h+total xs t ≤
    2*(row i).headCap+(row i).tailCap by grind only) (Std.le_of_lt gpos)
  grind only

private theorem squares_of_mass {ι : Type} (xs : List ι) (f : ι → Rat)
    (positive : ∀ j ∈ xs, 0 ≤ f j) :
    0 ≤ total xs f ∧ total xs (fun j => (f j)^2) ≤ (total xs f)^2 := by
  induction xs with
  | nil => simp [total]; grind only
  | cons i xs ih =>
    obtain ⟨nonneg,tail⟩ := ih (fun j hj => positive j (by simp [hj]))
    have hi := positive i (by simp)
    have cross := Rat.mul_nonneg hi nonneg
    simp only [total,List.map_cons,List.sum_cons] at *; grind only

/-- Global coset margin for any first defect with a positive floor, including
the very small real-zero case. The hypotheses give the analytic moment bounds. -/
theorem all_first_defects {ι : Type} (xs : List ι) (h t endTail : ι → Rat)
    {floor first : Rat} (hf : 0 < floor ∧ floor ≤ first)
    (pos : ∀ j ∈ xs, 0 ≤ h j ∧ 0 ≤ t j)
    (small : first ≤ 1/40 → ∃ u a : Rat,
      total xs (fun j => h j+t j) ≤ u+a ∧
      u ≤ 1-40*first+40*first*(decay (M/40)).hi ∧ a ≤ 110*first^2)
    (large : ∀ i, inBand i first → total xs h ≤ (head i).hi ∧
      (total xs t)^2 ≤ (whole i).hi ∧ ∀ j ∈ xs,
        t j ≤ (layer i).hi+endTail j ∧ (endTail j)^2 ≤ (rest i).hi) :
    total xs (fun j => (h j+t j)^2) ≤ 1-min (floor/2) (1/200) := by
  by_cases low : first ≤ 1/40
  · obtain ⟨u,a,mass,chord,tail⟩ := small low
    have fg : 0 ≤ first := by grind only
    have bound := small_first_gap fg low chord tail
    let f := fun j => h j+t j
    obtain ⟨p,sq⟩ := squares_of_mass xs f (fun j hj => by
      obtain ⟨p,q⟩ := pos j hj; dsimp [f]; grind only)
    have upper : total xs f ≤ 1-first/2 := Std.le_trans mass bound
    have q := Rat.mul_nonneg p (show 0 ≤ 1-total xs f by grind only)
    have m := Std.min_le_left (a := floor/2) (b := (1/200 : Rat))
    change total xs (fun j => (f j)^2) ≤ _
    have fl := hf.2
    grind only
  · obtain ⟨i,hi⟩ := cover (x := first) (by grind only)
    obtain ⟨hh,ht,hc⟩ := large i hi
    have paid := coset_rectangle i xs h t endTail pos hh ht hc
    have m := Std.min_le_right (a := floor/2) (b := (1/200 : Rat))
    grind only

end SubThreeQuartersEffective1Plus1.Rectangle
