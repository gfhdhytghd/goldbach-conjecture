import SubFourFifthsEffective1Plus1.Intervals

namespace SubFourFifthsEffective1Plus1.Rectangle

open Intervals
local infixl:65 " +~ " => plus
local infixl:65 " -~ " => sub
local infixl:70 " *~ " => times
local infixl:70 " /~ " => quot

abbrev M : Rat := 9/2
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

def tailSq (a l : Rat) (small : Bool := false) : Box :=
  clippedSq (1/4) M (if small then 1/12 else 9/100) (if small then 1/4 else 43/200)
    (if small then 1/6 else 157/1000) a l false small

structure Row where
  first : Rat
  cut : Rat
  scale : Rat
  next : Rat
  slots : Nat
  headCap : Rat
  tailCap : Rat

inductive Case where
  | tenth | fifth | threeTenths | twoFifths | threeFifths
  deriving DecidableEq, Repr

def row : Case → Row
  | .tenth => ⟨1/10,17/10,0,17/10,1,638/1000,324/1000⟩
  | .fifth => ⟨1/5,79/50,0,79/50,1,407/1000,429/1000⟩
  | .threeTenths => ⟨3/10,77/50,9/10,129/100,1,295/1000,464/1000⟩
  | .twoFifths => ⟨2/5,31/20,23/25,23/25,2,392/1000,442/1000⟩
  | .threeFifths => ⟨3/5,39/25,24/25,351/500,2,281/1000,414/1000⟩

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

def head (r : Row) := headAt (1/4) M r

def check (k : Case) : Bool :=
  let r := row k
  let h := head r
  let t := tailSq r.first r.cut
  h.ok && t.ok && decide (h.hi ≤ r.headCap ∧ 0 ≤ t.lo ∧ t.hi ≤ r.tailCap^2 ∧
    0 < r.tailCap ∧ r.headCap+r.tailCap < 97/100)

set_option maxRecDepth 16384
set_option maxHeartbeats 4000000

theorem all_rectangle_rows (k : Case) : check k = true := by
  cases k <;> decide +kernel

def roof : Case → Option Rat
  | .tenth => some (1/5)
  | .fifth => some (3/10)
  | .threeTenths => some (2/5)
  | .twoFifths => some (3/5)
  | .threeFifths => none

theorem rows_cover {v : Rat} (h : 1/10 ≤ v) :
    ∃ c, (row c).first ≤ v ∧ (roof c).all (fun b => decide (v ≤ b)) = true := by
  by_cases a : v ≤ 1/5
  · exact ⟨.tenth,h,by simpa [roof] using a⟩
  by_cases b : v ≤ 3/10
  · exact ⟨.fifth,by change 1/5 ≤ v; grind only,by simpa [roof] using b⟩
  by_cases d : v ≤ 2/5
  · exact ⟨.threeTenths,by change 3/10 ≤ v; grind only,by simpa [roof] using d⟩
  by_cases e : v ≤ 3/5
  · exact ⟨.twoFifths,by change 2/5 ≤ v; grind only,by simpa [roof] using e⟩
  exact ⟨.threeFifths,by change 3/5 ≤ v; grind only,rfl⟩

theorem fifth_slot_cutoff :
    (decay (85/54)).ok = true ∧ (1/5 : Rat) < (decay (85/54)).lo ∧
    (27/25 : Rat)*(85/54) = 17/10 := by decide +kernel

theorem small_first_arithmetic :
    (tailSq 0 1 true).ok = true ∧ (tailSq 0 1 true).hi < 18^2 ∧
    (27/25 : Rat)*(M-7/3) > 2 ∧ 1 < (27/25 : Rat)*2 ∧
    (decay (M/10)).ok = true ∧ (decay (M/10)).hi + 18/100 ≤ 1-1/20 := by
  decide +kernel

/- A finite upper sum for the clipped tail, the density surplus and the first
one or two slots. The field can also be the reals in a consumer of the package. -/
section
open Lean.Grind
variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F]
    [Std.IsLinearOrder F] [OrderedRing F]

private def sum {ι : Type} (z : List ι) (w : ι → F) := (z.map w).sum

theorem clipped_sum {ι : Type} (z : List ι) (w clip moment fee : ι → F) (r : F)
    (bound : ∀ i ∈ z, w i - clip i ≤ r*moment i+fee i) :
    sum z w ≤ sum z clip + r*sum z moment + sum z fee := by
  induction z with
  | nil => simp [sum]; grind only
  | cons a z ih =>
    have h := ih fun b hb => bound b (by simp [hb])
    have a1 := bound a (by simp)
    simp only [sum,List.map_cons,List.sum_cons] at h ⊢
    grind only
end

/-- The interval and square tests imply a strict margin for any attained
nonnegative clipped tail and any head bounded by the calculated envelope. -/
theorem certificate_margin (k : Case) {t h : Rat} (ht : t^2 ≤ (tailSq (row k).first (row k).cut).hi)
    (hh : h ≤ (head (row k)).hi) : h+t < 97/100 := by
  have all := all_rectangle_rows k
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at all
  obtain ⟨_,cap,_,tail,tpos,gap⟩ := all
  apply Classical.byContradiction
  intro hn
  have high : (row k).tailCap < t := by grind only
  have := Rat.mul_pos (a := t-(row k).tailCap) (b := t+(row k).tailCap)
    (by grind only) (by grind only)
  grind only

/-- The exponential lies below its chord between 0 and 1/10. Together
with the repelled tail and the computed endpoint this gives a linear gap. -/
theorem small_first_margin {l h t : Rat} (lo : 0 ≤ l) (hi : l ≤ 1/10)
    (chord : h ≤ 1-10*l+10*l*(decay (M/10)).hi) (tail : t ≤ 18*l^2) :
    h+t ≤ 1-l/2 := by
  have endpoint := small_first_arithmetic.2.2.2.2.2
  have p := Rat.mul_le_mul_of_nonneg_left endpoint (show 0 ≤ 10*l by grind only)
  have q := Rat.mul_nonneg lo (show 0 ≤ 1/10-l by grind only)
  grind only

/-- Rational fixed-rectangle transfer. For each possible first zero the
analytic head and tail estimates yield a height-independent positive gap. -/
theorem fixed_rectangle_margin {lower first h t : Rat} (floor : 0 ≤ lower ∧ lower ≤ first)
    (small : first ≤ 1/10 →
      h ≤ 1-10*first+10*first*(decay (M/10)).hi ∧ t ≤ 18*first^2)
    (large : ∀ k, (row k).first ≤ first → (roof k).all (fun b => decide (first ≤ b)) = true →
      t^2 ≤ (tailSq (row k).first (row k).cut).hi ∧ h ≤ (head (row k)).hi) :
    h+t ≤ 1-min (lower/2) (3/100) := by
  by_cases hl : first ≤ 1/10
  · obtain ⟨a,b⟩ := small hl
    have p := small_first_margin (Std.le_trans floor.1 floor.2) hl a b
    have q := Std.min_le_left (a := lower/2) (b := (3/100 : Rat))
    grind only
  · obtain ⟨k,l,u⟩ := rows_cover (v := first) (by grind only)
    obtain ⟨a,b⟩ := large k l u
    have p := certificate_margin k a b
    have q := Std.min_le_right (a := lower/2) (b := (3/100 : Rat))
    grind only

end SubFourFifthsEffective1Plus1.Rectangle
