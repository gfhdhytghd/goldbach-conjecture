import Sub723EffectiveGoldbach1Plus1.Bands
import Sub723EffectiveGoldbach1Plus1.PrimePairs

namespace Sub723EffectiveGoldbach1Plus1.Rectangle
open Detectors

def energy (c : Caps) : Rat :=
  capValue c.wholeHead * min (capValue c.head) (capValue c.wholeHead) +
    capValue c.tail*(2*capValue c.wholeHead+capValue c.wholeTail)

def single (i : Idx) := capValue (cap i).head + capValue (cap i).tail

def planBound : Plan → Rat
  | .all i => energy (cap i)
  | .split high one many => energy (cap high) +
    max (((profile many).spec.slots : Rat)*(single one)^2) ((single many)^2)

def known (lo hi t n : Nat) : Bool := decide (t ≤ lo ∨
  1 ≤ n ∧ 0 < hi ∧ (hi ≤ 100 ∧ t ≤ 3080 ∨ hi ≤ 300 ∧ t ≤ 1580 ∨
    hi ≤ 400 ∧ t ≤ 1290 ∨ hi ≤ 440 ∧ t ≤ 1180) ∨
  2 ≤ n ∧ (t ≤ 702 ∨ 0 < hi ∧ (hi ≤ 600 ∧ t ≤ 920 ∨
    hi ≤ 640 ∧ t ≤ 850 ∨ hi ≤ 680 ∧ t ≤ 740)))

def compatible (r : Row) : Bool := match r.plan with
  | .all i =>
    let s := (profile i).spec
    (profile i).globalData.isSome && known r.lo r.hi s.threshold s.slots &&
      decide (s.physical=r.lo ∧ s.base=r.lo ∧ s.firstHi=0)
  | .split high one many =>
    let h := (profile high).spec
    let o := (profile one).spec
    let m := (profile many).spec
    (profile high).globalData.isSome && known r.lo r.hi h.physical m.slots &&
      decide (r.lo<r.hi ∧ r.hi<h.physical ∧ h.base=r.lo ∧ h.firstHi=r.hi ∧
        h.slots=0 ∧ h.threshold=h.physical ∧ o.physical=r.lo ∧ o.base=r.lo ∧
        m.physical=r.lo ∧ m.base=r.lo ∧ o.firstHi=0 ∧ m.firstHi=0 ∧
        o.threshold=h.physical ∧ m.threshold=h.physical ∧ o.slots=1 ∧
        (m.slots=1 ∨ m.slots=2))

/-- The printed row ceilings are independently checked after all component rounding. -/
def rowMillionths : Band → Nat
  | .r0 => 950848
  | .r1 => 857213
  | .r2 => 721120
  | .r3 => 942975
  | .r4 => 770548
  | .r5 => 639307
  | .r6 => 544335
  | .r7 => 653991
  | .r8 => 966282
  | .r9 => 802972
  | .r10 => 961816
  | .r11 => 987025
  | .r12 => 948247
  | .r13 => 860157
  | .r14 => 835971
  | .r15 => 825069
  | .r16 => 859507
  | .r17 => 781420

theorem eighteen_rows (b : Band) : compatible (row b) = true ∧
    planBound (row b).plan ≤ (rowMillionths b : Rat)/1000000 ∧
    rowMillionths b ≤ 987025 := by
  cases b <;> decide +kernel

def mass (p : Rat) (xs : List Rat) := (xs.map (fun w => min p w)).sum
def countAbove (v : Rat) (xs : List Rat) := xs.countP (fun w => decide (v<w))

private theorem slot_layer {l u x : Rat} (lu : l≤u) :
    min u x ≤ min l x + (if l<x then u-l else 0) := by
  simp only [Rat.min_def]
  split <;> split <;> split <;> grind only

/-- A change of cutoff only charges slots strictly above the lower weight. -/
theorem layer_bound (xs : List Rat) {l u : Rat} (lu : l ≤ u) :
    mass u xs ≤ mass l xs+(countAbove l xs : Rat)*(u-l) := by
  induction xs with
  | nil => simp [mass,countAbove]; grind only
  | cons x xs ih =>
    have h := slot_layer (x := x) lu
    change min u x + mass u xs ≤ min l x + mass l xs + (countAbove l (x::xs) : Rat)*(u-l)
    by_cases hx : l<x <;> simp [countAbove,hx,Rat.natCast_add] at h ih ⊢ <;> grind only

def legal (xs : List Rat) (u : Rat) : List (Rat × Nat) → Prop
  | [] => True
  | (v,n)::rest => v≤u ∧ countAbove v xs≤n ∧ legal xs v rest

def telescoped (xs : List Rat) (u : Rat) : List (Rat × Nat) → Rat
  | [] => mass u xs
  | (v,n)::rest => (n : Rat)*(u-v)+telescoped xs v rest

theorem staircase_bound (xs : List Rat) (u : Rat) (steps : List (Rat × Nat))
    (valid : legal xs u steps) : mass u xs ≤ telescoped xs u steps := by
  induction steps generalizing u with
  | nil => exact Std.le_refl _
  | cons step rest ih =>
    obtain ⟨v,n⟩ := step
    obtain ⟨order,cap,ok⟩ := valid
    have next := ih v ok
    have charge := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr cap)
      (show 0 ≤ u-v by grind only)
    have this := layer_bound xs order
    simp only [telescoped]; grind only

def headSum (xs : List (Rat × Rat)) := (xs.map Prod.fst).sum
def tailSum (xs : List (Rat × Rat)) := (xs.map Prod.snd).sum
def squares (xs : List (Rat × Rat)) := (xs.map (fun (h,t) => (h+t)^2)).sum

theorem sum_dom (xs : List (Rat × Rat)) (pos : ∀ p ∈ xs, 0 ≤ p.1) :
    0 ≤ headSum xs ∧ ∀ p ∈ xs, p.1 ≤ headSum xs := by
  induction xs with
  | nil => simp [headSum]
  | cons x xs ih =>
    have hx := pos x (by simp)
    obtain ⟨hn,ht⟩ := ih (fun y hy => pos y (by simp [hy]))
    simp only [headSum,List.map_cons,List.sum_cons,List.mem_cons] at *
    refine ⟨by grind only,?_⟩
    rintro y (rfl|hy)
    · grind only
    · have h := ht y hy; grind only

theorem majorize (xs : List (Rat × Rat)) {H T : Rat}
    (caps : ∀ p ∈ xs, 0 ≤ p.1 ∧ p.1 ≤ H ∧ 0 ≤ p.2 ∧ p.2 ≤ T) :
    squares xs ≤ H*headSum xs+T*(2*headSum xs+tailSum xs) := by
  induction xs with
  | nil => simp [squares,headSum,tailSum]; grind only
  | cons x xs ih =>
    obtain ⟨hp,hc,tp,tc⟩ := caps x (by simp)
    have tail := ih (fun p h => caps p (by simp [h]))
    have h₁ := Rat.mul_nonneg hp (show 0≤H-x.1 by grind only)
    have h₂ := Rat.mul_nonneg hp (show 0≤T-x.2 by grind only)
    have h₃ := Rat.mul_nonneg tp (show 0≤T-x.2 by grind only)
    simp only [squares,headSum,tailSum,List.map_cons,List.sum_cons] at *
    grind only

structure Family (i : Idx) where
  parts : List (Rat × Rat)
  each : ∀ p ∈ parts, 0 ≤ p.1 ∧ p.1 ≤ capValue (cap i).head ∧ 0 ≤ p.2 ∧ p.2 ≤ capValue (cap i).tail
  wholeHead : headSum parts ≤ capValue (cap i).wholeHead
  wholeTail : tailSum parts ≤ capValue (cap i).wholeTail

theorem Family.bound {i : Idx} (v : Family i) : squares v.parts ≤ energy (cap i) := by
  let c := cap i
  let mh := min (capValue c.head) (capValue c.wholeHead)
  obtain ⟨_,indiv⟩ := sum_dom v.parts (fun p hp => (v.each p hp).1)
  have h := majorize v.parts (H := mh) (T := capValue c.tail) (by
    intro p hp
    obtain ⟨ha,hb,ta,tb⟩ := v.each p hp
    exact ⟨ha,Std.le_min_iff.mpr ⟨hb,Std.le_trans (indiv p hp) v.wholeHead⟩,ta,tb⟩)
  have positive (n : Nat) : (0 : Rat) ≤ capValue n := by
    have p := Rat.natCast_le_natCast.mpr (Nat.zero_le n)
    unfold capValue; grind only
  have hp : 0≤mh := Std.le_min_iff.mpr ⟨positive _,positive _⟩
  have a := Rat.mul_le_mul_of_nonneg_left v.wholeHead hp
  have b := Rat.mul_le_mul_of_nonneg_left (show 2*headSum v.parts+tailSum v.parts ≤
    2*capValue c.wholeHead+capValue c.wholeTail by have := v.wholeHead; have := v.wholeTail; dsimp [c] at *; grind only)
    (positive c.tail)
  unfold energy; dsimp [c,mh] at *; grind only

/-- A row with two low slots distinguishes one occupied coset from two. -/
inductive Evidence : Plan → Rat → Prop
  | all (i) (v : Family i) : Evidence (.all i) (squares v.parts)
  | one (i j k) (v : Family i) {x : Rat} (p : 0≤x) (h : x≤single k) :
      Evidence (.split i j k) (squares v.parts+x^2)
  | two (i j k) (v : Family i) {x y : Rat} (n : (profile k).spec.slots=2)
      (p : 0≤x) (q : 0≤y) (h : x≤single j) (t : y≤single j) :
      Evidence (.split i j k) (squares v.parts+x^2+y^2)

theorem row_ceiling (b : Band) {v : Rat} (h : Evidence (row b).plan v) :
    v ≤ (rowMillionths b : Rat)/1000000 := by
  have transfer {pl : Plan} {w : Rat} (e : Evidence pl w) : w ≤ planBound pl := by
    cases e with
    | all _ f => exact f.bound
    | one i j k f pos he =>
      have s := sq_mono pos he
      have m := Std.right_le_max (a := (((profile k).spec.slots : Nat) : Rat)*(single j)^2) (b := (single k)^2)
      have high := f.bound
      simp only [planBound]; grind only
    | two i j k f n px py hx hy =>
      have a := sq_mono px hx
      have z := sq_mono py hy
      have m := Std.left_le_max (a := (((profile k).spec.slots : Nat) : Rat)*(single j)^2) (b := (single k)^2)
      have high := f.bound
      simp only [planBound,n] at *; grind only
  exact Std.le_trans (transfer h) (eighteen_rows b).2.1

theorem row_rectangle (b : Band) {v : Rat} (h : Evidence (row b).plan v) : v < 199/200 := by
  have upper := row_ceiling b h
  have cap := Rat.natCast_le_natCast.mpr (eighteen_rows b).2.2
  grind only

theorem small_constants :
    let q := clippedSq 0 (39/10) ⟨35,85,50⟩ false true
    let k : Rat := 2*(2/3+3*(35/1000)+85/1000+50/1000)
    q.ok ∧ q.hi < 110^2 ∧ 1 < (27/25)*(M-k) ∧ 2 < (27/25)*(M-k+2/3) ∧
    (Intervals.decay ((39/10)/(27/25))).ok ∧ 1/100 < (Intervals.decay ((39/10)/(27/25))).lo ∧
    (Intervals.decay (2*M/100)).ok ∧
    (Intervals.decay (2*M/100)).hi+220/100^2+12100/100^3 < 1-1/100 := by decide +kernel

theorem small_chord {x v : Rat} (xp : 0 ≤ x)
    (chord : v ≤ 1+100*x*((Intervals.decay (2*M/100)).hi+220/100^2+12100/100^3-1)) :
    v ≤ 1-x := by
  have endpt := small_constants.2.2.2.2.2.2.2
  have m := Rat.mul_le_mul_of_nonneg_left (Std.le_of_lt endpt) xp
  grind only

theorem all_first_defects {x d v : Rat} (floor : 0<d ∧ d≤x)
    (small : x≤1/100 → v ≤ 1+100*x*((Intervals.decay (2*M/100)).hi+220/100^2+12100/100^3-1))
    (large : ∀ b, active b x → Evidence (row b).plan v) : v ≤ 1-min d (1/200) := by
  by_cases h : x≤1/100
  · have vbound := small_chord (by grind only : 0≤x) (small h)
    have dmin := Std.min_le_left (a := d) (b := (1/200 : Rat)); grind only
  · obtain ⟨b,ok⟩ := coverage (by grind only : 1/100≤x)
    have vbound := row_rectangle b (large b ok)
    have dmin := Std.min_le_right (a := d) (b := (1/200 : Rat)); grind only

end Sub723EffectiveGoldbach1Plus1.Rectangle
