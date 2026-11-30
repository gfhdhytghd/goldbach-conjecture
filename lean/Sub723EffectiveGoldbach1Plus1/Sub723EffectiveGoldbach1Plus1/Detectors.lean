import Sub723EffectiveGoldbach1Plus1.Intervals

namespace Sub723EffectiveGoldbach1Plus1.Detectors
open Intervals
local infixl:65 " +~ " => plus
local infixl:65 " -~ " => sub
local infixl:70 " *~ " => times
local infixl:70 " /~ " => quot
abbrev M : Rat := 87/25
abbrev eps : Rat := 1/1000000
abbrev milli (n : Nat) : Rat := (n : Rat)/1000

structure Params where
  x : Nat
  y : Nat
  z : Nat

def weight (t l a : Rat) : Box :=
  let u := decay (2*(l+a)*t)
  let v := decay (l*t)
  (point 1 -~ u) /~ point (6*(l+a)) +~
    (point 1 -~ v) /~ point (l*(l+a)) +~
    (u -~ v) /~ point ((l+a)*(l+2*a))

def clippedSq (a l : Rat) (p : Params) (group : Bool) (bare := false) : Box :=
  let x := milli p.x
  let y := milli p.y
  let z := milli p.z
  let k := 2*((if group then 1/3 else 2/3)+3*x+y+z)
  let c := (1+eps)*(1/2+(1/3+x)/y)/(x*z)
  let v := weight (1/3+x+y) l a *~ weight z l a *~ point (c*c)
  let e := decay ((M-k)*l)
  let out := if bare then v else v *~ e *~ e
  { out with ok := out.ok && decide (0<x ∧ 0<y ∧ 0<z ∧ 0<l ∧ k<M) }

/-- The square of the returned rational is checked against the enclosure. -/
def upperRoot (b : Box) : Box :=
  let n := ((b.hi*grid^2).ceil.toNat.sqrt+1 : Nat)
  let v := (n : Rat)/grid
  ⟨v,v,b.ok && decide (0 ≤ b.lo ∧ 0 ≤ v ∧ b.hi ≤ v^2)⟩

def clip (a l : Rat) (p : Params) (group : Bool) := upperRoot (clippedSq a l p group)

inductive Count where
  | slots
  | pintz (scale : Nat)
  | exponential (p : Params)

structure Spec where
  physical : Nat
  base : Nat
  cut : Nat
  threshold : Nat
  slots : Nat
  firstHi : Nat

/-- A count split n=0 is used only for the zero or elementary clipped head. -/
structure Head where
  scale : Nat
  count : Nat

structure Tail where
  layers : List (Nat × Count)
  terminal : Params

structure Global where
  head : Head
  tail : Tail
  uncut : Params

structure Profile where
  spec : Spec
  head : Head
  tail : Tail
  globalData : Option Global

def normalized (a x v : Rat) := transform ((v-a)/x) /~ transform (-a/x)
def xi (a x : Rat) := point (16*x/90) /~ transform (-a/x)

def cap (s : Spec) (b : Rat) (method : Count) (group : Bool) : Box := Id.run do
  let a := milli (if group then s.physical else s.base)
  match method with
  | .slots => return ⟨s.slots,s.slots,decide (b ≤ milli s.threshold)⟩
  | .exponential p =>
    let bound := clip (milli s.physical) b p false /~ decay (M*b)
    return ⟨bound.hi.floor,bound.hi.floor,bound.ok && !group⟩
  | .pintz i =>
    let x := milli i
    let z := xi a x
    let d := normalized a x b -~ z
    let w := if group then point 0 else z
    let n := ((1-w.lo)/(d.lo^2-w.hi-eps)).floor
    return ⟨n,n,d.ok && w.ok && decide (0<x ∧ 4*a/5 ≤ x ∧
      eps < d.lo ∧ w.hi < (d.lo-eps)^2 ∧ w.hi+eps < d.lo^2 ∧ 0 ≤ n)⟩

def tailFrom (s : Spec) (group : Bool) (p : Params) (prev : Rat) : List (Nat × Count) → Box
  | [] => clip (milli s.physical) prev p group
  | (v,method)::xs =>
    let b := milli v
    let step := cap s b method group *~ (decay (M*prev) -~ decay (M*b))
    let out := step +~ tailFrom s group p b xs
    { out with ok := out.ok && decide (prev<b) }

def tailValue (s : Spec) (t : Tail) (group : Bool) :=
  tailFrom s group t.terminal (milli s.cut) t.layers

def smaller (p q : Box) : Box := ⟨min p.lo q.lo,min p.hi q.hi,p.ok && q.ok⟩

def headValue (s : Spec) (h : Head) (group : Bool) : Box := Id.run do
  let a := milli s.physical
  let base := if group then a else milli s.base
  let l := milli s.cut
  let z := milli s.threshold
  let x := milli h.scale
  let n : Rat := h.count
  let m : Rat := s.slots
  let u := fun v => decay (M*v) -~ decay (M*l)
  if a == l then return point 0
  if h.scale == 0 then
    let r := point n *~ u a
    return {r with ok := r.ok && decide (l ≤ z ∧ h.count = s.slots ∧ a ≤ l)}
  let T := normalized base x
  let y := xi base x
  let D := T l -~ y
  let w := if group then point 0 else y
  let slope := u z /~ (T z -~ T l)
  let f := u a -~ slope *~ (T a -~ T l)
  let paid := if group || s.firstHi == 0 then point 0 else T (milli s.firstHi) -~ T l
  let v := (point 1 -~ w -~ point n *~ (D *~ D -~ w -~ point eps)) /~ (point 2 *~ D) -~ paid
  let rad := D.lo^2-w.hi-eps
  let root := milli ((rad*1000000).floor.toNat.sqrt)
  let sq := (point 1 -~ w) /~ (point 2 *~ (D +~ point root)) -~ paid
  let bound := slope *~ point (min v.hi sq.hi) +~ point (m*(max 0 f.hi))
  let few := point (min (n-1) m) *~ u a +~ point (max 0 (n-1-m)) *~ u z
  let res := max bound.hi few.hi
  return ⟨res,res,v.ok && sq.ok && f.ok && bound.ok && few.ok && decide
    (0 < x ∧ 2/x < M ∧ 4*base/5 ≤ x ∧ base ≤ a ∧ a ≤ z ∧ z < l ∧
      1 ≤ n ∧ eps < D.lo ∧ w.hi < (D.lo-eps)^2 ∧ 0 ≤ root ∧ root^2 ≤ rad ∧
      w.hi+eps < D.lo^2 ∧ 0 ≤ slope.lo ∧ 0 ≤ res)⟩

/-- The four upper bounds are integer trillionths; all functions above are recomputed. -/
structure Caps where
  head : Nat
  tail : Nat
  wholeHead : Nat
  wholeTail : Nat

abbrev capValue (n : Nat) : Rat := (n : Rat)/1000000000000
def fits (b : Box) (n : Nat) := b.ok && decide (0 ≤ b.hi ∧ b.hi ≤ capValue n)

def checks (p : Profile) (c : Caps) : Bool :=
  fits (headValue p.spec p.head true) c.head &&
    fits (tailValue p.spec p.tail true) c.tail &&
    match p.globalData with
    | none => true
    | some k =>
      fits (headValue p.spec k.head false) c.wholeHead &&
      fits (smaller (tailValue p.spec k.tail false)
        (clip (milli p.spec.physical) (milli p.spec.cut) k.uncut false)) c.wholeTail

/-- Retaining the square in Pintz (8.2) bounds the excess for arbitrary weighted count n. -/
theorem excess_square {n d e w A root : Rat} (hn : 0 ≤ n) (he : 0 ≤ e)
    (hr : root^2 ≤ d^2-w) (h : (n*d+e)^2 ≤ A*n+w*n^2) (hA : 0 ≤ A) :
    2*(d+root)*e ≤ A := by
  by_cases nz : n=0
  · subst n
    have sq := Lean.Grind.OrderedRing.sq_nonneg (a := e)
    have zero : e = 0 := by
      by_cases pos : 0 < e
      · have := Rat.mul_pos pos pos; grind only
      · grind only
    grind only
  have m := Rat.mul_nonneg (a := d^2-w-root^2) (b := n^2)
    (by grind only) (Lean.Grind.OrderedRing.sq_nonneg (a := n))
  have sq := Lean.Grind.OrderedRing.sq_nonneg (a := n*root-e)
  apply Rat.le_of_mul_le_mul_right _ (show 0 < n by grind only)
  grind only

end Sub723EffectiveGoldbach1Plus1.Detectors
