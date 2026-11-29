import BuchstabCenteredShort1Plus1.Grid
import Init.Grind.Ordered.Field

namespace BuchstabCenteredShort1Plus1.Grid

def Contains (b : Box) (v : Rat) := (b.lo : Rat) ≤ v ∧ v ≤ (b.hi : Rat)

def InBoxes : List Box → List Rat → Prop
  | [], [] => True
  | b::bs, v::vs => Contains b v ∧ InBoxes bs vs
  | _, _ => False

def subValue : List Rat → Nat → Rat
  | [], _ => 0
  | h::t, m => if m%2 == 1 then h+subValue t (m/2) else subValue t (m/2)

/-- Coordinates of actual factor groups, with the last factor obtained by subtraction. -/
def groupValue (bs : List Box) (vs : List Rat) (m : Nat) :=
  let size := 2^bs.length
  if m < size then subValue vs m else (scale : Rat) - subValue vs (2*size-1-m)

def mixedAt (m n l : Rat) : Prop :=
  13*60000 < 30*n ∨ (13*60000 < 45*n ∧
    (15*(4*m+n) < 34*60000 ∨ 25*m < 12*60000 ∨ 5*(12*m+n+4*l) < 34*60000))

def jointAt (f m n l : Rat) : Prop :=
  (13*60000 < 30*f ∧ 30*f < 17*60000) ∧
  ((15*m < 2*60000+15*n ∧ 15*n < 2*60000+15*m ∧ 33*l < 7*60000) ∨
  ((13*60000 < 30*m ∨ 13*60000 < 30*n ∨ 35*l < 9*60000) ∧
  mixedAt m n l ∧ mixedAt n m l))

private theorem mixed_inside {m n l : Box} {x y z' : Rat}
    (hx : Contains m x) (hy : Contains n y) (hz : Contains l z') (h : mixed m n l = true) :
    mixedAt x y z' := by
  simp [mixed, scale] at h
  simp only [decide_eq_true_eq, ← Rat.natCast_lt_natCast, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at h
  unfold Contains at hx hy hz
  unfold mixedAt
  grind

theorem joint_inside {f m n l : Box} {v x y z' : Rat}
    (hv : Contains f v) (hx : Contains m x) (hy : Contains n y) (hz : Contains l z')
    (h : tests f m n l = true) : jointAt v x y z' := by
  simp [tests, scale, Bool.and_eq_true, Bool.or_eq_true] at h
  simp only [decide_eq_true_eq, ← Rat.natCast_lt_natCast, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at h
  unfold jointAt
  have hm := mixed_inside hx hy hz
  have hn := mixed_inside hy hx hz
  unfold Contains at hv hx hy hz
  grind


private theorem partial_inside {bs : List Box} {vs : List Rat} (h : InBoxes bs vs) (m : Nat) :
    Contains (partialBox bs m) (subValue vs m) := by
  induction bs generalizing vs m with
  | nil => cases vs <;> simp_all [InBoxes, partialBox, subValue, Contains]
  | cons b bs ih =>
    cases vs with
    | nil => exact False.elim h
    | cons v vs =>
      obtain ⟨head,tail⟩ := h
      have lower := ih tail (m/2)
      simp only [partialBox, subValue]
      split
      · simp only [Contains, Rat.natCast_add] at head lower ⊢
        grind
      · exact lower

private theorem cast_sub (a b : Nat) (h : b ≤ a) :
    ((a-b : Nat) : Rat) = (a : Rat)-(b : Rat) := by
  have eq := congrArg (fun j : Nat => (j : Rat)) (Nat.sub_add_cancel h)
  simp only [Rat.natCast_add] at eq
  grind

theorem group_inside {bs : List Box} {vs : List Rat} (h : InBoxes bs vs)
    (total : ∀ m, subValue vs m ≤ (scale : Rat)) (m : Nat) :
    Contains (groupBox bs m) (groupValue bs vs m) := by
  by_cases small : m < 2^bs.length
  · simpa only [groupBox, groupValue, small, ↓reduceIte] using partial_inside h m
  · let mask := 2*2^bs.length-1-m
    let box := partialBox bs mask
    let value := subValue vs mask
    have hv : Contains box value := partial_inside h _
    have ht : value ≤ (scale : Rat) := total mask
    have low : box.lo ≤ scale := Rat.natCast_le_natCast.mp (Rat.le_trans hv.1 ht)
    simp only [groupBox, groupValue, small, ↓reduceIte]
    change ((scale-box.hi : Nat) : Rat) ≤ (scale : Rat)-value ∧
      (scale : Rat)-value ≤ ((scale-box.lo : Nat) : Rat)
    rw [cast_sub _ _ low]
    unfold Contains at hv
    by_cases ok : box.hi ≤ scale
    · rw [cast_sub _ _ ok]; grind
    · rw [Nat.sub_eq_zero_of_le (by omega : scale ≤ box.hi)]
      grind

theorem witness_inside {bs : List Box} {vs : List Rat} {code : Nat} (h : InBoxes bs vs)
    (total : ∀ m, subValue vs m ≤ (scale : Rat)) (valid : witness bs code = true) :
    jointAt (groupValue bs vs (code%16)) (groupValue bs vs (code/16%16))
      (groupValue bs vs (code/256))
      (groupValue bs vs (2^(bs.length+1)-1-code/16%16-code/256)) := by
  apply joint_inside (group_inside h total _) (group_inside h total _)
    (group_inside h total _) (group_inside h total _)
  simp only [witness, Bool.and_eq_true] at valid
  exact valid.1.2

theorem base_cutoff_slack :
    (799/6000 : Rat) < 2*(11333/20000)-1 ∧
    (799/6000 : Rat) < 4*(11333/20000)-2 ∧
    (799/6000 : Rat) < (20*(11333/20000)-9)/11 ∧
    (799/6000 : Rat) < (72*(11333/20000)-37)/11 ∧
    (17/30 : Rat) - 11333/20000 = 1/60000 := by decide +kernel

/-- Lengths and the window exponent are in units 1/60000. -/
def mixedFor (s m n l : Rat) : Prop :=
  60000-s < n ∨ (2*(60000-s) < 3*n ∧
    (4*m+n < 4*s ∨ 5*m < 6*s-60000 ∨ 12*m+n+4*l < 12*s))

def jointFor (s f m n l : Rat) : Prop :=
  (60000-s < f ∧ f < s) ∧
  ((m < n+2*s-60000 ∧ n < m+2*s-60000 ∧ l < 4*s-120000 ∧
    11*l < 20*s-540000 ∧ 11*l < 72*s-2220000) ∨
  ((60000-s < m ∨ 60000-s < n ∨ (11*60000 < 20*s ∧ 7*l < 12*s-300000)) ∧
    mixedFor s m n l ∧ mixedFor s n m l))

private theorem boundary_mixed_inside {m n l : Box} {s x y z' : Rat}
    (hs : 33999 < s) (hx : Contains m x) (hy : Contains n y) (hz : Contains l z')
    (valid : boundaryMixed m n l = true) : mixedFor s x y z' := by
  simp [boundaryMixed, scale] at valid
  simp only [decide_eq_true_eq, ← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_add,
    Rat.natCast_ofNat] at valid
  unfold Contains at hx hy hz
  unfold mixedFor
  grind

private theorem boundary_inside {f m n l : Box} {s v x y z' : Rat}
    (hs : 33999 < s) (hv : Contains f v) (hx : Contains m x) (hy : Contains n y)
    (hz : Contains l z') (valid : boundaryTests f m n l = true) : jointFor s v x y z' := by
  simp [boundaryTests, scale, Bool.and_eq_true, Bool.or_eq_true] at valid
  simp only [decide_eq_true_eq, ← Rat.natCast_le_natCast, Rat.natCast_mul, Rat.natCast_add,
    Rat.natCast_ofNat] at valid
  have one := boundary_mixed_inside hs hx hy hz
  have two := boundary_mixed_inside hs hy hx hz
  unfold Contains at hv hx hy hz
  unfold jointFor
  grind

/-- Any rational exponent strictly above 11333/20000 has strict margins on every
closed box carrying a record in the checked tree. -/
theorem witness_inside_above {bs : List Box} {vs : List Rat} {code : Nat} {θ : Rat}
    (hθ : (11333/20000 : Rat) < θ) (h : InBoxes bs vs)
    (total : ∀ m, subValue vs m ≤ (scale : Rat)) (valid : witness bs code = true) :
    jointFor (60000*θ) (groupValue bs vs (code%16)) (groupValue bs vs (code/16%16))
      (groupValue bs vs (code/256))
      (groupValue bs vs (2^(bs.length+1)-1-code/16%16-code/256)) := by
  apply boundary_inside (by grind) (group_inside h total _) (group_inside h total _)
    (group_inside h total _) (group_inside h total _)
  simp only [witness, Bool.and_eq_true] at valid
  exact valid.2

/-- Lower corner of the extremal box, in the order far, M, N, R of code 391. -/
theorem limiting_corner :
    ¬jointFor 33999 33570 26430 17334 16236 ∧
      jointFor 34000 33570 26430 17334 16236 := by
  unfold jointFor mixedFor
  decide +kernel

end BuchstabCenteredShort1Plus1.Grid
