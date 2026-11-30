import DeepBuchstabMinorant1Plus1.Grid
import Init.Grind.Ordered.Field

namespace DeepBuchstabMinorant1Plus1.Grid
set_option maxRecDepth 10000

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

theorem partial_inside {bs : List Box} {vs : List Rat} (h : InBoxes bs vs) (m : Nat) :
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

def mixedFor (s m n l : Rat) : Prop :=
  60000-s < n ∨ (2*(60000-s) < 3*n ∧
    (4*m+n < 4*s ∨ 5*m < 6*s-60000 ∨ 12*m+n+4*l < 12*s))

def jointFor (s f m n l : Rat) : Prop :=
  (60000-s < f ∧ f < s) ∧
  ((m < n+2*s-60000 ∧ n < m+2*s-60000 ∧ l < 4*s-120000 ∧
    11*l < 20*s-540000 ∧ 11*l < 72*s-2220000) ∨
  ((60000-s < m ∨ 60000-s < n ∨ (11*60000 < 20*s ∧ 7*l < 12*s-300000)) ∧
    mixedFor s m n l ∧ mixedFor s n m l))

def baseExponent : Rat := (window : Rat)/60000

theorem base_cutoff_slack :
    (z : Rat)/60000 < 2*baseExponent-1 ∧
    (z : Rat)/60000 < 4*baseExponent-2 ∧
    (z : Rat)/60000 < (20*baseExponent-9)/11 ∧
    (z : Rat)/60000 < (72*baseExponent-37)/11 ∧
    5/9 < baseExponent ∧ baseExponent < 9/16 := by decide +kernel

private theorem mixed_inside {m n l : Box} {s x y r : Rat} (hs : (window : Rat) ≤ s)
    (hx : Contains m x) (hy : Contains n y) (hr : Contains l r)
    (h : mixed m n l = true) : mixedFor s x y r := by
  simp [mixed,tau,window,scale] at h
  simp only [← Rat.natCast_lt_natCast, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at h
  unfold Contains at hx hy hr
  unfold window at hs
  unfold mixedFor
  grind

theorem box_inside {f m n l : Box} {s v x y r : Rat} (hs : (window : Rat) ≤ s)
    (hv : Contains f v) (hx : Contains m x) (hy : Contains n y) (hr : Contains l r)
    (hf : balanced f = true) (hn : narrow m n l = true) : jointFor s v x y r := by
  have one := mixed_inside hs hx hy hr
  have two := mixed_inside hs hy hx hr
  simp [balanced,tau,window,scale] at hf
  simp [narrow,small,tau,window,scale] at hn
  simp only [← Rat.natCast_lt_natCast, Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] at hf hn
  unfold Contains at hv hx hy hr
  unfold window at hs
  unfold jointFor
  grind

theorem ordinary_inside {bs : List Box} {vs : List Rat} {radix code : Nat} {s : Rat}
    (hs : (window : Rat) ≤ s) (h : InBoxes bs vs) (total : ∀ m, subValue vs m ≤ (scale : Rat))
    (valid : ordinary bs radix code = true) :
    jointFor s (groupValue bs vs (code%radix)) (groupValue bs vs (code/radix%radix))
      (groupValue bs vs (code/(radix*radix)))
      (groupValue bs vs (2^(bs.length+1)-1-code/radix%radix-code/(radix*radix))) := by
  simp only [ordinary, Bool.and_eq_true] at valid
  exact box_inside hs (group_inside h total _) (group_inside h total _)
    (group_inside h total _) (group_inside h total _) valid.1.2 valid.2

def fourthMoment (s m n : Rat) : Prop :=
  6*max m (60000-s) + 3*max (2*n) (60000-s) + 4*(60000-s) < 6*60000

/-- Envelope transfer with both the window exponent and the factor lengths variable. -/
theorem jutila_inside {M N : Nat} {s m n : Rat} (hs : (window : Rat) ≤ s)
    (hm : m ≤ (M : Rat)) (hn : n ≤ (N : Rat)) (h : jutila M N = true) :
    fourthMoment s m n := by
  simp only [jutila, decide_eq_true_eq] at h
  have h1 := Nat.le_max_left M tau
  have h2 := Nat.le_max_right M tau
  have h3 := Nat.le_max_left (2*N) tau
  have h4 := Nat.le_max_right (2*N) tau
  simp only [← Rat.natCast_lt_natCast, ← Rat.natCast_le_natCast, Rat.natCast_mul,
    Rat.natCast_add, Rat.natCast_ofNat] at h h1 h2 h3 h4
  have scale_eq : (scale : Rat) = 60000 := by decide +kernel
  have eq : (tau : Rat) = 60000-(window : Rat) := by decide +kernel
  unfold fourthMoment
  rw [Rat.max_def, Rat.max_def]
  split <;> split <;> grind

/-- At a narrow crossing the old prefix lies below the threshold and the new
prime is no larger than the sift cutoff. The new prefix is in the BHP strip. -/
theorem steering_crossing {s r old step extra : Rat}
    (hp : 0 < extra) (width : step+extra < 2*s-60000)
    (before : 2*old < 2*(60000-s)+2*extra-r)
    (crossed : 2*(60000-s)+2*extra ≤ 2*(old+step)+r) :
    2*(60000-s) < 2*(old+step)+r ∧ 2*(old+step)+r < 2*s := by grind

/-- A long weighted prefix with a genuine free integer. The combined
weighted length exceeds the far Type I cutoff. -/
theorem free_example :
    (9/16 : Rat) < 9/20+3/20 ∧
    (1-9/16 : Rat) < 9/20 ∧ (9/20 : Rat) < 9/16 ∧
    fourthMoment (60000*(9/16)) (60000*(9/20)) (60000*(3/20)) := by unfold fourthMoment; decide +kernel

/-- Every signed correction is checked against the *actual* complementary
length. The distinguished prime is in the last argument of the narrow test. -/
theorem correction_inside {f : Box} {top j : Nat} {s F u : Rat}
    (hs : (window : Rat) ≤ s) (fb : balanced f = true)
    (ok : correction f top j = true) (hf : Contains f F)
    (hu : Contains ⟨j*top/4,ceilDiv ((j+1)*top) 4⟩ u) :
    jointFor s F F ((scale:Rat)-F-u) u := by
  simp only [correction,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨cap,hn⟩ := ok
  apply box_inside hs hf hf _ hu fb hn
  unfold Contains at hf hu ⊢
  simp only at hu ⊢
  have hlo : f.lo+j*top/4 ≤ scale := by
    apply Rat.natCast_le_natCast.mp
    have hc := Rat.natCast_le_natCast.mpr cap
    simp only [Rat.natCast_add] at hc ⊢
    grind
  rw [cast_sub _ _ cap,cast_sub _ _ hlo]
  simp only [Rat.natCast_add]
  grind

theorem micro_slabs {xs : List Box} {top payload : Nat}
    (ok : micro xs top payload = true) :
    ∀ j, j < 4 → correction (partialBox xs (payload%16)) top j = true := by
  simp only [micro,Bool.and_eq_true] at ok
  intro j hj
  have enum : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases enum with rfl | rfl | rfl | rfl
  · exact ok.1.1.1.2
  · exact ok.1.1.2
  · exact ok.1.2
  · exact ok.2

private theorem split_le_ceil (n : Nat) : n/4 ≤ ceilDiv n 4 := by
  unfold ceilDiv
  omega

/-- No interval of crossed-prime exponents is lost through grid rounding. -/
theorem four_slabs_cover (top : Nat) (u : Rat) (lower : 0 ≤ u) (upper : u ≤ (top:Rat)) :
    ∃ j : Nat, j < 4 ∧ Contains ⟨j*top/4,ceilDiv ((j+1)*top) 4⟩ u := by
  have meet (n : Nat) := Rat.natCast_le_natCast.mpr (split_le_ceil n)
  have endcap : ceilDiv (4*top) 4 = top := by unfold ceilDiv; omega
  by_cases h0 : u ≤ ((ceilDiv top 4 : Nat):Rat)
  · refine ⟨0,by decide,?_⟩
    simpa [Contains] using And.intro lower h0
  by_cases h1 : u ≤ ((ceilDiv (2*top) 4 : Nat):Rat)
  · refine ⟨1,by decide,?_⟩
    simp only [Contains,Nat.one_mul]
    exact ⟨by have := meet top; grind,h1⟩
  by_cases h2 : u ≤ ((ceilDiv (3*top) 4 : Nat):Rat)
  · exact ⟨2,by decide,⟨by have := meet (2*top); grind,h2⟩⟩
  · refine ⟨3,by decide,⟨?_,?_⟩⟩
    · have := meet (3*top)
      grind
    · simpa only [show 3+1=4 by decide,endcap] using upper

def activatedBox : List Box := [⟨17568,17632⟩,⟨10848,10912⟩,⟨10878,10912⟩]

/-- Stored negative slab. The balanced and Jutila groups use p*q. The free
leg comes from the microscopic sift, after retaining its signed corrections. -/
theorem activated_negative_slab :
    micro activatedBox z (4147-4096) = true ∧
    window < (partialBox activatedBox 7).lo ∧
    (partialBox activatedBox 3).hi = 28544 ∧
    (partialBox activatedBox 4).hi = 10912 := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 50000 in
/-- All possible ordinary partitions of this same four-factor box fail.
The fourth-moment witness above plays a distinct role on this slab. -/
theorem activated_outside_ordinary :
    (List.range (16^3)).any (ordinary activatedBox 16) = false := by decide +kernel

theorem covers_pair_root : scale/2 < z+rootWidth ∧ 0 < z ∧ 2*window < 2*scale := by decide +kernel

end DeepBuchstabMinorant1Plus1.Grid
