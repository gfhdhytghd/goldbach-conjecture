import Sub47RoughChowlaGoldbach1Plus1.Buchstab

namespace Sub47RoughChowlaGoldbach1Plus1

/-- Partial sums for atanh, including the case where the lower sieve vanishes. -/
def oddLog (v : Rat) : Nat → Rat
  | 0 => 0
  | j+1 => oddLog v j + v^(2*j+1)/((2*j:Nat)+1:Rat)

def lowerF (s : Rat) (k : Nat) := 2*(1-sieveArg s)*oddLog (sieveArg s) k

private theorem odd_zero (k : Nat) : oddLog 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ j ih => simp [oddLog,ih,Rat.pow_succ,Rat.div_def,Rat.zero_add]

private theorem orderPow {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (j : Nat) : a^j ≤ b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

private theorem weighted_mono {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2)
    (k : Nat) : (1-a)*oddLog a k ≤ (1-b)*oddLog b k := by
  have base := Rat.mul_nonneg (show 0 ≤ b-a by grind) (show 0 ≤ 1-a-b by grind)
  have ab : (1-a)*a ≤ (1-b)*b := by grind
  have bp := Rat.mul_nonneg (show 0 ≤ 1-b by grind) (Rat.le_trans ha hab)
  induction k with
  | zero => simp [oddLog]
  | succ j ih =>
    have pn : 0 < ((2*j:Nat)+1:Rat) := by
      have : 0 ≤ ((2*j:Nat):Rat) := Rat.natCast_nonneg
      grind
    have m := Rat.mul_le_mul_of_nonneg_right ab (Rat.pow_nonneg (n := 2*j) ha)
    have l := Rat.mul_le_mul_of_nonneg_left (orderPow ha hab (2*j)) bp
    have t : (1-a)*a*a^(2*j) ≤ (1-b)*b*b^(2*j) := by grind
    have e := Rat.mul_le_mul_of_nonneg_right t (Rat.le_of_lt (Rat.inv_pos.mpr pn))
    simp only [oddLog,Rat.div_def,Rat.pow_succ] at *
    grind

private theorem odd_enclosure {v : Rat} (lo : 0 ≤ v) (hi : v ≤ 1/2) {k : Nat} (hk : 3 ≤ k) :
    oddLog v 3 ≤ oddLog v k ∧ oddLog v k ≤ oddLog v 3 + v^7/(7*(1-v*v)) := by
  have sq := Rat.mul_le_mul_of_nonneg_left hi lo
  have den : 0 < 7*(1-v*v) := by grind
  let T (j : Nat) := v^(2*j+1)/(7*(1-v*v))
  have cleared (j : Nat) : T j * (7*(1-v*v)) = v^(2*j+1) :=
    Rat.div_mul_cancel (Rat.ne_of_gt den)
  have step (j : Nat) (hj : 3 ≤ j) :
      0 ≤ v^(2*j+1)/((2*j:Nat)+1:Rat) ∧
      v^(2*j+1)/((2*j:Nat)+1:Rat) + T (j+1) ≤ T j := by
    have n7 : (7:Rat) ≤ ((2*j:Nat):Rat)+1 := by
      have n6 := Rat.natCast_le_natCast.mpr (show 6 ≤ 2*j by omega)
      grind
    let term := v^(2*j+1)/((2*j:Nat)+1:Rat)
    have pos := Rat.pow_nonneg (n := 2*j+1) lo
    have nn : 0 < ((2*j:Nat)+1:Rat) := by grind
    have pt : 0 ≤ term := Rat.mul_nonneg pos (Rat.le_of_lt (Rat.inv_pos.mpr nn))
    have eq : term*(((2*j:Nat):Rat)+1) = v^(2*j+1) := Rat.div_mul_cancel (Rat.ne_of_gt nn)
    have q := Rat.mul_le_mul_of_nonneg_left n7 pt
    have dif : 0 ≤ 1-v*v := by grind
    have eq₂ := Rat.mul_le_mul_of_nonneg_right (show 7*term ≤ v^(2*j+1) by grind) dif
    have e₁ := cleared j
    have e₂ := cleared (j+1)
    rw [show 2*(j+1)+1 = (2*j+1)+1+1 by omega,Rat.pow_succ,Rat.pow_succ] at e₂
    refine ⟨pt, Rat.le_of_mul_le_mul_right (c := 7*(1-v*v)) ?_ den⟩
    change (term+T (j+1))*(7*(1-v*v)) ≤ _
    grind
  have bounds : oddLog v 3 ≤ oddLog v k ∧ oddLog v k+T k ≤ oddLog v 3+T 3 := by
    induction hk with
    | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
    | @step j h ih =>
      have h' := step j h
      rw [show oddLog v (j+1) = oddLog v j + v^(2*j+1)/((2*j:Nat)+1:Rat) from rfl]
      grind
  have tail : 0 ≤ T k := Rat.mul_nonneg (Rat.pow_nonneg lo) (Rat.le_of_lt (Rat.inv_pos.mpr den))
  change _ ∧ _ ≤ oddLog v 3+T 3
  grind

private theorem arg_data {s : Rat} (hs : 0 < s) (hs' : s ≤ 4) :
    0 ≤ sieveArg s ∧ sieveArg s ≤ 1/2 ∧ (sieveArg s = 0 ∨ (1-sieveArg s)*s = 2) := by
  have e := Rat.div_mul_cancel (a := s-2) (Rat.ne_of_gt hs)
  have v : (s-2)/s ≤ 1/2 := by apply Rat.le_of_mul_le_mul_right (c := s) _ hs; grind
  unfold sieveArg
  grind

private theorem arg_order {s t : Rat} (hs : 0 < s) (hst : s ≤ t) : sieveArg s ≤ sieveArg t := by
  have ht : 0 < t := by grind
  have a := Rat.div_mul_cancel (a := s-2) (Rat.ne_of_gt hs)
  have b := Rat.div_mul_cancel (a := t-2) (Rat.ne_of_gt ht)
  have m : (s-2)/s ≤ (t-2)/t := by
    apply Rat.le_of_mul_le_mul_right (c := s*t) _ (Rat.mul_pos hs ht)
    calc (s-2)/s*(s*t) = ((s-2)/s*s)*t := by grind
         _ = (s-2)*t := by rw [a]
         _ ≤ (t-2)*s := by grind
         _ = ((t-2)/t*t)*s := by rw [b]
         _ = (t-2)/t*(s*t) := by grind
  unfold sieveArg
  grind

theorem lowerF_mono {s t : Rat} (hs : 0 < s) (hst : s ≤ t) (ht : t ≤ 4) (k : Nat) :
    lowerF s k ≤ lowerF t k := by
  have a := arg_data hs (Rat.le_trans hst ht)
  have b := arg_data (s := t) (by grind) ht
  have m := weighted_mono a.1 (arg_order hs hst) b.2.1 k
  unfold lowerF
  grind

theorem lowerF_enclosed {s : Rat} (hs : 0 < s) (ht : s ≤ 4) {k : Nat} (hk : 3 ≤ k) :
    2*logLow s/s ≤ lowerF s k ∧ lowerF s k ≤ 2*logHigh s/s := by
  have a := arg_data hs ht
  let v := sieveArg s
  have bounds := odd_enclosure a.1 a.2.1 hk
  have p : oddLog v 3 = v+v^3/3+v^5/5 := by
    simp [oddLog,Rat.div_def]
    grind
  have e₁ := Rat.div_mul_cancel (a := 2*logLow s) (Rat.ne_of_gt hs)
  have e₂ := Rat.div_mul_cancel (a := 2*logHigh s) (Rat.ne_of_gt hs)
  have mult : lowerF s k*s = 4*oddLog v k := by
    rcases a.2.2 with e | e
    · simp [lowerF,v,e,odd_zero]
    · change 2*(1-v)*oddLog v k*s = _
      change (1-v)*s = 2 at e
      calc 2*(1-v)*oddLog v k*s = 2*((1-v)*s)*oddLog v k := by grind
           _ = _ := by rw [e]; grind
  change oddLog v 3 ≤ oddLog v k ∧ _ ≤ oddLog v 3 + v^7/(7*(1-v*v)) at bounds
  have sl : logLow s = 2*oddLog v 3 := by rw [p]; rfl
  have sh : logHigh s = 2*oddLog v 3 + 2*(v^7/(7*(1-v*v))) := by
    rw [logHigh,sl]
    simp [v,Rat.div_def]
    grind
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := s) _ hs <;> grind

private theorem frac_anti {a m l h : Rat} (ha : 0 ≤ a) (hl : 0 < l) (lh : l ≤ h) :
    (a+m*h)/h ≤ (a+m*l)/l := by
  have hh : 0 < h := by grind
  have e := Rat.div_mul_cancel (a := a+m*h) (Rat.ne_of_gt hh)
  have f := Rat.div_mul_cancel (a := a+m*l) (Rat.ne_of_gt hl)
  have comp := Rat.mul_le_mul_of_nonneg_left lh ha
  apply Rat.le_of_mul_le_mul_right (c := h*l) _ (Rat.mul_pos hh hl)
  calc (a+m*h)/h*(h*l) = ((a+m*h)/h*h)*l := by grind
       _ = (a+m*h)*l := by rw [e]
       _ ≤ (a+m*l)*h := by grind
       _ = ((a+m*l)/l*l)*h := by rw [f]
       _ = (a+m*l)/l*(h*l) := by grind

private theorem min_div {a b r : Rat} (hr : 0 < r) : min a b / r = min (a/r) (b/r) := by
  have p := Rat.le_of_lt (Rat.inv_pos.mpr hr)
  by_cases h : a ≤ b
  · have m := Rat.mul_le_mul_of_nonneg_right h p
    simp only [Rat.div_def]
    grind
  · have m := Rat.mul_le_mul_of_nonneg_right (show b ≤ a by grind) p
    simp only [Rat.div_def]
    grind

private theorem mixed_anti {l h : Rat} (hl : 0 < l) (lh : l ≤ h) :
    mixedLevel h/h ≤ mixedLevel l/l := by
  have hh : 0 < h := by grind
  have m := frac_anti (m := (1/2:Rat)) (a := 1/2) (by decide +kernel) hl lh
  have n := frac_anti (m := (-3/2:Rat)) (a := (2-kappa)/2) (by decide +kernel) hl lh
  unfold mixedLevel
  rw [min_div hh,min_div hl]
  have a (x : Rat) : (1+x)/2 = 1/2+(1/2)*x := by grind
  have b (x : Rat) : (2-kappa-3*x)/2 = (2-kappa)/2+(-3/2)*x := by grind
  rw [a h,a l,b h,b l]
  grind

private theorem arg_range {b t : Rat} (bl : 3/25 ≤ b) (bh : b ≤ 1/5)
    (tl : 1/2 ≤ t) (th : t ≤ 3/5) : 0 < t/b-1 ∧ t/b-1 ≤ 4 := by
  have bp : 0 < b := by grind
  have e := Rat.div_mul_cancel (a := t) (Rat.ne_of_gt bp)
  have ll : (2:Rat) ≤ t/b := by apply Rat.le_of_mul_le_mul_right (c := b) _ bp; grind
  have hh : t/b ≤ (5:Rat) := by apply Rat.le_of_mul_le_mul_right (c := b) _ bp; grind
  grind

private theorem mrange {b : Rat} (bl : 3/25 ≤ b) (bh : b ≤ 1/5) :
    0 < mixedLevel b/b-1 ∧ mixedLevel b/b-1 ≤ 4 := by
  apply arg_range bl bh <;> unfold mixedLevel kappa <;> grind

theorem node_width (j : Nat) : betaNode (j+1)-betaNode j = 1/3200 := by
  simp only [betaNode,Rat.natCast_add]
  grind

private theorem node_range {j : Nat} (hj : j ≤ 256) : 3/25 ≤ betaNode j ∧ betaNode j ≤ 1/5 := by
  have a : 0 ≤ (j:Rat) := Rat.natCast_nonneg
  have b := Rat.natCast_le_natCast.mpr hj
  unfold betaNode
  grind

def gainDensity (t b : Rat) (k : Nat) :=
  max 0 (lowerF (mixedLevel b/b-1) k - lowerF (t/b-1) k)/(b*b)

def cellDensity (t : Rat) (j : Nat) := 3200*((cellUnits t j:Int):Rat)/10^9

/-- The rational lower rectangle lies below every tag, for every partial
    analytic sieve function from degree five onward. -/
theorem gain_density_bound {t b : Rat} {j k : Nat} (ht : 1/2 ≤ t) (ht' : t ≤ 3/5)
    (hj : j < 256) (hk : 3 ≤ k) (inside : betaNode j ≤ b ∧ b ≤ betaNode (j+1)) :
    cellDensity t j ≤ gainDensity t b k := by
  have l := node_range (j := j) (by omega)
  have h := node_range (j := j+1) (by omega)
  have bl : 3/25 ≤ b := by grind
  have bh : b ≤ 1/5 := by grind
  have mm := mrange bl bh
  have mh := mrange h.1 h.2
  have bb := arg_range bl bh ht ht'
  have al := arg_range l.1 l.2 ht ht'
  have ma := mixed_anti (l := b) (by grind) inside.2
  have ba := frac_anti (a := t) (m := 0) (Rat.le_trans (by decide +kernel) ht)
    (show 0 < betaNode j by grind) inside.1
  have f₁ := lowerF_mono mh.1 (show mixedLevel (betaNode (j+1))/betaNode (j+1)-1 ≤ mixedLevel b/b-1 by grind) mm.2 k
  have f₂ := lowerF_mono bb.1 (show t/b-1 ≤ t/betaNode j-1 by grind) al.2 k
  have u := cell_area_bound (t := t) inside
    (Rat.le_trans (lowerF_enclosed mh.1 mh.2 hk).1 f₁)
    (Rat.le_trans f₂ (lowerF_enclosed al.1 al.2 hk).2)
  rw [node_width] at u
  unfold cellDensity gainDensity
  simp only [Rat.div_def] at *
  grind

/-- A tagged subdivision contained in a single one of the 256 coarse cells. -/
inductive GainSum (t : Rat) (k j : Nat) : Rat → Rat → Rat → Prop where
  | cell {a b u} (lo : betaNode j ≤ a) (l : a ≤ u) (h : u ≤ b) (hi : b ≤ betaNode (j+1)) :
      GainSum t k j a b ((b-a)*gainDensity t u k)
  | join {a b c v w} : GainSum t k j a b v → GainSum t k j b c w → GainSum t k j a c (v+w)

theorem subcell_sum_bound {t a b v : Rat} {j k : Nat} (ht : 1/2 ≤ t) (ht' : t ≤ 3/5)
    (hj : j < 256) (hk : 3 ≤ k) (s : GainSum t k j a b v) : (b-a)*cellDensity t j ≤ v := by
  induction s with
  | cell low l h hi =>
    exact Rat.mul_le_mul_of_nonneg_left
      (gain_density_bound ht ht' hj hk ⟨Rat.le_trans low l,Rat.le_trans h hi⟩) (by grind)
  | join l r ih jh => grind

inductive WholeGain (t : Rat) (k : Nat) : Nat → Rat → Prop where
  | zero : WholeGain t k 0 0
  | add {j v w} : WholeGain t k j v → GainSum t k j (betaNode j) (betaNode (j+1)) w →
      WholeGain t k (j+1) (v+w)

theorem whole_gain_exists (t : Rat) (k n : Nat) : ∃ v, WholeGain t k n v := by
  induction n with
  | zero => exact ⟨0,.zero⟩
  | succ j ih =>
    obtain ⟨v,g⟩ := ih
    have w := node_width j
    have positive : (0:Rat) < 1/3200 := by decide +kernel
    have ordered := (Rat.le_iff_sub_nonneg (betaNode j) (betaNode (j+1))).mpr
      (w ▸ Rat.le_of_lt positive)
    exact ⟨_,g.add (.cell (u := betaNode j) Rat.le_refl Rat.le_refl ordered Rat.le_refl)⟩

/-- All rational tagged refinements of the coarse grid have this certified
    lower area, uniformly for all sufficiently long Taylor partial sums. -/
theorem tagged_buchstab_saving {t v : Rat} {k n : Nat} (ht : 1/2 ≤ t) (ht' : t ≤ 3/5)
    (hk : 3 ≤ k) (hn : n ≤ 256) (s : WholeGain t k n v) :
    ((savingUnits t n:Int):Rat)/10^9 ≤ v := by
  induction s with
  | zero => change (0:Rat)/10^9 ≤ 0; decide +kernel
  | @add j v w prev cell ih =>
    have a := subcell_sum_bound ht ht' (by omega) hk cell
    have b := ih (by omega)
    rw [node_width] at a
    simp only [savingUnits,Rat.intCast_add]
    unfold cellDensity at a
    grind

end Sub47RoughChowlaGoldbach1Plus1
