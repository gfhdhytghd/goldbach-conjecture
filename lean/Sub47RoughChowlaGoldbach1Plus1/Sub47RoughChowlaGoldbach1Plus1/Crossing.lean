import Sub47RoughChowlaGoldbach1Plus1.Roots

namespace Sub47RoughChowlaGoldbach1Plus1

/-- Independent positive power series for the primitive used in Roots.
    (1+h*w)/((1-w²)(1-h²*w²)) has coefficient b_j in even degree 2j. -/
def coeff (h : Rat) : Nat → Rat
  | 0 => 1
  | j+1 => 1+h*h*coeff h j

def monArea (j : Nat) (w : Rat) := w^(j+1)/((j:Rat)+1)

def seriesTerm (h w : Rat) (j : Nat) := coeff h j*(monArea (2*j) w + h*monArea (2*j+1) w)

def series (h w : Rat) : Nat → Rat
  | 0 => 0
  | j+1 => series h w j + seriesTerm h w j

private theorem power_order {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (j : Nat) : a^j ≤ b^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp only [Rat.pow_succ]
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right ih ha)
      (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg (Rat.le_trans ha hab)))

private theorem coeff_range {h : Rat} (hh : 0 ≤ h) (hs : h ≤ 1/2) (j : Nat) :
    0 ≤ coeff h j ∧ coeff h j ≤ 2 := by
  induction j with
  | zero => change (0:Rat) ≤ 1 ∧ (1:Rat) ≤ 2; decide +kernel
  | succ j ih =>
    have hh' := Rat.mul_nonneg hh hh
    have hi := Rat.mul_le_mul_of_nonneg_left hs hh
    have hi' := Rat.mul_le_mul_of_nonneg_right ih.2 hh'
    have lo := Rat.mul_nonneg hh' ih.1
    rw [coeff]
    grind

private theorem mon_range {w : Rat} (hw : 0 ≤ w) (j : Nat) :
    0 ≤ monArea j w ∧ monArea j w ≤ w^(j+1) := by
  have hn : (0:Rat) ≤ (j:Rat) := Rat.natCast_nonneg
  have den : (0:Rat) < (j:Rat)+1 := by grind
  have r := Rat.pow_nonneg (n := j+1) hw
  constructor
  · exact Rat.mul_nonneg r (Rat.le_of_lt (Rat.inv_pos.mpr den))
  · have := Rat.mul_le_mul_of_nonneg_left (show (1:Rat) ≤ (j:Rat)+1 by grind) r
    apply Rat.le_of_mul_le_mul_right (c := (j:Rat)+1) _ den
    rw [monArea,Rat.div_mul_cancel (Rat.ne_of_gt den)]
    grind

private theorem term_range {h w : Rat} (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (hw : 0 ≤ w) (ws : w ≤ 1/3) (j : Nat) :
    0 ≤ seriesTerm h w j ∧ seriesTerm h w j + 4*w^(2*(j+1)) ≤ 4*w^(2*j) := by
  have a := mon_range hw (2*j)
  have b := mon_range hw (2*j+1)
  have c := coeff_range hh hs j
  have pw := Rat.pow_nonneg (n := 2*j) hw
  have sm := Rat.mul_le_mul_of_nonneg_left ws pw
  have sq := Rat.mul_le_mul_of_nonneg_right ws (Rat.mul_nonneg pw hw)
  have h₁ := Rat.mul_le_mul_of_nonneg_left b.2 hh
  have h₂ := Rat.mul_le_mul_of_nonneg_right hs (Rat.pow_nonneg (n := 2*j+1+1) hw)
  have main := Rat.add_nonneg a.1 (Rat.mul_nonneg hh b.1)
  have h₃ := Rat.mul_le_mul_of_nonneg_right c.2 main
  have pos := Rat.mul_nonneg c.1 main
  change 0 ≤ coeff h j*_ ∧ coeff h j*_ + _ ≤ _
  rw [show 2*(j+1) = 2*j+1+1 by omega]
  simp only [Rat.pow_succ] at *
  grind

private theorem series_tail {h w : Rat} (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (hw : 0 ≤ w) (ws : w ≤ 1/3) {n k : Nat} (hk : n ≤ k) :
    0 ≤ series h w k-series h w n ∧ series h w k-series h w n ≤ 4*(1/3:Rat)^(2*n) := by
  have sum : series h w n ≤ series h w k ∧
      series h w k+4*w^(2*k) ≤ series h w n+4*w^(2*n) := by
    induction hk with
    | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
    | @step k h' ih =>
      have v := term_range hh hs hw ws k
      rw [series]
      grind
  have := power_order hw ws (2*n)
  have := Rat.pow_nonneg (n := 2*k) hw
  grind

private theorem term_mono {h u v : Rat} (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (hu : 0 ≤ u) (huv : u ≤ v) (j : Nat) : seriesTerm h u j ≤ seriesTerm h v j := by
  have a := (monomial_gap hu huv (2*j)).1
  have b := (monomial_gap hu huv (2*j+1)).1
  have p := Rat.mul_nonneg (show 0 ≤ v-u by grind) (Rat.pow_nonneg (n := 2*j) hu)
  have q := Rat.mul_nonneg (show 0 ≤ v-u by grind) (Rat.pow_nonneg (n := 2*j+1) hu)
  change _ ≤ monArea _ v-monArea _ u at a b
  have e := Rat.mul_le_mul_of_nonneg_left (show monArea (2*j+1) u ≤ monArea (2*j+1) v by grind) hh
  exact Rat.mul_le_mul_of_nonneg_left (by grind : monArea (2*j) u + _ ≤ monArea (2*j) v + _)
    (coeff_range hh hs j).1

private theorem series_slope {h u v : Rat} (hh : 0 ≤ h) (hs : h ≤ 1/2)
    (hu : 0 ≤ u) (huv : u ≤ v) (n : Nat) :
    v-u ≤ series h v (n+1)-series h u (n+1) := by
  induction n with
  | zero =>
    have m := power_order hu huv 2
    have e := Rat.mul_le_mul_of_nonneg_left m hh
    simp [series,seriesTerm,coeff,monArea,Rat.zero_add,Rat.div_def,Rat.pow_succ] at *
    grind
  | succ n ih =>
    have := term_mono hh hs hu huv (n+1)
    simp only [series] at ih ⊢
    grind

private theorem even_power (x : Rat) (n : Nat) : (x*x)^n = x^(2*n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by omega, Rat.pow_succ, ih]
    simp only [Rat.pow_succ]
    grind

private theorem mass_slope {u v : Rat} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/3) (n : Nat) :
    series 0 v n-series 0 u n ≤ (9/8)*(v-u) := by
  have le : series 0 v n-series 0 u n ≤ (v-u)*geometric (v*v) n := by
    induction n with
    | zero => simp [series,geometric]; grind
    | succ j ih =>
      have := (monomial_gap hu huv (2*j)).2
      have c : coeff 0 j = 1 := by cases j <;> simp [coeff,Rat.add_zero]
      simp only [series,geometric,seriesTerm,c,Rat.zero_mul,Rat.add_zero,Rat.one_mul,
        monArea,even_power]
      grind
  have vp := Rat.le_trans hu huv
  have sq := Rat.mul_le_mul_of_nonneg_left hv vp
  have pp := Rat.pow_nonneg (n := n) (Rat.mul_nonneg vp vp)
  have eq := geometric_eq (v*v) n
  have pos : 0 < 1-v*v := by grind
  have sg : geometric (v*v) n ≤ 9/8 := by
    apply Rat.le_of_mul_le_mul_right (c := 1-v*v) _ pos
    grind
  have := Rat.mul_le_mul_of_nonneg_right sg (show 0 ≤ v-u by grind)
  grind

private theorem series_zero (h : Rat) (n : Nat) : series h 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ j ih => simp [series,ih,seriesTerm,monArea,Rat.pow_succ,Rat.div_def,Rat.add_zero]

def Shape.powerPrim (p : Shape) (n : Nat) (w : Rat) : Rat :=
  match p with
  | .constant c => 2*c*series 0 w n
  | .publishedRise => (216/29)*series (5/29) w n
  | .directRise => (640/105)*series (48/105) w n
  | .falling => 4*series 0 w n+4*w/(1+w)

def Shape.good : Shape → Bool
  | .constant c => decide (3 ≤ c ∧ c ≤ 4)
  | _ => true

private theorem prim_slope {p : Shape} (good : p.good) {u v : Rat}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1/3) (n : Nat) :
    6*(v-u) ≤ p.powerPrim (n+1) v-p.powerPrim (n+1) u := by
  cases p with
  | constant c =>
    have hc : 3 ≤ c ∧ c ≤ 4 := of_decide_eq_true good
    have h := series_slope (h := 0) (by decide +kernel) (by decide +kernel) hu huv n
    have := Rat.mul_le_mul_of_nonneg_left h (show 0 ≤ 2*c by grind)
    have := Rat.mul_le_mul_of_nonneg_right hc.1 (show 0 ≤ v-u by grind)
    simp [Shape.powerPrim]; grind
  | publishedRise =>
    have := series_slope (h := 5/29) (by decide +kernel) (by decide +kernel) hu huv n
    simp [Shape.powerPrim]; grind
  | directRise =>
    have := series_slope (h := 48/105) (by decide +kernel) (by decide +kernel) hu huv n
    simp [Shape.powerPrim]; grind
  | falling =>
    have h := series_slope (h := 0) (by decide +kernel) (by decide +kernel) hu huv n
    have eu := Rat.div_mul_cancel (a := 4*u) (show 1+u ≠ 0 by grind)
    have ev := Rat.div_mul_cancel (a := 4*v) (show 1+v ≠ 0 by grind)
    have hu' := Rat.mul_le_mul_of_nonneg_right (show 1+u ≤ 4/3 by grind) (show 0 ≤ 1+v by grind)
    have fac : (1+u)*(1+v) ≤ 2 := by grind
    have delta := Rat.mul_le_mul_of_nonneg_right fac (show 0 ≤ 2*(v-u) by grind)
    have e : (4*v/(1+v)-4*u/(1+u))*((1+u)*(1+v)) = 4*(v-u) := by
      have x := congrArg (· * (1+u)) ev
      have y := congrArg (· * (1+v)) eu
      grind
    have gain : 2*(v-u) ≤ 4*v/(1+v)-4*u/(1+u) := by
      apply Rat.le_of_mul_le_mul_right (c := (1+u)*(1+v)) _ (Rat.mul_pos (by grind) (by grind))
      grind
    simp [Shape.powerPrim]; grind


def GoodRows (rows : List (Rat × Shape)) : Bool :=
  rows.all fun (e,p) => decide (1/3 ≤ e ∧ e ≤ 1/2) && p.good

/-- The default tail is zero in both supplied tables: both end at 1/2. -/
def powerCost (n : Nat) : List (Rat × Shape) → Rat → Rat
  | [], g => 6*(1-2*g)
  | (b,p)::rest, g =>
    if g < b then p.powerPrim n (1-2*g)-p.powerPrim n (1-2*b) + powerCost n rest b
    else powerCost n rest g

def powerMass (n : Nat) (g : Rat) := 2*series 0 (1-2*g) n

def powerMargin (n : Nat) (rows : List (Rat × Shape)) (g : Rat) :=
  let i := powerMass n g
  1+i+i*i-powerCost n rows g

theorem cost_slope {rows : List (Rat × Shape)} (good : GoodRows rows)
    {x y : Rat} (hx : 1/3 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) (n : Nat) :
    12*(y-x) ≤ powerCost (n+1) rows x-powerCost (n+1) rows y := by
  induction rows generalizing x y with
  | nil => simp [powerCost]; grind
  | cons row rest ih =>
    obtain ⟨b,p⟩ := row
    simp [GoodRows] at good
    have restGood : GoodRows rest := by simpa [GoodRows] using good.2
    have pb : 1/3 ≤ b ∧ b ≤ 1/2 := good.1.1
    have pg : p.good := good.1.2
    by_cases yb : y < b
    · have h := prim_slope pg (u := 1-2*y) (v := 1-2*x) (by grind) (by grind) (by grind) n
      simp [powerCost,yb,show x < b by grind]; grind
    · by_cases xb : x < b
      · have h := prim_slope pg (u := 1-2*b) (v := 1-2*x) (by grind) (by grind) (by grind) n
        have k := ih restGood pb.1 (by grind : b ≤ y) hy
        simp [powerCost,xb,yb]; grind
      · simpa [powerCost,xb,yb] using ih restGood hx hxy hy

private theorem mass_control {g : Rat} (lo : 1/3 ≤ g) (hi : g ≤ 1/2) (n : Nat) :
    0 ≤ powerMass (n+1) g ∧ powerMass (n+1) g ≤ 3/4 := by
  have a := mass_slope (u := 0) (v := 1-2*g) (by decide +kernel) (by grind) (by grind) (n+1)
  have b := series_slope (h := 0) (u := 0) (v := 1-2*g)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by grind) n
  simp only [series_zero] at a b
  unfold powerMass
  grind

/-- Quantitative strict monotonicity, uniform in Taylor order. -/
theorem margin_slope {rows : List (Rat × Shape)} (good : GoodRows rows)
    {x y : Rat} (hx : 1/3 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1/2) (n : Nat) :
    (3/4)*(y-x) ≤ powerMargin (n+1) rows y-powerMargin (n+1) rows x := by
  have c := cost_slope good hx hxy hy n
  have mx := mass_control hx (Rat.le_trans hxy hy) n
  have my := mass_control (Rat.le_trans hx hxy) hy n
  have dm := mass_slope (u := 1-2*y) (v := 1-2*x) (by grind) (by grind) (by grind) (n+1)
  have bound : powerMass (n+1) x-powerMass (n+1) y ≤ (9/2)*(y-x) := by
    unfold powerMass; grind
  have factor : 0 ≤ 1+powerMass (n+1) x+powerMass (n+1) y := by grind
  have h₁ := Rat.mul_le_mul_of_nonneg_right bound factor
  have h₂ := Rat.mul_le_mul_of_nonneg_right
    (show 1+powerMass (n+1) x+powerMass (n+1) y ≤ 5/2 by grind)
    (show 0 ≤ (9/2)*(y-x) by grind)
  unfold powerMargin
  grind

def tailUnit (n : Nat) : Rat := (1/3:Rat)^(2*n)

private theorem prim_tail {p : Shape} (good : p.good) {w : Rat} (hw : 0 ≤ w) (hs : w ≤ 1/3)
    {n k : Nat} (hk : n ≤ k) : 0 ≤ p.powerPrim k w-p.powerPrim n w ∧
    p.powerPrim k w-p.powerPrim n w ≤ 32*tailUnit n := by
  have helper {h : Rat} (hh : 0 ≤ h) (hp : h ≤ 1/2) :=
    series_tail hh hp hw hs hk
  have unitPos : 0 ≤ tailUnit n := Rat.pow_nonneg (by decide +kernel)
  cases p with
  | constant c =>
    have hc : 3 ≤ c ∧ c ≤ 4 := of_decide_eq_true good
    have b := helper (h := 0) (by decide +kernel) (by decide +kernel)
    change _ ∧ _ ≤ 4*tailUnit n at b
    have a := Rat.mul_nonneg (show 0 ≤ 2*c by grind) b.1
    have h₁ := Rat.mul_le_mul_of_nonneg_left b.2 (show 0 ≤ 2*c by grind)
    have h₂ := Rat.mul_le_mul_of_nonneg_right hc.2 unitPos
    simp [Shape.powerPrim]; grind
  | publishedRise =>
    have b := helper (h := 5/29) (by decide +kernel) (by decide +kernel)
    change _ ∧ _ ≤ 4*tailUnit n at b
    simp [Shape.powerPrim]; grind
  | directRise =>
    have b := helper (h := 48/105) (by decide +kernel) (by decide +kernel)
    change _ ∧ _ ≤ 4*tailUnit n at b
    simp [Shape.powerPrim]; grind
  | falling =>
    have b := helper (h := 0) (by decide +kernel) (by decide +kernel)
    change _ ∧ _ ≤ 4*tailUnit n at b
    simp [Shape.powerPrim]; grind

private theorem cost_tail {rs : List (Rat × Shape)} (good : GoodRows rs)
    {g : Rat} (hg : 1/3 ≤ g) (hg' : g ≤ 1/2) {n k : Nat} (hk : n ≤ k) :
    -(32*(rs.length:Rat)*tailUnit n) ≤ powerCost k rs g-powerCost n rs g ∧
    powerCost k rs g-powerCost n rs g ≤ 32*(rs.length:Rat)*tailUnit n := by
  have nn : 0 ≤ tailUnit n := Rat.pow_nonneg (by decide +kernel)
  induction rs generalizing g with
  | nil => simp [powerCost]; grind
  | cons row rest ih =>
    obtain ⟨b,p⟩ := row
    simp [GoodRows] at good
    have hr : GoodRows rest := by simpa [GoodRows] using good.2
    have pb : 1/3 ≤ b ∧ b ≤ 1/2 := good.1.1
    by_cases active : g < b
    · have a := prim_tail good.1.2 (w := 1-2*g) (by grind) (by grind) hk
      have c := prim_tail good.1.2 (w := 1-2*b) (by grind) (by grind) hk
      have h := ih hr pb.1 pb.2
      simp [powerCost,active,Rat.natCast_add]; grind
    · have h := ih hr hg hg'
      simp [powerCost,active,Rat.natCast_add]; grind

private theorem mass_tail {g : Rat} (hg : 1/3 ≤ g) (hg' : g ≤ 1/2) {n k : Nat} (hk : n ≤ k) :
    0 ≤ powerMass k g-powerMass n g ∧ powerMass k g-powerMass n g ≤ 8*tailUnit n := by
  have h := series_tail (h := 0) (w := 1-2*g) (by decide +kernel) (by decide +kernel)
    (by grind) (by grind) hk
  unfold powerMass tailUnit
  grind

theorem margin_tail {rows : List (Rat × Shape)} (good : GoodRows rows)
    (len : rows.length ≤ 14) {g : Rat} (lo : 1/3 ≤ g) (hi : g ≤ 1/2) {k : Nat} (hk : 22 ≤ k) :
    -(1/10^16) ≤ powerMargin k rows g-powerMargin 22 rows g ∧
    powerMargin k rows g-powerMargin 22 rows g ≤ 1/10^16 := by
  have c := cost_tail good lo hi hk
  have m := mass_tail lo hi hk
  have kn : k = (k-1)+1 := by omega
  have b := mass_control lo hi (k-1)
  rw [← kn] at b
  have a := mass_control lo hi 21
  change 0 ≤ powerMass 22 g ∧ powerMass 22 g ≤ _ at a
  have prod := Rat.mul_le_mul_of_nonneg_left (show 1+powerMass 22 g+powerMass k g ≤ 5/2 by grind) m.1
  have pos := Rat.mul_nonneg (show 0 ≤ 1+powerMass 22 g+powerMass k g by grind) m.1
  have ll : (rows.length:Rat) ≤ 14 := Rat.natCast_le_natCast.mpr len
  have nn : 0 ≤ tailUnit 22 := by decide +kernel
  have small : 468*tailUnit 22 < 1/10^16 := by decide +kernel
  have := Rat.mul_le_mul_of_nonneg_right ll nn
  unfold powerMargin
  grind

/-- Rounded lower cut of the zero. The strict buffer in its definition survives
    the passage to the limit of the primitive series. -/
def rootCut (rows : List (Rat × Shape)) (q : Rat) : Prop :=
  ∃ r : Rat, q < r ∧ 1/3 ≤ r ∧ r ≤ 1/2 ∧
    ∃ gap : Rat, 0 < gap ∧ ∃ n : Nat, ∀ k, n ≤ k → powerMargin k rows r ≤ -gap

theorem cut_lower {p q r} (hqr : q ≤ r) (h : rootCut p r) : rootCut p q := by
  obtain ⟨x,hr,rest⟩ := h
  exact ⟨x,by grind,rest⟩

theorem cut_rounded {p q} (h : rootCut p q) : ∃ r, q < r ∧ rootCut p r := by
  obtain ⟨x,hx,rest⟩ := h
  exact ⟨(q+x)/2,by grind,x,by grind,rest⟩

def Isolated (rows : List (Rat × Shape)) (l h : Rat) : Prop :=
  (∃ u, l < u ∧ rootCut rows u) ∧ (∃ v, v < h ∧ ¬rootCut rows v)

private theorem isolate {rs l h a b} (good : GoodRows rs) (len : rs.length ≤ 14)
    (params : l < a ∧ b < h ∧ 1/3 ≤ a ∧ a ≤ 1/2 ∧ 1/3 ≤ b ∧ b ≤ 1/2)
    (num : powerMargin 22 rs a < -(1/10^15) ∧ 1/10^15 < powerMargin 22 rs b) :
    Isolated rs l h := by
  obtain ⟨la,bh,al,ah,bl,bh'⟩ := params
  constructor
  · refine ⟨(l+a)/2,by grind,a,by grind,al,ah,1/10^16,by decide +kernel,22,?_⟩
    intro k hk
    have bound := (margin_tail good len al ah hk).2
    grind
  · refine ⟨b,bh,?_⟩
    rintro ⟨r,br,rl,rh,gap,hp,n,all⟩
    let k := max n 22
    have hk : 22 ≤ k := Nat.le_max_right ..
    have impossible := all k (Nat.le_max_left ..)
    have high := (margin_tail good len bl bh' hk).1
    have slope := margin_slope good bl (Rat.le_of_lt br) rh (k-1)
    rw [show k-1+1 = k by omega] at slope
    grind

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem published_root_isolated :
    Isolated published (3965963733398/10^13) (3965963733399/10^13) := by
  apply isolate (a := 396596373339801/10^15) (b := 396596373339899/10^15) <;> decide +kernel

theorem preprint_root_isolated :
    Isolated preprint (3712663518709/10^13) (3712663518710/10^13) := by
  apply isolate (a := 371266351870901/10^15) (b := 371266351870999/10^15) <;> decide +kernel

end Sub47RoughChowlaGoldbach1Plus1
