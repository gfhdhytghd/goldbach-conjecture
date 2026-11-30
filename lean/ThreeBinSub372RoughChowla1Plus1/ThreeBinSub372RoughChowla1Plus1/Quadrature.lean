import ThreeBinSub372RoughChowla1Plus1.Darboux

namespace ThreeBinSub372RoughChowla1Plus1

/-- Coefficient of v^j in atanh(v)/(1-v). -/
def odds : Nat → Rat
  | 0 => 0
  | j+1 => odds j + if (j+1)%2 = 1 then 1/((j:Rat)+1) else 0

def area (v : Rat) : Nat → Rat
  | 0 => 0
  | j+1 => area v j + 4*odds (j+1)*v^(j+2)/((j:Rat)+2)

theorem odds_range (j : Nat) : 0 ≤ odds j ∧ odds j ≤ (j:Rat) := by
  induction j with
  | zero => decide +kernel
  | succ j ih =>
    have hj : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    have h : 0 < (j:Rat)+1 := by grind
    have e := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt h)
    have pos : 0 ≤ 1/((j:Rat)+1) := Rat.mul_nonneg (by decide) (Rat.le_of_lt (Rat.inv_pos.mpr h))
    have prod := Rat.mul_le_mul_of_nonneg_left (show (1:Rat) ≤ (j:Rat)+1 by grind) pos
    simp only [odds,Rat.natCast_add]; split <;> grind

def areaTail (v : Rat) (j : Nat) := 4*v^(j+2)/(1-v)

theorem area_enclosed {v : Rat} (hv : 0 ≤ v) (hs : v ≤ 1/2) {n m : Nat} (hm : n ≤ m) :
    area v n ≤ area v m ∧ area v m ≤ area v n+areaTail v n := by
  have den : 0 < 1-v := by grind
  have rem (j : Nat) : areaTail v j*(1-v) = 4*v^(j+2) := Rat.div_mul_cancel (Rat.ne_of_gt den)
  have step (j : Nat) :
      area v j ≤ area v (j+1) ∧ area v (j+1)+areaTail v (j+1) ≤ area v j+areaTail v j := by
    have o := odds_range (j+1)
    rw [Rat.natCast_add] at o
    have jn : 0 ≤ (j:Rat) := Rat.natCast_nonneg
    have d : 0 < (j:Rat)+2 := by grind
    let term := 4*odds (j+1)*v^(j+2)/((j:Rat)+2)
    have te : term*((j:Rat)+2)=4*odds (j+1)*v^(j+2) := Rat.div_mul_cancel (Rat.ne_of_gt d)
    have vp : 0 ≤ v^(j+2) := Rat.pow_nonneg hv
    have tp : 0 ≤ term := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) o.1) vp)
      (Rat.le_of_lt (Rat.inv_pos.mpr d))
    have scale := Rat.mul_le_mul_of_nonneg_right (show 4*odds (j+1) ≤ 4*((j:Rat)+2) by grind) vp
    have bound : term ≤ 4*v^(j+2) := by apply Rat.le_of_mul_le_mul_right (c := (j:Rat)+2) _ d; grind
    have m1 := rem j
    have m2 := rem (j+1)
    have pw : v^(j+1+2) = v^(j+2)*v := Rat.pow_succ ..
    have gap : areaTail v j-areaTail v (j+1)=4*v^(j+2) := by
      apply Rat.le_antisymm <;> apply Rat.le_of_mul_le_mul_right (c := 1-v) _ den
      all_goals grind
    change area v j ≤ area v j+term ∧ area v j+term+_ ≤ _
    grind
  have h : area v n ≤ area v m ∧ area v m+areaTail v m ≤ area v n+areaTail v n := by
    induction hm with
    | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
    | @step j _ ih => have e := step j; grind
  have tailpos : 0 ≤ areaTail v m := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg hv))
    (Rat.le_of_lt (Rat.inv_pos.mpr den))
  grind

/-- Tagged rectangle bounds for every monomial in the transformed primitive. -/
def areaDensity (v : Rat) : Nat → Rat
  | 0 => 0
  | j+1 => areaDensity v j + 4*odds (j+1)*v^(j+1)

theorem area_cells {a b : Rat} (ha : 0 ≤ a) (hb : a ≤ b) (j : Nat) :
    (b-a)*areaDensity a j ≤ area b j-area a j ∧
      area b j-area a j ≤ (b-a)*areaDensity b j := by
  induction j with
  | zero => simp [areaDensity,area]; grind
  | succ j ih =>
    have m := monomial_gap ha hb (j+1)
    rw [Rat.natCast_add] at m
    rw [show (j:Rat)+(1:Nat)+1=(j:Rat)+2 by grind] at m
    have coef : 0 ≤ 4*odds (j+1) := Rat.mul_nonneg (by decide) (odds_range _).1
    have l := Rat.mul_le_mul_of_nonneg_left m.1 coef
    have r := Rat.mul_le_mul_of_nonneg_left m.2 coef
    simp only [areaDensity,area]
    simp only [Rat.div_def] at l r ⊢
    grind

/-- Exact Taylor enclosure for log((1+v)/(1-v)). -/
def oddPoly (v : Rat) : Nat → Rat
  | 0 => 0
  | j+1 => oddPoly v j+2*v^(2*j+1)/((2*j:Nat)+1:Rat)

def oddTail (v : Rat) (j : Nat) := 2*v^(2*j+1)/(((2*j:Nat)+1:Rat)*(1-v*v))

theorem odd_enclosed {v : Rat} (hv : 0 ≤ v) (hs : v ≤ 3/4) {n m : Nat} (hm : n ≤ m) :
    oddPoly v n ≤ oddPoly v m ∧ oddPoly v m ≤ oddPoly v n + oddTail v n := by
  have sq := Rat.mul_le_mul_of_nonneg_left hs hv
  have d : 0 < 1-v*v := by grind
  let f : Rat := ((2*n:Nat)+1:Rat)
  have fn : 0 < f := by have : 0 ≤ ((2*n:Nat):Rat) := Rat.natCast_nonneg; dsimp [f]; grind
  have den := Rat.mul_pos fn d
  let T (j : Nat) := 2*v^(2*j+1)/(f*(1-v*v))
  have eq (j : Nat) : T j*(f*(1-v*v))=2*v^(2*j+1) := Rat.div_mul_cancel (Rat.ne_of_gt den)
  have inc (j : Nat) (hj : n ≤ j) :
      oddPoly v j ≤ oddPoly v (j+1) ∧ oddPoly v (j+1)+T (j+1) ≤ oddPoly v j+T j := by
    have fn' : f ≤ ((2*j:Nat)+1:Rat) := by
      have := Rat.natCast_le_natCast.mpr (show 2*n ≤ 2*j by omega)
      dsimp [f]; grind
    have jj : 0 < ((2*j:Nat)+1:Rat) := by grind
    let a := 2*v^(2*j+1)/((2*j:Nat)+1:Rat)
    have pos : 0 ≤ a := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg hv))
      (Rat.le_of_lt (Rat.inv_pos.mpr jj))
    have aa : a*((2*j:Nat)+1:Rat)=2*v^(2*j+1) := Rat.div_mul_cancel (Rat.ne_of_gt jj)
    have le := Rat.mul_le_mul_of_nonneg_left fn' pos
    have le' := Rat.mul_le_mul_of_nonneg_right (show a*f ≤ 2*v^(2*j+1) by grind) (Rat.le_of_lt d)
    have e1 := eq j
    have e2 := eq (j+1)
    rw [show 2*(j+1)+1=(2*j+1)+1+1 by omega,Rat.pow_succ,Rat.pow_succ] at e2
    have result : a+T (j+1) ≤ T j := by apply Rat.le_of_mul_le_mul_right (c := f*(1-v*v)) _ den; grind
    change _ ≤ oddPoly v j+a ∧ oddPoly v j+a+_ ≤ _
    grind
  have h : oddPoly v n ≤ oddPoly v m ∧ oddPoly v m+T m ≤ oddPoly v n+T n := by
    induction hm with
    | refl => exact ⟨Rat.le_refl,Rat.le_refl⟩
    | @step j h ih => have e := inc j h; grind
  have p : 0 ≤ T m := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg hv))
    (Rat.le_of_lt (Rat.inv_pos.mpr den))
  change _ ∧ _ ≤ oddPoly v n+T n
  grind

end ThreeBinSub372RoughChowla1Plus1
