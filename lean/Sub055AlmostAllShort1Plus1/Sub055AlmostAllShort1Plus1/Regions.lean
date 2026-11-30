import Std
import Init.Grind.Ordered.Field

namespace Sub055AlmostAllShort1Plus1.Regions

/-- Each test expresses a STRICT cardinality saving at raw height N^(3/4).
The modulus has exponent r, the conductor-height product has exponent 1-a. -/
def meanValue (a m : Rat) := m/2 < 1/2 ∧ 1-a-m/2 < 1/2

def guthMaynard (a r m : Rat) :=
  r+m/2 < 1/2 ∧ r+3*m/5 < 1/2 ∧ 1-a-3*m/5 < 1/2

def jutila (a m : Rat) (k : Nat) :=
  m/2 < 1/2 ∧ (k:Rat)*(1-a-m) < 1/2 ∧ 1-a < 1/2

def family (a r m : Rat) :=
  2*(1-a)/3 < m ∧ m/2 < 1/2 ∧ (1-a)/2 < 1/2 ∧
    1-a+r/3-m < 1/2 ∧ 1-a-3*m/5 < 1/2

def published (a r m : Rat) :=
  meanValue a m ∨ guthMaynard a r m ∨ ∃ k : Nat, 0 < k ∧ jutila a m k

def plusFamily (a r m : Rat) := published a r m ∨ family a r m

def everyModulus (test : Rat → Rat → Rat → Prop) (d : Nat) (a : Rat) :=
  ∀ r : Rat, 0 ≤ r → r ≤ a → ∃ j : Nat, 1 ≤ j ∧ test a r ((j:Rat)/(d:Rat))

private theorem largestModulus {a m : Rat} (ha : a < 1/2) (h : published a a m) :
    m < 1 ∧ 1-a-m/2 < 1/2 := by
  rcases h with h | h | ⟨k,_,h⟩ <;> simp [meanValue,guthMaynard,jutila] at * <;> grind

private theorem family_necessary {a m : Rat} (h : family a a m) :
    m < 1 ∧ 2*(1-a)/3 < m ∧ 1-a-3*m/5 < 1/2 := by
  simp [family] at *; grind

private theorem grid_step {j d : Nat} (h : (j:Rat) < (d:Rat)) : (j:Rat)+1 ≤ (d:Rat) := by
  have hj := Rat.natCast_lt_natCast.mp h
  have h1 := Rat.natCast_le_natCast.mpr (show j+1 ≤ d by omega)
  simpa using h1

private theorem published_threshold {d : Nat} {a : Rat} (hd : 2 ≤ d)
    (ha : 0 ≤ a) (small : a < 1/2) :
    everyModulus published d a ↔ 1 < 2*(d:Rat)*a := by
  constructor
  · intro h
    obtain ⟨j,_,hj⟩ := h a ha (Rat.le_refl)
    obtain ⟨lt,ht⟩ := largestModulus small hj
    have dp : 0 < (d:Rat) := Rat.natCast_lt_natCast.mpr (show 0 < d by omega)
    have cancel := Rat.div_mul_cancel (a:=(j:Rat)) (Rat.ne_of_gt dp)
    have hlt := Rat.mul_lt_mul_of_pos_right lt dp
    have hm := Rat.mul_lt_mul_of_pos_right ht dp
    have := grid_step (j:=j) (d:=d) (by grind)
    grind
  · intro h r _ _
    refine ⟨d-1,by omega,Or.inl ?_⟩
    have dp : 0 < (d:Rat) := Rat.natCast_lt_natCast.mpr (show 0 < d by omega)
    have sub := congrArg (fun n : Nat => (n:Rat)) (Nat.sub_add_cancel (by omega : 1 ≤ d))
    have cast : ((d-1:Nat):Rat) = (d:Rat)-1 := by simp at sub; grind
    have cancel := Rat.div_mul_cancel (a:=((d-1:Nat):Rat)) (Rat.ne_of_gt dp)
    constructor
    · apply Rat.lt_of_mul_lt_mul_right (c:=(d:Rat)) <;> grind
    · apply Rat.lt_of_mul_lt_mul_right (c:=(d:Rat)) <;> grind

theorem published_two {a : Rat} (h : 0 ≤ a) (s : a < 1/2) :
    everyModulus published 2 a ↔ 1/4 < a := by
  rw [published_threshold (by decide) h s]; grind

theorem published_four {a : Rat} (h : 0 ≤ a) (s : a < 1/2) :
    everyModulus published 4 a ↔ 1/8 < a := by
  rw [published_threshold (by decide) h s]; grind

theorem published_five {a : Rat} (h : 0 ≤ a) (s : a < 1/2) :
    everyModulus published 5 a ↔ 1/10 < a := by
  rw [published_threshold (by decide) h s]; grind

theorem family_two {a : Rat} (h : 0 ≤ a) (s : a < 1/2) :
    everyModulus plusFamily 2 a ↔ 1/4 < a := by
  constructor
  · intro pass
    obtain ⟨j,_,old|new⟩ := pass a h (Rat.le_refl)
    · have := largestModulus s old
      have := grid_step (j:=j) (d:=2) (by grind)
      grind
    · have := family_necessary new
      have := grid_step (j:=j) (d:=2) (by grind)
      grind
  · intro ha r hr hra
    obtain ⟨j,jp,hj⟩ := (published_two h s).mpr ha r hr hra
    exact ⟨j,jp,Or.inl hj⟩

theorem family_four {a : Rat} (h : 0 ≤ a) (s : a < 1/2) :
    everyModulus plusFamily 4 a ↔ 1/20 < a := by
  constructor
  · intro pass
    obtain ⟨j,_,old|new⟩ := pass a h (Rat.le_refl)
    · have := largestModulus s old
      have := grid_step (j:=j) (d:=4) (by grind)
      grind
    · have := family_necessary new
      have := grid_step (j:=j) (d:=4) (by grind)
      grind
  · intro ha r hr hra
    exact ⟨3,by decide,Or.inr (by simp [family]; grind)⟩

theorem family_five {a : Rat} (h : 0 ≤ a) (s : a < 1/2) :
    everyModulus plusFamily 5 a ↔ 1/50 < a := by
  constructor
  · intro pass
    obtain ⟨j,_,old|new⟩ := pass a h (Rat.le_refl)
    · have := largestModulus s old
      have := grid_step (j:=j) (d:=5) (by grind)
      grind
    · have := family_necessary new
      have := grid_step (j:=j) (d:=5) (by grind)
      grind
  · intro ha r hr hra
    exact ⟨4,by decide,Or.inr (by simp [family]; grind)⟩

/-- The four largest of five factors in the whole ordered sieve polytope. -/
theorem group_range {p q r s t : Rat} (hp : 9/50 ≤ p) (pq : p ≤ q) (qr : q ≤ r)
    (rs : r ≤ s) (st : s ≤ t) (mass : p+q+r+s+t=1) : 4/5 ≤ 1-p ∧ 1-p ≤ 41/50 := by grind

/-- e is the sum of the four grouped height errors and f is the remaining error. -/
theorem five_GM {a r m e f : Rat} (ha : 1/24 ≤ a) (hr : r ≤ 1/400)
    (ml : 4/5 ≤ m) (mh : m ≤ 41/50)
    (el : -4/10000 ≤ e) (_eh : e ≤ 4/10000) (_fl : -1/10000 ≤ f) (fh : f ≤ 1/10000) :
    let v := 3*m/4+e
    let energy := 2*(3/4+e+f)
    r+2*m-2*v+energy < 2 ∧ r+18*m/5-4*v+energy < 2 ∧ 1-a+12*m/5-4*v+energy < 2 := by grind

theorem five_CGL {a r m e f : Rat} (ha : 1/24 ≤ a) (hr : r ≤ a)
    (ml : 4/5 ≤ m) (mh : m ≤ 41/50)
    (el : -4/10000 ≤ e) (_eh : e ≤ 4/10000) (_fl : -1/10000 ≤ f) (fh : f ≤ 1/10000) :
    let v := 3*m/4+e
    let energy := 2*(3/4+e+f)
    2*(1-a)/3 < m ∧ 2*m-2*v+energy < 2 ∧ (1-a)/2+3*m-4*v+energy < 2 ∧
      1-a+r/3+2*m-4*v+energy < 2 ∧ 1-a+12*m/5-4*v+energy < 2 := by grind

/-- One interval contains both the four- and five-factor Jutila test regions. -/
theorem jutila_high {a m e f : Rat} (ha : 1/24 ≤ a) (ml : 74/100 ≤ m) (mh : m ≤ 41/50)
    (el : -4/10000 ≤ e) (_eh : e ≤ 4/10000) (_fl : -1/10000 ≤ f) (fh : f ≤ 1/10000) :
    let gap := m-(4*m/5+e)
    let energy := 2*(4/5+e+f)
    2*gap+energy < 2 ∧ 2*(1-a+4*gap-2*m)+energy < 2 ∧ 1-a+16*gap-4*m+energy < 2 := by grind

theorem watt_mixed {a m n : Rat} (ha : 1/24 ≤ a) (hm : m ≤ 21/100)
    (mass : m+2*n=1) : 1-a-m-2*n ≤ -1/100 ∧ (1-a)/2+m-2*n ≤ -1/100 := by grind

theorem scale_products :
    (21/40:Rat)*(1/9)=7/120 ∧ (13/25:Rat)*(1/9)=13/225 ∧
    (21/40:Rat)*(1/20)=21/800 ∧ (13/25:Rat)*(1/22)=13/550 ∧
    (21/40:Rat)*(1/24)=7/320 ∧ (13/25:Rat)*(1/24)=13/600 ∧
    (13/600:Rat) < 3/125 ∧ (3/125:Rat) < 26/1075 := by decide +kernel

end Sub055AlmostAllShort1Plus1.Regions
