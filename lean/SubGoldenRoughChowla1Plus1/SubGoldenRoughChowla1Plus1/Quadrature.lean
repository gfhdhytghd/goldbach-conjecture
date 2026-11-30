import SubGoldenRoughChowla1Plus1.Counting

namespace SubGoldenRoughChowla1Plus1

inductive Profile where
  | published | direct | transferred
  deriving DecidableEq

def base : Profile → Rat
  | .transferred => 5/9
  | _ => 1/2

def rising : Profile → Rat → Rat
  | .published, x => 1/3 + 5*x/12
  | _, x => 57/160 + 3*x/5

def falling : Profile → Rat → Rat
  | .published, x => 7/11 - 5*x/22
  | _, x => 1-x

def band (p : Profile) (l h : Rat) := max (base p) (min (rising p l) (falling p h))
def level (p : Profile) (x : Rat) := band p x x
def mass (x : Rat) := 1/(x*(1-x))
def cost (p : Profile) (x : Rat) := 2*mass x * (1 / level p x)

structure Bounds where
  iLo : Rat
  iHi : Rat
  uLo : Rat
  uHi : Rat

def density (p : Profile) (l h : Rat) : Bounds :=
  ⟨mass h, mass l, 2*mass h * (1 / band p h l), 2*mass l * (1 / band p l h)⟩

private theorem inv_anti {x y : Rat} (hx : 0 < x) (h : x ≤ y) : 1/y ≤ 1/x := by
  have hy : 0 < y := by grind
  apply Rat.le_of_mul_le_mul_right (c := y) _ hy
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hy)]
  have pos := Rat.inv_pos.mpr hx
  have mono := Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt pos)
  have value := Rat.div_mul_cancel (a := 1) (Rat.ne_of_gt hx)
  simp only [Rat.div_def,Rat.one_mul] at value ⊢
  grind

private theorem mass_pos {x : Rat} (hx : 0 < x) (hy : x ≤ 1/2) : 0 < mass x := by
  simp only [mass,Rat.div_def,Rat.one_mul,Rat.inv_pos]
  exact Rat.mul_pos hx (by grind)

private theorem mass_anti {x y : Rat} (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/2) :
    mass y ≤ mass x := by
  apply inv_anti (Rat.mul_pos hx (by grind))
  have := Rat.mul_nonneg (by grind : 0 ≤ y-x) (by grind : 0 ≤ 1-x-y)
  grind

private theorem band_le {p : Profile} {l t h : Rat} (lt : l ≤ t) (th : t ≤ h) :
    band p l h ≤ level p t ∧ level p t ≤ band p h l := by
  cases p <;> simp only [band,level,rising,falling,base] <;> grind

private theorem band_pos (p : Profile) (l h : Rat) : 0 < band p l h := by
  have pos : 0 < base p := by cases p <;> decide +kernel
  unfold band
  grind

private theorem product_le {a b c d : Rat} (h1 : a ≤ b) (h2 : c ≤ d)
    (hc : 0 ≤ c) (hb : 0 ≤ b) : a*c ≤ b*d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h1 hc) (Rat.mul_le_mul_of_nonneg_left h2 hb)

theorem density_bounds {p : Profile} {l t h : Rat}
    (hl : 0 < l) (lt : l ≤ t) (th : t ≤ h) (hh : h ≤ 1/2) :
    let b := density p l h
    b.iLo ≤ mass t ∧ mass t ≤ b.iHi ∧ b.uLo ≤ cost p t ∧ cost p t ≤ b.uHi := by
  have ht : 0 < t := by grind
  have ml := mass_anti ht th hh
  have mh := mass_anti hl lt (by grind : t ≤ 1/2)
  have ⟨bl,bh⟩ := band_le (p := p) lt th
  have f1 := inv_anti (band_pos p t t) bh
  have f2 := inv_anti (band_pos p l h) bl
  have nonneg (x y : Rat) : 0 ≤ 1 / band p x y := by
    simp only [Rat.div_def,Rat.one_mul]
    exact Rat.le_of_lt (Rat.inv_pos.mpr (band_pos p x y))
  have mt := mass_pos ht (by grind : t ≤ 1/2)
  have mlo := mass_pos hl (by grind : l ≤ 1/2)
  exact ⟨ml,mh,product_le (by grind) f1 (nonneg h l) (by grind),
    product_le (by grind) f2 (nonneg t t) (by grind)⟩

/-- Arbitrary rational tagged partitions, including all irregular refinements. -/
inductive Tagged (p : Profile) : Rat → Rat → Rat → Rat → Prop where
  | cell {a t b} (h₁ : a ≤ t) (h₂ : t ≤ b) :
      Tagged p a b ((b-a)*mass t) ((b-a)*cost p t)
  | join {a m b i j u v} : Tagged p a m i u → Tagged p m b j v →
      Tagged p a b (i+j) (u+v)

theorem Tagged.ordered {p a b i u} (s : Tagged p a b i u) : a ≤ b := by
  induction s <;> grind

def Inside (b : Bounds) (i u : Rat) :=
  b.iLo ≤ i ∧ i ≤ b.iHi ∧ b.uLo ≤ u ∧ u ≤ b.uHi

def scaleBounds (w : Rat) (b : Bounds) : Bounds := ⟨w*b.iLo,w*b.iHi,w*b.uLo,w*b.uHi⟩

theorem tagged_enclosure {p a b i u} (s : Tagged p a b i u) {l h : Rat}
    (hl : 0 < l) (hh : h ≤ 1/2) (la : l ≤ a) (bh : b ≤ h) :
    Inside (scaleBounds (b-a) (density p l h)) i u := by
  induction s with
  | cell h₁ h₂ =>
    obtain ⟨i₁,i₂,u₁,u₂⟩ := density_bounds (p := p) hl (Rat.le_trans la h₁) (Rat.le_trans h₂ bh) hh
    have pos := Rat.le_trans h₁ h₂
    exact ⟨Rat.mul_le_mul_of_nonneg_left i₁ (by grind),
      Rat.mul_le_mul_of_nonneg_left i₂ (by grind),Rat.mul_le_mul_of_nonneg_left u₁ (by grind),
      Rat.mul_le_mul_of_nonneg_left u₂ (by grind)⟩
  | join s t ih jh =>
    have a₁ := ih la (Rat.le_trans t.ordered bh)
    have a₂ := jh (Rat.le_trans la s.ordered) bh
    simp only [Inside,scaleBounds] at a₁ a₂ ⊢
    grind

def plusBounds (a b : Bounds) : Bounds :=
  ⟨a.iLo+b.iLo,a.iHi+b.iHi,a.uLo+b.uLo,a.uHi+b.uHi⟩

/-- Outward rounding at the leaves keeps denominators small during kernel evaluation. -/
def down (x : Rat) : Rat := ((x*100000000).floor : Rat)/100000000
def up (x : Rat) : Rat := ((x*100000000).ceil : Rat)/100000000

def rounded (b : Bounds) : Bounds := ⟨down b.iLo,up b.iHi,down b.uLo,up b.uHi⟩

private theorem round_inside {b i u} (s : Inside b i u) : Inside (rounded b) i u := by
  have lower (x : Rat) : down x ≤ x := by
    have := Rat.floor_le (x*100000000)
    unfold down
    grind
  have upper (x : Rat) : x ≤ up x := by
    have := Rat.le_ceil (x := x*100000000)
    unfold up
    grind
  exact ⟨Rat.le_trans (lower _) s.1,Rat.le_trans s.2.1 (upper _),
    Rat.le_trans (lower _) s.2.2.1,Rat.le_trans s.2.2.2 (upper _)⟩

def quadrature (p : Profile) : Nat → Rat → Rat → Bounds
  | 0,l,h => rounded (scaleBounds (h-l) (density p l h))
  | n+1,l,h =>
    let m := (l+h)/2
    plusBounds (quadrature p n l m) (quadrature p n m h)

def Refines (p : Profile) : Nat → Rat → Rat → Rat → Rat → Prop
  | 0,l,h,i,u => Tagged p l h i u
  | n+1,l,h,i,u => ∃ i₁ u₁ i₂ u₂,
      Refines p n l ((l+h)/2) i₁ u₁ ∧ Refines p n ((l+h)/2) h i₂ u₂ ∧ i=i₁+i₂ ∧ u=u₁+u₂

theorem quadrature_correct {p n l h i u} (part : Refines p n l h i u)
    (hl : 0 < l) (lh : l ≤ h) (hh : h ≤ 1/2) : Inside (quadrature p n l h) i u := by
  induction n generalizing l h i u with
  | zero => exact round_inside (tagged_enclosure part hl hh Rat.le_refl Rat.le_refl)
  | succ n ih =>
    obtain ⟨_,_,_,_,left,right,rfl,rfl⟩ := part
    have a := ih left hl (by grind) (by grind)
    have b := ih right (by grind) (by grind) hh
    simp only [quadrature,Inside,plusBounds] at *
    grind

end SubGoldenRoughChowla1Plus1
