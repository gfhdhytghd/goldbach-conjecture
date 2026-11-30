import Sub47RoughChowlaGoldbach1Plus1.Roots

namespace Sub47RoughChowlaGoldbach1Plus1

/-- Successive coefficients and integrals of 2 atanh(v)/(1-v). -/
def tripPartial (x : Rat) : Nat → Rat × Rat
  | 0 => (0,0)
  | k+1 =>
    let (previous,area) := tripPartial x k
    let c := if k%2 = 1 then previous+2/(k:Rat) else previous
    (c,area+c*x^(k+1)/((k:Rat)+1))

def tripBand (g : Rat) : Box :=
  let x := (1-3*g)/(1-g)
  let v := (tripPartial x 27).2
  ⟨roundDown v,roundUp (v+2*x^28/(1-x))⟩

def massBand (g : Rat) : Box := (Form.scale 2 (primitive 0 (1-2*g))).bounds

def lowerBand (g : Rat) : Box :=
  let x := max 1 ((3/5)/g-1)
  (Form.scale (10/3) (.loss (1-1/x))).bounds

structure FourthBand where
  il : Rat
  iu : Rat
  jl : Rat
  ju : Rat
  lu : Rat

def fourthBand (n : Nat) : FourthBand :=
  let l := 1/4+(n:Rat)/1152
  let h := 1/4+((n:Rat)+1)/1152
  ⟨(massBand h).lo,(massBand l).hi,(tripBand h).lo,(tripBand l).hi,(lowerBand l).hi⟩

/-- The two comparisons with a common factor j are kept factored at j=0. -/
def FourthBand.check (b : FourthBand) : Bool :=
  let Hl := (1+b.jl)*b.il
  let Hu := (1+b.ju)*b.iu
  let Kl := (1+b.jl)^2+b.il^2
  let Ku := (1+b.ju)^2+b.iu^2
  let le := (Hu+Ku-10/3*b.il)/2
  let lp := b.lu-Hl
  let lows := max (max 0 le) (max lp (b.lu*b.ju))
  decide (0 ≤ b.il ∧ 0 ≤ b.jl ∧ 0 ≤ b.lu ∧ b.lu ≤ 10/3 ∧
     lows ≤ Kl/2 ∧ lows ≤ (Hl+Kl-b.lu*b.iu)/2 ∧
     le ≤ 10/3*b.jl ∧ lp ≤ 10/3*b.jl)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem fourth_cells_safe : (List.range 96).all (fun n => (fourthBand n).check) := by
  decide +kernel

private theorem fourth_product {al a au bl b bu : Rat}
    (h₀ : 0 ≤ al) (h₁ : al ≤ a) (h₂ : a ≤ au)
    (k₀ : 0 ≤ bl) (k₁ : bl ≤ b) (k₂ : b ≤ bu) :
    al*bl ≤ a*b ∧ a*b ≤ au*bu := by
  have p := Rat.mul_le_mul_of_nonneg_left k₁ h₀
  have q := Rat.mul_le_mul_of_nonneg_right h₁ (Rat.le_trans k₀ k₁)
  have r := Rat.mul_le_mul_of_nonneg_left k₂ (Rat.le_trans h₀ h₁)
  have s := Rat.mul_le_mul_of_nonneg_right h₂ (Rat.le_trans k₀ (Rat.le_trans k₁ k₂))
  grind

/-- Realization by aa=EO=OO=0, aE=H, aO=d, EE=K-2d, in units of W. -/
def FeasibleZero (i j ell d : Rat) : Prop :=
  let H := (1+j)*i
  let K := (1+j)^2+i^2
  0 ≤ H ∧ 0 ≤ d ∧ 0 ≤ K-2*d ∧ ell ≤ H+d ∧
  ell*i ≤ H+K-2*d ∧ H+K-2*d ≤ 10/3*i ∧ ell*j ≤ d ∧ d ≤ 10/3*j

theorem fourth_band_witness {n : Nat} (hn : n < 96) {i j ell : Rat}
    (hi : (fourthBand n).il ≤ i ∧ i ≤ (fourthBand n).iu)
    (hj : (fourthBand n).jl ≤ j ∧ j ≤ (fourthBand n).ju)
    (he : 0 ≤ ell ∧ ell ≤ (fourthBand n).lu) : ∃ d, FeasibleZero i j ell d := by
  let b := fourthBand n
  have checked := (List.all_eq_true.mp fourth_cells_safe) n (List.mem_range.mpr hn)
  change b.check = true at checked
  have c := of_decide_eq_true checked
  change b.il ≤ i ∧ i ≤ b.iu at hi
  change b.jl ≤ j ∧ j ≤ b.ju at hj
  change 0 ≤ ell ∧ ell ≤ b.lu at he
  have ci : 0 ≤ b.il := c.1
  have cj : 0 ≤ b.jl := c.2.1
  have cu : b.lu ≤ 10/3 := c.2.2.2.1
  have hl := fourth_product (al := 1+b.jl) (a := 1+j) (au := 1+b.ju)
    (by grind) (by grind) (by grind) ci hi.1 hi.2
  have kk := fourth_product (al := 1+b.jl) (a := 1+j) (au := 1+b.ju)
    (bl := 1+b.jl) (b := 1+j) (bu := 1+b.ju)
    (by grind) (by grind) (by grind) (by grind) (by grind) (by grind)
  have ii := fourth_product ci hi.1 hi.2 ci hi.1 hi.2
  have e₁ := (fourth_product (Rat.le_refl (a := (0:Rat))) he.1 he.2 ci hi.1 hi.2).2
  have e₂ := (fourth_product (Rat.le_refl (a := (0:Rat))) he.1 he.2 cj hj.1 hj.2).2
  have Hpos := Rat.mul_nonneg (show 0 ≤ 1+j by grind) (Rat.le_trans ci hi.1)
  have ej := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans he.2 cu) (Rat.le_trans cj hj.1)
  have boxIneq := c.2.2.2.2
  let H := (1+j)*i
  let K := (1+j)^2+i^2
  refine ⟨max (max 0 ((H+K-10/3*i)/2)) (max (ell-H) (ell*j)),?_⟩
  unfold FeasibleZero
  dsimp only [H,K]
  grind

end Sub47RoughChowlaGoldbach1Plus1
