import Sub055AlmostAllShort1Plus1.Quadrature
import Sub055AlmostAllShort1Plus1.Transfer

namespace Sub055AlmostAllShort1Plus1

/-- Bound on the density in the enlarged domain alpha >= 1/6. -/
theorem coarse_five_loss :
    (1:Rat)-4*(1/6)^4/(2880*(1/6)^5) = 119/120 := by decide +kernel

/-- Quantitative macroscopic drift. d1,d2 are the two ordered-simplex
densities, u,v the local logarithms divided by log Y. -/
theorem principal_drift {d1 d2 u v : Rat} (hd : 119/120 ≤ d2) (ordered : d2 ≤ d1)
    (hu : 1 ≤ u) (huv : u ≤ v) (hv : v ≤ 101/100) :
    (9/10)*(v-u) ≤ d1/u - d2/v := by
  have up : 0 < u := by grind
  have vp : 0 < v := by grind
  have mu := Rat.div_mul_cancel (a:=d1) (Rat.ne_of_gt up)
  have mv := Rat.div_mul_cancel (a:=d2) (Rat.ne_of_gt vp)
  have uvBound := Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (show u≤101/100 by grind)
    (Rat.le_of_lt vp)) (Rat.mul_le_mul_of_nonneg_left hv (by decide +kernel : 0 ≤ (101/100:Rat)))
  have right := Rat.mul_le_mul_of_nonneg_right ordered (Rat.le_of_lt vp)
  have gap := Rat.mul_le_mul_of_nonneg_right
    (show (9/10)*(u*v) ≤ d2 by grind) (show 0 ≤ v-u by grind)
  apply Rat.le_of_mul_le_mul_right (c:=v) _ vp
  apply Rat.le_of_mul_le_mul_right (c:=u) _ up
  calc
    _ = (9/10)*(u*v)*(v-u) := by grind only
    _ ≤ d2*(v-u) := gap
    _ = d2*v-d2*u := by grind only
    _ ≤ d1*v-d2*u := by grind
    _ = (d1/u-d2/v)*v*u := by
      have algebra (x y : Rat) : (x-y)*v*u = (x*u)*v-(y*v)*u := by grind only
      rw [algebra,mu,mv]

/-- Every prefix deficit can be estimated separately on a calibration block.
The exact normalizing multiplier preserves the upper prime bound. -/
theorem normalize_block (xs : List Nat) (b prime : Nat → Rat) {c y M : Rat}
    (pos : 0 < Wheel.sumOn xs b) (mass : 0 ≤ c*y) (margin : c*y ≤ M*Wheel.sumOn xs b)
    (hp : ∀ n ∈ xs, 0 ≤ prime n) (minor : ∀ n ∈ xs, b n ≤ prime n) :
    let k := c*y/Wheel.sumOn xs b
    Wheel.sumOn xs (fun n => k*b n) = c*y ∧
      ∀ n ∈ xs, k*b n ≤ M*prime n := by
  dsimp
  have nn : 0 ≤ c*y/Wheel.sumOn xs b := Rat.mul_nonneg mass (Rat.le_of_lt (Rat.inv_pos.mpr pos))
  have eq := Rat.div_mul_cancel (a:=c*y) (Rat.ne_of_gt pos)
  have cap := Rat.le_of_mul_le_mul_right (show c*y/Wheel.sumOn xs b*Wheel.sumOn xs b ≤
    M*Wheel.sumOn xs b by grind) pos
  refine ⟨by rw [Wheel.smul,eq],?_⟩
  intro n hn
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (minor n hn) nn)
    (Rat.mul_le_mul_of_nonneg_right cap (hp n hn))

theorem density_budget {a : Rat} :
    (30/13)*(1-a) < 2 ↔ 2/15 < a := by grind

theorem product_barrier {y b s h : Rat} (hb : 0 ≤ b) (hy : b ≤ y)
    (hs : 0 ≤ s) (hh : s ≤ h) : b*s ≤ y*h :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hh hb)
    (Rat.mul_le_mul_of_nonneg_right hy (Rat.le_trans hs hh))

/-- For each strict theta above the product there are strict internal exponents.
The witnesses also enforce y < 1 and h < 1. -/
theorem strict_scales {b s theta : Rat} (_hb : 0 < b) (b1 : b < 1) (hs : 0 < s)
    (s1 : s < 1) (gap : b*s < theta) :
    ∃ y h : Rat, b < y ∧ y < 1 ∧ s < h ∧ h < 1 ∧ y*h < theta := by
  let z := min ((1-b)/2) (min ((1-s)/2) ((theta-b*s)/4))
  have positive : 0 < z := by dsimp [z]; grind
  have range : z ≤ (1-b)/2 ∧ z ≤ (1-s)/2 ∧ z ≤ (theta-b*s)/4 := by dsimp [z]; grind
  have z1 : z ≤ 1 := by grind
  have zz := Rat.mul_le_mul_of_nonneg_right z1 (Rat.le_of_lt positive)
  have bz := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt b1) (Rat.le_of_lt positive)
  have sz := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt s1) (Rat.le_of_lt positive)
  exact ⟨b+z,s+z,by grind,by grind,by grind,by grind,by grind⟩

private theorem positive_square_sum (xs : List Nat) (f : Nat → Rat) (v : Rat) :
    0 ≤ Wheel.sumOn xs (fun i => (f i)^2) + (-2*v)*Wheel.sumOn xs f + (xs.length:Rat)*v^2 := by
  have nonneg := Wheel.snonneg (xs:=xs) (f:=fun i => (f i)^2 + (-2*v)*f i + v^2)
    (fun i _ => by have := Lean.Grind.OrderedRing.sq_nonneg (a:=f i-v); grind only)
  rwa [Wheel.sadd,Wheel.sadd,Wheel.smul,Wheel.sconst] at nonneg

/-- Cauchy on the two lists of moving ends. The discrepancy is the
combined length times v, so the lower energy is that length times v squared. -/
theorem discrepancy_energy (xs ys : List Nat) (f : Nat → Rat) (v : Rat)
    (difference : ((xs.length:Rat)+ys.length)*v = Wheel.sumOn xs f-Wheel.sumOn ys f) :
    ((xs.length:Rat)+ys.length)*v^2 ≤
      Wheel.sumOn xs (fun i => (f i)^2) + Wheel.sumOn ys (fun i => (f i)^2) := by
  have first := positive_square_sum xs f v
  have last := positive_square_sum ys f (-v)
  have eq := congrArg (fun x : Rat => 2*v*x) difference
  grind only

/-- Sum the errors of partial calibrated blocks and missing sites.
The charge assumption comes from counting each missing site at most ell times. -/
theorem calibrated_energy (ends : List Nat) (error missing : Nat → Rat) (c m ell holes : Rat)
    (en : 0 ≤ ell) (width : ∀ i ∈ ends, 0 ≤ missing i ∧ missing i ≤ ell)
    (bound : ∀ i ∈ ends, -c*(2*m+missing i) ≤ error i ∧ error i ≤ c*(2*m+missing i))
    (charge : Wheel.sumOn ends missing ≤ ell*holes) :
    Wheel.sumOn ends (fun i => (error i)^2) ≤
      8*c^2*(ends.length:Rat)*m^2 + 2*c^2*ell^2*holes := by
  have cn : 0 ≤ 2*c^2 := by have := Lean.Grind.OrderedRing.sq_nonneg (a:=c); grind only
  have localBound (i : Nat) (hi : i ∈ ends) :
      (error i)^2 ≤ 8*c^2*m^2 + (2*c^2*ell)*missing i := by
    have ⟨lo,up⟩ := bound i hi
    have ⟨nonneg,cap⟩ := width i hi
    have sq := Rat.mul_nonneg (show 0 ≤ c*(2*m+missing i)-error i by grind only)
      (show 0 ≤ c*(2*m+missing i)+error i by grind only)
    have square := Lean.Grind.OrderedRing.sq_nonneg (a:=2*m-missing i)
    have positive := Rat.mul_nonneg (Lean.Grind.OrderedRing.sq_nonneg (a:=c)) square
    have prod := Rat.mul_le_mul_of_nonneg_right cap nonneg
    have last := Rat.mul_le_mul_of_nonneg_left prod cn
    grind only
  have sum := Wheel.sle localBound
  rw [Wheel.sadd,Wheel.sconst,Wheel.smul] at sum
  have mass := Rat.mul_le_mul_of_nonneg_left charge (Rat.mul_nonneg cn en)
  grind only

end Sub055AlmostAllShort1Plus1
