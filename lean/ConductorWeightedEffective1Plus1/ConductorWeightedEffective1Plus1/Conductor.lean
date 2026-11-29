import Std

namespace ConductorWeightedEffective1Plus1
open Lean.Grind

/-- Least level of a character on the nested kernels of unit reduction. -/
def LeastLevel {U F : Type} [OfNat F 1] (K : Nat → U → Prop) (X : U → F) (a : Nat) :=
  (∀ x, K a x → X x = 1) ∧ ∀ j, (∀ x, K j x → X x = 1) → a ≤ j

/-- On the deeper kernel the lower-level character is already trivial.
This argument also works for the noncyclic groups of units at powers of two. -/
theorem unequal_levels {U F : Type} [CommSemiring F] {K : Nat → U → Prop}
    (nested : ∀ {i j}, i ≤ j → ∀ x, K j x → K i x) {X Y : U → F} {a b c : Nat}
    (hX : LeastLevel K X a) (hY : LeastLevel K Y b)
    (hXY : LeastLevel K (fun x => X x * Y x) c) (h : a ≠ b) : c = max a b := by
  have up := hXY.2 (max a b) (fun x hx => by
    change X x * Y x = 1
    rw [hX.1 x (nested (Nat.le_max_left ..) x hx), hY.1 x (nested (Nat.le_max_right ..) x hx)]
    simp [Semiring.one_mul])
  by_cases lt : a < b
  · have down := hY.2 (max a c) (fun x hx => by
      have e := hXY.1 x (nested (Nat.le_max_right ..) x hx)
      simpa [hX.1 x (nested (Nat.le_max_left ..) x hx), Semiring.one_mul] using e)
    omega
  · have down := hX.2 (max b c) (fun x hx => by
      have e := hXY.1 x (nested (Nat.le_max_right ..) x hx)
      simpa [hY.1 x (nested (Nat.le_max_left ..) x hx), Semiring.mul_one] using e)
    omega

abbrev UnitAt (p j : Nat) := {x : Nat // x < p^j ∧ x.gcd (p^j) = 1}

def unitKernel (p j k : Nat) (x : UnitAt p j) : Prop := x.val % p^k = 1 % p^k

theorem unitKernel_nested {p j i k : Nat} (le : i ≤ k) (x : UnitAt p j)
    (hx : unitKernel p j k x) : unitKernel p j i x := by
  have hx' := congrArg (fun y => y % p^i) hx
  simpa only [unitKernel, Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow p le)] using hx'

theorem unequal_unit_conductors {p j : Nat} {F : Type} [CommSemiring F]
    {X Y : UnitAt p j → F} {a b c : Nat}
    (hX : LeastLevel (unitKernel p j) X a) (hY : LeastLevel (unitKernel p j) Y b)
    (hXY : LeastLevel (unitKernel p j) (fun x => X x * Y x) c) (h : a ≠ b) :
    c = max a b := unequal_levels (fun le x hx => unitKernel_nested le x hx) hX hY hXY h

structure LocalFactor where
  p : Nat
  left : Nat
  right : Nat
  productLevel : Nat
  unequal : left ≠ right → productLevel = max left right

def LocalFactor.mismatch (x : LocalFactor) := x.p ^ (max x.left x.right - min x.left x.right)
def LocalFactor.productConductor (x : LocalFactor) := x.p ^ x.productLevel

theorem mismatch_dvd_product (xs : List LocalFactor) :
    (xs.map LocalFactor.mismatch).prod ∣ (xs.map LocalFactor.productConductor).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.prod_cons]
    apply Nat.mul_dvd_mul _ ih
    apply Nat.pow_dvd_pow
    by_cases h : x.left = x.right
    · simp [h]
    · rw [x.unequal h]; omega

/-- The conductor mismatch equals [r,d]/(r,d). -/
def mismatch (r d : Nat) := (r / r.gcd d) * (d / r.gcd d)

theorem gcd_mul_mismatch {r d : Nat} (hr : 0 < r) : r.gcd d * mismatch r d = r.lcm d := by
  let g := r.gcd d
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have l : g * (r / g) = r := Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)
  have k : g * (d / g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  apply Nat.eq_of_mul_eq_mul_left hg
  change g * (g * ((r/g)*(d/g))) = g * r.lcm d
  calc
    _ = (g*(r/g))*(g*(d/g)) := by ac_rfl
    _ = r*d := by rw [l,k]
    _ = _ := (Nat.gcd_mul_lcm r d).symm

theorem mismatch_ratio {r d : Nat} (hr : 0 < r) : d ≤ r * mismatch r d := by
  let g := r.gcd d
  have hpos : 0 < g := Nat.gcd_pos_of_pos_left _ hr
  have ha : 1 ≤ r/g := Nat.div_pos (Nat.gcd_le_left d hr) hpos
  have hg : g ≤ r := Nat.gcd_le_left d hr
  have eqn : g * (d/g) = d := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  calc
    d = g*(1*(d/g)) := by simpa using eqn.symm
    _ ≤ r*((r/g)*(d/g)) := Nat.mul_le_mul hg (Nat.mul_le_mul_right _ ha)

/-- Square and clear denominators in the fixed conductor factor. -/
theorem fixed_numerator_decay {r d c n : Nat} (hr : 0 < r) (hd : 0 < d)
    (hc : c ∣ r.lcm d) (hm : mismatch r d ∣ c) :
    r*d*c*((r.lcm d / c).gcd n)^2 * (mismatch r d)^2 ≤ (r.lcm d)^4 := by
  let l := r.lcm d
  let g := r.gcd d
  let m := mismatch r d
  have hl : 0 < l := Nat.pos_of_ne_zero (by simp [l, Nat.ne_of_gt hr, Nat.ne_of_gt hd])
  have cp : 0 < c := Nat.pos_of_dvd_of_pos hc hl
  have pos : 0 < l/c := Nat.div_pos (Nat.le_of_dvd hl hc) cp
  have num : r*d = g*l := (Nat.gcd_mul_lcm r d).symm
  have gm : g*m = l := gcd_mul_mismatch hr
  have cq : c*(l/c) = l := Nat.mul_div_cancel' hc
  have le := Nat.le_of_dvd cp hm
  have scaled : m*(l/c) ≤ l := Nat.le_trans (Nat.mul_le_mul_right (l/c) le) (Nat.le_of_eq cq)
  change r*d*c*((l/c).gcd n)^2*m^2 ≤ l^4
  calc
    _ ≤ r*d*c*(l/c)^2*m^2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.gcd_le_left n pos) 2))
    _ = (g*m)*l*(c*(l/c))*(m*(l/c)) := by rw [num]; simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul]; ac_rfl
    _ ≤ l*l*l*l := by rw [gm,cq]; exact Nat.mul_le_mul_left _ scaled
    _ = _ := by simp [Nat.pow_succ,Nat.mul_assoc]

/-- The r/d form of the fixed conductor bound with denominators cleared. -/
theorem fixed_ratio_decay {r d c n : Nat} (hr : 0 < r) (hd : 0 < d)
    (hc : c ∣ r.lcm d) (hm : mismatch r d ∣ c) :
    r*d*c*((r.lcm d / c).gcd n)^2*d^2 ≤ (r.lcm d)^4*r^2 := by
  let num := r*d*c*((r.lcm d / c).gcd n)^2
  have w := Nat.pow_le_pow_left (mismatch_ratio (d := d) hr) 2
  have fixed := fixed_numerator_decay (n := n) hr hd hc hm
  change num * (mismatch r d)^2 ≤ _ at fixed
  calc
    num*d^2 ≤ num*(r*mismatch r d)^2 := Nat.mul_le_mul_left _ w
    _ = (num*(mismatch r d)^2)*r^2 := by rw [Nat.mul_pow]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ fixed

/-- At pole conductor one, regular conductor five, and target two the squared
gcd envelope already exceeds the proposed m^(-3) after normalization. -/
theorem stronger_power_fails :
    ¬(1*5*5*((Nat.lcm 1 5 / 5).gcd 2)^2*(mismatch 1 5)^3 ≤ (Nat.lcm 1 5)^4) := by
  decide +kernel

def totient (q : Nat) : Nat := (List.range q).countP (fun a => decide (a.gcd q = 1))

theorem totient_pos {q : Nat} (hq : 0 < q) : 0 < totient q := by
  by_cases h : q = 1
  · subst q; decide
  · apply List.countP_pos_iff.mpr
    exact ⟨1, List.mem_range.mpr (by omega), by simp⟩

/-- Actual totient denominator. The right hand side is (l/φ(l))^4
and the factor on the left is m² times the squared bound from AC3 (13). -/
theorem fixed_totient_decay {r d c n : Nat} (hr : 0 < r) (hd : 0 < d)
    (hc : c ∣ r.lcm d) (hm : mismatch r d ∣ c) :
    ((r*d*c*((r.lcm d / c).gcd n)^2 : Nat) : Rat) /
      ((totient (r.lcm d) : Rat)^4) * ((mismatch r d : Rat)^2) ≤
      ((r.lcm d : Rat)^4) / ((totient (r.lcm d) : Rat)^4) := by
  let p : Rat := (totient (r.lcm d) : Rat)^4
  have lp : 0 < r.lcm d := Nat.pos_of_ne_zero (by simp [Nat.ne_of_gt hr, Nat.ne_of_gt hd])
  have t : (0 : Rat) < (totient (r.lcm d) : Rat) := by exact_mod_cast totient_pos lp
  have hp : 0 < p := by exact Rat.pow_pos t
  have h := fixed_numerator_decay (n := n) hr hd hc hm
  have cast : ((r*d*c*((r.lcm d / c).gcd n)^2 : Nat) : Rat) * (mismatch r d : Rat)^2 ≤
      (r.lcm d : Rat)^4 := by exact_mod_cast h
  change _ / p * _ ≤ _ / p
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hp).mp
  rw [show ∀ x y : Rat, x / p * y * p = x * y from fun x y => by
    rw [Rat.mul_comm (x/p) y, Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt hp), Rat.mul_comm]]
  rwa [Rat.div_mul_cancel (Rat.ne_of_gt hp)]

end ConductorWeightedEffective1Plus1
