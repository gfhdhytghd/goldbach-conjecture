import ShortIntervalGoldbach.ShortIntervalCert

namespace ShortIntervalGoldbach
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

private theorem pow_le_add {x : R} (hx : 1 ≤ x) (n k : Nat) : x^n ≤ x^(n+k) := by
  induction k with
  | zero => grind
  | succ k ih =>
    have h := OrderedRing.mul_le_mul_of_nonneg_left hx
      (Preorder.le_of_lt (pow_positive (by grind : 0 < x) (n+k)))
    rw [show n+(k+1) = (n+k)+1 by omega, Semiring.pow_succ]
    grind

private theorem root_ge_one (s : RealScale R) {z : R} (hz : 1 ≤ z) : 1 ≤ s.sqrt z := by
  have h := s.sqrt_sq z (by grind)
  exact le_of_square (s.sqrt_nonneg z (by grind)) (by grind)

/-- Elementary all-cutoff comparison for the two capped windows. -/
theorem RealScale.window_caps (s : RealScale R) {X : R} (hx : 4000000000000000000 ≤ X) :
    4*(s.log X)^3 ≤ s.sqrt X ∧ 4*(s.log X)^6 ≤ 13*s.sqrt X := by
  let r := s.sqrt X
  let L := s.log X
  let base : R := 4000000000000000000
  have hr : 0 < r := s.sqrt_pos (by grind)
  have hr2 : r^2 = X := s.sqrt_sq X (by grind)
  have rmin : (2000000000:R) ≤ r := le_of_square (Preorder.le_of_lt hr) (by grind)
  let z := r/2000000000
  let a := s.sqrt z
  let b := s.sqrt a
  let y := s.sqrt b
  have hz : 1 ≤ z := by dsimp [z]; grind
  have ha : 1 ≤ a := root_ge_one s hz
  have hb : 1 ≤ b := root_ge_one s ha
  have hy : 1 ≤ y := root_ge_one s hb
  have h₁ : a^2=z := s.sqrt_sq z (by grind)
  have h₂ : b^2=a := s.sqrt_sq a (by grind)
  have h₃ : y^2=b := s.sqrt_sq b (by grind)
  have y8 : y^8 = z := by grind
  have ry : 2000000000*y^8=r := by rw [y8]; dsimp [z]; grind
  have xx : base*y^16=X := by dsimp [base]; grind
  have lb := s.log_mono (a := base) (b := 2^62) (by dsimp [base]; grind) (by dsimp [base]; grind)
  rw [s.log_pow_two] at lb
  have ly := s.log_mul (a := base) (b := y^16) (by dsimp [base]; grind)
    (pow_positive (by grind : 0 < y) 16)
  rw [xx, s.log_power (by grind) 16] at ly
  have hlog := s.log_tangent (by grind : 0 < y)
  have := s.log_two.2
  have upper : L ≤ 43*y := by dsimp [L]; grind
  have lmin : 42 ≤ L := s.log_lower hx
  have cube := cube_mono (by grind : 0 ≤ L) upper
  have sixth := sq_mono (Preorder.le_of_lt (pow_positive (by grind : 0 < L) 3)) cube
  have small3 := pow_le_add hy 3 5
  have small6 := pow_le_add hy 6 2
  have yp := pow_positive (by grind : 0 < y) 8
  change 4*L^3 ≤ r ∧ 4*L^6 ≤ 13*r
  constructor <;> grind

theorem shortCount_trivial (s : RealScale R) {X : R} (hx : 0 ≤ X) (H : R) :
    (shortCount s X H : R) ≤ X := by
  have len := List.countP_le_length (l := midpoints s (X/2) X) (p := exceptional H)
  simp only [midpoints, List.length_range'] at len
  have h : shortCount s X H ≤ s.floorNat X := by unfold shortCount; unfold midpoints at *; omega
  exact Std.le_trans (OrderedRing.natCast_le_natCast_of_le _ _ h) (s.floor_le X hx)

/-- A factor m pays for a window above X/4. Shorter-than-admissible
windows are handled by the elementary count. -/
theorem short_goldbach_capped (s : RealScale R) (inputs : ShortIntervalGRHInputs s) {X H m : R}
    (hx : 4000000000000000000 ≤ X) (hH : 0 < H) (hm : 1 ≤ m) (cap : H ≤ m*(X/4)) :
    (shortCount s X H : R)*H ≤ m*(243/10:R)*X*(s.sqrt X*(s.log X)^3) := by
  let w := s.sqrt X*(s.log X)^3
  have root := s.sqrt_pos (x := X) (by grind)
  have rootSq := s.sqrt_sq X (by grind)
  have lmin := s.log_lower hx
  have pos : 0 < w := OrderedRing.mul_pos root (pow_positive (by grind) 3)
  have xw := OrderedRing.mul_nonneg (by grind : 0 ≤ X) (Preorder.le_of_lt pos)
  have grow := OrderedRing.mul_le_mul_of_nonneg_right hm xw
  change (shortCount s X H : R)*H ≤ m*(243/10:R)*X*w
  by_cases low : w ≤ H
  · by_cases high : H ≤ X/4
    · have main := short_goldbach_explicit s inputs X H hx low high
      have bound := OrderedRing.mul_le_mul_of_nonneg_right main (Preorder.le_of_lt hH)
      rw [Field.div_mul_cancel (Preorder.ne_of_gt hH)] at bound
      change (shortCount s X H : R)*H ≤ (243/10:R)*X*s.sqrt X*(s.log X)^3 at bound
      dsimp only [w] at grow xw ⊢
      grind
    · have caps := (s.window_caps hx).1
      have capW := OrderedRing.mul_le_mul_of_nonneg_right caps (Preorder.le_of_lt root)
      have atCap := short_goldbach_explicit s inputs X (X/4) hx (by grind) (Std.le_refl _)
      have posCap : 0 < X/4 := by grind
      have eg := OrderedRing.mul_le_mul_of_nonneg_right atCap (Preorder.le_of_lt posCap)
      rw [Field.div_mul_cancel (Preorder.ne_of_gt posCap)] at eg
      have mono := shortCount_mono_window s X (by grind : X/4 ≤ H)
      have cast := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ mono
      have cmp := OrderedRing.mul_le_mul_of_nonneg_right cast (Preorder.le_of_lt hH)
      have h₁ := OrderedRing.mul_le_mul_of_nonneg_left cap
        (OrderedRing.natCast_nonneg (R := R) (a := shortCount s X (X/4)))
      have h₂ := OrderedRing.mul_le_mul_of_nonneg_right eg (by grind : 0 ≤ m)
      dsimp only [w]
      grind
  · have small := OrderedRing.mul_le_mul_of_nonneg_right (shortCount_trivial s (by grind : 0 ≤ X) H)
      (Preorder.le_of_lt hH)
    have lim := OrderedRing.mul_le_mul_of_nonneg_left (by grind : H ≤ w) (by grind : 0 ≤ X)
    grind

/-- Substitute H=X^theta. This algebraic version needs no real-power
primitive and includes H=X and every 0<H≤X. -/
theorem short_polynomial_window (s : RealScale R) (inputs : ShortIntervalGRHInputs s) {X H : R}
    (hx : 4000000000000000000 ≤ X) (hp : 0 < H) (hu : H ≤ X) :
    (shortCount s X H : R) ≤ (486/5:R)*X*s.sqrt X*(s.log X)^3/H := by
  have bound := short_goldbach_capped s inputs hx hp (by grind : (1:R) ≤ 4) (by grind)
  apply le_div_pos hp
  grind

/-- For every integer j≥0, put B=j+3. This is the X/log(X)^j bound
throughout the admissible range. -/
theorem short_log_window (s : RealScale R) (inputs : ShortIntervalGRHInputs s) (X : R) (j : Nat)
    (hx : 4000000000000000000 ≤ X) (upper : s.sqrt X*(s.log X)^(j+3) ≤ X/4) :
    (shortCount s X (s.sqrt X*(s.log X)^(j+3)) : R) ≤ (243/10:R)*X/(s.log X)^j := by
  let r := s.sqrt X
  let L := s.log X
  let H := r*L^(j+3)
  have hr : 0 < r := s.sqrt_pos (by grind)
  have hL : 42 ≤ L := s.log_lower hx
  have pow := pow_le_add (by grind : 1 ≤ L) 0 j
  have hLj : 1 ≤ L^j := by simpa [Semiring.pow_zero] using pow
  have hL3 := pow_positive (by grind : 0 < L) 3
  have unit := OrderedRing.mul_pos hr hL3
  have low := OrderedRing.mul_le_mul_of_nonneg_right hLj (Preorder.le_of_lt unit)
  have eqH : H = L^j*(r*L^3) := by dsimp [H]; rw [Semiring.pow_add]; grind
  have hHp : 0 < H := by rw [eqH]; exact OrderedRing.mul_pos (by grind) unit
  have main := short_goldbach_explicit s inputs X H hx (by change r*L^3 ≤ H; grind) upper
  have bound := OrderedRing.mul_le_mul_of_nonneg_right main (Preorder.le_of_lt hHp)
  rw [Field.div_mul_cancel (Preorder.ne_of_gt hHp)] at bound
  apply le_div_pos (pow_positive (by grind : 0 < L) j)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right unit).mp
  change (shortCount s X H : R)*L^j*(r*L^3) ≤ (243/10:R)*X*(r*L^3)
  change (shortCount s X H : R)*H ≤ (243/10:R)*X*r*L^3 at bound
  rw [eqH] at bound
  grind

/-- Sixth-log window even when it exceeds X/4 at the lower endpoint. -/
theorem short_log_six_all (s : RealScale R) (inputs : ShortIntervalGRHInputs s) {X : R}
    (hx : 4000000000000000000 ≤ X) :
    (shortCount s X (s.sqrt X*(s.log X)^6) : R) ≤ (9/50:R)*X/s.log X := by
  let r := s.sqrt X
  let L := s.log X
  let H := r*L^6
  have hr : 0 < r := s.sqrt_pos (by grind)
  have rr : r^2 = X := s.sqrt_sq X (by grind)
  have hL : 42 ≤ L := s.log_lower hx
  have hp : 0 < H := OrderedRing.mul_pos hr (pow_positive (by grind) 6)
  have caps := (s.window_caps hx).2
  have room := OrderedRing.mul_le_mul_of_nonneg_left caps (Preorder.le_of_lt hr)
  have bound := short_goldbach_capped s inputs hx hp (by grind : (1:R) ≤ 13)
    (by change r*L^6 ≤ 13*(X/4); change r*(4*L^6) ≤ r*(13*r) at room; grind)
  have hL2 := sq_mono (a := (42:R)) (by grind) hL
  have sq := OrderedRing.mul_le_mul_of_nonneg_right hL2 (by grind : 0 ≤ X)
  have unit := OrderedRing.mul_pos hr (pow_positive (by grind : 0 < L) 3)
  have first : (shortCount s X H : R)*L^3 ≤ 13*(243/10:R)*X := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right unit).mp
    change (shortCount s X H : R)*(r*L^6) ≤ 13*(243/10:R)*X*(r*L^3) at bound
    grind
  apply le_div_pos (by grind : 0 < L)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (pow_positive (by grind : 0 < L) 2)).mp
  change (shortCount s X H : R)*L*L^2 ≤ (9/50:R)*X*L^2
  grind

end ShortIntervalGoldbach
