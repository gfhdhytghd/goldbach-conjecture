import ShortIntervalGoldbach.Witness

namespace ShortIntervalGoldbach
open Std Lean.Grind Field.NormNum
attribute [local instance] Semiring.natCast Ring.intCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def denominator (s : RealScale R) (X h : R) := s.floorNat ((27/100:R)*h/s.sqrt X)
def tailPrice (s : RealScale R) (t : R) := (7+10*s.log t)/t

theorem root_tail (s : RealScale R) {t : R} (ht : 10000 ≤ t) :
    7+10*s.log t ≤ (107/100:R)*s.sqrt t := by
  let v := s.sqrt t
  have hv := s.sqrt_nonneg t (by grind)
  have hsq : v^2 = t := s.sqrt_sq t (by grind)
  have hv100 := le_of_square (a := (100:R)) hv (by grind)
  have small : (0:R) < v/100 := by grind
  have log100 := s.log_mono (a := (100:R)) (b := 2^7) (by grind) (by grind)
  rw [s.log_pow_two] at log100
  have hlog := s.log_mul (a := v/100) (b := 100) small (by grind)
  have recover : v/100*100 = v := by grind
  rw [recover] at hlog
  have square := s.log_mul (a := v) (b := v) (by grind) (by grind)
  have vt : v*v = t := by grind
  rw [vt] at square
  have := s.log_tangent small
  have := s.log_two.2
  change 7+10*s.log t ≤ (107/100:R)*v
  grind

structure ParameterBounds (s : RealScale R) (X h t : R) : Prop where
  cutoff : 4000000000000000000 ≤ X
  lowerWidth : s.sqrt X*(s.log X)^3 ≤ 2*h
  rootPos : 0 < s.sqrt X
  logMin : 42 ≤ s.log X
  widthPos : 0 < h
  tMin : 10000 ≤ t
  floorLoss : (27/100-2/42^3:R)*h ≤ t*s.sqrt X
  pricePos : 0 ≤ tailPrice s t
  priceLog : tailPrice s t*t ≤ 5*s.log X
  priceRoot : tailPrice s t*s.sqrt t ≤ 107/100

theorem window_parameters (s : RealScale R) {X h : R} (hx : 4000000000000000000 ≤ X)
    (hlow : s.sqrt X*(s.log X)^3 ≤ 2*h) (hhigh : 8*h ≤ X) :
    ParameterBounds s X h (denominator s X h : R) := by
  let r := s.sqrt X
  let L := s.log X
  let z := (27/100:R)*h/r
  let t : R := (s.floorNat z : R)
  have hr : 0 < r := s.sqrt_pos (by grind)
  have hr2 : r^2 = X := s.sqrt_sq X (by grind)
  have hL : 42 ≤ L := s.log_lower hx
  have hc := cube_mono (a := (42:R)) (by grind) hL
  have wh := OrderedRing.mul_le_mul_of_nonneg_left hc (Preorder.le_of_lt hr)
  change r*L^3 ≤ 2*h at hlow
  have rh : 42^3*r ≤ 2*h := by grind
  have hh : 0 < h := by grind
  have cancel : z*r = 27/100*h := Field.div_mul_cancel (Preorder.ne_of_gt hr)
  have zpos : 0 ≤ z := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hr).mp
    grind
  have flo : t ≤ z := s.floor_le z zpos
  have upper : z < t+1 := by
    have u := s.lt_succ z
    rw [Semiring.natCast_succ] at u
    exact u
  have mulF := OrderedRing.mul_le_mul_of_nonneg_right flo (Preorder.le_of_lt hr)
  have mulU := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt upper) (Preorder.le_of_lt hr)
  have hmin : (10000:R) ≤ t := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hr).mp
    grind
  have loss : (27/100-2/42^3:R)*h ≤ t*r := by grind
  have small : 4*t ≤ r := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hr).mp
    grind
  have lg := s.log_mono (a := 4*t) (b := r) (by grind) small
  rw [s.log_mul (by grind) (by grind : 0 < t)] at lg
  have logFour := s.log_mul (a := 2) (b := 2) (by grind) (by grind)
  have four : (2:R)*2=4 := by grind
  rw [four] at logFour
  have logr := s.log_mul hr hr
  have rr : r*r=X := by grind
  rw [rr] at logr
  have log1 := s.log_mul (a := 1) (b := 1) (by grind) (by grind)
  have logt := s.log_mono (a := 1) (b := t) (by grind) (by grind)
  have pEq : tailPrice s t*t = 7+10*s.log t := Field.div_mul_cancel (by grind)
  have priceNonneg : 0 ≤ tailPrice s t := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (c := t) (by grind)).mp
    grind
  have prodLog : tailPrice s t*t ≤ 5*s.log X := by
    have := s.log_two.1
    grind
  have root := s.sqrt_pos (x := t) (by grind)
  have root2 := s.sqrt_sq t (by grind)
  have rootEst := root_tail s hmin
  have prodRoot : tailPrice s t*s.sqrt t ≤ 107/100 := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right root).mp
    have eqn : (tailPrice s t*s.sqrt t)*s.sqrt t = tailPrice s t*t := by grind
    rw [eqn, pEq]
    exact rootEst
  exact ⟨hx,hlow,hr,hL,hh,hmin,loss,priceNonneg,prodLog,prodRoot⟩

end ShortIntervalGoldbach
