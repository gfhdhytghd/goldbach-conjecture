import ThreeBinSub372RoughChowla1Plus1.Quadrature
import ThreeBinSub372RoughChowla1Plus1.Geometry
import ThreeBinSub372RoughChowla1Plus1.Crossing

namespace ThreeBinSub372RoughChowla1Plus1

def roundLo (unit x : Rat) := ((unit*x).floor : Rat)/unit
def roundHi (unit x : Rat) := ((unit*x).ceil : Rat)/unit

theorem round_valid {k x : Rat} (hk : 0 < k) : roundLo k x ≤ x ∧ x ≤ roundHi k x := by
  have h := Rat.floor_le (k*x)
  have h' : k*x ≤ ((k*x).ceil : Rat) := Rat.le_ceil
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := k) _ hk
  · rw [roundLo,Rat.div_mul_cancel (Rat.ne_of_gt hk)]; grind
  · rw [roundHi,Rat.div_mul_cancel (Rat.ne_of_gt hk)]; grind

def gBox (s : Rat) : Box :=
  if s ≤ 2 then ⟨0,0⟩ else
    let v := (s-2)/s
    let x := area v 40
    ⟨roundLo (10^20) x, roundHi (10^20) (x+areaTail v 40)⟩

def arg (s : Rat) := if s ≤ 2 then 0 else (s-2)/s

private theorem area_zero (k : Nat) : area 0 k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [area,ih,Rat.pow_succ,Rat.div_def,Rat.zero_add]

theorem gBox_contains {s : Rat} (hs : s ≤ 4) {k : Nat} (hk : 40 ≤ k) :
    (gBox s).Holds (area (arg s) k) := by
  by_cases low : s ≤ 2
  · simp [gBox,arg,low,Box.Holds,area_zero]
  · have pos : 0 < s := by grind
    have eq := Rat.div_mul_cancel (a := s-2) (Rat.ne_of_gt pos)
    have vpos : 0 ≤ (s-2)/s := Rat.mul_nonneg (by grind) (Rat.le_of_lt (Rat.inv_pos.mpr pos))
    have vhi : (s-2)/s ≤ 1/2 := by apply Rat.le_of_mul_le_mul_right (c := s) _ pos; grind
    have b := area_enclosed vpos vhi hk
    have a := (round_valid (x := area ((s-2)/s) 40) (show (0:Rat) < 10^20 by decide)).1
    have z := (round_valid (x := area ((s-2)/s) 40+areaTail ((s-2)/s) 40)
      (show (0:Rat) < 10^20 by decide)).2
    simp [gBox,arg,low,Box.Holds]; grind

def logTop (v : Rat) := roundHi (10^20) (oddPoly v 32 + oddTail v 32)

theorem logTop_valid {v : Rat} (lo : 0 ≤ v) (hi : v ≤ 3/4) {k : Nat} (hk : 32 ≤ k) :
    oddPoly v k ≤ logTop v := Rat.le_trans (odd_enclosed lo hi hk).2
      (round_valid (show (0:Rat) < 10^20 by decide)).2

def arc (m c a b : Rat) : Box :=
  let p := gBox (m*a+c)
  let q := gBox (m*b+c)
  ⟨(q.lo-p.hi)/m,(q.hi-p.lo)/m⟩

theorem arc_valid {m c a b : Rat} (hm : 0 < m) (ha : m*a+c ≤ 4) (hb : m*b+c ≤ 4)
    {k : Nat} (hk : 40 ≤ k) :
    (arc m c a b).Holds ((area (arg (m*b+c)) k-area (arg (m*a+c)) k)/m) := by
  have l := gBox_contains ha hk
  have r := gBox_contains hb hk
  have p : 0 ≤ m⁻¹ := Rat.le_of_lt (Rat.inv_pos.mpr hm)
  constructor
  · apply Rat.mul_le_mul_of_nonneg_right _ p; dsimp [Box.Holds] at l r; grind
  · apply Rat.mul_le_mul_of_nonneg_right _ p; dsimp [Box.Holds] at l r; grind

def onePin (t : Rat) (published : Bool) : Rat :=
  let B := if published then 3+kappa else 3
  let A := if published then 2+2*kappa else 2
  let H := if published then 2 else 2-kappa
  let joint := (2*H-A)/(A+2*B)
  let lo := max 5 (B/(H-A*t))
  let hi := if published then min 9 (1/(2*t-1)) else 1/(2*t-1)
  if hi ≤ lo then 0 else
    let r := arc (1/2) (-(1/2)) (1/joint) hi
    let f := arc (H/A) (-1-B/A) lo (1/joint)
    let b := arc t (-1) lo hi
    roundLo (10^20) (max 0 (r.lo+f.lo-b.hi))

def seedT : Rat := 57/100
def seedD : Rat := 267/2500

def slopeAt (j : Nat) : Rat :=
  let s := (j:Rat)/25
  let high := if s ≤ 5 then
    min (9/16) ((2*logTop ((s-2)/s)+(max 0 (s-4))^3/18)/s) else 9/16
  roundLo (10^7) (max 0 (((2+(gBox (s-2)).lo)/(s-1)-high)/s))

def seedL (j : Nat) : Rat := 86/1000 + 55/1000*(j:Rat)/80

def seedIndex (j : Nat) := (25*((seedT-seedL j)/min (seedL j) seedD)).ceil.toNat

def liftCell (slope : Nat → Rat) (t : Rat) (j : Nat) :=
  let l := seedL j
  let h := seedL (j+1)
  let y := min h seedD
  (h-l)*max 0 (seedT-max t (mixedLevel h))*slope (seedIndex j)/(h*y*y)

/-- The lower derivative on a closed argument interval, multiplied by the
    lower level gain and the lower measure, gives a cellwise rectangle. -/
theorem positive_rectangle {dx x X y Y gain G' slope actual : Rat}
    (hw : 0 ≤ dx) (hx : 0 < x) (hX : x ≤ X) (hy : 0 < y) (hY : y ≤ Y)
    (hg : 0 ≤ gain) (hG : gain ≤ G') (hs : 0 ≤ slope) (hd : slope ≤ actual) :
    dx*gain*slope/(X*Y*Y) ≤ dx*G'*actual/(x*y*y) := by
  have den := Rat.mul_pos (Rat.mul_pos hx hy) hy
  have big := Rat.mul_pos (Rat.mul_pos (show 0 < X by grind) (show 0 < Y by grind))
    (show 0 < Y by grind)
  have num := Rat.mul_le_mul_of_nonneg_left hG hw
  have nn := Rat.mul_nonneg hw hg
  have nn' := Rat.mul_nonneg hw (Rat.le_trans hg hG)
  have n₁ := Rat.mul_le_mul_of_nonneg_right num hs
  have n₂ := Rat.mul_le_mul_of_nonneg_left hd nn'
  have d₁ := Rat.mul_le_mul_of_nonneg_right hX (Rat.le_of_lt hy)
  have d₂ := Rat.mul_le_mul_of_nonneg_left hY (Rat.le_trans (Rat.le_of_lt hx) hX)
  have d₃ := Rat.mul_le_mul_of_nonneg_right (Rat.le_trans d₁ d₂) (Rat.le_of_lt hy)
  have d₄ : X*Y*y ≤ X*Y*Y := Rat.mul_le_mul_of_nonneg_left hY (Rat.mul_nonneg (by grind) (by grind))
  have denOrd : x*y*y ≤ X*Y*Y := by grind
  let v := dx*gain*slope/(X*Y*Y)
  have vp : 0 ≤ v := Rat.mul_nonneg (Rat.mul_nonneg nn hs) (Rat.le_of_lt (Rat.inv_pos.mpr big))
  have eq : v*(X*Y*Y) = dx*gain*slope := Rat.div_mul_cancel (Rat.ne_of_gt big)
  have ord := Rat.mul_le_mul_of_nonneg_left denOrd vp
  apply Rat.le_of_mul_le_mul_right (c := x*y*y) _ den
  rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
  change v*(x*y*y) ≤ _
  grind

end ThreeBinSub372RoughChowla1Plus1
