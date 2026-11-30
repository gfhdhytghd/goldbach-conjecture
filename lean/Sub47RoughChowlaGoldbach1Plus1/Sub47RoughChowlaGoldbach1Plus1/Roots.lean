import Sub47RoughChowlaGoldbach1Plus1.Darboux

namespace Sub47RoughChowlaGoldbach1Plus1

structure Box where
  lo : Rat
  hi : Rat

def Box.Holds (b : Box) (v : Rat) := b.lo ≤ v ∧ v ≤ b.hi

def Box.plus (a b : Box) : Box := ⟨a.lo+b.lo,a.hi+b.hi⟩

def Box.scale (k : Rat) (b : Box) : Box :=
  if 0 ≤ k then ⟨k*b.lo,k*b.hi⟩ else ⟨k*b.hi,k*b.lo⟩

def Box.squared (b : Box) : Box :=
  if 0 ≤ b.lo then ⟨b.lo*b.lo,b.hi*b.hi⟩
  else if b.hi ≤ 0 then ⟨b.hi*b.hi,b.lo*b.lo⟩
  else ⟨0,max (b.lo*b.lo) (b.hi*b.hi)⟩

private theorem scale_inside {b : Box} {v : Rat} (hv : b.Holds v) (k : Rat) :
    (b.scale k).Holds (k*v) := by
  unfold Box.Holds at *
  simp only [Box.scale]
  split
  · exact ⟨Rat.mul_le_mul_of_nonneg_left hv.1 (by assumption),
      Rat.mul_le_mul_of_nonneg_left hv.2 (by assumption)⟩
  · have hn : 0 ≤ -k := by grind
    have a := Rat.mul_le_mul_of_nonneg_left hv.1 hn
    have c := Rat.mul_le_mul_of_nonneg_left hv.2 hn
    grind

private theorem square_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) : a*a ≤ b*b := by
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h ha)
    (Rat.mul_le_mul_of_nonneg_left h (Rat.le_trans ha h))

private theorem square_inside {b : Box} {v : Rat} (hv : b.Holds v) :
    b.squared.Holds (v*v) := by
  unfold Box.Holds at *
  unfold Box.squared
  split
  · exact ⟨square_mono (by assumption) hv.1,square_mono (by grind) hv.2⟩
  · split
    · have a := square_mono (a := -b.hi) (b := -v) (by grind) (by grind)
      have c := square_mono (a := -v) (b := -b.lo) (by grind) (by grind)
      grind
    · by_cases h : 0 ≤ v
      · have := square_mono h hv.2
        have := Rat.mul_nonneg h h
        grind
      · have := square_mono (a := -v) (b := -b.lo) (by grind) (by grind)
        have := Rat.mul_nonneg (show 0 ≤ -v by grind) (show 0 ≤ -v by grind)
        grind

def roundDown (x : Rat) := (((x*10^22).floor : Int) : Rat)/10^22
def roundUp (x : Rat) := (((x*10^22).ceil : Int) : Rat)/10^22

private theorem round_out (x : Rat) : roundDown x ≤ x ∧ x ≤ roundUp x := by
  have p : 0 < (10^22:Rat) := by decide +kernel
  constructor
  · apply Rat.le_of_mul_le_mul_right (c := 10^22) _ p
    rw [roundDown,Rat.div_mul_cancel (Rat.ne_of_gt p)]
    exact Rat.floor_le _
  · apply Rat.le_of_mul_le_mul_right (c := 10^22) _ p
    rw [roundUp,Rat.div_mul_cancel (Rat.ne_of_gt p)]
    exact Rat.le_ceil

inductive Form where
  | q (v : Rat)
  | loss (x : Rat)
  | add (a b : Form)
  | scale (k : Rat) (a : Form)
  | square (a : Form)

def Form.value (L : Rat → Rat) : Form → Rat
  | .q v => v
  | .loss x => L x
  | .add a b => a.value L+b.value L
  | .scale k a => k*a.value L
  | .square a => a.value L*a.value L

def Form.valid : Form → Bool
  | .q _ => true
  | .loss x => decide (0 ≤ x ∧ x ≤ 1/2)
  | .add a b => a.valid && b.valid
  | .scale _ a | .square a => a.valid

def Form.bounds : Form → Box
  | .q v => ⟨v,v⟩
  | .loss x =>
    let y := logPartial x 34
    ⟨roundDown y-mesh,roundUp (y+2*x^35)+mesh⟩
  | .add a b => a.bounds.plus b.bounds
  | .scale k a => a.bounds.scale k
  | .square a => a.bounds.squared

def SampledLogs (L : Rat → Rat) := ∀ x, 0 ≤ x → x ≤ 1/2 → Tagged mesh 0 x (L x)

theorem sampledLogs_exist : ∃ L, SampledLogs L := by
  classical
  have h (x : Rat) : ∃ v, 0 ≤ x → x ≤ 1/2 → Tagged mesh 0 x v := by
    by_cases hx : 0 ≤ x ∧ x ≤ 1/2
    · obtain ⟨v,p⟩ := Tagged.exists_model hx.1 hx.2
      exact ⟨v,fun _ _ => p⟩
    · exact ⟨0,fun a b => (hx ⟨a,b⟩).elim⟩
  exact ⟨fun x => (h x).choose, fun x => (h x).choose_spec⟩

theorem form_bounds {L} (sample : SampledLogs L) (e : Form) (valid : e.valid) :
    e.bounds.Holds (e.value L) := by
  induction e with
  | q v => exact ⟨Rat.le_refl,Rat.le_refl⟩
  | loss x =>
    have hx : 0 ≤ x ∧ x ≤ 1/2 := of_decide_eq_true valid
    have h := tagged_log_box hx.1 hx.2 (sample x hx.1 hx.2) 34
    have lo := (round_out (logPartial x 34)).1
    have hi := (round_out (logPartial x 34+2*x^35)).2
    change roundDown _-mesh ≤ L x ∧ L x ≤ roundUp _+mesh
    grind
  | add a b ih jh =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp valid
    have u := ih ha
    have v := jh hb
    simp only [Form.bounds,Box.Holds,Box.plus,Form.value] at *
    grind
  | scale k a ih => exact scale_inside (ih valid) k
  | square a ih => exact square_inside (ih valid)

/-- Primitive of 1/((1-u²)(1-hu)), expressed with L(x)=-log(1-x). -/
def primitive (h w : Rat) : Form :=
  .scale (1/(1-h*h)) (.add (.loss w) (.add (.scale ((h-1)/2) (.loss (w*w))) (.scale (-h) (.loss (h*w)))))

inductive Shape where
  | constant (c : Rat)
  | publishedRise
  | directRise
  | falling

def Shape.prim (p : Shape) (g : Rat) : Form :=
  let w := 1-2*g
  match p with
  | .constant c => .scale (2*c) (primitive 0 w)
  | .publishedRise => .scale (216/29) (primitive (5/29) w)
  | .directRise => .scale (640/105) (primitive (48/105) w)
  | .falling => .add (.scale 4 (primitive 0 w)) (.q (4*w/(1+w)))

def published : List (Rat × Shape) :=
  [(15/32,.publishedRise),(8/17,.falling),(1/2,.constant (34/9))]

def leftCut (t : Rat) := (5*t-2+7/32)/3

def preprint : List (Rat × Shape) :=
  let c₀ : Rat := 34471/10000
  let c₁ : Rat := 34353/10000
  let c₂ : Rat := 427/125
  let c₃ : Rat := 2126/625
  let c₄ : Rat := 8459/2500
  let c₅ : Rat := 4219/1250
  let top := 2/c₅
  [(leftCut (57/100),.constant c₀),(leftCut (29/50),.constant c₁),
   (leftCut (117/200),.constant c₂),(leftCut (59/100),.constant c₃),
   (leftCut (74/125),.constant c₄),(leftCut top,.constant c₅),
   (103/256,.directRise),(1-top,.falling),(1-74/125,.constant c₅),
   (1-59/100,.constant c₄),(1-117/200,.constant c₃),(1-29/50,.constant c₂),
   (1-57/100,.constant c₁),(1/2,.constant c₀)]

def integrate : List (Rat × Shape) → Rat → Form
  | [], _ => .q 0
  | (b,p)::rest, g =>
    if g < b then .add (.add (p.prim g) (.scale (-1) (p.prim b))) (integrate rest b)
    else integrate rest g

def scoreForm (g : Rat) : Form :=
  let i := Form.scale 2 (primitive 0 (1-2*g))
  .add (.q 1) (.add i (.square i))

def marginForm (profile : List (Rat × Shape)) (g : Rat) : Form :=
  .add (scoreForm g) (.scale (-1) (integrate profile g))

def SignBrackets (p : List (Rat × Shape)) (l h : Rat) : Prop :=
  ∀ L, SampledLogs L →
    (marginForm p l).value L < -(1/10^15) ∧ 1/10^15 < (marginForm p h).value L

private theorem signs {p l h}
    (v : (marginForm p l).valid ∧ (marginForm p h).valid)
    (num : (marginForm p l).bounds.hi < -(1/10^15) ∧ 1/10^15 < (marginForm p h).bounds.lo) :
    SignBrackets p l h := by
  intro L sample
  have left := (form_bounds sample _ v.1).2
  have right := (form_bounds sample _ v.2).1
  grind

set_option maxRecDepth 16384
set_option maxHeartbeats 5000000

theorem published_root : SignBrackets published (3965963733398/10^13) (3965963733399/10^13) := by
  apply signs <;> decide +kernel

theorem preprint_root : SignBrackets preprint (3712663518709/10^13) (3712663518710/10^13) := by
  apply signs <;> decide +kernel

theorem benchmark_order :
    (3965963733399/10^13:Rat) < 3995915010887/10^13 ∧
    (3712663518710/10^13:Rat) < 3/8 ∧
    (3/8:Rat) < 3775/10000 ∧ (3775/10000:Rat) < 3775406687981/10^13 := by decide +kernel

end Sub47RoughChowlaGoldbach1Plus1
