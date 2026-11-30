import Std
import Init.Grind.Ordered.Field

namespace SubFourFifthsEffective1Plus1.Schedule

abbrev R : Rat := 4/19
abbrev A : Rat := 12/5
abbrev core : Rat := 257/1000
abbrev wide : Rat := 2/5
abbrev gap : Rat := 9/100
abbrev eps : Rat := 1/1000000
abbrev U : Rat := 1-eps
abbrev nu : Rat := 1+2*eps
abbrev tiny : Rat := 1/1000
abbrev switchDepth : Rat := 19/125
abbrev localCap : Rat := 4/165
abbrev localEps : Rat := 1/4000

def K (r w : Rat) := 3*(3*r+2*w)/8
def den (v : Rat) := (1-2*v)*(1-4*v)

abbrev smallCap : Rat := 37/200
abbrev poleCut (g : Rat) : Rat := (R+g)/2+1/2000
def deepMargin (c g : Rat) :=
  let v := g+(R-c)/2+1/100000
  g*(1-6*v)-(9*c/8+3*poleCut g/4)*v

def adaptiveWidth (c : Rat) := 8/19-33*c/38

inductive Regime where | moderate | small | localized | adaptiveLow | adaptiveHigh
  deriving Repr, DecidableEq
inductive Test where | intercept | ratio | absolute | ratioAbs | blended | fixed
  deriving Repr, DecidableEq
inductive Strip where | pair | deepLow | deepHigh | linear (branch : Regime) (test : Test)
  deriving Repr, DecidableEq

structure Parameters where
  c : Rat
  g : Rat
  w : Rat
  loss : Rat
  mid : Rat

def params : Regime → Parameters
  | .moderate => ⟨R,gap,core,eps,1/4⟩
  | .small => ⟨smallCap,smallCap/2,core,eps,1/4⟩
  | .localized => ⟨localCap,localCap/2,wide,localEps,1/3⟩
  | .adaptiveLow => ⟨localCap,localCap/2,adaptiveWidth localCap,eps,1/3⟩
  | .adaptiveHigh => ⟨3/20,3/40,adaptiveWidth (3/20),eps,1/3⟩

def cross (p : Parameters) := p.g/(9*p.c/8+6*p.g)

def edges : Strip → Rat × Rat
  | .pair => (0,tiny)
  | .deepLow | .deepHigh => (smallCap,R)
  | .linear b t =>
    let p := params b
    match t with
    | .intercept | .ratio => (tiny,cross p)
    | .absolute | .ratioAbs => (cross p,switchDepth)
    | .blended => (switchDepth,p.mid)
    | .fixed => (p.mid,1/2)

def surplus : Strip → Rat → Rat
  | .deepLow, c => deepMargin c gap
  | .deepHigh, c => deepMargin c (c/2)
  | .pair, v => 4*den v*(U*(1-6*v)-nu*K R core/2)-3*core*(3-4*v)*(1-6*v)
  | .linear b t, v =>
    let p := params b
    let bound := 1-p.loss
    let charge := 1+2*p.loss
    match t with
    | .intercept => (1-2*v)*(bound*(1-6*v)-charge*9*p.c/8)-3*p.c*(1-6*v)/4
    | .ratio => (1-6*v)*(4*den v-3*v*(3-4*v))-3*charge*v*den v
    | .absolute => (1-2*v)*(bound*v-charge*p.g)-3*p.c*v/4
    | .ratioAbs => 4*den v-3*v*(3-4*v)
    | .blended => (2-A*v)*(bound*v-charge*p.g)-A*p.w*v
    | .fixed => (bound-A*p.w)*v-charge*p.g

structure Coeffs where
  c0 : Rat
  c1 : Rat
  c2 : Rat
  c3 : Rat

def coeffs (s : Strip) : Coeffs :=
  let (a,b) := edges s
  let f := surplus s
  let c := f a
  let d := f b
  let p := 27*f ((2*a+b)/3)-8*c-d
  let q := 27*f ((a+2*b)/3)-c-8*d
  ⟨c,(2*p-q)/18,(2*q-p)/18,d⟩

def bern (c : Coeffs) (u v : Rat) :=
  c.c0*u^3 + 3*c.c1*u^2*v + 3*c.c2*u*v^2 + c.c3*v^3

theorem positive_coefficients (s : Strip) :
    let c := coeffs s
    0 < c.c0 ∧ 0 < c.c1 ∧ 0 < c.c2 ∧ 0 < c.c3 := by
  cases s with
  | pair | deepLow | deepHigh => decide +kernel
  | linear b t => cases b <;> cases t <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem interpolate (s : Strip) (v : Rat) :
    let (a,b) := edges s
    (b-a)^3 * surplus s v = bern (coeffs s) (b-v) (v-a) := by
  cases s with
  | pair => simp only [edges, coeffs, bern, surplus, K, den]; grind only
  | deepLow | deepHigh => simp only [edges, coeffs, bern, surplus, deepMargin, poleCut]; grind only
  | linear b t => cases t <;> simp only [edges, coeffs, bern, surplus, den] <;> grind only

theorem edges_increase (s : Strip) : (edges s).1 < (edges s).2 := by
  cases s with
  | pair | deepLow | deepHigh => decide +kernel
  | linear branch test => cases branch <;> cases test <;> decide +kernel

/-- Positivity between the endpoints, including endpoints themselves. -/
theorem every_depth (s : Strip) {v : Rat} (lo : (edges s).1 ≤ v) (hi : v ≤ (edges s).2) :
    0 < surplus s v := by
  let a := (edges s).1
  let b := (edges s).2
  have hab : a < b := edges_increase s
  obtain ⟨h0,h1,h2,h3⟩ := positive_coefficients s
  have hu : 0 ≤ b-v := by change v ≤ b at hi; grind only
  have ht : 0 ≤ v-a := by change a ≤ v at lo; grind only
  have u2 := Rat.mul_nonneg hu hu
  have t2 := Rat.mul_nonneg ht ht
  have cross₁ := Rat.mul_nonneg (Rat.mul_nonneg (Std.le_of_lt h1) u2) ht
  have cross₂ := Rat.mul_nonneg (Rat.mul_nonneg (Std.le_of_lt h2) hu) t2
  have left := Rat.mul_nonneg (Std.le_of_lt h0) (Rat.mul_nonneg u2 hu)
  have right := Rat.mul_nonneg (Std.le_of_lt h3) (Rat.mul_nonneg t2 ht)
  have eqn : (b-a)^3 * surplus s v = bern (coeffs s) (b-v) (v-a) := interpolate s v
  have pos : 0 < bern (coeffs s) (b-v) (v-a) := by
    by_cases h : v < b
    · have p : 0 < b-v := by grind only
      have := Rat.mul_pos h0 (Rat.mul_pos (Rat.mul_pos p p) p)
      unfold bern; grind only
    · have p : 0 < v-a := by grind only
      have := Rat.mul_pos h3 (Rat.mul_pos (Rat.mul_pos p p) p)
      unfold bern; grind only
  have p : 0 < b-a := by grind only
  have p3 : 0 < (b-a)^3 := by have := Rat.mul_pos (Rat.mul_pos p p) p; grind only
  exact (Rat.mul_pos_iff_of_pos_left p3).mp (eqn ▸ pos)

inductive Band where | one | two | three | four | five | six deriving Repr, DecidableEq

structure Ring where
  a : Rat
  b : Rat
  l : Rat

def ring : Band → Ring
  | .one => ⟨core,26/100,49/100⟩
  | .two => ⟨26/100,27/100,46/100⟩
  | .three => ⟨27/100,29/100,39/100⟩
  | .four => ⟨29/100,32/100,32/100⟩
  | .five => ⟨32/100,36/100,24/100⟩
  | .six => ⟨36/100,79/200,1/10⟩

def validWith (c g : Rat) (v : Ring) : Prop :=
  let ⟨a,b,l⟩ := v
  let price := K c b+6*g
  a < b ∧ b ≤ wide ∧ 0 < l ∧ l < 1/2 ∧
  2*b+l*price < U ∧ A*b+5*l*g < U ∧ b+l*g < 1/2 ∧
  4*b+2*l*price < 2*U ∧ 2*A*b+10*l*g < 2*U ∧ 2*b+2*l*g < 1 ∧
  R < a-(2-4*l)*g ∧ R < 2*a-c-(2-2*l)*g ∧
  (a+b)/2+l*g < 1 ∧ 3*b+2*l*g < 2

instance (c g : Rat) (v : Ring) : Decidable (validWith c g v) := by cases v; unfold validWith; infer_instance

theorem every_annulus (b : Band) : validWith R gap (ring b) := by cases b <;> decide +kernel

def smallRing (b : Band) : Ring := match b with
  | .six => ⟨36/100,397/1000,1/10⟩
  | _ => ring b

theorem each_small_annulus (b : Band) : validWith smallCap (smallCap/2) (smallRing b) := by
  cases b <;> decide +kernel

theorem annuli_cover :
    (ring .one).a=core ∧ (ring .one).b=(ring .two).a ∧ (ring .two).b=(ring .three).a ∧
    (ring .three).b=(ring .four).a ∧ (ring .four).b=(ring .five).a ∧
    (ring .five).b=(ring .six).a ∧ (ring .six).b=79/200 := by decide +kernel

def coreConditions (c g outer : Rat) : Prop :=
    let k := K c core
    let t : Rat := 1/100
    let v := tiny
    4*core+nu*(k+6*g) < 2*U ∧ 2*A*core+5*nu*g < 2*U ∧
    2*core+nu*g < 1 ∧ core+nu*g < 1/2 ∧ 3*core/2+nu*g < 1 ∧
    (3/4)*((c+t)/(1-2*v)+2*t/den v)+nu*(9*c/8+3*t/4)/(1-6*v) < U ∧
    4*core*v+nu*k*v/(1-6*v) < t ∧
    outer-2*g > R ∧ c+g < outer ∧ g < 1/2

instance (c g outer : Rat) : Decidable (coreConditions c g outer) := by unfold coreConditions; infer_instance

theorem moderate_core : coreConditions R gap (ring .six).b := by decide +kernel
theorem small_core : coreConditions smallCap (smallCap/2) (smallRing .six).b := by decide +kernel

theorem depth_transitions (b : Regime) :
    let p := params b
    tiny < cross p ∧ cross p < 1/7 ∧ cross p < switchDepth ∧ switchDepth < p.mid ∧
    A*p.mid ≤ 1 ∧ 9*p.c/8/(1-6*cross p) = p.g/cross p := by cases b <;> decide +kernel

/-- Uniform envelope for charging a geometric repulsion price and an independent absolute gap. -/
theorem support_envelope {k g v : Rat} (hg : 0 < g) (hk : g < k) :
    (v < 1/7 ∧ k ≤ (k+6*g)*(1-6*v)) ∨ g ≤ (k+6*g)*v := by
  by_cases h : g ≤ (k+6*g)*v
  · exact .inr h
  · left
    have hp : 0 < k+6*g := by grind only
    constructor
    · apply Classical.byContradiction
      intro hn
      have := Rat.mul_nonneg (a := k+6*g) (b := v-1/7) (by grind only) (by grind only)
      grind only
    · grind only

/-- The first Gram inequality has a strict margin for every interior conductor cap. -/
theorem local_open_shallow {c : Rat} (lo : 0 ≤ c) (hi : c < localCap) :
    let e := (localCap-c)/100
    0 < e ∧ e < localEps ∧ 4*wide+(1+2*e)*(K c wide+3*c) < 2*(1-e) := by
  have sq := Lean.Grind.OrderedRing.sq_nonneg (a := localCap-c)
  dsimp [K,localCap,wide,localEps] at *
  grind only

theorem local_other_tests :
    let c := localCap
    let k := K c wide
    let charge := 1+2*localEps
    let bound := 1-localEps
    let v := tiny
    let a : Rat := 1/8
    4*wide+k+3*c = 2 ∧ 2*A*wide+5*charge*c/2 < 2*bound ∧
    2*wide+charge*c/2 < 1 ∧ wide+charge*c/2 < 1/2 ∧
    (3/4)*(3*a/den v+2*(wide-a)/(1-4*v))+charge*k/(2*(1-6*v)) < bound ∧
    9*a/(4*den v)+charge*k/(1-6*v) < bound ∧ 4*wide*v < 1/500 ∧
    2/500+charge*c/2 < 1/32 ∧ c+1/500 < 1/16 ∧ c+1/500 < 3/5 ∧
    3*c/2 < wide ∧ 3*wide/2+charge*c/2 < 1 ∧ c < 5/26 := by decide +kernel

theorem localized_choice {d theta : Rat} (pos : 0 < d) (cap : d < localCap)
    (window : 2*d < theta-3/5) :
    ∃ c, 0 < c ∧ d < c ∧ c < localCap ∧ 3/5+c < theta-d := by
  let c := (d + min localCap (theta-3/5-d))/2
  have hl : d < min localCap (theta-3/5-d) :=
    Std.lt_min_iff.mpr ⟨cap, by grind only⟩
  have h₁ := Std.min_le_left (a := localCap) (b := theta-3/5-d)
  have h₂ := Std.min_le_right (a := localCap) (b := theta-3/5-d)
  exact ⟨c, by dsimp [c]; grind only, by dsimp [c]; grind only,
    by dsimp [c]; grind only, by dsimp [c]; grind only⟩

theorem deep_sign_budgets :
    let s : Rat := 1/1000
    let v : Rat := 11/100
    let k := 9*R/8+3*s/4
    (1+s)*k*v/(1-6*v) < gap ∧ s+R/2 < v ∧ R+R/2 < 9/25 ∧
    1-R < 1-9/25+R ∧ (1-2/5+1/5 : Rat)=4/5 ∧ (15/19 : Rat)<4/5 := by decide +kernel

/-- The boundary polynomials suffice throughout the two-dimensional deep region. -/
theorem deep_progression_depth {c g : Rat} (low : smallCap ≤ c) (high : c ≤ R)
    (gl : gap ≤ g) (gh : g ≤ c/2) : 0 < deepMargin c g := by
  have p : 0 < deepMargin c gap := every_depth .deepLow low high
  have q : 0 < deepMargin c (c/2) := every_depth .deepHigh low high
  let h := c/2
  let l := gap
  have hl : l < h := by dsimp [l,h,smallCap,gap] at *; grind only
  have left := Rat.mul_nonneg (a := h-g) (b := deepMargin c l) (by dsimp [h]; grind only) (by exact Std.le_of_lt p)
  have right := Rat.mul_nonneg (a := g-l) (b := deepMargin c h) (by dsimp [l]; grind only) (by exact Std.le_of_lt q)
  have wedge := Rat.mul_nonneg (a := g-l) (b := h-g) (by dsimp [l]; grind only) (by dsimp [h]; grind only)
  have curve := Rat.mul_nonneg (Std.le_of_lt (show 0 < h-l by grind only)) wedge
  have identity : (h-l)*deepMargin c g =
      (h-g)*deepMargin c l+(g-l)*deepMargin c h+(51/8)*(h-l)*(g-l)*(h-g) := by
    unfold deepMargin poleCut; grind only
  have pos : 0 < (h-l)*deepMargin c g := by
    by_cases eg : g=h
    · subst g
      exact Rat.mul_pos (by grind only) q
    · have ng : 0 < h-g := by dsimp [h] at *; grind only
      have := Rat.mul_pos ng p
      dsimp [l] at left right wedge curve identity ⊢
      grind only
  exact (Rat.mul_pos_iff_of_pos_left (show 0 < h-l by grind only)).mp pos

inductive DeepBand where | first | second | third | fourth deriving Repr, DecidableEq

def deepEdges : DeepBand → Rat × Rat
  | .first => (9/40,1/4)
  | .second => (1/4,7/25)
  | .third => (7/25,8/25)
  | .fourth => (8/25,9/25)

theorem deep_regular_sup (b : DeepBand) :
    let (a,w) := deepEdges b
    let v := gap/(K R w+6*gap)
    0 < v ∧ v < 1/7 ∧ a/2+(1-2*w)*v > 3*R/4 ∧
    a/2+(1-A*w)/5 > 3*R/4 ∧ a/2+1/2-w > 3*R/4 := by cases b <;> decide +kernel

theorem deep_scales :
    let a : Rat := 9/40
    let b : Rat := 27/100
    4*a+K R a+3*R < 2 ∧ 2*A*a+5*R/2 < 2 ∧ 2*a+R/2 < 1 ∧
    2*R+R/2 < 2*b ∧ b-smallCap < poleCut gap ∧ 2*poleCut (R/2) < 1-R ∧
    R/2+1/100000 < 1/7 ∧ R+poleCut (R/2) < wide ∧ R < b ∧
    3*b/2+R/2 < 1 ∧ (19/4)*R=1 ∧ 1-R=15/19 := by decide +kernel

theorem progression_rate (c g : Rat) :
    1-c+2*g-2*(g+(R-c)/2+1/100000) = 1-R-2/100000 := by grind only

def adaptiveEndpoint (c : Rat) : Prop :=
  let w := adaptiveWidth c
  let k := K c w
  let v := tiny
  let mark := c+3/1000
  let cut := 2*c+15/1000
  let s : Rat := 1/100
  let low := (3/4)*(3*cut/den v+2*(w-cut)/(1-4*v))
  let linear := (3/4)*((c+s)/(1-2*v)+2*s/den v)
  4*w+k+3*c=2 ∧ 2*A*w+5*nu*c/2 < 2*U ∧ 2*w+nu*c/2 < 1 ∧
    w+nu*c/2 < 1/2 ∧ low+nu*k/(2*(1-6*v)) < U ∧
    linear+nu*(9*c/8+3*s/4)/(1-6*v) < U ∧ 4*w*v+nu*k*v/(1-6*v)<s ∧
    4*w*v < 1/500 ∧ c+1/500 < mark ∧ c+1/500 < 3/5 ∧
    2/500+nu*c/2 < (cut-mark)/2 ∧ 3*c/2 < w ∧ 3*w/2+nu*c/2 < 1

instance (c : Rat) : Decidable (adaptiveEndpoint c) := by unfold adaptiveEndpoint; infer_instance

theorem adaptive_endpoints : adaptiveEndpoint localCap ∧ adaptiveEndpoint (3/20) ∧
    adaptiveWidth localCap=wide ∧ (16/109 : Rat)<3/20 := by decide +kernel

/-- Every remaining scalar test at the limiting width is affine in the cap.
The same interpolation applies to each cleared depth test at fixed depth. -/
theorem affine_positive {a b c intercept slope : Rat} (low : a ≤ c) (high : c ≤ b)
    (first : 0 < intercept+slope*a) (last : 0 < intercept+slope*b) :
    0 < intercept+slope*c := by
  by_cases sign : 0 ≤ slope
  · have := Rat.mul_nonneg sign (show 0 ≤ c-a by grind only); grind only
  · have := Rat.mul_nonneg (show 0 ≤ -slope by grind only) (show 0 ≤ b-c by grind only); grind only

def AdaptiveCut (d theta c : Rat) : Prop :=
  0 < c ∧ d < c ∧ c < 3/20 ∧ 3/5+c < theta-d ∧ 11/19+71*c/38 < theta-d

theorem adaptive_choice {d theta : Rat} (pos : 0 < d) (thetaBound : theta ≤ 1)
    (slack : 2*d < theta-3/5) (width : 109*d < 38*theta-22) :
    ∃ c, AdaptiveCut d theta c := by
  let top := min (3/20 : Rat) (min (theta-d-3/5) ((38*(theta-d)-22)/71))
  have sep : d < top := Std.lt_min_iff.mpr ⟨by grind only,
    Std.lt_min_iff.mpr ⟨by grind only, by grind only⟩⟩
  have h₁ := Std.min_le_left (a := (3/20 : Rat)) (b := min (theta-d-3/5) ((38*(theta-d)-22)/71))
  have h₂ := Std.min_le_right (a := (3/20 : Rat)) (b := min (theta-d-3/5) ((38*(theta-d)-22)/71))
  have h₃ := Std.min_le_left (a := theta-d-3/5) (b := (38*(theta-d)-22)/71)
  have h₄ := Std.min_le_right (a := theta-d-3/5) (b := (38*(theta-d)-22)/71)
  exact ⟨(d+top)/2, by unfold AdaptiveCut; dsimp [top] at *; grind only⟩

def TwoTierCut (d theta c : Rat) : Prop :=
  0 < d ∧ d < c ∧ c ≤ smallCap ∧ 603/1000+c < theta-d ∧
    ∀ i : Band, let row := smallRing i
      1-row.a+(1-2*row.l)*c < theta-d ∧ 1-2*row.a+(2-row.l)*c < theta-d

theorem two_tier_window_sample : TwoTierCut (11/80) (9/10) (139/1000) := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro i; cases i <;> decide +kernel

end SubFourFifthsEffective1Plus1.Schedule
