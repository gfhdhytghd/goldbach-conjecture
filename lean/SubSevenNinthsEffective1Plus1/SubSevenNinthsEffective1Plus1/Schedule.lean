import Std
import Init.Grind.Ordered.Field

namespace SubSevenNinthsEffective1Plus1.Schedule

abbrev R : Rat := 16/67
abbrev A : Rat := 12/5
abbrev core : Rat := 13/50
abbrev wide : Rat := 2/5
abbrev gap : Rat := 1/20
abbrev eps : Rat := 1/1000000
abbrev U : Rat := 1-eps
abbrev nu : Rat := 1+2*eps
abbrev tiny : Rat := 1/1000
abbrev switchDepth : Rat := 19/125
abbrev localCap : Rat := 4/165
abbrev localEps : Rat := 1/4000

def K (r w : Rat) := 3*(3*r+2*w)/8
def den (v : Rat) := (1-2*v)*(1-4*v)

abbrev zeta : Rat := 1/10000000
abbrev sigma : Rat := 83/1000
abbrev alpha : Rat := 987/1000
abbrev beta : Rat := 477/100
abbrev linearCap : Rat := 19/100
def depth (c g : Rat) := g+(R-c)/2+zeta
def geo (c t : Rat) := 9*c/8+3*t/4
def deepMargin (c g : Rat) := g-(geo c (sigma*c)+6*g)*depth c g
def winMargin (z h : Rat) := h-((3/20)*(9*z/8+6*h)+3*(201/1000)/4)*(h+(1-z)/2+1/1000)
def adaptiveWidth (c : Rat) := 8/19-33*c/38

inductive Regime where | moderate | localized | adaptiveLow | adaptiveHigh
  deriving Repr, DecidableEq
inductive Test where | intercept | ratio | absolute | ratioAbs | blended | fixed
  deriving Repr, DecidableEq
inductive Strip where | pair | deepLow | deepHigh | winLow | winHigh | linear (branch : Regime) (test : Test)
  deriving Repr, DecidableEq

structure Parameters where
  c : Rat
  g : Rat
  w : Rat
  loss : Rat
  mid : Rat

def params : Regime → Parameters
  | .moderate => ⟨R,gap,3/10,eps,1/3⟩
  | .localized => ⟨localCap,localCap/2,wide,localEps,1/3⟩
  | .adaptiveLow => ⟨localCap,localCap/2,adaptiveWidth localCap,eps,1/3⟩
  | .adaptiveHigh => ⟨3/20,3/40,adaptiveWidth (3/20),eps,1/3⟩

def cross (p : Parameters) := p.g/(9*p.c/8+6*p.g)

def edges : Strip → Rat × Rat
  | .pair => (0,tiny)
  | .deepLow | .deepHigh => (2*gap,R)
  | .winLow | .winHigh => (1/2,1)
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
  | .winLow, z => winMargin z (1/4)
  | .winHigh, z => winMargin z (z/2)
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
  | pair | deepLow | deepHigh | winLow | winHigh => decide +kernel
  | linear b t => cases b <;> cases t <;> decide +kernel

set_option maxHeartbeats 1500000 in
theorem interpolate (s : Strip) (v : Rat) :
    let (a,b) := edges s
    (b-a)^3 * surplus s v = bern (coeffs s) (b-v) (v-a) := by
  cases s with
  | pair => simp only [edges, coeffs, bern, surplus, K, den]; grind only
  | deepLow | deepHigh => simp only [edges, coeffs, bern, surplus, deepMargin, geo, depth]; grind only
  | winLow | winHigh => simp only [edges, coeffs, bern, surplus, winMargin]; grind only
  | linear b t => cases t <;> simp only [edges, coeffs, bern, surplus, den] <;> grind only

theorem edges_increase (s : Strip) : (edges s).1 < (edges s).2 := by
  cases s with
  | pair | deepLow | deepHigh | winLow | winHigh => decide +kernel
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
    3*c/2 < wide ∧ 3*wide/2+charge*c/2 < 1 ∧ (33/8)*c < 1 := by decide +kernel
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
    adaptiveWidth localCap=wide ∧ (33/8 : Rat)*R < 1 := by decide +kernel

/-- Every remaining scalar test at the limiting width is affine in the cap.
The same interpolation applies to each cleared depth test at fixed depth. -/
theorem affine_positive {a b c intercept slope : Rat} (low : a ≤ c) (high : c ≤ b)
    (first : 0 < intercept+slope*a) (last : 0 < intercept+slope*b) :
    0 < intercept+slope*c := by
  by_cases sign : 0 ≤ slope
  · have := Rat.mul_nonneg sign (show 0 ≤ c-a by grind only); grind only
  · have := Rat.mul_nonneg (show 0 ≤ -slope by grind only) (show 0 ≤ b-c by grind only); grind only


structure Ring where
  a : Rat
  b : Rat
  gain : Rat

inductive Moderate where | one | two | three | four
def ordinary : Moderate → Ring
  | .one => ⟨core,7/25,9/20⟩
  | .two => ⟨7/25,3/10,2/5⟩
  | .three => ⟨3/10,8/25,3/10⟩
  | .four => ⟨8/25,7/20,1/4⟩

theorem decoupled_annulus (i : Moderate) :
    let ⟨a,b,l⟩ := ordinary i
    a < b ∧ b ≤ wide ∧ 0 < l ∧ l < 1/2 ∧
    2*b+l*(K R b+6*gap) < U ∧ A*b+5*l*gap < U ∧ b+l*gap < 1/2 ∧
    4*b+2*l*(K R b+6*gap)<2*U ∧ 2*A*b+10*l*gap<2*U ∧ 2*b+2*l*gap<1 ∧
    R < a-(2-4*l)*gap ∧ R < 2*a-(2-2*l)*gap ∧
    (a+b)/2+l*gap < 1 ∧ 3*b+2*l*gap < 2 := by cases i <;> decide +kernel

theorem ordinary_core :
    let w := core
    let e : Rat := 3/10
    let s : Rat := 1/100
    let v := tiny
    4*w+nu*(K R w+6*gap)<2*U ∧ 2*A*w+5*nu*gap<2*U ∧ 2*w+nu*gap<1 ∧
    (3/4)*((R+s)/(1-2*v)+2*s/den v)+nu*(9*R/8+3*s/4)/(1-6*v)<U ∧
    4*e*v+nu*K R e*v/(1-6*v)<s ∧ e+nu*gap<1/2 ∧ 3*e/2+nu*gap<1 ∧
    R<2*e-R-2*gap ∧ R+gap<e ∧ R<7/20-2*gap := by decide +kernel

/-- Endpoint interpolation for a concave quadratic, including a collapsed interval. -/
theorem concave_positive (f : Rat → Rat) {l h g curvature : Rat}
    (gl : l ≤ g) (gh : g ≤ h) (p : 0 < f l) (q : 0 < f h) (cc : 0 ≤ curvature)
    (id : (h-l)*f g = (h-g)*f l+(g-l)*f h+curvature*(h-l)*(g-l)*(h-g)) :
    0 < f g := by
  by_cases eql : g = l
  · simpa [eql] using p
  have lt : l < g := by grind only
  have dh : 0 < h-l := by grind only
  have left := Rat.mul_nonneg (show 0 ≤ h-g by grind only) (Std.le_of_lt p)
  have right := Rat.mul_pos (show 0 < g-l by grind only) q
  have curve := Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg cc (Std.le_of_lt dh))
      (show 0 ≤ g-l by grind only)) (show 0 ≤ h-g by grind only)
  apply (Rat.mul_pos_iff_of_pos_left dh).mp
  grind only

theorem deep_small_frequency {c g : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R)
    (gl : gap ≤ g) (gh : g ≤ c/2) : 0 < deepMargin c g := by
  apply concave_positive (deepMargin c) gl gh (every_depth .deepLow lo hi)
      (every_depth .deepHigh lo hi) (show (0 : Rat) ≤ 6 by decide)
  unfold deepMargin geo depth; grind only

def largeSurplus (c g t : Rat) :=
  (2*t-2*depth c g)*(geo c t+6*g)+(2-alpha*c-beta*t)*g

theorem linear_constants :
    let v := R/2+zeta
    0 < 1-4*v ∧ v < 1/7 ∧ 3/(4*(1-2*v)) < alpha ∧
    3*(3-4*v)/(4*den v) < beta ∧ (alpha+beta*sigma)*v < 2*sigma ∧
    2*(9*(2*gap)/8+6*gap)-3*v/2-beta*gap > 0 ∧
    0 < 2-alpha*R-beta*linearCap := by decide +kernel

/-- The weight already covers the shallow-family count at the conductor split.
Its cleared surplus increases to the right of that split. -/
theorem deep_large_frequency {c g t : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R)
    (gl : gap ≤ g) (gh : g ≤ c/2) (start : sigma*c ≤ t) :
    0 < largeSurplus c g t := by
  let s := sigma*c
  let v := depth c g
  have vmax : v ≤ R/2+zeta := by dsimp [v,depth]; grind only
  have kpos : 0 ≤ geo c s := by dsimp [geo,s,sigma,gap] at *; grind only
  have small := deep_small_frequency lo hi gl gh
  have extra : 0 < 2*s-(alpha*c+beta*s)*v := by
    have room : 0 < 2*sigma-(alpha+beta*sigma)*(R/2+zeta) := by decide +kernel
    have pos := Rat.mul_pos (show 0 < c by dsimp [gap] at *; grind only) room
    have mult := Rat.mul_nonneg (a := alpha*c+beta*s) (b := R/2+zeta-v)
      (by dsimp [s,sigma,alpha,beta,gap] at *; grind only) (by grind only)
    dsimp [s,sigma,alpha,beta] at *; grind only
  have geom : 0 < geo c s+6*g := by dsimp [gap] at *; grind only
  have paid := Rat.mul_pos geom extra
  have damp : 0 < 2-alpha*c-beta*s := by dsimp [s,alpha,beta,sigma,R] at *; grind only
  have supp : 0 < g-(geo c s+6*g)*v := small
  have keep := Rat.mul_pos damp supp
  have atStart : 0 < largeSurplus c g s := by
    unfold largeSurplus; dsimp [v] at *; grind only
  have deriv : 0 ≤ 9*c/4+(12-beta)*g-3*v/2+3*(t+s)/2 := by
    dsimp [s,v,depth,alpha,beta,sigma,R,gap,zeta] at *; grind only
  have inc := Rat.mul_nonneg (a := t-s) (b := 9*c/4+(12-beta)*g-3*v/2+3*(t+s)/2)
    (by change 0 ≤ t-sigma*c; grind only) deriv
  unfold largeSurplus geo at *; dsimp [v] at *; grind only

theorem progression_rate (c g : Rat) :
    1-c+2*g-2*depth c g = 1-R-2*zeta := by unfold depth; grind only

/-- Both ramified and unramified real slots can use the same angular sieve length. -/
theorem retained_scales {c g : Rat} (cl : 2*gap ≤ c) (ch : c ≤ R) (_gl : 0 ≤ g) (gh : g ≤ c/2) :
    let e := min (31/100 : Rat) (c+linearCap)
    c < e ∧ e-c ≤ linearCap ∧ R < 2*e-c-g ∧ R < 2*linearCap-g ∧
    c+linearCap < 1/2 ∧ 2*linearCap < 1-c ∧ 3*e/2+g < 1 ∧
    R < wide-g ∧ c+2*(27/100)<1 ∧ c+2*g<1 := by
  simp only [Rat.min_def]
  split <;> dsimp [gap,linearCap,R,wide] at * <;> grind only

/-- The folded small-overlap core and the divisor-restricted large-overlap core. -/
theorem core_overlap {c : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R) :
    let w : Rat := 1/5
    let b : Rat := 27/100
    let f := 2*b-c+1/20
    4*w+K c w+3*c<2 ∧ c/2<(2-2*A*w)/5 ∧ c/2<1-2*w ∧
    A*f+3*(2*c+2*b+1/20)/8+3*c<2 ∧ c/2<(2-A*f)/5 ∧ c/2<1-f ∧
    3*b+c/2<2 := by dsimp [K,A,gap,R] at *; grind only

inductive DeepBand where | a | b | c | d | e | f | g | h | i | j | k | l
def deepRing : DeepBand → Ring
  | .a => ⟨1/5,21/100,1/20⟩
  | .b => ⟨21/100,23/100,1/20⟩
  | .c => ⟨23/100,1/4,1/20⟩
  | .d => ⟨1/4,27/100,1/20⟩
  | .e => ⟨27/100,274/1000,0⟩
  | .f => ⟨274/1000,282/1000,0⟩
  | .g => ⟨282/1000,295/1000,0⟩
  | .h => ⟨295/1000,31/100,0⟩
  | .i => ⟨31/100,33/100,0⟩
  | .j => ⟨33/100,35/100,0⟩
  | .k => ⟨35/100,38/100,0⟩
  | .l => ⟨38/100,2/5,0⟩

def arcMargin (w : Ring) (g : Rat) :=
  (w.a+w.gain-R-g)*(K R w.b+6*g)+2*(1-2*w.b)*g

theorem deep_annulus (band : DeepBand) {g : Rat} (gl : gap ≤ g) (gh : g ≤ R/2) :
    let w := deepRing band
    0 < arcMargin w g ∧ R+g < w.a+w.gain+2*(1-A*w.b)/5 ∧
      R+g < w.a+w.gain+1-2*w.b := by
  let w := deepRing band
  have ends : 0 < arcMargin w gap ∧ 0 < arcMargin w (R/2) ∧
      3*R/2 < w.a+w.gain+2*(1-A*w.b)/5 ∧ 3*R/2 < w.a+w.gain+1-2*w.b := by
    cases band <;> decide +kernel
  have h := concave_positive (arcMargin w) gl gh ends.1 ends.2.1 (show (0 : Rat) ≤ 6 by decide)
    (by unfold arcMargin; grind only)
  exact ⟨h,by have := ends.2.2.1; change R+g < w.a+w.gain+2*(1-A*w.b)/5; grind only,
    by have := ends.2.2.2; change R+g < w.a+w.gain+1-2*w.b; grind only⟩

theorem window_depth {z h : Rat} (cl : 1/2 ≤ z) (ch : z ≤ 1) (gl : 1/4 ≤ h) (gh : h ≤ z/2) :
    0 < winMargin z h := by
  apply concave_positive (winMargin z) gl gh (every_depth .winLow cl ch)
    (every_depth .winHigh cl ch) (show (0 : Rat) ≤ 9/10 by decide +kernel)
  unfold winMargin; grind only

def WindowCut (d theta c : Rat) : Prop :=
  0 < c ∧ d < c ∧ c < 3/20 ∧ 3/5+c/2 < theta-d ∧ 11/19+26*c/19 < theta-d

theorem window_choice {d theta : Rat} (pos : 0 < d) (cap : d < 3/20)
    (edge : 3*d < 2*(theta-3/5)) (wide : 45*d < 19*theta-11) :
    ∃ c, WindowCut d theta c := by
  let top := min (3/20 : Rat) (min (2*(theta-d-3/5)) ((19*(theta-d)-11)/26))
  have sep : d < top := Std.lt_min_iff.mpr ⟨cap, Std.lt_min_iff.mpr ⟨by grind only, by grind only⟩⟩
  have a := Std.min_le_left (a := (3/20 : Rat)) (b := min (2*(theta-d-3/5)) ((19*(theta-d)-11)/26))
  have b := Std.min_le_right (a := (3/20 : Rat)) (b := min (2*(theta-d-3/5)) ((19*(theta-d)-11)/26))
  have t := Std.min_le_left (a := 2*(theta-d-3/5)) (b := (19*(theta-d)-11)/26)
  have u := Std.min_le_right (a := 2*(theta-d-3/5)) (b := (19*(theta-d)-11)/26)
  exact ⟨(d+top)/2, by unfold WindowCut; dsimp [top] at *; grind only⟩

theorem window_sample : WindowCut (29/1000) (13/20) (3/100) ∧
    (13/20 : Rat)-29/1000 = 621/1000 := by unfold WindowCut; decide +kernel

end SubSevenNinthsEffective1Plus1.Schedule

