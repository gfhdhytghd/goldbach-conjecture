import Std
import Init.Grind.Ordered.Field

namespace Sub723EffectiveGoldbach1Plus1.Schedule

abbrev R : Rat := 5/18
abbrev A : Rat := 12/5
abbrev core : Rat := 57/200
abbrev wide : Rat := 5/12
abbrev transition : Rat := 9/25
abbrev mesh : Rat := 1/1000
abbrev gap : Rat := 1/20
abbrev eps : Rat := 1/1000000
abbrev U : Rat := 1-eps
abbrev nu : Rat := 1+2*eps
abbrev tiny : Rat := 1/1000
abbrev switchDepth : Rat := 19/125
abbrev zeta : Rat := 1/1000000
abbrev cut : Rat := 3/200
abbrev alpha : Rat := 25/24
abbrev beta : Rat := 23/4
abbrev linearCap : Rat := 21/100
abbrev winCap : Rat := 2/25

def K (c b : Rat) := 3*(3*c+2*b)/8
def den (u : Rat) := (1-2*u)*(1-4*u)
def start (c : Rat) := 29/100+c/5
def depth (c g : Rat) := g+(R-c)/2+zeta
def price (c g t : Rat) := 2*(c+t)+2*g
def smallMargin (c g : Rat) := g-price c g cut*depth c g
def bigMargin (c g t : Rat) := (2*t-2*depth c g)*price c g t+(2-alpha*c-beta*t)*g
def foldedMargin (x g : Rat) := (x-R-g)*2*(x+mesh+g)+2*(1-2*(x+mesh))*g
def width (c : Rat) := 5/12-c/4
abbrev fixedA : Rat := 7/3

inductive Regime where | ordinary | window
inductive Test where | intercept | ratio | absolute | ratioAbs | blended | fixed
inductive Segment where | first | second | third | fourth | fifth
inductive Side where | low | high
inductive Strip where
  | pair | folded (s : Side) | small (p : Segment) (s : Side) | big (p : Segment) (s : Side)
  | linear (r : Regime) (t : Test) | uniformBlend | gramLow | gramMid

def cuts : Segment → Rat × Rat
  | .first => (2*gap,13/100)
  | .second => (13/100,3/20)
  | .third => (3/20,17/100)
  | .fourth => (17/100,1/5)
  | .fifth => (1/5,R)

def side : Side → Rat → Rat
  | .low, _ => gap
  | .high, c => c/2

structure Parameters where
  c : Rat
  g : Rat
  w : Rat
  loss : Rat

def params : Regime → Parameters
  | .ordinary => ⟨R,gap,33/100,eps⟩
  | .window => ⟨winCap,winCap/8,width winCap,eps*winCap⟩

def cross (p : Parameters) := p.g/(9*p.c/8+6*p.g)
def edges : Strip → Rat × Rat
  | .pair => (0,tiny)
  | .folded _ => (2*gap,R)
  | .small p _ | .big p _ => cuts p
  | .uniformBlend => (switchDepth,1/3)
  | .gramLow => (0,3/50)
  | .gramMid => (3/50,39/400)
  | .linear b t =>
    let p := params b
    match t with
    | .intercept | .ratio => (tiny,cross p)
    | .absolute | .ratioAbs => (cross p,switchDepth)
    | .blended => (switchDepth,1/3)
    | .fixed => (1/3,1/2)

def surplus : Strip → Rat → Rat
  | .pair, v => 4*den v*(U*(1-6*v)-nu*K R core/2)-3*core*(3-4*v)*(1-6*v)
  | .folded s,c => foldedMargin (start c) (side s c)
  | .small _ s,c => smallMargin c (side s c)
  | .big _ s,c => bigMargin c (side s c) cut-1/1000
  | .gramLow,v => (1-6*v)*(8*(1-eps*winCap)*den v-3*wide*(3-4*v))
       -4*(1+2*eps*winCap)*K winCap wide*den v
  | .gramMid,v => 4*den v*(2*(1-eps*winCap)*v-(1+2*eps*winCap)*winCap/2)
       -3*width winCap*(3-4*v)*v
  | .uniformBlend,v => (2-A*v)*((1-eps*winCap)*v-(1+2*eps*winCap)*winCap/8)-v
  | .linear b t,v =>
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
  | pair | uniformBlend | gramLow | gramMid => decide +kernel
  | folded s => cases s <;> decide +kernel
  | small p s | big p s => cases p <;> cases s <;> decide +kernel
  | linear b t => cases b <;> cases t <;> decide +kernel

set_option maxHeartbeats 1800000 in
theorem interpolate (s : Strip) (v : Rat) :
    let (a,b) := edges s
    (b-a)^3 * surplus s v = bern (coeffs s) (b-v) (v-a) := by
  cases s with
  | pair | uniformBlend | gramLow | gramMid => simp only [edges,coeffs,bern,surplus,K,den]; grind only
  | folded s => cases s <;> simp only [edges,coeffs,bern,surplus,foldedMargin,start,side] <;> grind only
  | small p s | big p s =>
    cases p <;> cases s <;>
      simp only [cuts,edges,coeffs,bern,surplus,side,smallMargin,bigMargin,price,depth] <;> grind only
  | linear b t => cases t <;> simp only [edges,coeffs,bern,surplus,den] <;> grind only

theorem edges_increase (s : Strip) : (edges s).1 < (edges s).2 := by
  cases s with
  | pair | uniformBlend | gramLow | gramMid => decide +kernel
  | folded s => cases s <;> decide +kernel
  | small p s | big p s => cases p <;> cases s <;> decide +kernel
  | linear b t => cases b <;> cases t <;> decide +kernel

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

theorem depth_transitions (b : Regime) :
    let p := params b
    tiny < cross p ∧ cross p < 1/7 ∧ cross p < switchDepth ∧ switchDepth < 1/3 ∧
    9*p.c/8/(1-6*cross p) = p.g/cross p := by cases b <;> decide +kernel

structure Ring where
  a : Rat
  b : Rat
  gain : Rat

inductive Moderate where | a | b | c | d | e | f | g | h
def ordinary : Moderate → Ring
  | .a => ⟨core,29/100,48/100⟩
  | .b => ⟨29/100,3/10,46/100⟩
  | .c => ⟨3/10,315/1000,41/100⟩
  | .d => ⟨315/1000,33/100,35/100⟩
  | .e => ⟨33/100,345/1000,30/100⟩
  | .f => ⟨345/1000,36/100,24/100⟩
  | .g => ⟨36/100,375/1000,15/100⟩
  | .h => ⟨375/1000,38/100,8/100⟩

theorem decoupled_annulus (i : Moderate) :
    let ⟨a,b,l⟩ := ordinary i
    a < b ∧ b ≤ wide ∧ 0 < l ∧ l < 1/2 ∧
    2*b+l*(K R b+6*gap) < U ∧ A*b+5*l*gap < U ∧ b+l*gap < 1/2 ∧
    4*b+2*l*(K R b+6*gap)<2*U ∧ 2*A*b+10*l*gap<2*U ∧ 2*b+2*l*gap<1 ∧
    R < a-(2-4*l)*gap ∧ R < 2*a-(2-2*l)*gap ∧
    (a+b)/2+l*gap < 1 ∧ 3*b+2*l*gap < 2 := by cases i <;> decide +kernel

theorem ordinary_core :
    let e : Rat := 33/100
    let s : Rat := 1/100
    let v := tiny
    4*core+nu*(K R core+6*gap)<2*U ∧ 2*A*core+5*nu*gap<2*U ∧ 2*core+nu*gap<1 ∧
    (3/4)*((R+s)/(1-2*v)+2*s/den v)+nu*(9*R/8+3*s/4)/(1-6*v)<U ∧
    4*e*v+nu*K R e*v/(1-6*v)<s ∧ e+nu*gap<1/2 ∧ 3*e/2+nu*gap<1 ∧
    R<2*e-R-2*gap ∧ R+gap<e ∧ R<19/50-2*gap := by decide +kernel

theorem segment_cover {c : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R) :
    ∃ p, (cuts p).1 ≤ c ∧ c ≤ (cuts p).2 := by
  by_cases a : c ≤ 13/100
  · exact ⟨.first,lo,a⟩
  by_cases b : c ≤ 3/20
  · exact ⟨.second,by change 13/100 ≤ c; grind only,b⟩
  by_cases e : c ≤ 17/100
  · exact ⟨.third,by change 3/20 ≤ c; grind only,e⟩
  by_cases f : c ≤ 1/5
  · exact ⟨.fourth,by change 17/100 ≤ c; grind only,f⟩
  exact ⟨.fifth,by change 1/5 ≤ c; grind only,hi⟩

theorem deep_small_frequency {c g : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R)
    (gl : gap ≤ g) (gh : g ≤ c/2) : 0 < smallMargin c g := by
  obtain ⟨p,l,h⟩ := segment_cover lo hi
  apply concave_positive (smallMargin c) gl gh (every_depth (.small p .low) l h)
    (every_depth (.small p .high) l h) (show (0 : Rat) ≤ 2 by decide)
  unfold smallMargin price depth; grind only

theorem deep_large_frequency {c g t : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R)
    (gl : gap ≤ g) (gh : g ≤ c/2) (tl : cut ≤ t) : 0 < bigMargin c g t := by
  obtain ⟨p,l,h⟩ := segment_cover lo hi
  have atCut : 0 < bigMargin c g cut-1/1000 := by
    apply concave_positive (fun y => bigMargin c y cut-1/1000) gl gh
      (every_depth (.big p .low) l h) (every_depth (.big p .high) l h) (show (0 : Rat) ≤ 4 by decide)
    unfold bigMargin price depth; grind only
  let deriv := 4*c+(4-beta)*g-4*depth c g+8*cut
  have lb : 0 ≤ deriv+1/8 := by dsimp [deriv,depth,gap,beta,cut,R,zeta] at *; grind only
  have slope := Rat.mul_nonneg lb (show 0 ≤ t-cut by grind only)
  have square := Lean.Grind.OrderedRing.sq_nonneg (a := t-cut-1/64)
  dsimp [deriv,bigMargin,price,depth] at *
  grind only

theorem linear_constants :
    let v := R/2+zeta
    0 < 1-4*v ∧ v < 1/5 ∧ 3/(4*(1-2*v)) < alpha ∧
    3*(3-4*v)/(4*den v) < beta ∧ 0 < 2-alpha*R-beta*linearCap ∧
    (87/25 : Rat)*R = 29/30 ∧ 1-R = 13/18 ∧ wide = 5/12 := by decide +kernel

theorem progression_rate (c g : Rat) :
    1-c+2*g-2*depth c g = 1-R-2*zeta := by unfold depth; grind only

theorem retained_scales {c g : Rat} (cl : 2*gap ≤ c) (ch : c ≤ R) (_gl : 0 ≤ g) (gh : g ≤ c/2) :
    let e := min (7/20 : Rat) (c+linearCap)
    c < e ∧ e-c ≤ linearCap ∧ R < 2*e-c-g ∧ R < 2*linearCap-g ∧
    c+linearCap < 1/2 ∧ 2*linearCap < 1-c ∧ 3*e/2+g < 1 ∧
    R ≤ wide-g ∧ c+2*transition<1 ∧ c+2*g<1 := by
  simp only [Rat.min_def]
  split <;> dsimp [gap,linearCap,wide,transition,R] at * <;> grind only

/-- Common modulus repulsion is uniform to depth 1/2. -/
theorem core_overlap {c s g : Rat} (cl : 2*gap ≤ c) (ch : c ≤ R) (sl : 0 ≤ s)
    (sh : s ≤ c) (gh : g ≤ c/2) :
    let b := start c-s
    let f := 2*b-c+s
    0 < b ∧ b < transition ∧ A*f+2*(b+s)+2*g < 2 ∧ g < 1-f ∧ 3*b+g < 2 := by
  dsimp [start,A,transition,gap,R] at *; grind only

theorem folded_start {c g : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R)
    (gl : gap ≤ g) (gh : g ≤ c/2) : 0 < foldedMargin (start c) g := by
  apply concave_positive (foldedMargin (start c)) gl gh (every_depth (.folded .low) lo hi)
    (every_depth (.folded .high) lo hi) (show (0 : Rat) ≤ 2 by decide)
  unfold foldedMargin; grind only

/-- Applies to every adjacent pair of levels, including a shortened final interval. -/
theorem folded_annulus {c g s a b : Rat} (lo : 2*gap ≤ c) (hi : c ≤ R)
    (gl : gap ≤ g) (gh : g ≤ c/2) (sl : 0 ≤ s) (al : start c ≤ a+s)
    (ab : a ≤ b) (step : b ≤ a+mesh) (cap : b ≤ wide) :
    0 < (a+s-R-g)*(2*(b+s)+2*g)+2*(1-2*b)*g ∧
      R+g < a+s+2*(1-fixedA*b)/5 ∧ R+g < a+s+1-2*b := by
  let x := a+s
  let z := start c
  have head := folded_start lo hi gl gh
  have inc := Rat.mul_nonneg (a := x-z) (b := 2*(x+z)+2*mesh-2*R-4*g)
    (by dsimp [x,z]; grind only)
    (by dsimp [x,z,start,mesh,R,gap] at *; grind only)
  have hx : 0 < foldedMargin x g := by dsimp [foldedMargin,x,z] at *; grind only
  have test : 0 < (a+s-R-g)*(2*(b+s)+2*g)+2*(1-2*b)*g := by
    by_cases early : a+s ≤ R+g
    · have m := Rat.mul_nonneg (a := x+mesh-b-s) (b := R+g-x)
        (by dsimp [x]; grind only) (by dsimp [x]; grind only)
      have n := Rat.mul_nonneg (a := x+mesh-b) (b := g)
        (by dsimp [x]; grind only) (by dsimp [gap] at *; grind only)
      dsimp [foldedMargin,x] at *; grind only
    · have p := Rat.mul_nonneg (a := a+s-R-g) (b := 2*(b+s)+2*g)
        (by grind only) (by dsimp [start,R,gap] at *; grind only)
      have q := Rat.mul_pos (a := 1-2*b) (b := g)
        (by dsimp [wide] at *; grind only) (by dsimp [gap] at *; grind only)
      grind only
  refine ⟨test,?_,?_⟩ <;> dsimp [start,R,fixedA,gap,mesh,wide] at * <;> grind only

/-- A dyadic denominator bin with overlapping images still saves 1-2b+j. -/
theorem crowded_sector {a b j g : Rat} (hj : 0 ≤ j) (step : b ≤ a+mesh)
    (cap : b ≤ wide) (gh : g ≤ R/2) : R+g < a+1-2*b+j := by
  dsimp [R,mesh,wide] at *; grind only

theorem outer_barrier (r : Rat) : 3*r/2 < wide ↔ r < R := by
  dsimp [R,wide]; constructor <;> intro h <;> grind only

theorem endpoint_example : (1 : Rat)-4999/18000 = 13001/18000 ∧
    wide-3*(4999/18000)/2 = 1/12000 ∧ 13001/18000 < (723/1000 : Rat) ∧
    R < (7/25 : Rat) := by decide +kernel

/-- Above q-aspect saturation, the generic pointwise term in MPR is constant. -/
theorem plateau {r : Rat} (hr : 7/25 ≤ r) : wide-3*r/2 ≤ -1/300 := by
  unfold wide; grind only

theorem window_gram_upper {C v : Rat} (cc : C ≤ winCap) (cp : 0 ≤ C)
    (vl : 39/400 ≤ v) :
    (1+2*eps*winCap)*C/2 < (2*(1-eps*winCap)-4*width C)*v := by
  have h := Rat.mul_nonneg (a := v-39/400) (b := 2*(1-eps*winCap)-4*width C)
    (by grind only) (by dsimp [width,winCap,eps] at *; grind only)
  dsimp [winCap,eps,width] at *; grind only

theorem window_bulk {C c g s : Rat} (cp : 0 < C) (cc : C ≤ winCap) (ch : c ≤ C)
    (gh : g ≤ c/2) (sp : 0 ≤ s) (sh : s ≤ c) :
    let b := width C-s
    let f := 2*b-c+s
    0 < b ∧ A*f+5*g<2 ∧ f+g<1 ∧ 3*b+g<2 ∧ c+2*wide<1 ∧
    2*A*width C+5*(1+2*eps*winCap)*C/8 < 2*(1-eps*C) ∧
    A*width C+3*(1+2*eps*winCap)*C/8 < 1-eps*C := by
  dsimp [A,width,winCap,wide,eps] at *; grind only

theorem window_marking :
    let u := 1-eps*winCap
    let charge := 1+2*eps*winCap
    let a : Rat := 15/100
    let mark : Rat := 9/100
    let v := tiny
    let k := K winCap wide
    (3/4)*(3*a/den v+2*(wide-a)/(1-4*v))+charge*k/(2*(1-6*v)) < u ∧
    9*a/(4*den v)+charge*k/(1-6*v) < u ∧ 4*wide*v < 1/500 ∧
    2/500+charge*winCap/8 < (a-mark)/2 ∧ winCap+1/500 < mark ∧
    winCap+1/500<7/12 ∧ 3*wide/2+charge*winCap/2<1 ∧
    wide/2+1/1000<21/100 ∧ winCap+2*(21/100)<7/12 ∧ wide<4/9 := by decide +kernel

theorem window_ring {C c g s a b : Rat} (cp : 0 < C) (cc : C ≤ winCap)
    (ch : c ≤ C) (gl : C/8 ≤ g) (gh : g ≤ c/2) (sp : 0 ≤ s)
    (al : width C ≤ a+s) (step : b ≤ a+C/100) (bh : b ≤ wide) :
    0 < (a+s-wide+C/2-g)*(K C wide+3*C)+2*(1-2*b)*g ∧
    wide-C/2+g < a+s+2*(1-fixedA*b)/5 ∧ wide-C/2+g < a+s+1-2*b := by
  let D := K C wide+3*C
  have rate : 0 < 2*(1-2*b)-D/2 := by dsimp [D,K,wide,winCap] at *; grind only
  have extra := Rat.mul_pos rate (show 0 < g by grind only)
  have mix := Rat.mul_nonneg (a := a+s-wide+C/2-g/2) (b := D)
    (by dsimp [width,wide] at *; grind only) (by dsimp [D,K,wide]; grind only)
  dsimp [D,K,wide,width,winCap,fixedA] at *; grind only

theorem window_depth {C z h t : Rat} (cp : 0 ≤ C) (cc : C ≤ winCap)
    (zh : z ≤ 1) (gl : 1/8 ≤ h) (gh : h ≤ z/2)
    (_tl : 0 ≤ t) (th : t ≤ 21/100) :
    (C*(9*z/8+6*h)+3*t/4)*(h+(1-z)/2+1/1000) < h := by
  let v := h+(1-z)/2+1/1000
  have vt : 0 ≤ v := by dsimp [v]; grind only
  have ht := Rat.mul_nonneg (show 0 ≤ 21/100-t by grind only) vt
  have mx := Rat.mul_nonneg (a := 501/1000-v) (b := C) (by dsimp [v]; grind only) cp
  have mx' := Rat.mul_nonneg (a := winCap-C) (b := 501/1000) (by grind only) (by decide +kernel)
  have m := Rat.mul_nonneg (a := z-2*h) (b := 3*(21/100)/8-9*(winCap*(501/1000))/8)
    (by grind only) (by decide +kernel)
  have n := Rat.mul_nonneg (a := z-2*h) (b := winCap*(501/1000)-C*v)
    (by grind only) (by grind only)
  have q := Rat.mul_nonneg (a := h) (b := winCap*(501/1000)-C*v)
    (by grind only) (by grind only)
  dsimp [v,winCap] at *; grind only

def WindowCut (d theta C : Rat) : Prop :=
  d < C ∧ C < winCap ∧ 7/12+C/2 < theta-d

theorem window_choice {d theta : Rat} (_pos : 0 < d) (cap : d < winCap)
    (rate : 3*d < 2*(theta-7/12)) : ∃ C, WindowCut d theta C := by
  let top := min winCap (2*(theta-d-7/12))
  have h : d < top := Std.lt_min_iff.mpr ⟨cap,by grind only⟩
  have a := Std.min_le_left (a := winCap) (b := 2*(theta-d-7/12))
  have b := Std.min_le_right (a := winCap) (b := 2*(theta-d-7/12))
  exact ⟨(d+top)/2, by unfold WindowCut; dsimp [top] at *; grind only⟩

theorem window_examples : WindowCut (1/100) (3/5) (11/1000) ∧
    WindowCut (1/24) (13/20) (9/200) ∧ WindowCut (3/40) (3/4) (31/400) := by
  unfold WindowCut; decide +kernel

end Sub723EffectiveGoldbach1Plus1.Schedule
