import ChenSubTenGRH.Basic
import ChenSubTenGRH.RationalAnalysis

namespace ChenSubTenGRH

abbrev Bounded (x b : Rat) := -b ≤ x ∧ x ≤ b

private theorem bounded_add {x y b c : Rat} (hx : Bounded x b) (hy : Bounded y c) :
    Bounded (x+y) (b+c) := by unfold Bounded at *; grind

private theorem bounded_mul {x y b c : Rat} (hx : Bounded x b) (hy : Bounded y c) :
    Bounded (x*y) (b*c) := by
  obtain ⟨h₁,h₂⟩ := hx
  obtain ⟨h₃,h₄⟩ := hy
  have pp := Rat.mul_nonneg (show 0 ≤ b+x by grind) (show 0 ≤ c+y by grind)
  have pm := Rat.mul_nonneg (show 0 ≤ b+x by grind) (show 0 ≤ c-y by grind)
  have mp := Rat.mul_nonneg (show 0 ≤ b-x by grind) (show 0 ≤ c+y by grind)
  have mm := Rat.mul_nonneg (show 0 ≤ b-x by grind) (show 0 ≤ c-y by grind)
  constructor <;> grind

abbrev Inside (l r x : Rat) := l ≤ x ∧ x ≤ r

/-- Exact first and second divided differences, including repeated arguments.
    The last bound controls the first-order Taylor remainder divided by (t-x)^2. -/
structure Divided (l r : Rat) (f : Rat → Rat) (value first second : Rat) where
  sec : Rat → Rat → Rat
  bend : Rat → Rat → Rat
  first_eq : ∀ t x, Inside l r t → Inside l r x → f t-f x = (t-x)*sec t x
  second_eq : ∀ t x, Inside l r t → Inside l r x → sec t x-sec x x = (t-x)*bend t x
  value_bd : ∀ x, Inside l r x → Bounded (f x) value
  first_bd : ∀ t x, Inside l r t → Inside l r x → Bounded (sec t x) first
  second_bd : ∀ t x, Inside l r t → Inside l r x → Bounded (bend t x) second

private def affineData (l r p q v d : Rat) (hv : ∀ x, Inside l r x → Bounded (p+q*x) v)
    (hq : Bounded q d) : Divided l r (fun t => p+q*t) v d 0 where
  sec := fun _ _ => q
  bend := fun _ _ => 0
  first_eq := by intros; grind
  second_eq := by intros; grind
  value_bd := hv
  first_bd := by intros; exact hq
  second_bd := by intros; decide +kernel

private def invAffineData (l r p q v d : Rat)
    (hv : ∀ x, Inside l r x → 0 < p+q*x ∧ 1 ≤ v*(p+q*x)) (hq : Bounded (-q) d) :
    Divided l r (fun t => 1/(p+q*t)) v (d*v*v) (d*v*v*(d*v)) := by
  let f := fun t => 1/(p+q*t)
  let s := fun t x => (-q)*f t*f x
  have val (x : Rat) (h : Inside l r x) : Bounded (f x) v := by
    obtain ⟨h₁,h₂⟩ := hv x h
    have hp : 0 < f x := Rat.mul_pos (by decide) (Rat.inv_pos.mpr h₁)
    have hu := div_le_of h₁ h₂
    change 1/(p+q*x) ≤ v at hu
    exact ⟨by dsimp [f] at hp ⊢; grind, hu⟩
  have law (t x : Rat) (ht : Inside l r t) (hx : Inside l r x) :
      f t-f x = (t-x)*s t x := by
    have e (u : Rat) (hu : Inside l r u) : f u*(p+q*u)=1 :=
      Rat.div_mul_cancel (by have := (hv u hu).1; grind)
    have h₁ := congrArg (f x * ·) (e t ht)
    have h₂ := congrArg (f t * ·) (e x hx)
    dsimp [s]
    grind
  have sb (t x : Rat) (ht : Inside l r t) (hx : Inside l r x) :
      Bounded (s t x) (d*v*v) := bounded_mul (bounded_mul hq (val t ht)) (val x hx)
  exact {
    sec := s, bend := fun t x => s t x*((-q)*f x)
    first_eq := law
    second_eq := by
      intro t x ht hx
      have h := congrArg (· *((-q)*f x)) (law t x ht hx)
      dsimp [s] at h ⊢
      grind
    value_bd := val, first_bd := sb
    second_bd := fun t x ht hx => bounded_mul (sb t x ht hx) (bounded_mul hq (val x hx)) }

private def sumData {l r v d e w h k : Rat} {f g : Rat → Rat}
    (F : Divided l r f v d e) (G : Divided l r g w h k) :
    Divided l r (fun t => f t+g t) (v+w) (d+h) (e+k) where
  sec := fun t x => F.sec t x + G.sec t x
  bend := fun t x => F.bend t x + G.bend t x
  first_eq := by intro t x ht hx; have := F.first_eq t x ht hx; have := G.first_eq t x ht hx; grind
  second_eq := by intro t x ht hx; have := F.second_eq t x ht hx; have := G.second_eq t x ht hx; grind
  value_bd := fun x hx => bounded_add (F.value_bd x hx) (G.value_bd x hx)
  first_bd := fun t x ht hx => bounded_add (F.first_bd t x ht hx) (G.first_bd t x ht hx)
  second_bd := fun t x ht hx => bounded_add (F.second_bd t x ht hx) (G.second_bd t x ht hx)

private def productData {l r v d e w h k : Rat} {f g : Rat → Rat}
    (F : Divided l r f v d e) (G : Divided l r g w h k) :
    Divided l r (fun t => f t*g t) (v*w) (d*w+v*h) (e*w+d*h+v*k) where
  sec := fun t x => F.sec t x*g t + f x*G.sec t x
  bend := fun t x => F.bend t x*g t + F.sec x x*G.sec t x + f x*G.bend t x
  first_eq := by
    intro t x ht hx
    have := congrArg (· * g t) (F.first_eq t x ht hx)
    have := congrArg (f x * ·) (G.first_eq t x ht hx)
    grind
  second_eq := by
    intro t x ht hx
    have := congrArg (· * g t) (F.second_eq t x ht hx)
    have := congrArg (F.sec x x * ·) (G.first_eq t x ht hx)
    have := congrArg (f x * ·) (G.second_eq t x ht hx)
    grind
  value_bd := fun x hx => bounded_mul (F.value_bd x hx) (G.value_bd x hx)
  first_bd := fun t x ht hx => bounded_add (bounded_mul (F.first_bd t x ht hx) (G.value_bd t ht))
    (bounded_mul (F.value_bd x hx) (G.first_bd t x ht hx))
  second_bd := fun t x ht hx => bounded_add (bounded_add
    (bounded_mul (F.second_bd t x ht hx) (G.value_bd t ht))
    (bounded_mul (F.first_bd x x hx hx) (G.first_bd t x ht hx)))
    (bounded_mul (F.value_bd x hx) (G.second_bd t x ht hx))

/-- Finite-difference form of |f''|≤M. It applies directly to rational Riemann
    sums and does not require a differentiation or integration oracle. -/
def Curvature (l r M : Rat) (f : Rat → Rat) :=
  ∀ x d, 0 ≤ d → l ≤ x-d → x+d ≤ r → Within (f (x-d)+f (x+d)) (2*f x) (M*d^2)

theorem divided_curvature {l r v d e M : Rat} {f : Rat → Rat} (F : Divided l r f v d e)
    (h : 2*e ≤ M) : Curvature l r M f := by
  intro x u hu hl hr
  have hx : Inside l r x := ⟨by grind, by grind⟩
  have remainder (t : Rat) (ht : Inside l r t) :
      f t-f x = (t-x)*F.sec x x + (t-x)^2*F.bend t x := by
    have h₁ := F.first_eq t x ht hx
    have h₂ := congrArg ((t-x) * ·) (F.second_eq t x ht hx)
    grind
  have ht : Inside l r (x-u) := ⟨hl, by grind⟩
  have ht' : Inside l r (x+u) := ⟨by grind, hr⟩
  have ha := remainder (x-u) ht
  have hb := remainder (x+u) ht'
  obtain ⟨lo,hi⟩ := bounded_add (F.second_bd (x-u) x ht hx) (F.second_bd (x+u) x ht' hx)
  have pos := Rat.pow_nonneg (n := 2) hu
  have a := Rat.mul_le_mul_of_nonneg_left (show -M ≤ F.bend (x-u) x + F.bend (x+u) x by grind) pos
  have b := Rat.mul_le_mul_of_nonneg_left (show F.bend (x-u) x + F.bend (x+u) x ≤ M by grind) pos
  constructor <;> grind

def aCut : Rat := (aNumerator : Rat)/(aDenominator : Rat)
def bCut : Rat := 1/3

/-- Integrating in y from 0 to 1 gives log((1-t-b)/b)/(t(1-t)) for b=1/3. -/
def density (y t : Rat) : Rat :=
  (bCut + (-1)*t)*(1/(bCut+y*bCut+(-y)*t))*(1/(0+1*t)+1/(1+(-1)*t))

theorem density_curvature {y : Rat} (hy : Inside 0 1 y) :
    Curvature aCut bCut 5000 (density y) := by
  let numerator := affineData aCut bCut bCut (-1) (1/4) 1 (by
    intro t ht
    unfold Inside aCut bCut at ht
    unfold bCut Bounded
    grind) (by decide +kernel)
  let inverse := invAffineData aCut bCut (bCut+y*bCut) (-y) 3 1 (by
    intro t ht
    have h := Rat.mul_nonneg hy.1 (show 0 ≤ bCut-t by have := ht.2; grind)
    unfold bCut at h ⊢
    constructor <;> grind) (by unfold Bounded Inside at *; grind)
  let left := invAffineData aCut bCut 0 1 11 1 (by
    intro t ht; unfold Inside aCut at ht; constructor <;> grind) (by decide +kernel)
  let right := invAffineData aCut bCut 1 (-1) 2 1 (by
    intro t ht; unfold Inside bCut at ht; constructor <;> grind) (by decide +kernel)
  exact divided_curvature (productData (productData numerator inverse) (sumData left right)) (by decide +kernel)

/-- Composite midpoint sum on 2^n uniform cells. -/
def quad (f : Rat → Rat) (a h : Rat) : Nat → Rat
  | 0 => h*f (a+h/2)
  | n+1 => quad f a (h/2) n + quad f (a+h/2) (h/2) n

def trap (f : Rat → Rat) (a h : Rat) : Nat → Rat
  | 0 => h*(f a+f (a+h))/2
  | n+1 => trap f a (h/2) n + trap f (a+h/2) (h/2) n

private theorem midpoint_cell {l r M : Rat} {f : Rat → Rat} (hf : Curvature l r M f)
    (hM : 0 ≤ M) {a h : Rat} (hl : l ≤ a) (hr : a+h ≤ r) (hh : 0 ≤ h) (j : Nat) :
    Within (quad f a h j) (h*f (a+h/2)) (M*h^3/24) := by
  induction j generalizing a h with
  | zero =>
    have pos := Rat.mul_nonneg hM (Rat.pow_nonneg (n := 3) hh)
    simp only [quad, Within]
    grind
  | succ j ih =>
    obtain ⟨h₁,h₂⟩ := ih (a := a) (h := h/2) hl (by grind) (by grind)
    obtain ⟨h₃,h₄⟩ := ih (a := a+h/2) (h := h/2) (by grind) (by grind) (by grind)
    obtain ⟨u,v⟩ := hf (a+h/2) (h/4) (by grind) (by grind) (by grind)
    have hu := Rat.mul_le_mul_of_nonneg_left u (show 0 ≤ h/2 by grind)
    have hv := Rat.mul_le_mul_of_nonneg_left v (show 0 ≤ h/2 by grind)
    have eq₁ : a+h/2-h/4 = a+h/2/2 := by grind
    have eq₂ : a+h/2+h/4 = a+h/2+h/2/2 := by grind
    rw [eq₁,eq₂] at hu hv
    simp only [quad, Within]
    grind

theorem midpoint_refinement {l r M : Rat} {f : Rat → Rat} (hf : Curvature l r M f)
    (hM : 0 ≤ M) {a h : Rat} (hl : l ≤ a) (hr : a+h ≤ r) (hh : 0 ≤ h) (n j : Nat) :
    Within (quad f a h (n+j)) (quad f a h n) ((M*h^3/24)*(1/4 : Rat)^n) := by
  induction n generalizing a h with
  | zero => simpa [quad] using midpoint_cell hf hM hl hr hh j
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := ih (a := a) (h := h/2) hl (by grind) (by grind)
    obtain ⟨h₃,h₄⟩ := ih (a := a+h/2) (h := h/2) (by grind) (by grind) (by grind)
    simp only [Nat.succ_add, quad, Within, Rat.pow_succ _ n]
    grind

/-- General mesh with n cells of width w, each refined j times. -/
def mesh (f : Rat → Rat) (a w : Rat) (j : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => mesh f a w j n + quad f (a+(n : Rat)*w) w j

theorem midpoint_error {l r M : Rat} {f : Rat → Rat} (hf : Curvature l r M f)
    (hM : 0 ≤ M) (a h : Rat) (n j : Nat) (hn : 0 < n) (hh : 0 ≤ h)
    (hl : l ≤ a) (hr : a+h ≤ r) :
    Within (mesh f a (h/(n : Rat)) j n) (mesh f a (h/(n : Rat)) 0 n)
      (M*h^3/(24*(n : Rat)^2)) := by
  let w := h/(n : Rat)
  have hn' := Rat.natCast_pos.mpr hn
  have hw : 0 ≤ w := Rat.mul_nonneg hh (Rat.le_of_lt (Rat.inv_pos.mpr hn'))
  have he : w*(n : Rat)=h := Rat.div_mul_cancel (by grind)
  have localSum (k : Nat) (hk : k ≤ n) : Within (mesh f a w j k) (mesh f a w 0 k)
      ((k : Rat)*(M*w^3/24)) := by
    induction k with
    | zero => simp [mesh, Within]; decide +kernel
    | succ k ih =>
      obtain ⟨u,v⟩ := ih (by omega)
      have lo := Rat.mul_nonneg (show 0 ≤ (k : Rat) from Rat.natCast_nonneg) hw
      have hi := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hk) hw
      simp only [Rat.natCast_add, Rat.natCast_ofNat] at hi
      obtain ⟨p,q⟩ := midpoint_cell hf hM (a := a+(k : Rat)*w) (h := w) (by grind) (by grind) hw j
      simp only [mesh, quad, Within, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  have denom : 0 < 24*(n : Rat)^2 := Rat.mul_pos (by decide) (Rat.pow_pos hn')
  have eq : (n : Rat)*(M*w^3/24) = M*h^3/(24*(n : Rat)^2) := by
    have eq₁ := Rat.div_mul_cancel (a := M*h^3) (show 24*(n : Rat)^2 ≠ 0 by grind)
    have eq₂ := congrArg (fun q : Rat => M*q^3) he
    apply Rat.le_antisymm
    all_goals apply Rat.le_of_mul_le_mul_right (c := 24*(n : Rat)^2) _ denom; grind
  rw [← eq]
  exact localSum n (by omega)

private theorem quad_mono {f g : Rat → Rat} {a h : Rat} (hh : 0 ≤ h)
    (H : ∀ t, Inside a (a+h) t → f t ≤ g t) (n : Nat) :
    quad f a h n ≤ quad g a h n := by
  induction n generalizing a h with
  | zero => exact Rat.mul_le_mul_of_nonneg_left (H _ ⟨by grind, by grind⟩) hh
  | succ n ih =>
    have h₁ := ih (a := a) (h := h/2) (by grind)
      (fun t ht => H t ⟨ht.1, by have := ht.2; grind⟩)
    have h₂ := ih (a := a+h/2) (h := h/2) (by grind)
      (fun t ht => H t ⟨by have := ht.1; grind, by have := ht.2; grind⟩)
    simp only [quad]
    grind

private theorem quad_const (c a h : Rat) (n : Nat) : quad (fun _ => c) a h n = h*c := by
  induction n generalizing a h with
  | zero => rfl
  | succ n ih => simp only [quad, ih]; grind

private theorem quad_lin (f g : Rat → Rat) (c a h : Rat) (n : Nat) :
    quad (fun u => c*f u+g u) a h n = c*quad f a h n + quad g a h n := by
  induction n generalizing a h with
  | zero => simp only [quad]; grind
  | succ n ih => simp only [quad, ih]; grind

private theorem quad_add (f g : Rat → Rat) (a h : Rat) (n : Nat) :
    quad (fun u => f u+g u) a h n = quad f a h n + quad g a h n := by
  simpa using quad_lin f g 1 a h n

private theorem quad_twice (f : Rat → Rat) (a h : Rat) (n : Nat) :
    quad (fun u => 2*f u) a h n = 2*quad f a h n := by
  simpa [quad_const, Rat.add_zero] using quad_lin f (fun _ => 0) 2 a h n

def MidConvex (l r : Rat) (f : Rat → Rat) :=
  ∀ a h, 0 ≤ h → l ≤ a → a+h ≤ r → 2*f (a+h/2) ≤ f a+f (a+h)

private theorem inv_mid {p q : Rat} (hp : 0 < p) (hq : 0 < q) :
    2*(1/((p+q)/2)) ≤ 1/p+1/q := by
  have pos := Rat.mul_pos (Rat.mul_pos hp hq) (show 0 < p+q by grind)
  have h₁ := Rat.div_mul_cancel (a := 1) (show p ≠ 0 by grind)
  have h₂ := Rat.div_mul_cancel (a := 1) (show q ≠ 0 by grind)
  have h₃ := Rat.div_mul_cancel (a := 1) (show (p+q)/2 ≠ 0 by grind)
  have h4 := congrArg (· * (q*(p+q))) h₁
  have h5 := congrArg (· * (p*(p+q))) h₂
  have h6 := congrArg (· * (p*q)) h₃
  have sq : 0 ≤ (p-q)*(p-q) := by
    rcases (show 0 ≤ p-q ∨ p-q ≤ 0 from Rat.le_total) with h | h
    · exact Rat.mul_nonneg h h
    · have := Rat.mul_nonneg (show 0 ≤ q-p by grind) (show 0 ≤ q-p by grind)
      grind
  apply Rat.le_of_mul_le_mul_right _ pos
  grind

private theorem density_convex_y (t : Rat) (ht : Inside aCut bCut t) :
    MidConvex 0 1 (fun y => density y t) := by
  intro y h hh hl _
  let den := fun u => bCut+u*bCut+(-u)*t
  have hd (u : Rat) (hu : 0 ≤ u) : 0 < den u := by
    have pos := Rat.mul_nonneg hu (show 0 ≤ bCut-t by have := ht.2; grind)
    dsimp [den]
    unfold bCut at pos ⊢
    grind
  have hi := inv_mid (hd y hl) (hd (y+h) (by grind))
  have he : (den y + den (y+h))/2 = den (y+h/2) := by dsimp [den]; grind
  rw [he] at hi
  have h₁ : 0 < 0+1*t := by have := ht.1; unfold aCut at this; grind
  have h₂ : 0 < 1+(-1)*t := by have := ht.2; unfold bCut at this; grind
  have p₁ := Rat.mul_pos (show (0 : Rat) < 1 by decide) (Rat.inv_pos.mpr h₁)
  have p₂ := Rat.mul_pos (show (0 : Rat) < 1 by decide) (Rat.inv_pos.mpr h₂)
  have w := Rat.mul_nonneg (show 0 ≤ bCut+(-1)*t by have := ht.2; grind)
    (show 0 ≤ 1/(0+1*t)+1/(1+(-1)*t) by grind)
  have hm := Rat.mul_le_mul_of_nonneg_right hi w
  dsimp [den] at hm
  unfold density
  grind

private theorem below_single_trap {l r : Rat} {f : Rat → Rat} (cv : MidConvex l r f)
    {a h : Rat} (hh : 0 ≤ h) (hl : l ≤ a) (hr : a+h ≤ r) (j : Nat) :
    quad f a h j ≤ h*(f a + f (a+h))/2 := by
  induction j generalizing a h with
  | zero =>
    have hmid := Rat.mul_le_mul_of_nonneg_left (cv a h hh hl hr) hh
    simp only [quad]; grind
  | succ j ih =>
    have hmid := Rat.mul_le_mul_of_nonneg_left (cv a h hh hl hr) hh
    have h₁ := ih (a := a) (h := h/2) (by grind) hl (by grind)
    have h₂ := ih (a := a+h/2) (h := h/2) (by grind) (by grind) (by grind)
    have eq : a+h/2+h/2 = a+h := by grind
    simp only [eq] at h₂
    simp only [quad]
    grind

theorem midpoint_below_trapezoid {l r : Rat} {f : Rat → Rat} (cv : MidConvex l r f)
    {a h : Rat} (hh : 0 ≤ h) (hl : l ≤ a) (hr : a+h ≤ r) (n j : Nat) :
    quad f a h (n+j) ≤ trap f a h n := by
  induction n generalizing a h with
  | zero => simpa [trap] using below_single_trap cv hh hl hr j
  | succ n ih =>
    have p := ih (a := a) (h := h/2) (by grind) hl (by grind)
    have q := ih (a := a+h/2) (h := h/2) (by grind) (by grind) (by grind)
    simp only [Nat.succ_add, quad, trap]
    grind

def switchSample (j : Nat) := quad
  (fun y => quad (density y) aCut (bCut-aCut) (6+j)) 0 1 (3+j)
def volumeCap := trap (fun y => quad (density y) aCut (bCut-aCut) 6) 0 1 3 +
    5000*(bCut-aCut)^3/(24*64^2)

/-- The bounds hold along every dyadic refinement of the actual double
    Riemann integral, not just at the sampled grid. -/
theorem switch_midpoint_upper (j : Nat) : switchSample j ≤ volumeCap := by
  let f := fun y => quad (density y) aCut (bCut-aCut) 6
  let err := 5000*(bCut-aCut)^3/(24*64^2)
  have width : 0 ≤ bCut-aCut := by decide +kernel
  have upper (y : Rat) (hy : Inside 0 1 y) :
      quad (density y) aCut (bCut-aCut) (6+j) ≤ f y+err := by
    have h := (midpoint_refinement (density_curvature hy) (by decide)
      (a := aCut) (h := bCut-aCut) Rat.le_refl (by grind) width 6 j).1
    dsimp [f,err]
    have eq : (1/4 : Rat)^6 = 1/64^2 := by decide +kernel
    rw [eq] at h
    grind
  have cv : MidConvex 0 1 f := by
    intro y h hh hl hr
    have pt := quad_mono (f := fun t => 2*density (y+h/2) t)
      (g := fun t => density y t+density (y+h) t) width
      (fun t ht => density_convex_y t ⟨ht.1, by have := ht.2; grind⟩ y h hh hl hr) 6
    rw [quad_twice,quad_add] at pt
    exact pt
  have hm := quad_mono (a := 0) (h := 1) (by decide)
    (fun y hy => upper y ⟨hy.1, by have := hy.2; grind⟩) (3+j)
  rw [quad_add,quad_const] at hm
  have tr := midpoint_below_trapezoid cv (a := 0) (h := 1) (by decide) Rat.le_refl (by decide +kernel) 3 j
  change _ ≤ trap f 0 1 3 + err
  change quad _ 0 1 (3+j) ≤ _
  grind

private theorem density_curvature_y {t : Rat} (ht : Inside aCut bCut t) :
    Curvature 0 1 5000 (fun y => density y t) := by
  let K := (bCut-t)*(1/t+1/(1-t))
  have ht₁ : 0 < t := by have := ht.1; unfold aCut at this; grind
  have ht₂ : 0 < 1-t := by have := ht.2; unfold bCut at this; grind
  have p := Rat.mul_pos (show (0 : Rat) < 1 by decide) (Rat.inv_pos.mpr ht₁)
  have q := Rat.mul_pos (show (0 : Rat) < 1 by decide) (Rat.inv_pos.mpr ht₂)
  have u := div_le_of (a := 1) (c := 11) ht₁ (by have := ht.1; unfold aCut at this; grind)
  have v := div_le_of (a := 1) (c := 2) ht₂ (by have := ht.2; unfold bCut at this; grind)
  have hb : Bounded (bCut-t) (1/4) := by unfold Inside aCut bCut at ht; unfold bCut Bounded; grind
  have hK := bounded_mul hb (show Bounded (1/t+1/(1-t)) 13 by constructor <;> grind)
  let const := affineData 0 1 K 0 4 0 (by intro x _; dsimp [K]; obtain ⟨_,_⟩ := hK; constructor <;> grind)
    (by decide +kernel)
  let inv := invAffineData 0 1 bCut (bCut-t) 3 (1/4) (by
    intro x hx
    have h := Rat.mul_nonneg (show 0 ≤ bCut-t by have := ht.2; grind) hx.1
    unfold bCut at h ⊢
    constructor <;> grind) (by obtain ⟨_,_⟩ := hb; constructor <;> grind)
  have cv := divided_curvature (productData const inv) (M := 5000) (by decide +kernel)
  have eq (y : Rat) : density y t = (K+0*y)*(1/(bCut+(bCut-t)*y)) := by
    unfold density K
    have : bCut+y*bCut+(-y)*t = bCut+(bCut-t)*y := by grind
    rw [this]
    grind
  intro x d h₀ hl hr
  simp only [eq]
  exact cv x d h₀ hl hr

private theorem quad_within {f g : Rat → Rat} {a h e : Rat} (hh : 0 ≤ h)
    (H : ∀ t, Inside a (a+h) t → Within (f t) (g t) e) (n : Nat) :
    Within (quad f a h n) (quad g a h n) (h*e) := by
  have bound (f g : Rat → Rat) (hfg : ∀ t, Inside a (a+h) t → f t-g t ≤ e) :
      quad f a h n - quad g a h n ≤ h*e := by
    have hm := quad_mono (f := f) (g := fun t => g t+e) hh (fun t ht => by have := hfg t ht; grind) n
    rw [quad_add,quad_const] at hm
    grind
  exact ⟨bound f g (fun t ht => (H t ht).1), bound g f (fun t ht => (H t ht).2)⟩

/-- A modulus of convergence for the double Riemann sum. This also identifies
    the integral independently of the finite upper cap. -/
theorem switch_refinement (j k : Nat) :
    let h := bCut-aCut
    Within (switchSample (j+k)) (switchSample j)
      ((5000*h^3/24)*(1/4 : Rat)^(6+j) + (h*5000/24)*(1/4 : Rat)^(3+j)) := by
  let h := bCut-aCut
  let g := fun y => quad (density y) aCut h (6+j)
  have hw : 0 ≤ h := by decide +kernel
  have top : aCut+h = bCut := by dsimp [h]; grind
  have cy : Curvature 0 1 (h*5000) g := by
    intro y d hd hl hr
    have cmp := quad_within (f := fun t => density (y-d) t+density (y+d) t)
      (g := fun t => 2*density y t) hw
      (fun t ht => density_curvature_y ⟨ht.1, top ▸ ht.2⟩ y d hd hl hr) (6+j)
    rw [quad_add,quad_twice] at cmp
    obtain ⟨p,q⟩ := cmp
    dsimp only [g]
    constructor <;> grind
  have finer (y : Rat) (hy : Inside 0 (0+1) y) :=
    midpoint_refinement (density_curvature (y := y) ⟨hy.1,by have := hy.2; grind⟩)
      (by decide) (a := aCut) (h := h) Rat.le_refl (by rw [top]; exact Rat.le_refl) hw (6+j) k
  have inner := quad_within (a := 0) (h := 1) (by decide) finer (3+j+k)
  have outer := midpoint_refinement cy (show 0 ≤ h*5000 by grind)
    (a := 0) (h := 1) Rat.le_refl (by decide +kernel) (by decide +kernel) (3+j) k
  obtain ⟨u,v⟩ := inner
  obtain ⟨p,q⟩ := outer
  dsimp only [g] at p q
  unfold switchSample
  simp only [← Nat.add_assoc]
  change Within (quad _ 0 1 (3+j+k)) (quad _ 0 1 (3+j)) _
  change Within (quad (fun y => quad (density y) aCut h (6+j+k)) 0 1 (3+j+k))
    (quad (fun y => quad (density y) aCut h (6+j)) 0 1 (3+j)) _
  constructor <;> grind

end ChenSubTenGRH
