import ChenSubTenGRH.Domain

namespace ChenSubTenGRH

/-- Each leaf can use both endpoints. This covers right-hand samples in the
    inner variable and mixed endpoints for the outer reciprocal. -/
def endpointSum (f : Rat → Rat → Rat) (a h : Rat) : Nat → Rat
  | 0 => h*f a (a+h)
  | k+1 => endpointSum f a (h/2) k + endpointSum f (a+h/2) (h/2) k

private theorem telescope (f : Rat → Rat → Rat) (P : Rat → Rat)
    (step : ∀ x y, 0 ≤ x → x ≤ y → y ≤ 1 → P y-P x ≤ (y-x)*f x y)
    {a h : Rat} (ha : 0 ≤ a) (hh : 0 ≤ h) (ht : a+h ≤ 1) (n : Nat) :
    P (a+h)-P a ≤ endpointSum f a h n := by
  induction n generalizing a h with
  | zero =>
    have cmp := step a (a+h) ha (by grind) ht
    change _ ≤ h*f a (a+h)
    grind
  | succ n ih =>
    have left := ih (a := a) (h := h/2) ha (by grind) (by grind)
    have right := ih (a := a+h/2) (h := h/2) (by grind) (by grind) (by grind)
    rw [show a+h/2+h/2=a+h by grind] at right
    simp only [endpointSum]
    grind

def lowerDensity (k : Nat) (x : Rat) := logSum (1+x) (k+1)/(2+x)

private theorem first_term (x : Rat) (hx : 0 ≤ x) :
    lowerDensity 0 x*((2+x)^2) = 2*x := by
  have hd : 0 < 2+x := by grind
  have e₁ := Rat.div_mul_cancel (a := (1+x)-1) (show ((1+x)+1) ≠ 0 by grind)
  have e₂ := Rat.div_mul_cancel (a := logSum (1+x) 1) (show 2+x ≠ 0 by grind)
  change lowerDensity 0 x*(2+x) = _ at e₂
  have scaled := congrArg (·*(2+x)) e₂
  simp only [logSum,partialSeries,logTerm,oddDen,logZ] at scaled
  grind

private theorem density_right {u y : Rat} (hu : 0 ≤ u) (huy : u ≤ y) (hy : y ≤ 1) (k : Nat) :
    u*innerPoly u ≤ lowerDensity k y := by
  have hu1 := (lower_tangents u 0 ⟨hu,by grind⟩ ⟨by decide,by decide⟩ 0).2.1
  change u*innerPoly u ≤ lowerDensity 0 u at hu1
  have vy := Rat.mul_le_mul_of_nonneg_left hy hu
  have pos := Rat.mul_nonneg (show 0 ≤ y-u by grind) (show 0 ≤ 4-u*y by grind)
  have e₁ := congrArg (·*(2+y)^2) (first_term u hu)
  have e₂ := congrArg (·*(2+u)^2) (first_term y (by grind))
  have den := Rat.mul_pos (Rat.pow_pos (n := 2) (show 0 < 2+u by grind))
    (Rat.pow_pos (n := 2) (show 0 < 2+y by grind))
  have monotone : lowerDensity 0 u ≤ lowerDensity 0 y := by
    apply Rat.le_of_mul_le_mul_right _ den
    grind
  have hz : 0 ≤ logZ (1+y) := Rat.mul_nonneg (by grind)
    (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  have deeper := Rat.mul_le_mul_of_nonneg_right (log_lower (x := 1+y) hz (show 1 ≤ k+1 by omega))
    (Rat.le_of_lt (Rat.inv_pos.mpr (show 0 < 2+y by grind)))
  exact Rat.le_trans hu1 (Rat.le_trans monotone deeper)

def innerPrimitive (r : Rat) := (28/125)*r^2-(32/375)*r^3
def outerPrimitive (r : Rat) :=
  (8/25)*((28/375)*r^3-(8/375)*r^4)-(16/225)*((7/125)*r^4-(32/1875)*r^5)

private theorem inner_cell {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) (k : Nat) :
    0 ≤ innerPrimitive y-innerPrimitive x ∧
    innerPrimitive y-innerPrimitive x ≤ (y-x)*lowerDensity k y := by
  let p := fun u : Rat => u*innerPoly u
  let m := (x+y)/2
  have sample (u : Rat) (h : Inside x y u) : 0 ≤ p u ∧ p u ≤ lowerDensity k y :=
    ⟨(lower_tangents u 0 ⟨by have := h.1; grind, by have := h.2; grind⟩
      ⟨by decide,by decide⟩ 0).1,density_right (by have := h.1; grind) h.2 hy k⟩
  obtain ⟨p₁,q₁⟩ := sample x ⟨Rat.le_refl,hxy⟩
  obtain ⟨p₂,q₂⟩ := sample m ⟨by dsimp [m]; grind,by dsimp [m]; grind⟩
  obtain ⟨p₃,q₃⟩ := sample y ⟨hxy,Rat.le_refl⟩
  have rule : innerPrimitive y-innerPrimitive x=(y-x)/6*(p x+4*p m+p y) := by
    dsimp [innerPrimitive,p,innerPoly,m]; grind
  have pos := Rat.mul_nonneg (show 0 ≤ (y-x)/6 by grind) (show 0 ≤ p x+4*p m+p y by grind)
  have cmp := Rat.mul_le_mul_of_nonneg_left
    (show p x+4*p m+p y ≤ 6*lowerDensity k y by grind) (show 0 ≤ (y-x)/6 by grind)
  rw [rule]
  exact ⟨pos,by grind⟩

def innerSample (k n : Nat) (r : Rat) := endpointSum (fun _ y => lowerDensity k y) 0 r n

theorem inner_integral_lower {r : Rat} (hr : Inside 0 1 r) (k n : Nat) :
    innerPrimitive r ≤ innerSample k n r := by
  have cmp := telescope (fun _ y => lowerDensity k y) innerPrimitive
    (fun _ _ a b c => (inner_cell a b c k).2) (a := 0) (h := r) (by decide) hr.1
    (by have := hr.2; grind) n
  rw [Rat.zero_add,show innerPrimitive 0=0 by decide +kernel] at cmp
  unfold innerSample
  grind

private theorem outer_cell (k n : Nat) (x y : Rat) (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1) :
    outerPrimitive y-outerPrimitive x ≤ (y-x)*(innerSample k n y/(3+x)) := by
  let p := fun u : Rat => outerPoly u*innerPrimitive u
  let h := y-x
  let low := innerPrimitive y/(3+x)
  have den : 0 < 3+x := by grind
  have sample (u : Rat) (h₁ : x ≤ u) (h₂ : u ≤ y) : p u ≤ low := by
    have t := lower_tangents 0 u ⟨by decide,by decide⟩ ⟨by grind,by grind⟩ k
    have v := (inner_cell (x := 0) (y := u) (by decide) (by grind) (by grind) 0).1
    have zero : innerPrimitive 0=0 := by decide +kernel
    have increasing := (inner_cell (x := u) (y := y) (by grind) h₂ hy 0).1
    have d := Rat.mul_le_mul_of_nonneg_right t.2.2.2 (show 0 ≤ 3+u by grind)
    have e := Rat.div_mul_cancel (a := 1) (show 3+u ≠ 0 by grind)
    have p₀ := Rat.mul_le_mul_of_nonneg_left (show 3+x ≤ 3+u by grind) t.2.2.1
    have upper := Rat.mul_le_mul_of_nonneg_right (show outerPoly u*(3+x) ≤ 1 by grind)
      (show 0 ≤ innerPrimitive u by grind)
    apply le_div_of den
    dsimp [p]
    grind
  have bounds := (show 0 ≤ h by dsimp [h]; grind)
  have a := sample x Rat.le_refl hxy
  have b := sample (x+h/4) (by grind) (by dsimp [h]; grind)
  have c := sample (x+h/2) (by grind) (by dsimp [h]; grind)
  have d := sample (x+3*h/4) (by grind) (by dsimp [h]; grind)
  have e := sample y hxy Rat.le_refl
  let s := 7*p x+32*p (x+h/4)+12*p (x+h/2)+32*p (x+3*h/4)+7*p y
  have rule : outerPrimitive y-outerPrimitive x=(h/90)*s := by
    dsimp [s,p,h,outerPrimitive,outerPoly,innerPrimitive]; grind
  have upper := Rat.mul_le_mul_of_nonneg_left (show s ≤ 90*low by dsimp [s]; grind)
    (show 0 ≤ h/90 by grind)
  have actual := Rat.mul_le_mul_of_nonneg_right (inner_integral_lower ⟨by grind,hy⟩ k n)
    (Rat.le_of_lt (Rat.inv_pos.mpr den))
  have raise := Rat.mul_le_mul_of_nonneg_left actual bounds
  change h*low ≤ h*(innerSample k n y/(3+x)) at raise
  rw [rule]
  change _ ≤ h*_
  grind

def baseDouble (k : Nat) := endpointSum (fun x y => innerSample k k y/(3+x)) 0 1 k

/-- Both meshes may be refined without changing this lower bound. The exact
    polynomial cell identities use Simpson's and Boole's positive weights. -/
theorem base_integral_lower (k : Nat) : baseCorrection ≤ baseDouble k := by
  have cmp := telescope _ outerPrimitive (outer_cell k k) (a := 0) (h := 1)
    (by decide) (by decide) (by decide +kernel) k
  have val : outerPrimitive (0+1)-outerPrimitive 0=baseCorrection := by decide +kernel
  rw [val] at cmp
  exact cmp

end ChenSubTenGRH
