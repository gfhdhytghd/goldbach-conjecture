import Std

namespace Sub21400AlmostAllShort1Plus1

theorem hww_leading {a r m : Rat} :
    2*m + (7/64)*r < (1-a)/2 ↔ m < (1-a)/4 - (7/128)*r := by grind

theorem hww_saving {a r m : Rat} :
    (1-a)/2 + 2*m + (7/64)*r < 1 ↔ m < (1+a)/4 - (7/128)*r := by grind

theorem py_equal_gaps {a u g : Rat} :
    1-a-2*u+4*g < 4*g ↔ (1-a)/2 < u := by grind

/-- Lower bounds for the right sides of the count estimates, never for observed samples. -/
structure Failure (x r m g D : Rat) (withCGL : Bool) : Prop where
  hybrid : D ≤ max (2*g) (x+2*g-m)
  huxley : D ≤ max (2*g) (x+6*g-2*m)
  scalarGM : D ≤ max (r+2*g) (max (r+4*g-2*m/5) (x+4*g-8*m/5))
  jutila : ∀ h : Rat, 1 ≤ h →
    D ≤ max (2*g) (max (h*(x+4*g-2*m)) (x+h*(8*g-2*m)))
  cgl : withCGL = true → ∀ divisor : Rat, 0 ≤ divisor → divisor ≤ r →
    D ≤ max (2*g) (max ((x+r-divisor)/2-m+4*g)
      (max (x+divisor/3-2*m+4*g) (x-8*m/5+4*g)))

private theorem diagonal {x r m g D : Rat} {c : Bool} (hr : 0 ≤ r) (hd : D ≤ 2*g) :
    Failure x r m g D c := by
  constructor <;> intros <;> grind

/-- All conditions are affine on the monomial's grouped length, with k fixed. -/
def cert (upper g x D : Rat) (c : Bool) : Bool := decide (
  D ≤ x+2*g-upper ∧ D ≤ x+6*g-2*upper ∧ D ≤ x ∧ 0 ≤ 8*g-2*upper ∧
  (D ≤ 4*g-2*upper/5 ∨ D ≤ x+4*g-8*upper/5 ∨ D ≤ (1+8*g-2*upper)/2) ∧
  (c = true → D ≤ x/2-upper+4*g ∨ D ≤ x-8*upper/5+4*g))

private theorem cert_sound {upper m g x x0 r D : Rat} {c : Bool}
    (h : cert upper g x0 D c = true) (hm : m ≤ upper) (hx : x0 ≤ x)
    (hr : 0 ≤ r) (hrx : x+r = 1) : Failure x r m g D c := by
  simp only [cert, decide_eq_true_eq] at h
  obtain ⟨mv, hu, xx, slope, gm, cg⟩ := h
  constructor
  · grind
  · grind
  · rcases gm with s | s | s <;> grind
  · intro j hj
    have nn : 0 ≤ j*(8*g-2*m) := Rat.mul_nonneg (by grind) (by grind)
    grind
  · intro hc v hv1 hv2
    rcases cg hc with s | s <;> grind

structure Profile where
  slots : Nat
  upper : Rat
  gap : Rat
  x0 : Rat
  cgl : Bool

def Profile.demand (p : Profile) := 2*(p.slots : Rat)*p.gap

def Profile.test (p : Profile) : Bool :=
  (List.range p.slots).all fun k =>
    k == 0 || cert ((k : Rat)*p.upper) ((k : Rat)*p.gap) p.x0 p.demand p.cgl

def four : Profile := ⟨4, 251/1000, 1/15, 17/18, true⟩
def eight : Profile := ⟨8, 1251/10000, 27/800, 17/18, true⟩
def switchPublished : Profile := ⟨8, 1/8, 1/32, 15/16, false⟩
def switchPreprint : Profile := ⟨8, 1/8, 7/208, 49/52, true⟩

theorem profiles_checked : four.test && eight.test &&
    switchPublished.test && switchPreprint.test = true := by decide +kernel

/-- k counts length units with repetition. There is no cutoff on monomial degree. -/
theorem all_monomials (p : Profile) (checked : p.test = true) (nn : 0 ≤ p.gap)
    {k : Nat} (pos : 0 < k) {x r m : Rat} (hx : p.x0 ≤ x) (hr : 0 ≤ r)
    (sum : x+r = 1) (hm : m ≤ (k : Rat)*p.upper) :
    Failure x r m ((k : Rat)*p.gap) p.demand p.cgl := by
  by_cases lt : k < p.slots
  · have h := List.all_eq_true.mp checked k (List.mem_range.mpr lt)
    simp only [Bool.or_eq_true, beq_iff_eq] at h
    exact cert_sound (h.resolve_left (by omega)) hm hx hr sum
  · have le : (p.slots : Rat) ≤ (k : Rat) := by exact_mod_cast (Nat.le_of_not_gt lt)
    have b := Rat.mul_le_mul_of_nonneg_right le nn
    apply diagonal hr
    unfold Profile.demand
    grind

/-- Exponent inequality for any rational amplifier length and extra smooth powers. -/
theorem amplified_lower {x r m G lam extra : Rat}
    (rs : 0 ≤ r) (amp : m ≤ 4*G) (n : 0 ≤ extra) (weyl : lam ≤ x/6) :
    7*x/8-4*lam ≤ x+2*G-m+max 0 (2*m-x/2+7*r/64)-4*lam+extra*(x/6-lam) := by
  have ht : 0 ≤ extra*(x/6-lam) := Rat.mul_nonneg n (by grind)
  grind

def Profile.smoothTest (p : Profile) : Bool := decide (
  let lam := p.upper/2-p.gap
  0 ≤ lam ∧ lam < p.x0/6 ∧ p.upper ≤ 4*p.gap ∧
  p.demand < p.x0-4*lam ∧ p.demand < 7*p.x0/8-4*lam)

theorem smooth_profiles_checked : four.smoothTest && eight.smoothTest &&
    switchPublished.smoothTest && switchPreprint.smoothTest = true := by decide +kernel

/-- Eight equal lengths. At unequal gaps an eighth power of the smallest factor works. -/
theorem unequal_gaps {minimum sum x : Rat} (h : 8*minimum < sum) (hx : x ≤ 1) :
    max (16*minimum) (x+16*minimum-1) < 2*sum := by grind

theorem published_switch {x g : Rat} (hx : x < 15/16) (pos : 0 < g) :
    max (14*g) (x-7/8+14*g) < 16*g ∨ max (14*g) (x-7/4+42*g) < 16*g := by grind

theorem preprint_switch {x r g : Rat} (hx : x < 49/52) (hr : x+r = 1) (pos : 0 < g) :
    max (14*g) (x-7/8+14*g) < 16*g ∨
    max (14*g) (max (x/2-7/8+28*g) (max (x+r/3-7/4+28*g) (x-7/5+28*g))) < 16*g := by
  grind

private def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => binom n k + binom n (k+1)

/-- Coefficient after all inactive slots are fixed at the convolution unit. -/
def collected (order mu free : Nat) : Int :=
  ((List.range' 1 order).map fun j =>
    (if j%2=1 then (1 : Int) else -1) *
    Int.ofNat (binom order j * binom j mu * binom (j-1) (free-1))).sum

theorem nonzero_boxes :
    [collected 3 0 2, collected 3 0 3, collected 3 2 3] = [-1,1,3] ∧
    [collected 4 0 2, collected 4 0 3, collected 4 2 3] = [-1,1,-6] := by decide +kernel

theorem length_witnesses :
    (1/3 : Rat) < 2*(499/2000) ∧ 2*(499/2000 : Rat) < 1/2 ∧
    2*(499/2000 : Rat) + 2*(501/2000) = 1 ∧
    (1/3 : Rat) < 3/8 ∧ (3/8 : Rat) < 1/2 ∧
    (1251/10000 : Rat) < (5*(1249/10000))/4 := by decide +kernel

theorem endpoints :
    (1/9 : Rat) < 3/26 ∧ (3/26 : Rat) < 1/8 ∧
    (21/40 : Rat)/9 = 7/120 ∧ (13/25 : Rat)/9 = 13/225 ∧
    (21/40 : Rat)/10 = 21/400 ∧ (13/25 : Rat)/10 = 13/250 := by decide +kernel

end Sub21400AlmostAllShort1Plus1
