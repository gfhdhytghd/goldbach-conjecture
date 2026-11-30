import Sub550CenteredGoldbach1Plus1.Profile

namespace AO2.Profile

/-- The fixed-modulus conclusion (1.2), after G=N in exponent units. -/
def jutilaInput (j p h r v : Rat) : Prop :=
  r≤2*v ∨ r≤h+j*(8*v-2*p) ∨ r≤j*(h-2*p+4*v)

theorem jutila_lower {j p h r v x : Rat} (pos : 0<j) (input : jutilaInput j p h r v)
    (plateau : 2*x≤r) (u : 8*j*x≤r+j*(2*p)-h) (w : 4*j*x≤r+j*(2*p-h)) : x≤v := by
  apply Classical.byContradiction
  intro bad
  have hx : 0<x-v := by grind
  have := Rat.mul_pos pos hx
  rcases input with z|z|z <;> grind

/-- The per-character bound from Theorem 1.1 with a count of at most X^kappa characters. -/
def gmInput (κ p h r v : Rat) : Prop :=
  r≤κ+2*v ∨ 5*r≤5*κ-2*p+20*v ∨ 5*r≤5*h-8*p+20*v

theorem gm_lower {κ p h r v x : Rat} (input : gmInput κ p h r v)
    (a : 2*x≤r-κ) (b : 20*x≤5*r+2*p-5*κ) (c : 20*x≤5*r+8*p-5*h) : x≤v := by
  rcases input with z|z|z <;> grind

/-- The first alternative includes low amplitudes outside the scope of Proposition 12.1.
In the case N>W the fixed-character mean value gives the second alternative. -/
def gmLongInput (j κ p h r v : Rat) : Prop :=
  3*p≤10*v ∨ r≤κ+2*v ∨ 2*r≤h+κ-2*p+8*v ∨
    (j+1)*r≤κ+j*(h-2*p+6*v) ∨
    (4*j+3)*r≤(4*j+1)*κ+2*h-4*j*p+24*j*v

theorem gm_long_lower {j κ p h r v x : Rat} (pos : 0<j) (input : gmLongInput j κ p h r v)
    (low : 10*x≤3*p) (cap : 2*x≤r-κ) (tall : 8*x≤2*r+2*p-h-κ)
    (u : 6*j*x≤(j+1)*r+j*(2*p-h)-κ)
    (w : 24*j*x≤(4*j+3)*r+4*j*p-2*h-(4*j+1)*κ) : x≤v := by
  apply Classical.byContradiction
  intro bad
  have hx : 0<x-v := by grind
  have := Rat.mul_pos pos hx
  rcases input with z|z|z|z|z <;> grind

/-- All cleared limbs of a fixed powered-product bound are affine in height and
cardinality. This lemma also permits equality along the rho=0 face. -/
theorem affine_rectangle {a b c h0 h1 r0 r1 h r : Rat}
    (lh : h0≤h) (rh : h≤h1) (lr : r0≤r) (rr : r≤r1) (positive : 0<r)
    (l0 : 0≤a*h0+b*r0+c) (u0 : 0≤a*h1+b*r0+c)
    (l1 : 0<a*h0+b*r1+c) (u1 : 0<a*h1+b*r1+c)
    (edge0 : 0<r0 → 0<a*h0+b*r0+c ∧ 0<a*h1+b*r0+c) (nn : 0≤r0) :
    0<a*h+b*r+c := by
  have choose (v : Rat) (x : 0<a*h0+b*v+c) (y : 0<a*h1+b*v+c) : 0<a*h+b*v+c := by
    by_cases up : 0≤a
    · have := Rat.mul_le_mul_of_nonneg_left lh up
      grind
    · have := Rat.mul_le_mul_of_nonneg_left rh (show 0≤ -a by grind)
      grind
  have top := choose r1 l1 u1
  by_cases z : r0=0
  · subst r0
    have bottom : 0≤a*h+c := by
      by_cases up : 0≤a
      · have := Rat.mul_le_mul_of_nonneg_left lh up
        grind
      · have := Rat.mul_le_mul_of_nonneg_left rh (show 0≤ -a by grind)
        grind
    have := strict_from_zero (a:=b) (b:=a*h+c) positive rr bottom (by grind)
    grind
  · have both := edge0 (show 0<r0 by grind)
    have bottom := choose r0 both.1 both.2
    by_cases up : 0≤b
    · have := Rat.mul_le_mul_of_nonneg_left lr up
      grind
    · have := Rat.mul_le_mul_of_nonneg_left rr (show 0≤ -b by grind)
      grind

theorem cover_surplus {ρ h t den sum lower : Rat} (positive : 0<den)
    (deficits : lower≤den*sum) (ticket : den*ρ<lower+den*(h-t)/2) :
    ρ<sum+(h-t)/2 := by
  apply Rat.lt_of_mul_lt_mul_left (c:=den) _ (Rat.le_of_lt positive)
  grind

/-- Split on the *individual* character width W. In the short case the
middle limb of Theorem 1.1 is dominated by its last limb. In the long
case Proposition 12.1 (or the mean value if N>W) gives the other five. -/
theorem gm_all_lengths {j κ p h r v : Rat}
    (fixed : gmInput κ p h r v)
    (long : 5*(h-κ)≤6*p → gmLongInput j κ p h r v) :
    gmLongInput j κ p h r v ∨ 5*r≤5*h-8*p+20*v := by
  by_cases range : 5*(h-κ)≤6*p
  · exact .inl (long range)
  · rcases fixed with cap|mid|last
    · exact .inl (.inr (.inl cap))
    · exact .inr (by grind)
    · exact .inr last

end AO2.Profile
