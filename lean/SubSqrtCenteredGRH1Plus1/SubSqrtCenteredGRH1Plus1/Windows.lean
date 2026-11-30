import SubSqrtCenteredGRH1Plus1.PrimeDeterminant

namespace SubSqrt.Windows
open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Mixed-boundary comparison gives m ≤ κ r² ≤ M. The continuum
eigenvalue relation then transfers the quadratic radius, on both sides. -/
theorem ground_scale {a κ r m M C S : R} (ha : 0≤a)
    (mixed : m≤κ*r*r ∧ κ*r*r≤M) (eigen : a*κ=C*S) :
    m*a≤C*S*r*r ∧ C*S*r*r≤M*a := by
  have l := OrderedRing.mul_le_mul_of_nonneg_right mixed.1 ha
  have u := OrderedRing.mul_le_mul_of_nonneg_right mixed.2 ha
  have eq : κ*r*r*a=C*S*r*r := by rw [←eigen]; grind only
  exact ⟨eq ▸ l,eq ▸ u⟩

/-- Loss from the ground mass and the first continuum gap. Units are ground
eigenvalues. The hypotheses hold uniformly once the form discrepancy is ≤1/4. -/
theorem rayleigh {a t g b m : R} (ha : 0<a) (cap : t≤a) (gap : 3*a≤4*g)
    (gapCap : g≤a) (normB : 4*b≤5*a) (mass : 3*a≤4*m)
    (ineq : g*m≤(g+b)*(a-t)) : 4*t≤3*a := by
  have h := OrderedRing.mul_nonneg (show 0≤4*g-3*a by grind only) (show 0≤4*m by grind only)
  have h' := OrderedRing.mul_nonneg (show 0≤4*m-3*a by grind only) (show 0≤3*a by grind only)
  have h'' := OrderedRing.mul_nonneg (show 0≤9*a-4*(g+b) by grind only) (show 0≤a-t by grind only)
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_pos ha (show 0<4*t-3*a by grind only)
  grind only

/-- Both signs follow from a single cumulative-discrepancy bound. The two
analytic inputs come from integration by parts and mixed-boundary Poincaré. -/
theorem form_bound {v energy derivative cdf r p : R}
    (hr : 0≤r) (hc : 0≤cdf) (hp : 0<p)
    (variation : -4*cdf*r*derivative≤v ∧ v≤4*cdf*r*derivative)
    (coercivity : p*derivative≤energy) :
    -(4*cdf*r*energy) ≤ p*v ∧ p*v≤4*cdf*r*energy := by
  have c := OrderedRing.mul_nonneg (show 0≤4*cdf by grind only) hr
  have lim := OrderedRing.mul_le_mul_of_nonneg_left coercivity c
  have lo := OrderedRing.mul_le_mul_of_nonneg_left variation.1 (Std.le_of_lt hp)
  have hi := OrderedRing.mul_le_mul_of_nonneg_left variation.2 (Std.le_of_lt hp)
  grind only

/-- A single predicate G specifies the good totals before any radius is chosen. -/
theorem simultaneous {N W : Type} (G : N→Prop) (admissible : N→W→Prop)
    (a t g b m : N→W→R)
    (bounds : ∀ n, G n → ∀ w, admissible n w →
      0<a n w ∧ t n w≤a n w ∧ 3*a n w≤4*g n w ∧ g n w≤a n w ∧
      4*b n w≤5*a n w ∧ 3*a n w≤4*m n w ∧
      g n w*m n w≤(g n w+b n w)*(a n w-t n w)) :
    ∀ n, G n → ∀ w, admissible n w → 4*t n w≤3*a n w := by
  intro n hn w hw
  obtain ⟨ha,cap,gap,gc,norm,mass,ineq⟩ := bounds n hn w hw
  exact rayleigh ha cap gap gc norm mass ineq

/-- Universal quantification of the closed disc in scaled coordinates. -/
theorem discs {F W : Type} [Field F] (v : Fredholm.Magnitude F R)
    (G : Nat→Prop) (admissible : Nat→W→Prop)
    (r c : Nat→W→R) (eigen : Nat→W→Nat→F) (det : Nat→W→F→F)
    (bounds : ∀ n, G n → ∀ w, admissible n w →
      r n w*c n w<1 ∧ ∀ j, v.norm (eigen n w j)≤c n w)
    (product : ∀ n w z,
      Fredholm.Tends (fun k => v.norm (Fredholm.product (fun j => z*eigen n w j) 0 k)) (v.norm (det n w z)) ∧
      ∃ k, ∀ l, Fredholm.mass (fun j => v.norm (z*eigen n w j)) k l≤1/2) :
    ∀ n, G n → ∀ w, admissible n w → ∀ z, v.norm z≤r n w → det n w z≠0 := by
  intro n hn w hw z hz
  obtain ⟨inside,cap⟩ := bounds n hn w hw
  obtain ⟨limit,tail⟩ := product n w z
  exact Fredholm.disc_free v _ _ _ hz cap inside limit tail

attribute [local instance] Semiring.natCast

/-- A real radius can be tested in twice-the-midpoint coordinates. -/
def closed (N : Nat) (h : R) (p : Nat) := (N:R)≤2*(p:R)+2*h ∧ 2*(p:R)≤(N:R)+2*h
def interior (N : Nat) (h : R) (p : Nat) := (N:R)<2*(p:R)+2*h ∧ 2*(p:R)<(N:R)+2*h

theorem enlarge {N p : Nat} {h r : R} (gap : h<r) (within : closed N h p) :
    interior N r p := by unfold closed at within; unfold interior; grind only

/-- The product and Rayleigh properties for an indexed physical profile.
The arithmetic mass retains both prime factors and both endpoint tests. -/
structure Profile (N : Nat) (keep : Nat→Prop) (R : Type)
    [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] where
  weight : Nat→R
  positive : ∀ p, PrimeDeterminant.PairAt N keep p → 0<weight p
  a : R
  t : R
  gap : R
  b : R
  ha : 0<a
  cap : t≤a
  hgap : 0<gap
  eigen : Nat→R
  upper : ∀ j, eigen j≤t
  attained : t=a → ∃ j, eigen j=a
  isZero : R→Prop
  zeros : ∀ z, isZero z ↔ ∃ j, z*eigen j=1
  below : gap*PrimeDeterminant.primeMass N keep weight (List.range (N+1))≤(gap+b)*(a-t)
  above : a-t≤PrimeDeterminant.primeMass N keep weight (List.range (N+1))

theorem prime_segments {W : Type} (N : Nat) (admissible : W→Prop)
    (keep : W→Nat→Prop) (P : ∀ w, admissible w → Profile N (keep w) R) :
    (∀ w (hw : admissible w), ∀ z, 0≤z → z*(P w hw).a≤1 → ¬(P w hw).isZero z) ↔
    ∀ w, admissible w → ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p≠q ∧ p+q=N ∧ keep w p ∧ keep w q := by
  have criterion (w) (hw : admissible w) :=
    let u := P w hw
    PrimeDeterminant.segment_iff_primes N (keep w) u.weight u.positive u.ha u.cap u.hgap
      u.eigen u.upper u.attained u.isZero u.zeros u.below u.above
  constructor
  · intro free w hw
    obtain ⟨p,hp,q,hq,eq,ne,wp,wq⟩ := (criterion w hw).mp (free w hw)
    exact ⟨p,q,hp,hq,ne,eq,wp,wq⟩
  · intro pairs w hw
    obtain ⟨p,q,hp,hq,ne,eq,wp,wq⟩ := pairs w hw
    exact (criterion w hw).mpr ⟨p,hp,q,hq,eq,ne,wp,wq⟩

end SubSqrt.Windows
