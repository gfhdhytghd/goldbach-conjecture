import Sub143PublishedShortGoldbach1Plus1.Profiles

namespace Sub143PublishedShortGoldbach1Plus1.Cert

abbrev mesh := 384
abbrev quantum := 1000000000
abbrev Knot := Nat × Nat

def caps : List Nat := [52602,54363,55515,56219,56591,56714,56715,56648,56439,56153]
def capIndex (i : Nat) := min 9 (if i<3*mesh then (i-2*mesh)/(mesh/8) else i/mesh+5)

def baseNodes (i : Nat) : List Knot → Bool
  | [] => i==2*mesh+1
  | (lo,hi)::tail => lo*i ≤ mesh*quantum && mesh*quantum ≤ hi*i &&
    baseNodes (i+1) tail

/-- The three lists walk in parallel, so a delayed value costs one list head. -/
def advances (i : Nat) (prev left : Knot) : List Knot → List Knot → Bool
  | now::rest, right::delay =>
    let d := 6*mesh*mesh
    let lb := 3*mesh*mesh*(2*(i-1)*prev.1+left.1+right.1)
    let ub := 3*mesh*mesh*(2*(i-1)*prev.2+left.2+right.2)
    d*i*now.1 + quantum ≤ lb && ub + quantum ≤ d*i*now.2 &&
      100000*(4*mesh*mesh*(max prev.2 now.2)+quantum) ≤
        (caps[capIndex (i-1)]?.getD 0)*(4*mesh*mesh*quantum) &&
      advances (i+1) now right rest delay
  | [], _ => i==5*mesh+1
  | _, _ => false

def envelopeOK (table : List Knot) : Bool :=
  table.length==4*mesh+1 && baseNodes mesh (table.take (mesh+1)) &&
  advances (2*mesh+1) (table[mesh]?.getD (0,0)) (table.headD (0,0)) (table.drop (mesh+1)) (table.drop 1) &&
  let knot := table[2*mesh]?.getD (0,0)
  169314*quantum < 300000*knot.1 && 300000*knot.2 < 169316*quantum

/-- Rational interval propagation for one trapezoid, conditional on the
quadrature remainder established from the delay equation in the manuscript. -/
theorem enclose_step {p l r u P L R U w x y : Rat}
    (nonneg : 0≤w) (prev : p≤x ∧ x≤P) (left : l≤y ∧ y≤L)
    {z : Rat} (right : r≤z ∧ z≤R) {a d : Rat} (positive : 0<d)
    (low : d*u≤w*p+(l+r)/2-a) (high : w*P+(L+R)/2+a≤d*U)
    {h : Rat} (error : w*x+(y+z)/2-a≤d*h ∧ d*h≤w*x+(y+z)/2+a) :
    u≤h ∧ h≤U := by
  have hp := Rat.mul_le_mul_of_nonneg_left prev.1 nonneg
  have hP := Rat.mul_le_mul_of_nonneg_left prev.2 nonneg
  have h1 : d*u≤d*h := by grind
  have h2 : d*h≤d*U := by grind
  constructor
  · apply Classical.byContradiction
    intro bad
    have hh := Rat.mul_lt_mul_of_pos_left (Rat.not_le.mp bad) positive
    grind
  · apply Classical.byContradiction
    intro bad
    have hh := Rat.mul_lt_mul_of_pos_left (Rat.not_le.mp bad) positive
    grind

/-- Outward maximum of the ten constant bounds and the reciprocal branch.
The return value is a fraction in lowest terms only when convenient. -/
def omegaCap (cl cu q Q : Nat) : Nat × Nat := Id.run do
  let mut top := 0
  for j in [:8] do
    if (16+j)*q≤8*cu && 8*cl≤(17+j)*Q then
      top := max top (caps[j]?.getD 0)
  if 3*q≤cu && cl≤4*Q then top := max top 56439
  if 4*q≤cu then top := max top 56153
  if cl<2*Q then
    let d := max Q (max cl 1)
    if top*d<100000*Q then return (Q,d)
  return (top,100000)

end Sub143PublishedShortGoldbach1Plus1.Cert
