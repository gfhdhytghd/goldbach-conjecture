import SubGoldenRoughChowla1Plus1.Quadrature

namespace SubGoldenRoughChowla1Plus1

/-- Exact projection of the three limiting inequalities in Maynard III, Proposition 5.3,
    when the longer input prime has length exponent 1-α. -/
theorem published_split_iff (α δ : Rat) :
    (∃ v, 7*v+12*(1/2+δ-v) < 4 ∧ 2*δ+v < 1-α ∧ 1-α < 1-v) ↔
    δ < (5*α-2)/12 ∧ δ < (3-5*α)/22 := by
  constructor
  · rintro ⟨v,h₁,h₂,h₃⟩
    grind
  · rintro ⟨h₁,h₂⟩
    exact ⟨((2+12*δ)/5 + min α (1-α-2*δ))/2,by grind,by grind,by grind⟩

/-- Limiting parameter inequalities for Lichtman's Proposition 5.2 with Q₃=1.
    The strict split leaves room for the proposition's epsilon losses. -/
theorem direct_split {α t : Rat} (ha : 0 < α) (hb : α ≤ 1/2) (ht : 1/2 ≤ t)
    (h₁ : t < 1-α) (h₂ : t < (2-7/32+3*α)/5) :
    ∃ a b : Rat, 0 < a ∧ 0 < b ∧ a+b=t ∧ a<α ∧ 2*α+b<1 ∧
      7/32+α+a+5*b < 2 ∧ 2*(7/32)*(α-b)+α+a+5*b < 2 := by
  let r := min (α/2) (min ((1-α-t)/2) ((2-7/32+3*α-5*t)/8))
  refine ⟨α-r,t-α+r,?_⟩
  dsimp [r]
  grind

def spectralExponent : Rat := 7/32
def pivotLow (t : Rat) := 2*t-1
def pivotHigh (t : Rat) :=
  min ((1-(1+spectralExponent)*t)/(3/2-2*spectralExponent))
      ((2-2*t-spectralExponent)/3)

/-- Terminal exponents for the three left sides when the greedy packing succeeds. -/
def packingMargins (t : Rat) : Prop :=
  2*pivotLow t < pivotHigh t ∧ 2*pivotLow t < 1-t ∧
  spectralExponent+2*t+3*pivotLow t < 2 ∧
  (2+2*spectralExponent)*t+(3-4*spectralExponent)*pivotLow t < 2

instance {t} : Decidable (packingMargins t) := by unfold packingMargins; infer_instance

theorem support_constants :
    pivotLow (5/9) = 1/9 ∧ pivotHigh (5/9) = 193/864 ∧
    (5/9)/3 < pivotHigh (5/9) ∧ packingMargins (5/9) ∧
    (57/112)/2 = pivotHigh (57/112) ∧ packingMargins (57/112) := by decide +kernel

end SubGoldenRoughChowla1Plus1
