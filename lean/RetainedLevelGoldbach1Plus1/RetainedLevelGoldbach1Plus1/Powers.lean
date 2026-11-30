import Std

namespace AH1.Powers

def timeWeight (p : Rat) := p + max 0 (p-1/2)

def uncond (l p z : Rat) := 1 + min (2*l-z) (timeWeight p-2*z)/2
def ordinary (l a p z : Rat) :=
  min (uncond l p z) (1+(timeWeight p+p-a-z)/2)
def dirichlet (l a p z : Rat) :=
  min (ordinary l a p z) (1+max (l-z) (2*l-a)/2)

/-- Closed limiting support of a high retained dyad (away from buffered faces). -/
structure Box (v cut : Rat) where
  l : Rat
  a : Rat
  beta : Rat
  gamma : Rat
  p : Rat
  z : Rat
  theta : Rat
  nu : Rat
  hLength : 0 ≤ theta ∧ theta ≤ l ∧ l ≤ 1/2
  divisor : 0 ≤ nu ∧ nu ≤ theta
  lengths : v ≤ a ∧ v ≤ beta ∧ a+beta = 1/2+l ∧ gamma = 1/2-l
  speeds : l+nu ≤ p ∧ p ≤ l+nu+1/2-theta
  levels : cut ≤ z ∧ z ≤ 1/2-theta
  primeGuard : 1/2 < beta → z+theta ≤ a

theorem kills_old_witness {v cut : Rat} (hv : v < cut) (b : Box v cut)
    (primeLong : 1/2 < b.beta) : v < b.a := by
  have := b.primeGuard primeLong
  have := b.hLength.1
  have := b.levels.1
  grind only

theorem exact_speed_branch (p z : Rat) :
    timeWeight p < 2*z ↔ p < (if z ≤ 1/4 then 2*z else z+1/4) := by
  grind [timeWeight]

theorem speed_frontier {l p z : Rat} (hz : 1/4 < z) (hp : p < z+1/4) :
    uncond l p z < 1 := by grind [uncond,timeWeight]

theorem uniform_speed_price {l p z cut eta : Rat} (hz : cut ≤ z)
    (hp : p ≤ z+1/4-eta) :
    uncond l p z ≤ 1-min (cut-1/4) eta := by grind [uncond,timeWeight]

theorem corner_iff {l a p z : Rat} (hz : 1/4 < z) :
    1 ≤ dirichlet l a p z ↔
      z ≤ 2*l ∧ z+1/4 ≤ p ∧ a+z ≤ 3*p-1/2 ∧ (z ≤ l ∨ a ≤ 2*l) := by
  grind [dirichlet,ordinary,uncond,timeWeight]

theorem canonical_corner {l a p z : Rat} (hz : 3/8 ≤ z) (ha : a ≤ 1) :
    1 ≤ dirichlet l a p z ↔ z ≤ 2*l ∧ z+1/4 ≤ p ∧ (z ≤ l ∨ a ≤ 2*l) := by
  rw [corner_iff (by grind)]
  grind

theorem envelope_upper {v cut : Rat} (b : Box v cut) :
    dirichlet b.l b.a b.p b.z ≤ 1+(1-cut)/2 := by
  have := b.hLength.2.2
  have := b.levels.1
  unfold dirichlet ordinary uncond
  grind

def extremal {v cut : Rat} (hv : v ≤ cut) (lo : 0 < cut) (hi : cut < 1/2) : Box v cut where
  l := 1/2
  a := cut
  beta := 1-cut
  gamma := 0
  p := 3/4+cut/2
  z := cut
  theta := 0
  nu := 0
  hLength := by grind
  divisor := by grind
  lengths := by grind
  speeds := by grind
  levels := by grind
  primeGuard := by grind

theorem sharp (v cut : Rat) (hv : v ≤ cut) (lo : 0 < cut) (hi : cut < 1/2) :
    ∃ b : Box v cut, dirichlet b.l b.a b.p b.z = 1+(1-cut)/2 := by
  refine ⟨extremal hv lo hi, ?_⟩
  dsimp [extremal,dirichlet,ordinary,uncond,timeWeight]
  grind

theorem infimum (t : Rat) (above : 5/4 < t) :
    ∃ cut : Rat, 1/4 < cut ∧ cut < 1/2 ∧ 5/4 < 1+(1-cut)/2 ∧ 1+(1-cut)/2 < t := by
  refine ⟨max (3/8) (1/2-(t-5/4)), ?_⟩
  grind

theorem no_minimizer {cut : Rat} (hi : cut < 1/2) : 5/4 < 1+(1-cut)/2 := by grind

theorem canonical :
    dirichlet (1/2) (3/8) (15/16) (3/8) = 21/16 ∧
    (177/128 : Rat)-21/16 = 9/128 ∧ (3/8 : Rat)+1/4 = 5/8 := by
  grind [dirichlet,ordinary,uncond,timeWeight]

/-- Canonical full-fast high tail, target RMS, unnormalized energy and count exponents. -/
theorem recombined_prices :
    (1+(7/64)/2-3/8 : Rat) = 87/128 ∧
    (1/2+7/64-3/8 : Rat) = 15/64 ∧
    (2+2*(7/64)-2*(3/8) : Rat) = 47/32 ∧
    (2*(7/64)-2*(3/8) : Rat) = -(17/32) := by grind

end AH1.Powers
