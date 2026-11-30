import Sub325SignedMellinShort1Plus1.Transfer

namespace Sub325SignedMellinShort1Plus1

open Std Lean.Grind

/-- Finite lists can keep multiplicities and additional zero or character labels. -/
theorem empty_sparse_list {ι : Type} (zs : List ι) (β : ι → Rat)
    (strip : ∀ ρ ∈ zs, β ρ ≤ 7/8) {v : Rat} (cut : v < 1/8) :
    zs.filter (fun ρ => decide (1-β ρ ≤ v)) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hz
  obtain ⟨mem, low⟩ := List.mem_filter.mp hz
  have := _root_.of_decide_eq_true low
  have := strip z mem
  grind

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]
attribute [local instance] Semiring.natCast

/-- On an actual block the short-slot and long-slot norms bound the entire
annular coefficient. No individual artificial shifted mode is required. -/
structure EnergyBlock (K : Type) [Field K] [LE K] [LT K] (x h S A : Nat) where
  support : List Nat
  weights : Nat → Nat → K
  central : Nat → K
  annulus : Nat → K
  far : Nat → K
  higherPowers : Nat → K
  shortEnergy : K
  longEnergy : K
  gap : K
  positive : 0 < gap
  identity : ∀ n ∈ window x h, primeMass weights support n + higherPowers n =
    central n + annulus n + far n
  centralLower : ∀ n ∈ window x h, 4 ≤ n → n%2=0 → 3*gap ≤ central n
  schwarz : ∀ n ∈ window x h, (annulus n)^2 ≤ shortEnergy*longEnergy
  normBudget : shortEnergy*longEnergy ≤ gap^2
  powerCost : ∀ n ∈ window x h, higherPowers n ≤ gap
  farBudget : total (window x h) (fun n => (far n)^2) * (S : K) ≤ (A : K)*(h : K)*gap^2

def EnergyBlock.toArcBlock {x h S A : Nat} (b : EnergyBlock K x h S A) :
    ArcBlock K x h S 0 A where
  support := b.support
  weights := b.weights
  drop := fun _ => false
  center := b.central
  annulus := b.annulus
  far := b.far
  higherPowers := b.higherPowers
  gap := b.gap
  positive := b.positive
  identity := b.identity
  centralLower := fun n hn four even _ => b.centralLower n hn four even
  signedAnnulus := by
    intro n hn _ _ _
    have sq := b.schwarz n hn
    have cap := b.normBudget
    have pos := b.positive
    apply Classical.byContradiction
    intro neg
    have := OrderedRing.mul_pos (show 0 < -b.annulus n - b.gap by grind)
      (show 0 < -b.annulus n + b.gap by grind)
    grind
  powerCost := b.powerCost
  discards := by simp
  energy := b.farBudget

theorem block_count_from_energies {x h S A : Nat} (b : EnergyBlock K x h S A) :
    exceptions x h*S ≤ A*h := by simpa using block_transfer b.toArcBlock

/-- Genuine prime pairs and the floor of the rational target power. The
analytic input is visible in the type, including every translated tile. -/
theorem two_prime_from_energies {θ : Rat} (hθ : candidateBoundary < θ) (unit : θ ≤ 1)
    {A X₀ : Nat}
    (analytic : ∀ u, X₀ ≤ u → ∀ z, u ≤ z → z < u+rationalFloor u θ →
      let l := rationalFloor z (blockExponent θ)
      0 < l ∧ l ≤ 2*rationalFloor u θ ∧
        Nonempty (EnergyBlock K z l (rationalFloor u (candidateRate θ)) A))
    {x : Nat} (xp : 0 < x) (hx : X₀ ≤ x) :
    let k := θ.den*(candidateRate θ).den
    let m := θ.num.toNat*(candidateRate θ).den
    let r := (candidateRate θ).num.toNat*θ.den
    (exceptions x (rationalFloor x θ))^k ≤ (6*A)^k*x^(m-r) := by
  apply Nat.le_trans (conditional_two_prime_floor_bound (K := K) (D := 0) (A := A)
    hθ unit (X₀ := X₀) ?_ xp hx)
  · simp
  · intro u hu z low high
    obtain ⟨positive, length, ⟨block⟩⟩ := analytic u hu z low high
    exact ⟨positive, length, ⟨block.toArcBlock⟩⟩

end Sub325SignedMellinShort1Plus1
