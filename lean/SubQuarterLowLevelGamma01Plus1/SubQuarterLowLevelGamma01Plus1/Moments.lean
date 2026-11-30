import SubQuarterLowLevelGamma01Plus1.Goldbach

namespace AM5.Moments
open Std Lean.Grind TrackQ AH1
attribute [local instance] Semiring.natCast Ring.intCast

abbrev Blocks (R : Type) := Nat → Nat → R

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The supplied cardinality enumerates each even target in a block once. -/
def Within (card : Nat → Nat) (budget : Nat → R) (f : Blocks R) : Prop :=
  ∃ c : R, 0 ≤ c ∧ ∃ first : Nat, ∀ y, first ≤ y → energy (card y) (f y) ≤ c*budget y

theorem subtract {card : Nat → Nat} {budget : Nat → R} {f g h : Blocks R}
    (id : ∀ y i, i < card y → f y i = g y i + h y i)
    (full : Within card budget f) (part : Within card budget h) :
    Within card budget g := by
  obtain ⟨a,ha,y₁,h₁⟩ := full
  obtain ⟨b,hb,y₂,h₂⟩ := part
  refine ⟨2*(a+b),by grind only,max y₁ y₂,?_⟩
  intro y hy
  have e := low_energy (id y)
  have ha₁ := h₁ y (by omega)
  have hb₂ := h₂ y (by omega)
  grind only

/-- At any budget controlling low+arithmetic, the two standalone upper
bounds are equivalent. No orthogonality between those arrays enters. -/
theorem coupling {card : Nat → Nat} {budget : Nat → R} {corrected low arithmetic : Blocks R}
    (id : ∀ y i, i < card y → corrected y i = low y i + arithmetic y i)
    (bound : Within card budget corrected) :
    Within card budget low ↔ Within card budget arithmetic := by
  constructor
  · exact subtract (fun y i h => (id y i h).trans (by grind only)) bound
  · exact subtract id bound

/-- Price full R₁ and the ACTUAL high-minus-arithmetic array. Arithmetic can
be P, the surviving columns at RMS 3/4, D or its continuous volume, at
whichever scale both independent prices hold. -/
theorem matched_coupling {card : Nat → Nat} {budget : Nat → R}
    {one low arithmetic remainder : Blocks R}
    (matchRows : ∀ y i, i < card y → one y i = low y i + arithmetic y i + remainder y i)
    (full : Within card budget one) (price : Within card budget remainder) :
    Within card budget low ↔ Within card budget arithmetic := by
  let combined : Blocks R := fun y i => low y i + arithmetic y i
  have hc : Within card budget combined := subtract matchRows full price
  exact coupling (fun _ _ _ => rfl) hc

def Subcubic (card : Nat → Nat) (scale : Rat → Nat → R) (f : Blocks R) : Prop :=
  ∃ theta : Rat, theta < 3 ∧ Within card (scale theta) f

theorem enlarge {card : Nat → Nat} {a b : Nat → R} {f : Blocks R}
    (bound : Within card a f) (incl : ∀ y, a y ≤ b y) : Within card b f := by
  obtain ⟨c,hc,Y,h⟩ := bound
  exact ⟨c,hc,Y,fun y hy => Std.le_trans (h y hy)
    (OrderedRing.mul_le_mul_of_nonneg_left (incl y) hc)⟩

/-- Instantiate scale(theta,Y) with the unnormalized Y^theta. A fixed
positive gap absorbs epsilon losses. The reference price is for low+D. -/
theorem subcubic_iff {card : Nat → Nat} {scale : Rat → Nat → R}
    (mono : ∀ a b : Rat, a ≤ b → ∀ y, scale a y ≤ scale b y)
    {corrected low D : Blocks R}
    (id : ∀ y i, i < card y → corrected y i = low y i + D y i)
    (refPrice : Subcubic card scale corrected) :
    Subcubic card scale low ↔ Subcubic card scale D := by
  obtain ⟨u,hu,ref⟩ := refPrice
  constructor
  · rintro ⟨v,hv,part⟩
    by_cases h : u ≤ v
    · exact ⟨v,hv,(coupling id (enlarge ref (mono u v h))).mp part⟩
    · exact ⟨u,hu,(coupling id ref).mp (enlarge part (mono v u (by grind only)))⟩
  · rintro ⟨v,hv,part⟩
    by_cases h : u ≤ v
    · exact ⟨v,hv,(coupling id (enlarge ref (mono u v h))).mpr part⟩
    · exact ⟨u,hu,(coupling id ref).mpr (enlarge part (mono v u (by grind only)))⟩

/-- Finite reverse estimate for a lower bound large compared to the corrected energy. -/
theorem transfer_lower {I : Nat} {low principal corrected : Nat → R}
    (matchRows : ∀ i < I, corrected i = low i + principal i)
    (small : 4*energy I corrected ≤ energy I principal) :
    energy I principal ≤ 4*energy I low := by
  have h := low_energy (full := corrected) (low := principal) (high := low)
    (fun i hi => (matchRows i hi).trans (by grind only))
  grind only

/-- Countermodel to an implication between upper envelopes only. On I targets
a coherent component may have arbitrary energy while the two priced arrays vanish. -/
theorem envelope_model (I : Nat) (a : Rat) :
    energy I (fun _ => (-a)+a) = 0 ∧ energy I (fun _ => -a) = (I:Rat)*a^2 ∧
    energy I (fun _ => a) = (I:Rat)*a^2 := by
  unfold energy
  simp only [sum_const]
  grind only

/-- Squared norm of a nonconstant ternary column on complete periods of even
targets. This checks the power-envelope counterexample without a constant
numerator column for P-D. -/
def ternary (i : Nat) (amplitude : Rat) : Rat :=
  if i % 3 = 0 then 0 else if i % 3 = 1 then amplitude else -amplitude

theorem ternary_energy (K : Nat) (A : Rat) :
    energy (3*K) (fun i => ternary i A) = (K:Rat)*(2*A^2) := by
  unfold energy
  rw [sum_blocks,← sum_const]
  apply sum_congr
  intro j _
  simp [sum,ternary,Nat.add_mod]
  grind only

end AM5.Moments
