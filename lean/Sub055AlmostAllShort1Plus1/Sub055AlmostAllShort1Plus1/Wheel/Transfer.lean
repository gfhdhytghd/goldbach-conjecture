import Sub055AlmostAllShort1Plus1.Wheel.Moments

namespace Sub055AlmostAllShort1Plus1.Wheel
open Std Lean.Grind
attribute [local instance] Semiring.natCast
noncomputable section
local instance transferDecidable (p : Prop) : Decidable p := Classical.propDecidable p

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def star (ps : Factors) (rows : List Factors) (xs : List Nat) (mass : Nat → K) (n : Nat) :=
  sumOn ([]::rows) (fun s => starRow ps s xs mass n)

def rowCap (C : K) (s : Factors) : K := (C/(phi s:K))*2^s.length

structure Family (W : Nat) (rows : List Factors) : Prop where
  large : ∀ p∈rows.flatten, 2≤p
  coprime : ∀ p∈rows.flatten, p.Coprime W
  distinct : ∀ p∈rows.flatten, ∀ q∈rows.flatten, p≠q → p.Coprime q
  squarefree : ∀ s∈rows, s.Pairwise Nat.Coprime
  positive : ∀ s∈rows, 0<s.prod

/-- A one-sided transfer theorem. Its only distributional hypotheses are on
the actual joint residue masses. The exception cap is an explicit finite sum
over denominator tuples, including the incomplete-period remainders. -/
theorem progression_transfer (ps : Factors) (rows : List Factors) (xs : List Nat) (mass : Nat → K)
    (t start count m : Nat) (d delta C norm D : K)
    (wp : 0<ps.prod) (st : start%ps.prod=t%ps.prod) (unit : ∀ i∈xs, unitAt ps i=true)
    (fam : Family ps.prod rows) (sand : Sandwich ps t rows xs mass norm delta C)
    (ng : 0<((good ps t).length:K)) (sc : D*norm=normalizer ps) (singular : 1≤D)
    (hd : 0≤d) (margin : 2*d≤delta) :
    ∃ bad : List Nat, (bad.length:K)*d^(2*m) ≤ momentBudget rows (rowCap C) count (2*m) ∧
      ∀ n∈samples start ps.prod count, n∉bad → d≤star ps rows xs mass n := by
  let V := conditioned ps t norm xs mass
  let S := fun n => sumOn rows (fun s => V s n)
  let ns := samples start ps.prod count
  let bad := ns.filter (fun n => decide (d<mag (S n)))
  obtain ⟨base, coef⟩ := sandwich_row_bounds sand ng
  have bounds (s : Factors) (hs : s∈rows) (n : Nat) : mag (V s n) ≤ rowCap C s :=
    row_envelope s _ n _ (fun p hp => fam.large p (List.mem_flatten.mpr ⟨s,hs,hp⟩))
      (fam.squarefree s hs) (coef s hs)
  refine ⟨bad,progression_markov rows _ _ _ m count start ps.prod d hd fam.large fam.coprime
    fam.distinct bounds,?_⟩
  intro n hn pass
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hn
  have same : (start+ps.prod*j)%ps.prod=t%ps.prod := (stable_mod (Nat.dvd_refl _) _ _).trans st
  let n := start+ps.prod*j
  have identity (s : Factors) (hs : s∈([]::rows)) : starRow ps s xs mass n = D*V s n := by
    apply condition_identity _ _ _ _ t n _ _ sc wp _ same unit
    rcases List.mem_cons.mp hs with rfl | h
    · decide
    · exact fam.positive _ h
  have close : mag (S n) ≤ d := by
    apply Classical.byContradiction; intro h
    have larger : d < mag (S n) := by grind
    exact pass (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨j,hj,rfl⟩,decide_eq_true larger⟩)
  have lower := neg_le_mag (S n)
  have one := base n
  change delta≤V [] n at one
  have main : d≤V [] n + S n := by grind
  have cmp := OrderedRing.mul_le_mul_of_nonneg_right singular (Std.le_trans hd main)
  change d≤sumOn ([]::rows) (fun s => starRow ps s xs mass n)
  rw [scongr identity,smul,scons]
  change d≤D*(V [] n + S n)
  grind

end
end Sub055AlmostAllShort1Plus1.Wheel
