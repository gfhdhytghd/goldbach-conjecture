import Sub143PublishedShortGoldbach1Plus1.Replay
import Sub143PublishedShortGoldbach1Plus1.ShortCount

namespace Sub143PublishedShortGoldbach1Plus1.Cert
def verifiedDebits := entries.map (fun e => e.2.upper)
theorem verifiedDebit_sum : verifiedDebits.sum = 944191237 := complete_replay.2.1
end Sub143PublishedShortGoldbach1Plus1.Cert

namespace Sub143PublishedShortGoldbach1Plus1
open Cert

/-- Each comparison is oriented according to the sign of its Buchstab term. -/
structure SignedComparison where
  reference : Rat
  short : Rat
  error : Rat

private theorem sumComparison (rows : List SignedComparison)
    (h : ∀ b ∈ rows, b.reference ≤ b.short+b.error) :
    (rows.map (·.reference)).sum ≤ (rows.map (·.short)).sum + (rows.map (·.error)).sum := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil]; decide +kernel
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    grind

inductive DebitBounds (norm : Rat) : List Rat → List Nat → Prop
  | nil : DebitBounds norm [] []
  | cons {a : Rat} {n : Nat} {rest : List Rat} {units : List Nat} :
      a≤norm*(n:Rat)/1000000000 → DebitBounds norm rest units →
      DebitBounds norm (a::rest) (n::units)

/-- Each rational upper sum has the corresponding integer certificate entry. -/
private theorem sumDebits {values : List Rat} {units : List Nat} {norm : Rat}
    (h : DebitBounds norm values units) :
    values.sum ≤ norm*(units.sum:Rat)/1000000000 := by
  induction h with
  | nil => simp only [List.sum_nil]; grind
  | cons h hs ih =>
    simp only [List.sum_cons, Rat.natCast_add]
    grind

/-- Analytic inputs for one good start. Per-strip majorants and each signed
comparison are provided separately. The total numerical budget is a deduction. -/
structure AnalyticRow (U h : Nat) where
  select : Selector
  z : Nat
  steps : Nat
  reference : List Nat
  norm : Rat
  ratio : Rat
  norm_pos : 0<norm
  ratio_nonneg : 0≤ratio
  rangeReference : inSieveRange z steps reference
  rangeShort : inSieveRange z steps (window U h)
  pnt : norm*(999/1000) ≤ ratio*((reference.filter (fun n => decide n.Prime)).length : Rat)
  debitPieces : List Rat
  referenceLoss : ratio*(lostSum select z steps reference : Rat) ≤ debitPieces.sum+norm/1000
  debitBounds : DebitBounds norm debitPieces verifiedDebits
  branches : List SignedComparison
  signedReference : ratio*(sieveSum select z steps reference : Rat) = (branches.map (·.reference)).sum
  signedShort : (sieveSum select z steps (window U h) : Rat) = (branches.map (·.short)).sum
  branchComparison : ∀ b ∈ branches, b.reference ≤ b.short+b.error
  precision : (branches.map (·.error)).sum ≤ norm/1000

def AnalyticRow.toCompared {U h : Nat} (r : AnalyticRow U h) : ComparedRow U h where
  select := r.select
  z := r.z
  steps := r.steps
  reference := r.reference
  norm := r.norm
  ratio := r.ratio
  norm_pos := r.norm_pos
  ratio_nonneg := r.ratio_nonneg
  rangeReference := r.rangeReference
  rangeShort := r.rangeShort
  pnt := r.pnt
  debit := by
    have hi := sumDebits r.debitBounds
    rw [verifiedDebit_sum] at hi
    have he := r.referenceLoss
    grind
  compare := by
    rw [r.signedReference, r.signedShort]
    have hs := sumComparison r.branches r.branchComparison
    have he := r.precision
    grind

theorem prime_count_from_branches {U h : Nat} (r : AnalyticRow U h) :
    r.norm/100 ≤ ((primeList U h).length : Rat) := short_count r.toCompared

end Sub143PublishedShortGoldbach1Plus1

