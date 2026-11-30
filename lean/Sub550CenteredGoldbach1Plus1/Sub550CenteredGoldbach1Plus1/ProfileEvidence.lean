import Sub550CenteredGoldbach1Plus1.Coverage
import Sub550CenteredGoldbach1Plus1.Dispatch

namespace AO2.Profile

/-- Expand an accepted lookup at an arbitrary rational height and cardinality.
The lower tuple, its denominator, its covering law and all corner inequalities
are included in the conclusion. -/
theorem lookup_corners {p : Params} {xs : List Nat} {entry : Entry p}
    (matchOK : matchesEntry xs entry=true) {h ρ : Rat}
    (low : (p.time:Rat)≤h) (high : h≤(p.top:Rat)) (positive : 0<ρ) (diag : ρ≤h) :
    (entry.lengths.zip xs).all (fun (a,b) => a≤b)=true ∧
    ∃ q den law, Contains q h ρ ∧
      (List.range entry.lengths.length).all (fun i => votes (unpack 8 law) i==den)=true ∧
      corner p entry.lengths (unpack 8 law) den q.a q.l q.b=true ∧
      corner p entry.lengths (unpack 8 law) den q.a q.r q.b=true ∧
      corner p entry.lengths (unpack 8 law) den q.b q.l q.b=true ∧
      corner p entry.lengths (unpack 8 law) den q.b q.r q.b=true := by
  have dominated := (matchesEntry_sound xs entry matchOK).2.1
  obtain ⟨q,d,w,inside,cell⟩ := entry_covers_strip entry low high (Rat.le_of_lt positive) diag
  refine ⟨dominated,q,d,w,inside,?_⟩
  simp only [cellOK,Bool.and_eq_true] at cell
  exact ⟨cell.1.1.1.1.2,cell.1.1.1.2,cell.1.1.2,cell.1.2,cell.2⟩

end AO2.Profile
