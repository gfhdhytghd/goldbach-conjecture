import Sub550CenteredGoldbach1Plus1.Profile

namespace AO2.Profile

def matchesEntry {p : Params} (xs : List Nat) (e : Entry p) : Bool :=
  (xs.length==e.lengths.length) && (e.lengths.zip xs).all (fun (a,b) => a≤b)

theorem matchesEntry_sound {p : Params} (xs : List Nat) (e : Entry p)
    (ok : matchesEntry xs e=true) : xs.length=e.lengths.length ∧
    (e.lengths.zip xs).all (fun (a,b) => a≤b)=true ∧ check p e.lengths e.proof=true := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨beq_iff_eq.mp a,b,e.checked⟩

end AO2.Profile
