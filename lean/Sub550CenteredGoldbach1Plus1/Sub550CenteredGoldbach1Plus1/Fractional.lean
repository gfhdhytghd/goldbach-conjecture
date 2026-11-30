import Sub550CenteredGoldbach1Plus1.Interpolation

namespace AO2.Profile

def groupMass (tag : Nat) (i : Nat) : List Rat → Rat
  | [] => 0
  | d::ds => (if ((tag/256) >>> i)%2==1 then d else 0)+groupMass tag (i+1) ds

def coveredMass (tags : List Nat) (i : Nat) (ds : List Rat) : Rat :=
  (tags.map fun tag => groupMass tag i ds).sum

private theorem coveredMass_cons (tags : List Nat) (i : Nat) (d : Rat) (ds : List Rat) :
    coveredMass tags i (d::ds)=(votes tags i:Rat)*d+coveredMass tags (i+1) ds := by
  induction tags with
  | nil => simp [coveredMass,votes,Rat.zero_add]
  | cons tag tags ih =>
    unfold coveredMass at ih ⊢
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    by_cases sel : ((tag/256) >>> i)%2==1
    · simp [groupMass,votes,sel]
      grind
    · simp [groupMass,votes,sel]
      grind

private theorem cover_mass (tags : List Nat) (den : Nat) (ds : List Rat) (i : Nat)
    (law : ∀ j<ds.length, votes tags (i+j)=den) : coveredMass tags i ds=(den:Rat)*ds.sum := by
  induction ds generalizing i with
  | nil =>
    induction tags with
    | nil => simp [coveredMass]
    | cons tag tags ih =>
      simpa [coveredMass,groupMass,Rat.zero_add] using ih (by simp)
  | cons d ds ih =>
    have head : votes tags i=den := by simpa using law 0 (by simp)
    have rest : ∀ j<ds.length, votes tags (i+1+j)=den := by
      intro j hj
      have m := law (j+1) (by simpa using hj)
      simpa [Nat.add_assoc,Nat.add_comm 1] using m
    rw [coveredMass_cons,head,ih _ rest,List.sum_cons]
    grind

/-- Each factor deficit occurs exactly the checked number of times, including
in a denominator-two fractional cover. The order of the packed groups is immaterial. -/
theorem cell_cover_mass {p : Params} {xs : List Nat} {q : Rect} {den word : Nat}
    (ok : cellOK p xs q den word=true) (deficits : List Rat) (size : deficits.length=xs.length) :
    coveredMass (unpack 8 word) 0 deficits=(den:Rat)*deficits.sum := by
  simp only [cellOK,Bool.and_eq_true] at ok
  apply cover_mass
  intro j hj
  have member : j∈List.range xs.length := List.mem_range.mpr (size ▸ hj)
  simpa using (List.all_eq_true.mp ok.1.1.1.1.2 j member)

/-- Contract for a generated narrow or hybrid lookup. The group multiplicity
and the affine estimate both use the very same cell and packed law. -/
def CatalogueSound (p : Params) (lookup : List Nat → Bool) : Prop :=
  ∀ xs, lookup xs=true → ∃ e : Entry p, matchesEntry xs e=true ∧
    ∀ h r : Rat, (p.time:Rat)≤h → h≤(p.top:Rat) → 0<r → r≤h →
      ∃ q d w, Contains q h r ∧ cellOK p e.lengths q d w=true ∧
        (∀ ds : List Rat, ds.length=e.lengths.length → coveredMass (unpack 8 w) 0 ds=(d:Rat)*ds.sum) ∧
        ∀ a b c : Rat, (∀ x, x=q.a ∨ x=q.b → ∀ y, y=q.l ∨ y=q.r →
          (cornerSurplus p e.lengths (unpack 8 w) d x y q.b:Rat)≤a*(x:Rat)+b*(y:Rat)+c) →
          0<a*h+b*r+c

theorem catalogue_sound {p : Params} {lookup : List Nat→Bool}
    (checked : ∀ xs, lookup xs=true → ∃ e : Entry p,
      matchesEntry xs e=true ∧ check p e.lengths e.proof=true) : CatalogueSound p lookup := by
  intro xs accept
  obtain ⟨e,matched,_⟩ := checked xs accept
  refine ⟨e,matched,?_⟩
  intro h r lo hi positive diag
  obtain ⟨q,d,w,inside,cell,strict⟩ := entry_affine_surplus e lo hi positive diag
  exact ⟨q,d,w,inside,cell,cell_cover_mass cell,strict⟩

end AO2.Profile
