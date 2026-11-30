import SubGoldenRoughChowla1Plus1.Certificates

namespace SubGoldenRoughChowla1Plus1

/-- A tagged partition refining the next dyadic grid also refines the present one. -/
theorem Refines.coarser {p n a b i u} (s : Refines p (n+1) a b i u) :
    Refines p n a b i u := by
  induction n generalizing a b i u with
  | zero =>
    obtain ⟨_, _, _, _, l, r, rfl, rfl⟩ := s
    exact Tagged.join l r
  | succ n ih =>
    obtain ⟨i₁, u₁, i₂, u₂, l, r, rfl, rfl⟩ := s
    exact ⟨i₁,u₁,i₂,u₂,ih l,ih r,rfl,rfl⟩

theorem Refines.forget {p n m a b i u} (nm : n ≤ m) (s : Refines p m a b i u) :
    Refines p n a b i u := by
  induction nm with
  | refl => exact s
  | step _ ih => exact ih (Refines.coarser s)

theorem Refines.exists_grid (p : Profile) (n : Nat) {l h : Rat} (lh : l ≤ h) :
    ∃ i u, Refines p n l h i u := by
  induction n generalizing l h with
  | zero => exact ⟨_,_,Tagged.cell (t := l) Rat.le_refl lh⟩
  | succ n ih =>
    obtain ⟨i₁,u₁,left⟩ := ih (l := l) (h := (l+h)/2) (by grind)
    obtain ⟨i₂,u₂,right⟩ := ih (l := (l+h)/2) (h := h) (by grind)
    exact ⟨_,_,i₁,u₁,i₂,u₂,left,right,rfl,rfl⟩

/-- Rounded lower Darboux cut on all tagged refinements. Observations may combine
    both sums, e.g. the continuous polynomial giving the model score. -/
def darbouxCut (p : Profile) (l h : Rat) (f : Rat → Rat → Rat) (q : Rat) : Prop :=
  ∃ n a, q < a ∧ ∀ i u, Refines p n l h i u → a ≤ f i u

/-- Strict order in the rational-cut representation of the integrals. -/
def StrictBelow (f g : Rat → Prop) : Prop :=
  (∀ q, f q → g q) ∧ ∃ q, g q ∧ ¬ f q

theorem cut_lt_of_bounds {p l h n f g} {a b : Rat} (lh : l ≤ h) (gap : a < b)
    (upper : ∀ i u, Refines p n l h i u → f i u ≤ a)
    (lower : ∀ i u, Refines p n l h i u → b ≤ g i u) :
    StrictBelow (darbouxCut p l h f) (darbouxCut p l h g) := by
  have cut_upper {q} (hq : darbouxCut p l h f q) : q < a := by
    obtain ⟨m,c,qc,all⟩ := hq
    obtain ⟨i,u,part⟩ := Refines.exists_grid p (max n m) lh
    have h₁ := all i u (Refines.forget (Nat.le_max_right ..) part)
    have h₂ := upper i u (Refines.forget (Nat.le_max_left ..) part)
    grind
  constructor
  · intro q hq
    have := cut_upper hq
    exact ⟨n,b,by grind,lower⟩
  · exact ⟨a,⟨n,b,gap,lower⟩,fun hq => Rat.lt_irrefl (cut_upper hq)⟩

def upperCostCut (p : Profile) (l : Rat) := darbouxCut p l (1/2) fun _ u => u
def modelScoreCut (p : Profile) (l : Rat) := darbouxCut p l (1/2) fun i _ => 1+i+i*i
def squareRootCut (p : Profile) (l : Rat) := darbouxCut p l (1/2) fun i _ => 4*i

private theorem grid_inside {p n l i u} (hl : 0 < l) (lh : l ≤ 1/2)
    (s : Refines p n l (1/2) i u) : Inside (gridBox p n l (1/2)) i u := by
  rw [gridBox_eq]
  exact quadrature_correct s hl lh Rat.le_refl

private theorem model_mono {l i : Rat} (hl : 0 ≤ l) (hi : l ≤ i) :
    1+l+l*l ≤ 1+i+i*i := by
  have := Rat.mul_nonneg (by grind : 0 ≤ i-l) (by grind : 0 ≤ i+l)
  grind

theorem positive_cut {p n l gap} (hl : 0 < l) (lh : l ≤ 1/2) (hg : 0 ≤ gap)
    (test : PositiveBox (gridBox p n l (1/2)) gap) :
    StrictBelow (upperCostCut p l) (modelScoreCut p l) ∧
    StrictBelow (upperCostCut p l) (squareRootCut p l) := by
  let box := gridBox p n l (1/2)
  have lo : 0 ≤ box.iLo := test.1
  have m : box.uHi < 1+box.iLo+box.iLo*box.iLo := by have := test.2.1; dsimp [box]; grind
  have b : box.uHi < 4*box.iLo := by have := test.2.2; dsimp [box]; grind
  have upper (i u) (part : Refines p n l (1/2) i u) : u ≤ box.uHi :=
    (grid_inside hl lh part).2.2.2
  exact ⟨cut_lt_of_bounds lh m upper (fun _ _ part => model_mono lo (grid_inside hl lh part).1),
    cut_lt_of_bounds lh b upper (fun _ _ part =>
      Rat.mul_le_mul_of_nonneg_left (grid_inside hl lh part).1 (by decide +kernel))⟩

theorem negative_cut {p n l} (hl : 0 < l) (lh : l ≤ 1/2)
    (test : NegativeBox (gridBox p n l (1/2))) :
    StrictBelow (modelScoreCut p l) (upperCostCut p l) := by
  let box := gridBox p n l (1/2)
  have lo : 0 ≤ box.iLo := test.1
  have gap : 1+box.iHi+box.iHi*box.iHi < box.uLo := by have := test.2; dsimp [box]; grind
  apply cut_lt_of_bounds lh gap
  · intro i u part
    have s := grid_inside hl lh (p := p) (n := n) part
    exact model_mono (Rat.le_trans lo s.1) s.2.1
  · exact fun _ _ part => (grid_inside hl lh part).2.2.1

def BracketsModel (p : Profile) (lo hi : Rat) : Prop :=
  StrictBelow (modelScoreCut p lo) (upperCostCut p lo) ∧
  StrictBelow (upperCostCut p hi) (modelScoreCut p hi)

theorem integral_brackets :
    BracketsModel .published (399/1000) (2/5) ∧
    BracketsModel .direct (383/1000) (387/1000) ∧
    BracketsModel .transferred (378/1000) (379/1000) := by
  exact ⟨⟨negative_cut (by decide +kernel) (by decide +kernel) published_bracket.1,
    (positive_cut (by decide +kernel) (by decide +kernel) (by decide +kernel) published_bracket.2).1⟩,
    ⟨negative_cut (by decide +kernel) (by decide +kernel) direct_bracket.1,
    (positive_cut (by decide +kernel) (by decide +kernel) (by decide +kernel) direct_bracket.2).1⟩,
    ⟨negative_cut (by decide +kernel) (by decide +kernel) transferred_bracket.1,
    (positive_cut (by decide +kernel) (by decide +kernel) (by decide +kernel) transferred_bracket.2).1⟩⟩

theorem integral_strict_improvement :
    StrictBelow (upperCostCut .transferred witnessCut) (squareRootCut .transferred witnessCut) :=
  (positive_cut (by decide +kernel) (by decide +kernel) (by decide +kernel) witness_separation).2

/-- Strict improvement holds for every rational cutoff in the full cubic strip.
    On the two halves of the interval, fixed enclosing cells suffice. -/
theorem strict_improvement_cubic {l : Rat} (hl : 1/3 ≤ l) (lh : l < 1/2) :
    StrictBelow (upperCostCut .transferred l) (squareRootCut .transferred l) := by
  have leftLo : (density .transferred (1/3) (1/2)).iLo = 4 := by decide +kernel
  have rightLo : (density .transferred (5/12) (1/2)).iLo = 4 := by decide +kernel
  have leftHi : (density .transferred (1/3) (1/2)).uHi = 81/5 := by decide +kernel
  have rightHi : (density .transferred (5/12) (1/2)).uHi = 2592/175 := by decide +kernel
  have all (i u : Rat) (part : Refines .transferred 1 l (1/2) i u) :
      u ≤ 79/5*(1/2-l) ∧ 16*(1/2-l) ≤ 4*i := by
    obtain ⟨_,_,_,_,left,right,rfl,rfl⟩ := part
    have b₁ := tagged_enclosure (l := 1/3) (h := 1/2) left
      (by decide +kernel) Rat.le_refl hl (by grind)
    have b₂ := tagged_enclosure (l := 5/12) (h := 1/2) right
      (by decide +kernel) Rat.le_refl (by grind) Rat.le_refl
    simp only [Inside,scaleBounds,leftLo,rightLo,leftHi,rightHi] at b₁ b₂
    grind
  exact cut_lt_of_bounds (Rat.le_of_lt lh)
    (show 79/5*(1/2-l) < 16*(1/2-l) by grind)
    (fun i u part => (all i u part).1) (fun i u part => (all i u part).2)

end SubGoldenRoughChowla1Plus1
