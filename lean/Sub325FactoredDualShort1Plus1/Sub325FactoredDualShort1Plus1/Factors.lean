import Sub325FactoredDualShort1Plus1.Dispersion

namespace Sub325FactoredDualShort1Plus1

open Std Lean.Grind
variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

/-- Size eligibility only. In the last branch the two selected entries are at
different positions. x can be the outer smooth variable and z the Poisson variable. -/
def SizeCover (β : K) (smooth : K → Prop) (xs : List K) : Prop :=
  (∃ x rest, xs=x::rest ∧ β ≤ x ∧ smooth x) ∨
  (∃ left right, xs=left++right ∧ 1-β ≤ left.sum ∧ left.sum ≤ β) ∨
  (∃ x z rest, xs=x::z::rest ∧ smooth x ∧ smooth z ∧
    1/6 ≤ x ∧ x < 1-β ∧ 2*β-1 < z ∧ z ≤ x)

private theorem first_crossing (xs : List K) (acc β : K)
    (below : acc < 1-β) (enough : 1-β ≤ acc+xs.sum)
    (step : ∀ x ∈ xs, x ≤ 2*β-1) :
    ∃ left right, xs=left++right ∧ 1-β ≤ acc+left.sum ∧ acc+left.sum ≤ β := by
  induction xs generalizing acc with
  | nil => simp only [List.sum_nil] at enough; grind
  | cons x tail ih =>
    have dx := step x (by simp)
    by_cases hit : 1-β ≤ acc+x
    · exact ⟨[x],tail,rfl,by simp only [List.sum_cons,List.sum_nil]; grind⟩
    · have next : 1-β ≤ acc+x+tail.sum := by simp only [List.sum_cons] at enough; grind
      obtain ⟨left,right,eq,lo,hi⟩ := ih (acc+x) (by grind) next
        (fun z hz => step z (List.mem_cons_of_mem _ hz))
      exact ⟨x::left,right,by simp [eq],by simp only [List.sum_cons]; grind⟩

private theorem ordered_cover (xs : List K) (β : K) (smooth : K → Prop)
    (lo : 4/7 ≤ β) (hi : β ≤ 3/5) (norm : xs.sum=1)
    (ord : xs.Pairwise fun x z => z ≤ x)
    (cut : ∀ x ∈ xs, 2*β-1 < x → smooth x) : SizeCover β smooth xs := by
  cases xs with
  | nil => simp only [List.sum_nil] at norm; grind
  | cons x tail =>
    by_cases big : β ≤ x
    · exact Or.inl ⟨x,tail,rfl,big,cut x (by simp) (by grind)⟩
    by_cases hit : 1-β ≤ x
    · exact Or.inr (Or.inl ⟨[x],tail,rfl,by simp only [List.sum_cons,List.sum_nil]; grind⟩)
    cases tail with
    | nil => simp only [List.sum_cons,List.sum_nil] at norm; grind
    | cons z tail =>
      have xz := (List.pairwise_cons.mp ord).1 z (by simp)
      have sorted := (List.pairwise_cons.mp ord).2
      by_cases small : z ≤ 2*β-1
      · obtain ⟨l,r,eq,lower,upper⟩ := first_crossing (z::tail) x β (by grind)
          (by simp only [List.sum_cons] at norm ⊢; grind) (by
            intro t ht
            rcases List.mem_cons.mp ht with rfl | mem
            · exact small
            · have := (List.pairwise_cons.mp sorted).1 t mem; grind)
        exact Or.inr (Or.inl ⟨x::l,r,by simp [eq],by simp only [List.sum_cons]; grind⟩)
      by_cases largeOuter : 1/6 ≤ x
      · exact Or.inr (Or.inr ⟨x,z,tail,rfl,cut x (by simp) (by grind),
          cut z (by simp) (by grind),largeOuter,by grind,by grind,xz⟩)
      cases tail with
      | nil => simp only [List.sum_cons,List.sum_nil] at norm; grind
      | cons t rest =>
        have zt := (List.pairwise_cons.mp sorted).1 t (by simp)
        by_cases triple : 1-β ≤ x+z+t
        · exact Or.inr (Or.inl ⟨[x,z,t],rest,rfl,by
            simp only [List.sum_cons,List.sum_nil]; grind⟩)
        obtain ⟨l,r,eq,lower,upper⟩ := first_crossing rest (x+z+t) β (by grind)
          (by simp only [List.sum_cons] at norm; grind) (by
            intro s hs
            have := (List.pairwise_cons.mp (List.pairwise_cons.mp sorted).2).1 s hs
            grind)
        exact Or.inr (Or.inl ⟨x::z::t::l,r,by simp [eq],by simp only [List.sum_cons]; grind⟩)

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
private theorem sum_perm {xs ys : List K} (p : xs.Perm ys) : xs.sum=ys.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; grind
  | trans _ _ left right => exact left.trans right

/-- Any number of labelled factors, including the order-seven identity. The
strict slack above 4/7 absorbs fixed dyadic constants in the Möbius cutoff. -/
theorem order_seven_size_cover (mob sm : List K) {β : K} (lo : 4/7 ≤ β)
    (hi : β ≤ 3/5) (norm : (mob++sm).sum=1) (cut : ∀ x ∈ mob, x ≤ 2*β-1) :
    ∃ xs, xs.Perm (mob++sm) ∧ SizeCover β (· ∈ sm) xs := by
  classical
  let cmp (x z : K) := decide (z ≤ x)
  let xs := (mob++sm).mergeSort cmp
  have perm : xs.Perm (mob++sm) := List.mergeSort_perm _ _
  have ordered : xs.Pairwise fun x z => z ≤ x := by
    have h := List.pairwise_mergeSort (le := cmp) (fun a b c => by simp [cmp]; grind)
      (fun a b => by simp [cmp]; grind) (mob++sm)
    simpa only [xs,cmp,decide_eq_true_eq] using h
  refine ⟨xs,perm,ordered_cover xs β _ lo hi ((sum_perm perm).trans norm) ordered ?_⟩
  intro x hx big
  rcases List.mem_append.mp (perm.mem_iff.mp hx) with h | h
  · have := cut x h; grind
  · exact h

/-- Exhaustive subset exponents for n equal factors, allowing padded units. -/
def subsetSums : List Rat → List Rat
  | [] => [0]
  | x::xs => let rest := subsetSums xs; rest ++ rest.map (x+·)

theorem sublist_sum_mem {ys xs : List Rat} (h : ys.Sublist xs) :
    ys.sum ∈ subsetSums xs := by
  induction h with
  | slnil => simp [subsetSums]
  | cons x _ ih => exact List.mem_append_left _ ih
  | cons_cons x _ ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,by simp⟩)

private theorem equal_fifth_sums :
    (subsetSums (List.replicate 5 (1/5))).all
      (fun s => decide (s ≤ 2/5 ∨ 3/5 ≤ s)) = true := by decide +kernel

private theorem equal_seventh_sums :
    (subsetSums (List.replicate 7 (1/7))).all
      (fun s => decide (s ≤ 3/7 ∨ 4/7 ≤ s)) = true := by decide +kernel

/-- Direct coordinate, Poisson triangle, all bilinear partitions, frozen
two-factor strip, and the strict factored split all fail on this vector.
The high-offset witness is k=1/8. -/
theorem quintuple_uncovered {y : Rat} (lo : 17/30 ≤ y) (hi : y ≤ 3/5) :
    (1/5 : Rat) < y ∧ y-4/5 < 0 ∧ y < 4/5+(1/8)/2 ∧
    (∀ s ∈ subsetSums (List.replicate 5 (1/5)), ¬ (1-y < s ∧ s < y)) ∧
    (3*y-1)/2 < 3/5 ∧
    ¬ (∃ δ : Rat, 2*(4/5)+1/8-2*y < δ ∧ δ < 1-y+1/8) := by
  have sums := List.all_eq_true.mp equal_fifth_sums
  refine ⟨by grind,by grind,by grind,?_,by grind,quintuple_no_split hi⟩
  intro s hs
  have cases := _root_.of_decide_eq_true (sums s hs)
  rcases cases with l | r <;> grind

/-- Six Möbius factors of exponent 1/7, one smooth of exponent 1/7,
and unit smooth factors. Even the permissive geometric tests fail here. -/
theorem seventh_uncovered {y : Rat} (hi : y < 4/7) :
    y-6/7 < 0 ∧ y < 6/7+(1/8)/2 ∧
    (∀ s ∈ subsetSums (List.replicate 7 (1/7)), ¬ (1-y ≤ s ∧ s ≤ y)) ∧
    (3*y-1)/2 < 6/7 ∧ (1/7 : Rat) < 1/6 := by
  have sums := List.all_eq_true.mp equal_seventh_sums
  refine ⟨by grind,by grind,?_,by grind,by decide +kernel⟩
  intro s hs
  have cases := _root_.of_decide_eq_true (sums s hs)
  rcases cases with l | r <;> grind

/-- Necessary tests for the four proposed estimates at q=1. The direct
coordinate needs only positive length here. The two-smooth test even permits
reusing an entry. The dual test drops all restrictions on the outer group. -/
def LongTests (sm mob : List Rat) (y k : Rat) : Prop :=
  (∃ s ∈ sm, y ≤ s ∨ 1-s < y ∨ 1-s+k/2 < y) ∨
  (∃ s ∈ subsetSums (sm++mob), 1-y < s ∧ s < y) ∨
  (∃ s ∈ sm, ∃ t ∈ sm, 1-s-t ≤ (3*y-1)/2) ∨
  (∃ s ∈ sm, ∃ δ : Rat, 2*(1-s)+k-2*y < δ ∧ δ < 1-y+k)

theorem no_four_way_cover {y k : Rat} (lo : 17/30 ≤ y) (hi : y ≤ 3/5) (pk : 0 ≤ k) :
    ¬ LongTests (List.replicate 5 (1/5)) [] y k := by
  obtain ⟨large,coord,_,part,frozen,_⟩ := quintuple_uncovered lo hi
  unfold LongTests
  simp only [List.append_nil, List.mem_replicate]
  rintro (⟨s,hs,direct⟩ | ⟨s,hs,bal⟩ | ⟨s,hs,t,ht,two⟩ | ⟨s,hs,δ,near,far⟩)
  · rw [hs.2,show (1-1/5 : Rat)=4/5 by decide +kernel] at direct
    rcases direct with d | d | d <;> grind only
  · exact part s hs bal
  · rw [hs.2,ht.2,show (1-1/5-1/5 : Rat)=3/5 by decide +kernel] at two
    exact (Std.not_le_of_gt frozen) two
  · rw [hs.2,show (1-1/5 : Rat)=4/5 by decide +kernel] at near
    exact (quintuple_no_split (k := k) hi) ⟨δ,near,far⟩

end Sub325FactoredDualShort1Plus1
