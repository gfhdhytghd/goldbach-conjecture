import SubSqrtCenteredGRH1Plus1.Exponents

namespace SubSqrt.Factors
open Std Lean.Grind

structure Factor where
  size : Rat
  mobius : Bool
  deriving DecidableEq

def mass : List Factor → Rat
  | [] => 0
  | f::fs => f.size+mass fs

def medium (s hi : Rat) (fs : List Factor) :=
  ∃ sub : List Factor, sub.Sublist fs ∧ s≤mass sub ∧ mass sub≤hi

private theorem cross {s : Rat} {xs : List Factor}
    (tiny : ∀ f ∈ xs, f.size<s) (over : s≤mass xs) (hs : 0<s) :
    ∃ ys : List Factor, ys.Sublist xs ∧ s≤mass ys ∧ mass ys<2*s := by
  induction xs with
  | nil => simp [mass] at over; grind only
  | cons f fs ih =>
    by_cases rest : s≤mass fs
    · obtain ⟨ys,sub,h1,h2⟩ := ih (fun g h => tiny g (by simp [h])) rest
      exact ⟨ys,sub.cons _,h1,h2⟩
    · have := tiny f (by simp)
      exact ⟨_,.refl _,over,by simp only [mass]; grind only⟩

private theorem split_mass (p : Factor→Bool) (xs : List Factor) :
    mass (xs.filter p)+mass (xs.filter fun a => !(p a))=mass xs := by
  induction xs with
  | nil => change (0:Rat)+0=0; decide +kernel
  | cons f fs ih => cases h : p f <;> simp [h,mass] <;> grind only

private theorem mass_nonneg {xs : List Factor} (h : ∀ f ∈ xs, 0≤f.size) : 0≤mass xs := by
  induction xs with
  | nil => simp [mass]
  | cons f fs ih =>
    have := h f (by simp)
    have := ih (fun g hg => h g (by simp [hg]))
    simp only [mass]; grind only

/-- Order four has at most eight factors and every Möbius exponent is at most
1/4 plus dyadic slack. The lemma allows arbitrary tuple length. -/
theorem classify_range {s hi slack : Rat} (hs : 0<s) (twice : 2*s≤hi)
    (three : 1+slack<3*hi) (room : s+slack<1) (mobCap : 1/4+slack≤hi)
    (xs : List Factor) (total : 1-slack≤mass xs ∧ mass xs≤1+slack)
    (pos : ∀ f ∈ xs, 0≤f.size) (mu : ∀ f ∈ xs, f.mobius=true → f.size≤1/4+slack) :
    medium s hi xs ∨
      let small := xs.filter fun f => decide (f.size<s)
      let big := xs.filter fun f => !(decide (f.size<s))
      mass small<s ∧ (big.length=1 ∨ big.length=2) ∧
      ∀ f ∈ big, hi<f.size ∧ f.mobius=false := by
  by_cases mid : medium s hi xs
  · exact .inl mid
  right
  let sm := xs.filter fun f => decide (f.size<s)
  let bg := xs.filter fun f => !(decide (f.size<s))
  have split : mass sm+mass bg=mass xs := split_mass _ _
  have tiny : mass sm<s := by
    apply Classical.byContradiction
    intro nottiny
    have h : ∀ f ∈ sm, f.size<s := by intro f hf; simpa [sm] using (List.mem_filter.mp hf).2
    obtain ⟨ys,sub,lo,hi⟩ := cross h (by grind only) hs
    exact mid ⟨ys,sub.trans List.filter_sublist,lo,by grind only⟩
  have large (f) (hf : f ∈ bg) : hi<f.size ∧ f.mobius=false := by
    obtain ⟨mem,notlt⟩ := List.mem_filter.mp hf
    have lower : s≤f.size := by
      have h : ¬f.size<s := by simpa using notlt
      grind only
    have bigger : hi<f.size := by
      apply Classical.byContradiction; intro no
      exact mid ⟨[f],List.singleton_sublist.mpr mem,by simp only [mass]; grind only,
        by simp only [mass]; grind only⟩
    have bound := mu f mem
    exact ⟨bigger,by cases he : f.mobius <;> simp_all <;> grind only⟩
  refine ⟨tiny,?_,large⟩
  have smpos := mass_nonneg (xs:=sm) (fun f hf => pos f (List.mem_filter.mp hf).1)
  have bgpos : ∀ f ∈ bg, 0≤f.size := fun f hf => pos f (List.mem_filter.mp hf).1
  change bg.length=1 ∨ bg.length=2
  cases eq : bg with
  | nil => rw [eq] at split; simp [mass] at split; grind only
  | cons a tail =>
    cases tail with
    | nil => simp
    | cons b rest =>
      cases rest with
      | nil => simp
      | cons c cs =>
        have ha := (large a (by simp [eq])).1
        have hb := (large b (by simp [eq])).1
        have hc := (large c (by simp [eq])).1
        have hcs := mass_nonneg (xs:=cs) (fun f hf => bgpos f (by simp [eq,hf]))
        rw [eq] at split; simp only [mass] at split; grind only

theorem classify {θ s : Rat} (hs : 0<s) (h1 : 24*s≤θ) (h2 : 1/3+8*s≤θ)
    (xs : List Factor) (total : 1-s≤mass xs ∧ mass xs≤1+s) (cap : s≤1/16)
    (pos : ∀ f ∈ xs, 0≤f.size) (mu : ∀ f ∈ xs, f.mobius=true → f.size≤1/4+s) :
    medium s (θ-s) xs ∨
      let small := xs.filter fun f => decide (f.size<s)
      let big := xs.filter fun f => !(decide (f.size<s))
      mass small<s ∧ (big.length=1 ∨ big.length=2) ∧
      ∀ f ∈ big, θ-s<f.size ∧ f.mobius=false := by
  exact classify_range (slack:=s) hs (by grind only) (by grind only) (by grind only)
    (by grind only) xs total pos mu

theorem classify_near_half (xs : List Factor)
    (total : 1-1/100≤mass xs ∧ mass xs≤1+1/100)
    (pos : ∀ f ∈ xs, 0≤f.size)
    (mu : ∀ f ∈ xs, f.mobius=true → f.size≤1/4+1/100) :
    medium (19/100) (39/100) xs ∨
      let small := xs.filter fun f => decide (f.size<19/100)
      let big := xs.filter fun f => !(decide (f.size<19/100))
      mass small<19/100 ∧ (big.length=1 ∨ big.length=2) ∧
      ∀ f ∈ big, 39/100<f.size ∧ f.mobius=false := by
  exact classify_range (slack:=1/100) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) xs total pos mu

/-- Possible nonempty subproducts at the balanced triple have exponents
1/3, 2/3 or 1. No subproduct lies below 1/3 with a positive margin. -/
theorem triple {s : Rat} (hs : 0<s) :
    let f : Factor := ⟨1/3,false⟩
    ¬medium s (1/3-s) [f,f,f] := by
  dsimp only; rintro ⟨ys,sub,lo,hi⟩
  have same : ∀ a ∈ ys, a=(⟨1/3,false⟩ : Factor) := by
    intro a ha
    simpa using sub.subset ha
  cases ys with
  | nil => simp [mass] at lo; grind only
  | cons a as =>
    have eq := same a (by simp)
    have pos := mass_nonneg (xs:=as) (fun b hb => by
      rw [same b (by simp [hb])]
      decide +kernel)
    simp only [mass,eq] at hi
    grind only

end SubSqrt.Factors
