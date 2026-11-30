import DeuringHeilbronnEffective1Plus1.PrimePairs

namespace DeuringHeilbronnEffective1Plus1
open Lean.Grind

section
variable {F : Type} [Field F] [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F]

private theorem gt_mono {ι : Type} (xs : List ι) {f g : ι → F}
    (h : ∀ i ∈ xs, f i ≤ g i) : total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have p := ih (fun i hi => h i (by simp [hi]))
    have q := h x (by simp)
    simp only [total,List.map_cons,List.sum_cons] at p ⊢
    grind only

private theorem gt_add {ι : Type} (xs : List ι) (f g : ι → F) :
    total xs (fun i => f i+g i) = total xs f + total xs g := by
  induction xs with
  | nil => simp [total]; grind only
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; grind only

private theorem gt_scale {ι : Type} (xs : List ι) (c : F) (f : ι → F) :
    total xs (fun i => c*f i) = c*total xs f := by
  induction xs with
  | nil => simp [total,Semiring.mul_zero]
  | cons x xs ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; grind only

private theorem gt_swap {ι κ : Type} (xs : List ι) (ys : List κ) (f : ι → κ → F) :
    total xs (fun i => total ys (f i)) = total ys (fun j => total xs (fun i => f i j)) := by
  induction xs with
  | nil => induction ys with
    | nil => rfl
    | cons y ys ih => simp only [total,List.map_nil,List.map_cons,List.sum_cons,List.sum_nil] at ih ⊢; grind only
  | cons x xs ih =>
    change total ys (f x) + total xs (fun i => total ys (f i)) =
      total ys (fun j => f x j + total xs (fun i => f i j))
    rw [gt_add,ih]

/-- Finite Schur bound after taking absolute values of the ordinate Gram
matrix. The bound uses its row mass and counts each zero with multiplicity. -/
theorem ordinate_gram {ι : Type} (xs : List ι) (w : ι → F) (K : ι → ι → F) (row : F)
    (pos : ∀ i ∈ xs, ∀ j ∈ xs, 0 ≤ K i j)
    (symm : ∀ i j, K i j = K j i)
    (mass : ∀ i ∈ xs, total xs (K i) ≤ row) :
    total xs (fun i => total xs (fun j => (w i*w j)*K i j)) ≤
      row*total xs (fun i => (w i)^2) := by
  let q (i j : ι) := (w i)^2*K i j
  let b (i : ι) := total xs (q i)
  let e (i : ι) := total xs (fun j => (w i*w j)*K i j)
  have two (i) (hi : i ∈ xs) : 2*e i ≤ b i + total xs (fun j => q j i) := by
    rw [show 2*e i = total xs (fun j => 2*((w i*w j)*K i j)) from (gt_scale ..).symm]
    change _ ≤ total xs (q i) + _
    rw [← gt_add]
    apply gt_mono
    intro j hj
    have := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a := w i-w j)) (pos i hi j hj)
    simp only [q]; rw [← symm i j]; grind only
  have all := gt_mono xs two
  rw [gt_scale,gt_add] at all
  have swapped := gt_swap xs xs q
  rw [← swapped] at all
  change 2*total xs e ≤ total xs b + total xs b at all
  have each (i) (hi : i ∈ xs) : b i ≤ row*(w i)^2 := by
    change total xs (fun j => (w i)^2*K i j) ≤ _
    rw [gt_scale]
    have := OrderedRing.mul_le_mul_of_nonneg_left (mass i hi) (OrderedRing.sq_nonneg (a := w i))
    grind only
  have paid := gt_mono xs each
  rw [gt_scale] at paid
  change total xs e ≤ _
  grind only
end

/-- If the product character is trivial on the squarefree large-prime part,
its conductor divides lcm(r,d)/rStar. The bounded leftover costs at most 24. -/
theorem matched_conductor_size {r rStar b cond : Nat} (hp : 0 < rStar)
    (hr : r ≤ 24*rStar) (h : cond*rStar ≤ r*b) : cond ≤ 24*b := by
  apply Nat.le_of_mul_le_mul_right (c := rStar) _ hp
  calc
    _ ≤ r*b := h
    _ ≤ (24*rStar)*b := Nat.mul_le_mul_right _ hr
    _ = _ := by ac_rfl


/-- An empty sublevel is harmless. On a nonempty sublevel the lower bound
for the real gap supplies a linear factor to the ordinary counting bound. -/
theorem density_with_repulsion {n : Nat} {d c r : Rat} (hd : 0 ≤ d) (hc : 0 ≤ c) (hr : 0 ≤ r)
    (count : (n : Rat) ≤ c) (support : 0 < n → 1 ≤ d*r) : (n : Rat) ≤ d*(r*c) := by
  by_cases hn : 0 < n
  · have := Rat.mul_le_mul_of_nonneg_right (support hn) hc
    grind only
  · have h : n = 0 := by omega
    subst n; change (0 : Rat) ≤ _; exact Rat.mul_nonneg hd (Rat.mul_nonneg hr hc)

/-- Local character orthogonality at p dividing the additive target.
After translation the additive phase is constant, so a nontrivial
multiplicative eigenvalue forces the local coefficient to vanish. -/
theorem matched_local_vanishing {F ι : Type} [Field F] (xs : List ι) (translate : ι → ι)
    (perm : (xs.map translate).Perm xs) (f : ι → F) {v : F} (hv : v ≠ 1)
    (eig : ∀ i ∈ xs, f (translate i)=v*f i) : total xs f = 0 := by
  have ps {a b : List F} (p : a.Perm b) : a.sum = b.sum := by
    induction p with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; grind only
    | trans _ _ h k => exact h.trans k
  have shift := ps (perm.map f)
  simp only [List.map_map] at shift
  have term := congrArg List.sum (List.map_congr_left eig)
  have mul (l : List ι) : total l (fun i => v*f i) = v*total l f := by
    induction l with
    | nil => simp [total,Semiring.mul_zero]
    | cons i l h => simp only [total,List.map_cons,List.sum_cons] at h ⊢; grind only
  change (xs.map (fun i => f (translate i))).sum = total xs f at shift
  change (xs.map (fun i => f (translate i))).sum = total xs (fun i => v*f i) at term
  rw [mul] at term
  have h : (v-1)*total xs f = 0 := by grind only
  rcases Field.of_mul_eq_zero h with a | b
  · exact False.elim (hv (by grind only))
  · exact b

end DeuringHeilbronnEffective1Plus1
