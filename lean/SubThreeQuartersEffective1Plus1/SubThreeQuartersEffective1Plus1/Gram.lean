import SubThreeQuartersEffective1Plus1.PrimePairs

namespace SubThreeQuartersEffective1Plus1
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

omit [LE F] [LT F] [Std.LawfulOrderLT F] [Std.IsLinearOrder F] [OrderedRing F] in
private theorem gt_congr {ι : Type} (xs : List ι) {f g : ι → F}
    (same : ∀ i ∈ xs, f i = g i) : total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left same)

private theorem product_of_totals {ι : Type} (xs : List ι) (f g : ι → F) :
    total xs f * total xs g = total xs (fun i => total xs (fun j => f i*g j)) := by
  calc
    _ = total xs g * total xs f := by grind only
    _ = total xs (fun i => total xs g * f i) := (gt_scale xs (total xs g) f).symm
    _ = _ := by
      apply gt_congr
      intro i _
      rw [gt_scale]
      grind only

/-- Pointwise inequality for a complex average over a fiber. The list contains
only the translates meeting the support. The hypotheses identify their sums
with the full-period average and bound their multiplicity. -/
theorem folded_fiber {ι : Type} (xs : List ι) (re im : ι → F)
    (period k ar ai : F) (multiplicity : total xs (fun _ => (1 : F)) ≤ k)
    (reAvg : total xs re = period*ar) (imAvg : total xs im = period*ai) :
    period^2*(ar^2+ai^2) ≤ k*total xs (fun i => (re i)^2+(im i)^2) := by
  have scalar (w : ι → F) : (total xs w)^2 ≤ k*total xs (fun i => (w i)^2) := by
    have bound := ordinate_gram xs w (fun _ _ => (1 : F)) k
      (fun _ _ _ _ => OrderedRing.zero_le_one) (fun _ _ => rfl) (fun _ _ => multiplicity)
    simp only [Semiring.mul_one] at bound
    rw [← product_of_totals] at bound
    grind only
  have a := scalar re
  have b := scalar im
  rw [reAvg] at a
  rw [imAvg] at b
  rw [gt_add]
  grind only

/-- If k divides the exceptional conductor, the lcm of either regular
conductor and the exceptional conductor divides this common multiple. -/
theorem overlap_conductor (k multiplier d : Nat) :
    Nat.lcm (k*multiplier) d ∣ multiplier*Nat.lcm k d := by
  apply Nat.lcm_dvd
  · obtain ⟨v,ev⟩ := Nat.dvd_lcm_left k d
    exact ⟨v,by rw [ev]; ac_rfl⟩
  · exact Nat.dvd_mul_left_of_dvd (Nat.dvd_lcm_right k d) multiplier

/-- The complex dual sieve on a finite target interval, including restriction to
an arithmetic progression. The hypotheses concern pairs of additive frequencies
and the coefficient norm after the character Gauss transform. -/
theorem progression_sieve {ι κ : Type} (targets : List κ) (freq : List ι)
    (re im : κ → ι → F) (weight : ι → F) (kernel : ι → ι → F) (row mass : F)
    (entries : ∀ i ∈ freq, ∀ j ∈ freq,
      total targets (fun n => re n i*re n j+im n i*im n j) ≤ weight i*weight j*kernel i j)
    (positive : ∀ i ∈ freq, ∀ j ∈ freq, 0 ≤ kernel i j)
    (symmetric : ∀ i j, kernel i j = kernel j i)
    (rows : ∀ i ∈ freq, total freq (kernel i) ≤ row)
    (nonneg : 0 ≤ row) (coefficients : total freq (fun i => (weight i)^2) ≤ mass) :
    total targets (fun n => (total freq (re n))^2+(total freq (im n))^2) ≤ row*mass := by
  let entry (n : κ) (i j : ι) := re n i*re n j+im n i*im n j
  have expand (n : κ) : (total freq (re n))^2+(total freq (im n))^2 =
      total freq (fun i => total freq (entry n i)) := by
    calc
      _ = (total freq (re n))*(total freq (re n))+(total freq (im n))*(total freq (im n)) := by grind only
      _ = _ := by
        rw [product_of_totals, product_of_totals, ← gt_add]
        apply gt_congr
        intro i _
        exact (gt_add freq (fun j => re n i*re n j) (fun j => im n i*im n j)).symm
  calc
    _ = total targets (fun n => total freq (fun i => total freq (entry n i))) :=
      gt_congr targets (fun n _ => expand n)
    _ = total freq (fun i => total targets (fun n => total freq (entry n i))) := gt_swap ..
    _ = total freq (fun i => total freq (fun j => total targets (fun n => entry n i j))) :=
      gt_congr freq (fun i _ => gt_swap targets freq (fun n j => entry n i j))
    _ ≤ total freq (fun i => total freq (fun j => weight i*weight j*kernel i j)) :=
      gt_mono freq (fun i hi => gt_mono freq (fun j hj => entries i hi j hj))
    _ ≤ row*total freq (fun i => (weight i)^2) := ordinate_gram freq weight kernel row positive symmetric rows
    _ ≤ row*mass := OrderedRing.mul_le_mul_of_nonneg_left coefficients nonneg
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

end SubThreeQuartersEffective1Plus1
