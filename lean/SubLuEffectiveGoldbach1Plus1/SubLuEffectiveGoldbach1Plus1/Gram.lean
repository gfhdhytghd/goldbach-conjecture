import SubLuEffectiveGoldbach1Plus1.Divisors

namespace SubLuEffectiveGoldbach1Plus1

open Lean.Grind
attribute [local instance] Semiring.natCast

section
variable {K : Type} [Field K]

/-- Translation by a unit permutes the reduced residues. A nontrivial
character quotient has an eigenvalue different from one for some translation. -/
theorem character_sum_zero {ι : Type} (units : List ι) (translate : ι → ι)
    (p : (units.map translate).Perm units) (value : ι → K) (c : K)
    (hc : c ≠ 1) (eig : ∀ a ∈ units, value (translate a) = c*value a) :
    total units value = 0 := by
  have sumPerm (xs ys : List K) (eqv : xs.Perm ys) : xs.sum = ys.sum := by
    induction eqv with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; grind only
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  have perm := sumPerm _ _ (p.map value)
  have same : total units (fun a => value (translate a)) = total units value := by
    simpa [total,List.map_map, Function.comp_def] using perm
  have changeSum : total units (fun a => value (translate a)) = total units (fun a => c*value a) :=
    congrArg List.sum (List.map_congr_left eig)
  rw [changeSum,total_scale] at same
  have hzero : (c-1)*total units value = 0 := by grind only
  rcases Field.of_mul_eq_zero hzero with h | h
  · exact False.elim (hc (by grind only))
  · exact h

private theorem total_congr {ι : Type} {xs : List ι} {f g : ι → K}
    (h : ∀ i ∈ xs, f i = g i) : total xs f = total xs g :=
  congrArg List.sum (List.map_congr_left h)

private theorem inner_expand {ι κ : Type} (us : List ι) (is : List κ)
    (f g : κ → ι → K) (x y : κ → K) :
    total us (fun a => total is (fun i => x i*f i a) * total is (fun j => y j*g j a)) =
      total is (fun i => total is (fun j => (x i*y j)*total us (fun a => f i a*g j a))) := by
  calc
    _ = total us (fun a => total is (fun i => total is (fun j =>
          (x i*y j)*(f i a*g j a)))) := by
        apply total_congr; intro a _
        rw [show total is (fun i => x i*f i a) * total is (fun j => y j*g j a) =
          total is (fun j => y j*g j a) * total is (fun i => x i*f i a) by grind only,
          ← total_scale]
        apply total_congr; intro i _
        rw [show total is (fun j => y j*g j a)*(x i*f i a) =
          (x i*f i a)*total is (fun j => y j*g j a) by grind only, ← total_scale]
        apply total_congr; intro j _; grind only
    _ = _ := by
        rw [total_swap us is]
        apply total_congr; intro i _
        rw [total_swap us is]
        apply total_congr; intro j _
        exact total_scale us _ _

private theorem delta_sum {ι : Type} [DecidableEq ι] (xs : List ι) (hd : xs.Nodup)
    (i : ι) (w : ι → K) (c : K) :
    total xs (fun j => w j*(if i=j then c else 0)) = if i ∈ xs then w i*c else 0 := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    obtain ⟨notin,nd⟩ := List.nodup_cons.mp hd
    change w a*(if i=a then c else 0) + total xs _ = _
    rw [ih nd]
    by_cases h : i=a
    · subst a; simp [notin,Semiring.add_zero]
    · simp [h,Semiring.mul_zero] <;> grind only

/-- Bilinear Parseval for any finite collection of distinct character columns.
Use g = conjugate f and y = conjugate x over the complex numbers. -/
theorem character_gram {ι κ : Type} [DecidableEq κ] (us : List ι) (is : List κ)
    (hd : is.Nodup) (f g : κ → ι → K) (norm : K)
    (diag : ∀ i ∈ is, total us (fun a => f i a*g i a) = norm)
    (sep : ∀ i ∈ is, ∀ j ∈ is, i ≠ j → ∃ t : ι → ι, ∃ c : K,
      (us.map t).Perm us ∧ c ≠ 1 ∧ ∀ a ∈ us, f i (t a)*g j (t a)=c*(f i a*g j a))
    (x y : κ → K) :
    total us (fun a => total is (fun i => x i*f i a)*total is (fun j => y j*g j a)) =
      norm*total is (fun i => x i*y i) := by
  rw [inner_expand, ← total_scale]
  apply total_congr; intro i hi
  calc
    _ = total is (fun j => (x i*y j)*(if i=j then norm else 0)) := by
      apply total_congr; intro j hj
      by_cases h : i=j
      · subst j; simp [diag i hi]
      · obtain ⟨t,c,perm,hc,ev⟩ := sep i hi j hj h
        have zero := character_sum_zero us t perm (fun a => f i a*g j a) c hc ev
        simp [h,zero]
    _ = _ := by rw [delta_sum is hd]; simp [hi]; grind only

end

/-- Sublevel counts are grouped by individual character, with multiplicities. -/
theorem column_second_moment (ns : List Nat) (m : Nat) (h : ∀ n ∈ ns, n ≤ m) :
    (ns.map (fun n => n*n)).sum ≤ m*ns.sum := by
  induction ns with
  | nil => simp
  | cons n ns ih =>
    have t := ih (fun v hv => h v (by simp [hv]))
    have u := Nat.mul_le_mul_right n (h n (by simp))
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

end SubLuEffectiveGoldbach1Plus1
