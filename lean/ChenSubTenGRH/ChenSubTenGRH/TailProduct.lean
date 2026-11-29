import ChenSubTenGRH.PositiveTransfer

namespace ChenSubTenGRH

theorem expSum_mono_arg {x y : Rat} (hx : 0 ≤ x) (hxy : x ≤ y) (n : Nat) :
    expSum x n ≤ expSum y n := by
  induction n with
  | zero => exact Rat.le_refl
  | succ n ih =>
    have h := Rat.mul_le_mul_of_nonneg_right (SieveRun.pow_mono hx hxy n)
      (Rat.le_of_lt (Rat.inv_pos.mpr (fac_pos n)))
    change expSum x n+x^n/fac n ≤ expSum y n+y^n/fac n
    grind

private theorem expTerm_shift {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    expTerm y (n+1)+x*expTerm y n ≤ expTerm (x+y) (n+1) := by
  have id (v : Rat) (k : Nat) : expTerm v k * fac k = v^k :=
    Rat.div_mul_cancel (by have := fac_pos k; grind)
  have h := binomial_lower x y hx hy n
  have eq₁ := id y (n+1)
  have eq₂ := id (x+y) (n+1)
  have eq₃ := congrArg (fun v : Rat => x*((n : Rat)+1)*v) (id y n)
  apply Rat.le_of_mul_le_mul_right (c := fac (n+1)) _ (fac_pos _)
  simp only [fac] at eq₁ eq₂ ⊢
  grind

private theorem expSum_shift {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y) (n : Nat) :
    expSum y (n+1)+x*expSum y n ≤ expSum (x+y) (n+1) := by
  induction n with
  | zero => simp [expSum,partialSeries,expTerm,fac]; decide +kernel
  | succ n ih =>
    have t := expTerm_shift hx hy n
    change expSum y (n+1)+expTerm y (n+1)+x*(expSum y n+expTerm y n) ≤
      expSum (x+y) (n+1)+expTerm (x+y) (n+1)
    grind

/-- A finite exponential prefix bounds the inverse product. The degree grows
    with the input list. The final supremum bound has no length restriction. -/
theorem tail_product_prefix (ps : List α) (g : α → Rat) (c : Rat) (hc : 0 ≤ c)
    (hu : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1)
    (hf : ∀ p ∈ ps, 1 ≤ (1-g p)*(1+c*g p)) :
    1 ≤ avoid g ps * expSum (c*total ps g) (ps.length+1) := by
  induction ps with
  | nil => change (1 : Rat) ≤ 1*expSum (c*0) 1; simp only [Rat.mul_zero]; decide +kernel
  | cons p ps ih =>
    have unit := hu p (by simp)
    have tail : ∀ q ∈ ps, 0 ≤ g q ∧ g q ≤ 1 := fun q h => hu q (by simp [h])
    have ind := ih tail (fun q h => hf q (by simp [h]))
    let V := avoid g ps
    let n := ps.length+1
    let y := c*total ps g
    let x := c*g p
    have hy : 0 ≤ y := Rat.mul_nonneg hc (total_nonneg _ _ (fun q h => (tail q h).1))
    have h₀ := exp_lower hy (i := n) (j := n+1) (by omega)
    have h₁ := expSum_shift (Rat.mul_nonneg hc unit.1) hy n
    have bound : (1+x)*expSum y n ≤ expSum (x+y) (n+1) := by grind
    have hv : 0 ≤ V := (avoid_unit ps g tail).1
    have w := Rat.mul_nonneg (show 0 ≤ 1-g p by grind) hv
    have cmp := Rat.mul_le_mul_of_nonneg_left bound w
    change 1 ≤ V*expSum y n at ind
    have cmp₂ := Rat.mul_le_mul_of_nonneg_right (hf p (by simp))
      (show 0 ≤ V*expSum y n by grind)
    have sum : c*total (p::ps) g=x+y := by dsimp [x,y,total]; grind
    rw [sum]
    change 1 ≤ ((1-g p)*V)*expSum (x+y) (n+1)
    dsimp only [x] at cmp cmp₂ ⊢
    grind

theorem tail_product_floor (ps : List α) (g : α → Rat) (c B U : Rat) (hc : 0 ≤ c)
    (hu : ∀ p ∈ ps, 0 ≤ g p ∧ g p ≤ 1)
    (hf : ∀ p ∈ ps, 1 ≤ (1-g p)*(1+c*g p)) (hm : total ps g ≤ B)
    (cap : ∀ n, expSum (c*B) n ≤ U) : 1 ≤ U*avoid g ps := by
  have lo := tail_product_prefix ps g c hc hu hf
  have cmp := expSum_mono_arg (Rat.mul_nonneg hc (total_nonneg _ _ (fun p h => (hu p h).1)))
    (Rat.mul_le_mul_of_nonneg_left hm hc) (ps.length+1)
  have h := Rat.mul_le_mul_of_nonneg_left (Rat.le_trans cmp (cap _)) (avoid_unit ps g hu).1
  grind

end ChenSubTenGRH
