import SubUnitAndKPPExplicitGRH1Plus1.Interface

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def twinFactor (R : Type) [Field R] (p : Nat) : R :=
  let den := (p-1)^2
  if Nat.Prime p then ((den-1:Nat):R)/(den:R) else 1

private theorem factorBounds {p : Nat} (hp : 3 ≤ p) : 0 ≤ twinFactor R p ∧ twinFactor R p ≤ 1 := by
  let d := (p-1)^2
  have hn : 0 < d := Nat.pow_pos (by omega : 0 < p-1)
  have hd : (0:R) < (d:R) := by have u := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 d hn; simpa [Semiring.natCast_zero] using u
  have sub := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ (Nat.sub_le d 1)
  have h0 : (0:R) ≤ ((d-1:Nat):R) := OrderedRing.natCast_nonneg
  unfold twinFactor
  split
  · change 0 ≤ ((d-1:Nat):R)/(d:R) ∧ ((d-1:Nat):R)/(d:R) ≤ 1
    have inv := Field.IsOrdered.inv_pos_iff.mpr hd
    constructor
    · rw [Field.div_eq_mul_inv]
      exact OrderedRing.mul_nonneg h0 (Preorder.le_of_lt inv)
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hd).mp
      rw [Field.div_mul_cancel (Preorder.ne_of_gt hd), Semiring.one_mul]
      exact sub
  · grind

private theorem step_lower (n p : Nat) (hp : 3 ≤ p) :
    (Budget.productStep n p:R) ≤ (n:R)*twinFactor R p := by
  let d := (p-1)^2
  have hn : 0 < d := Nat.pow_pos (by omega : 0 < p-1)
  have hd : (0:R) < (d:R) := by have u := OrderedRing.natCast_lt_natCast_of_lt (R := R) 0 d hn; simpa [Semiring.natCast_zero] using u
  have raw := Nat.div_mul_le_self (n*(d-1)) d
  have cast := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ raw
  rw [Semiring.natCast_mul, Semiring.natCast_mul] at cast
  by_cases h : Nat.Prime p
  · have hkeep := prime_kept h
    simp only [Budget.productStep, hkeep, ite_true, twinFactor, h]
    change ((n*(d-1)/d:Nat):R) ≤ (n:R)*(((d-1:Nat):R)/(d:R))
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right hd).mp
    rw [Semiring.mul_assoc, Field.div_mul_cancel (Preorder.ne_of_gt hd)]
    exact cast
  · simp only [twinFactor, h, ite_false, Semiring.mul_one]
    unfold Budget.productStep
    split
    · change ((n*(d-1)/d:Nat):R) ≤ (n:R)
      have b := Nat.mul_le_mul_left n (Nat.sub_le d 1)
      exact OrderedRing.natCast_le_natCast_of_le _ _ (Nat.div_le_of_le_mul (by simpa [Nat.mul_comm] using b : n*(d-1) ≤ d*n))
    · exact Std.le_refl _

private theorem trueProd_nonneg (I : List Nat) (hi : ∀ p ∈ I, 3 ≤ p) :
    0 ≤ (I.map (twinFactor R)).prod := by
  induction I with
  | nil => simp; grind
  | cons p I ih =>
    exact OrderedRing.mul_nonneg (factorBounds (R := R) (hi p (by simp))).1
      (ih (fun q hq => hi q (by simp [hq])))

private theorem rounded_product_lower (I : List Nat) (hi : ∀ p ∈ I, 3 ≤ p) (n : Nat) :
    ((I.foldl Budget.productStep n:Nat):R) ≤ (n:R)*(I.map (twinFactor R)).prod := by
  induction I generalizing n with
  | nil => simp [Semiring.mul_one, Std.le_refl]
  | cons p I ih =>
    have hp := hi p (by simp)
    have hI := fun q hq => hi q (List.mem_cons_of_mem _ hq)
    have h := ih hI (Budget.productStep n p)
    have bound := OrderedRing.mul_le_mul_of_nonneg_right (step_lower (R := R) n p hp)
      (trueProd_nonneg (R := R) I hI)
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    grind only

/-- The finite lower bound relates the rounded accumulator to the exact
Euler factors at ordinary primes. The remaining odd tail factor is 4091/4092. -/
theorem twin_partial_product :
    (132001/100000:R) < 2*((List.range 1023).map (fun i => twinFactor R (2*i+3))).prod*(1-1/4092) := by
  let I := (List.range 1023).map (fun j => 2*j+3)
  have lo := rounded_product_lower (R := R) I (by
    intro p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    omega) 20000000000
  have calcNat : I.foldl Budget.productStep 20000000000 = 13203987106 := by
    simpa only [I, List.foldl_map, Budget.fixedProduct] using Budget.twinProduct
  rw [calcNat] at lo
  simp only [I, List.map_map, Function.comp_def] at lo
  grind only

/-- Product form of the finite union bound used before passage to the infinite tail. -/
theorem product_deficit (I : List R) (inside : ∀ a ∈ I, 0 ≤ a ∧ a ≤ 1) :
    1-I.sum ≤ (I.map (fun x => 1-x)).prod := by
  have sumPos (J : List R) (h : ∀ x ∈ J, 0 ≤ x) : 0 ≤ J.sum := by
    induction J with
    | nil => simp [Std.le_refl]
    | cons x J ih =>
      have a := h x (by simp)
      have b := ih (fun x hx => h x (by simp [hx]))
      simp only [List.sum_cons]; grind only
  induction I with
  | nil => simp; grind only
  | cons x I ih =>
    have hx := inside x (by simp)
    have hI := fun y hy => inside y (List.mem_cons_of_mem _ hy)
    have p := OrderedRing.mul_le_mul_of_nonneg_left (ih hI) (by grind : 0 ≤ 1-x)
    have s := OrderedRing.mul_nonneg hx.1 (sumPos I (fun y hy => (hI y hy).1))
    simp only [List.map_cons, List.sum_cons, List.prod_cons]
    grind only

private theorem reciprocal_square_step (c u : R) (hc : 0 < c) (hu : 0 < u) :
    1/(c*(u+1)^2) ≤ 1/(c*u)-1/(c*(u+1)) := by
  let v := u+1
  have hv : 0 < v := by dsimp [v]; grind only
  have cu := OrderedRing.mul_pos hc hu
  have cv := OrderedRing.mul_pos hc hv
  have vv := OrderedRing.mul_pos hv hv
  have cv2 := OrderedRing.mul_pos hc (by grind only : 0 < v^2)
  have da := Field.div_mul_cancel (x := (1:R)) (Preorder.ne_of_gt cu)
  have db := Field.div_mul_cancel (x := (1:R)) (Preorder.ne_of_gt cv)
  have de := Field.div_mul_cancel (x := (1:R)) (Preorder.ne_of_gt cv2)
  change 1/(c*v^2) ≤ 1/(c*u)-1/(c*v)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (OrderedRing.mul_pos hu cv2)).mp
  calc
    1/(c*v^2)*(u*(c*v^2)) = (1/(c*v^2)*(c*v^2))*u := by grind only
    _ = u := by rw [de, Semiring.one_mul]
    _ ≤ v^2-u*v := by dsimp [v]; grind only
    _ = (1/(c*u)*(c*u))*v^2-(1/(c*v)*(c*v))*(u*v) := by rw [da,db]; simp only [Semiring.one_mul]
    _ = _ := by grind only

private theorem tail_factor (i : Nat) (hi : 0 < i) :
    1-twinFactor R (2*i+3) ≤ 1/(4*(i:R))-1/(4*((i:R)+1)) := by
  let u : R := i
  let v := u+1
  let d := (2*i+3-1)^2
  have h := OrderedRing.pos_natCast_of_pos (R := R) i hi
  have hu : 0 < u := h
  have ds : 0 < d := Nat.pow_pos (by omega : 0 < 2*i+3-1)
  have dc : (d:R) = 4*v^2 := by
    rw [show d=(2*(i+1))^2 from congrArg (fun j : Nat => j^2) (show 2*i+3-1=2*(i+1) by omega),
      Semiring.natCast_pow, Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast 2, Semiring.natCast_succ i]
    dsimp [u,v]; grind only
  have dcpos := OrderedRing.pos_natCast_of_pos (R := R) d ds
  have dn : ((d-1:Nat):R)+1=(d:R) := by
    rw [← Semiring.natCast_succ, show d-1+1 = d by omega]
  have small : 1-twinFactor R (2*i+3) ≤ 1/(4*v^2) := by
    change 1-(if Nat.Prime (2*i+3) then ((d-1:Nat):R)/(d:R) else 1) ≤ _
    rw [← dc]
    have inv := Field.IsOrdered.inv_pos_iff.mpr dcpos
    split
    · apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right dcpos).mp
      have a := Field.div_mul_cancel (x := ((d-1:Nat):R)) (Preorder.ne_of_gt dcpos)
      have b := Field.div_mul_cancel (x := (1:R)) (Preorder.ne_of_gt dcpos)
      grind only
    · simp only [Field.div_eq_mul_inv, Semiring.one_mul]; grind only
  exact Std.le_trans small (reciprocal_square_step 4 u (by grind only) hu)

private def tailAt (R : Type) [Field R] (n : Nat) : R :=
  ((List.range n).map (fun j => twinFactor R (2*(1023+j)+3))).prod

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem append_product (I J : List R) : (I++J).prod = I.prod*J.prod := by
  induction I with
  | nil => simp [Semiring.one_mul]
  | cons x I ih => simp only [List.cons_append,List.prod_cons,ih,Semiring.mul_assoc]

omit [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
private theorem tailAt_next (n : Nat) :
    tailAt R (n+1) = tailAt R n * twinFactor R (2*(1023+n)+3) := by
  simp [tailAt, List.range_succ, append_product, List.prod_cons, Semiring.mul_one]

private theorem tail_lower (n : Nat) :
    1-1/4092+1/(4*((1023+n:Nat):R)) ≤ tailAt R n ∧ tailAt R n ≤ 1 := by
  induction n with
  | zero => simp only [tailAt, List.range_zero, List.map_nil, List.prod_nil, Nat.add_zero,
      ← Semiring.ofNat_eq_natCast]; grind only
  | succ n ih =>
    let i := 1023+n
    have f := factorBounds (R := R) (p := 2*i+3) (by omega)
    have loss := tail_factor (R := R) i (by dsimp [i]; omega)
    have mixed := OrderedRing.mul_nonneg (a := 1-tailAt R n) (b := 1-twinFactor R (2*i+3))
      (by grind only) (by grind only)
    have upper := OrderedRing.mul_le_mul_of_nonneg_right ih.2 f.1
    rw [tailAt_next, show 1023+(n+1) = i+1 by dsimp [i]; omega, Semiring.natCast_succ]
    change _ ≤ tailAt R n*twinFactor R (2*i+3) ∧ tailAt R n*twinFactor R (2*i+3) ≤ 1
    change 1-1/4092+1/(4*(i:R)) ≤ _ ∧ _ at ih
    grind only

/-- Every extension of the numerical Euler prefix by any number of ordinary
odd prime factors retains the certified bound, before taking the limit. -/
theorem twin_all_long_products (n : Nat) :
    (132001/100000:R) < 2*((List.range (1023+n)).map (fun j => twinFactor R (2*j+3))).prod := by
  let F := ((List.range 1023).map (fun j => twinFactor R (2*j+3))).prod
  have base : (132001/100000:R) < 2*F*(1-1/4092) := twin_partial_product
  have pos := trueProd_nonneg (R := R) ((List.range 1023).map (fun j => 2*j+3)) (by
    intro p hp; obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp; omega)
  simp only [List.map_map, Function.comp_def] at pos
  have hF : 0 ≤ F := pos
  have hn := OrderedRing.pos_natCast_of_pos (R := R) (1023+n) (by omega)
  have hi := Field.IsOrdered.inv_pos_iff.mpr (by grind only : 0 < 4*((1023+n:Nat):R))
  have t := (tail_lower (R := R) n).1
  have tr : 1-1/4092 ≤ tailAt R n := by
    simp only [Field.div_eq_mul_inv, Semiring.one_mul] at t ⊢
    grind only
  have bigger := OrderedRing.mul_le_mul_of_nonneg_left tr (by grind only : 0 ≤ 2*F)
  rw [List.range_add, List.map_append, append_product, List.map_map]
  change (132001/100000:R) < 2*(F*tailAt R n)
  grind only

def inverseSquareSum (R : Type) [Field R] : Nat → R
  | 0 => 0
  | n+1 => inverseSquareSum R n+1/((n+1:Nat):R)^2

private theorem inverseSquareSum_telescope (n : Nat) :
    inverseSquareSum R (n+1) ≤ 2-1/((n+1:Nat):R) := by
  induction n with
  | zero =>
    simp only [inverseSquareSum, Nat.zero_add, Semiring.natCast_one]
    grind only
  | succ n ih =>
    have hp := OrderedRing.pos_natCast_of_pos (R := R) (n+1) (by omega)
    have step := reciprocal_square_step (1:R) ((n+1:Nat):R) (by grind only) hp
    simp only [Semiring.one_mul] at step
    rw [inverseSquareSum, Semiring.natCast_succ (n+1)]
    grind only

/-- Total mass of the rational cell majorants for the nonnegative Fejér
kernel, with any finite truncation on either side of the central interval. -/
theorem fejer_cell_budget (n : Nat) (m : R) (hm : 0 ≤ m) :
    4*m+2*m*inverseSquareSum R n ≤ 8*m := by
  have bound : inverseSquareSum R n ≤ 2 := by
    cases n with
    | zero => change (0:R) ≤ 2; grind only
    | succ n =>
      have h := inverseSquareSum_telescope (R := R) n
      have p := OrderedRing.pos_natCast_of_pos (R := R) (n+1) (by omega)
      have hi := Field.IsOrdered.inv_pos_iff.mpr p
      simp only [Field.div_eq_mul_inv, Semiring.one_mul] at h
      grind only
  have := OrderedRing.mul_le_mul_of_nonneg_left bound (by grind only : 0 ≤ 2*m)
  grind only

end SubUnitAndKPPExplicitGRH1Plus1
