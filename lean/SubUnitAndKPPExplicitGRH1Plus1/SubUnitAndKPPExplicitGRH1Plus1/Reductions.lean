import SubUnitAndKPPExplicitGRH1Plus1.Count
import SubUnitAndKPPExplicitGRH1Plus1.Finite
import SubUnitAndKPPExplicitGRH1Plus1.Budgets

namespace SubUnitAndKPPExplicitGRH1Plus1
open Std Lean.Grind
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem prime_kept {p : Nat} (hp : Nat.Prime p) : Budget.keep p = true := by
  apply List.all_eq_true.mpr
  intro d hd
  by_cases h : d = p
  · simp [h]
  · have hn : d ≠ 1 := by
      intro he
      subst d
      exact (by decide : ¬ (1 ∈ Budget.smallDivisors)) hd
    have : p % d ≠ 0 := fun hz => (hp.2 d (Nat.dvd_of_mod_eq_zero hz)).elim hn h
    simp [h, this]

def ProperPower (n : Nat) : Prop :=
  ∃ p k : Nat, Nat.Prime p ∧ 2 ≤ k ∧ p^k = n

noncomputable def proper (n : Nat) : Bool :=
  @decide (ProperPower n) (Classical.propDecidable _)

theorem power_strip {n : Nat} (ex : IsExceptional n) (w : Nat → R) {L : R}
    (hw : ∀ i ≤ n, 0 ≤ w i ∧ w i ≤ L)
    (support : ∀ i ≤ n, w i ≠ 0 → Nat.Prime i ∨ ProperPower i) :
    convolution w w n ≤ 2*((List.range (n+1)).countP proper : R)*L^2 := by
  classical
  let rev := fun i => n-i
  have reflect : (List.range (n+1)).reverse = (List.range (n+1)).map rev := by
    simpa [← List.range_eq_range', rev] using (List.reverse_range' (s := 0) (n := n+1))
  have card : (List.range (n+1)).countP (proper ∘ rev) = (List.range (n+1)).countP proper := by
    rw [← List.countP_map, ← reflect, List.countP_reverse]
  have aux (I : List Nat) (hi : ∀ i ∈ I, i ≤ n) :
      (I.map (fun i => w i * w (n-i))).sum ≤
      ((I.countP proper : R) + (I.countP (proper ∘ rev) : R))*L^2 := by
    induction I with
    | nil => simp [Semiring.natCast_zero]; grind
    | cons i t ih =>
      have hn := hi i (by simp)
      have ht := ih (fun j hj => hi j (by simp [hj]))
      have ha := hw i hn
      have hb := hw (n-i) (by omega)
      have prod := OrderedRing.mul_le_mul_of_nonneg_right ha.2 hb.1
      have prod' := OrderedRing.mul_le_mul_of_nonneg_left hb.2 (by grind : 0 ≤ L)
      have z := OrderedRing.sq_nonneg (a := L)
      have vanish (h₁ : proper i = false) (h₂ : (proper ∘ rev) i = false) :
          w i * w (n-i) = 0 := by
        by_cases z₁ : w i = 0
        · simp [z₁, Semiring.zero_mul]
        by_cases z₂ : w (n-i) = 0
        · simp [z₂, Semiring.mul_zero]
        have np : ¬ ProperPower i := by simpa [proper] using h₁
        have nq : ¬ ProperPower (n-i) := by simpa [Function.comp, proper, rev] using h₂
        exact False.elim (ex.2.2 ⟨i, n-i, (support i hn z₁).resolve_right np,
          (support _ (by omega) z₂).resolve_right nq, by omega⟩)
      cases h₁ : proper i <;> cases h₂ : (proper ∘ rev) i <;>
        simp only [List.map_cons, List.sum_cons, List.countP_cons, h₁, h₂,
          Bool.false_eq_true, ite_false, ite_true, Nat.add_zero, Semiring.natCast_succ] <;>
        try have hz := vanish h₁ h₂
      all_goals grind only
  have := aux (List.range (n+1)) (fun i hi => by have := List.mem_range.mp hi; omega)
  rw [card] at this
  unfold convolution
  grind

/-- A matrix version of the positive-kernel estimate used in the short window. -/
def total {ι : Type} (I : List ι) (f : ι → R) : R := (I.map f).sum

theorem total_le {ι : Type} (I : List ι) (f g : ι → R)
    (h : ∀ i ∈ I, f i ≤ g i) : total I f ≤ total I g := by
  induction I with
  | nil => simp [total, Std.le_refl]
  | cons i I ih =>
    have a := h i (by simp)
    have b := ih (fun j hj => h j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

theorem total_add {ι : Type} (I : List ι) (f g : ι → R) :
    total I (fun i => f i + g i) = total I f + total I g := by
  induction I with
  | nil => simp [total]; grind
  | cons i I ih => simp only [total, List.map_cons, List.sum_cons] at *; grind

theorem total_scale {ι : Type} (I : List ι) (c : R) (f : ι → R) :
    total I (fun i => c * f i) = c*total I f := by
  induction I with
  | nil => simp [total, Semiring.mul_zero]
  | cons i I ih => simp only [total, List.map_cons, List.sum_cons] at *; grind

theorem total_swap {ι κ : Type} (I : List ι) (J : List κ) (f : ι → κ → R) :
    total I (fun i => total J (f i)) = total J (fun j => total I (fun i => f i j)) := by
  induction I with
  | nil =>
    have zero := total_scale J (0:R) (fun _ => (1:R))
    simpa [total, Semiring.zero_mul] using zero.symm
  | cons i I ih =>
    change total J (f i) + total I (fun k => total J (f k)) =
      total J (fun j => f i j + total I (fun k => f k j))
    rw [total_add, ih]

theorem localized_quadratic_form {ι : Type} (I : List ι) (K : ι → ι → R)
    (A B : ι → R) (D : R) (pos : ∀ i ∈ I, ∀ j ∈ I, 0 ≤ K i j)
    (symm : ∀ i j, K i j = K j i)
    (localMass : ∀ j ∈ I, (I.map (fun i => K j i*(A i)^2)).sum ≤ D) :
    (I.map (fun i => (I.map (fun j => K i j*(A i*B i)*(A j*B j))).sum)).sum ≤
      D*(I.map (fun i => (B i)^2)).sum := by
  let f := fun i j => K i j*(A i*B i)*(A j*B j)
  let g := fun i j => (B i)^2*(K i j*(A j)^2)
  have pt (i) (hi : i ∈ I) (j) (hj : j ∈ I) : 2*f i j ≤ g i j + g j i := by
    have t := OrderedRing.mul_nonneg (pos i hi j hj)
      (OrderedRing.sq_nonneg (a := A i*B j-A j*B i))
    dsimp [f, g]
    rw [← symm i j]
    grind
  have t := total_le I (fun i => total I (fun j => 2*f i j))
    (fun i => total I (fun j => g i j+g j i))
    (fun i hi => total_le I _ _ (pt i hi))
  simp only [total_scale, total_add] at t
  have swap := total_swap I I g
  have ub := total_le I (fun i => total I (g i)) (fun i => D*(B i)^2) (by
    intro i hi
    dsimp [g]
    rw [total_scale]
    have := OrderedRing.mul_le_mul_of_nonneg_left (localMass i hi)
      (OrderedRing.sq_nonneg (a := B i))
    unfold total
    grind)
  rw [total_scale] at ub
  change total I (fun i => total I (f i)) ≤ D * total I (fun i => (B i)^2)
  grind

/-- Rational certificate for a whole block. The inputs are Fourier coefficients
and their squared errors; no exceptional count bound is an input. -/
structure FourierBlock (I : List Nat) (D G B : R) where
  observed : Nat → Coefficient R
  model : Nat → Coefficient R
  powerCeiling : ∀ k ∈ I, IsExceptional k → (observed k).re ≤ D
  modelFloor : ∀ k ∈ I, IsExceptional k → D+G ≤ (model k).re
  energyCeiling : energy I observed model ≤ B

theorem FourierBlock.count {I : List Nat} {D G B : R} (f : FourierBlock I D G B)
    (pos : 0 < G) : (I.countP exceptional : R)*G^2 ≤ B := by
  have aux := count_gap_le_energy I exceptional f.observed f.model
    (show D < D+G by grind)
    (fun k hk e => f.powerCeiling k hk (exceptional_spec.mp e))
    (fun k hk e => f.modelFloor k hk (exceptional_spec.mp e))
  have hb := f.energyCeiling
  grind

end SubUnitAndKPPExplicitGRH1Plus1
