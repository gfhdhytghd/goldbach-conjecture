import KuznetsovKloosterman1Plus1.Foundation.Fourier

namespace Dispersion
open Lean.Grind TrackQ
attribute [local instance] Semiring.natCast Ring.intCast

/-- Executable inverse representative, including the unique residue modulo 1. -/
def invRep (q x : Nat) : Int :=
  ((List.range q).find? (fun u : Nat => decide (Cong q ((x:Int)*u) 1))).getD 0

theorem invRep_agrees {q x : Nat} (hq : 0 < q) (hu : x.Coprime q) :
    Cong q (invRep q x) (inverse q x) := by
  apply inverse_unique (show UnitAt q (x:Int) from hu)
  let u := rep q (inverse q x)
  have hx : Cong q ((x:Int)*u) 1 :=
    ((show Cong q (x:Int) x from rfl).mul (rep_cong hq _)).trans (inverse_spec hu)
  unfold invRep
  cases hh : (List.range q).find? (fun v : Nat => decide (Cong q ((x:Int)*v) 1)) with
  | none =>
    have hf := List.find?_eq_none.mp hh u (List.mem_range.mpr (rep_lt hq _))
    simp [hx] at hf
  | some v =>
    have hv : decide (Cong q ((x:Int)*v) 1) = true := List.find?_some (p := fun t : Nat => decide (Cong q ((x:Int)*t) 1)) hh
    exact of_decide_eq_true hv

structure KlIndex where
  s : Int
  h : Int
  k : Int
deriving Repr

def slope (q : Nat) (i j : KlIndex) (ell : Int) (x y : Nat) : Int :=
  ell - i.h*i.k*invRep q x + j.h*j.k*invRep q y

def intercept (q : Nat) (i j : KlIndex) (N : Int) (x y : Nat) : Int :=
  i.s*x - j.s*y + N*(i.h*invRep q x-j.h*invRep q y)

variable {R : Type} [CommRing R] {q : Nat}

def closedPair (E : AdditivePhase q R) (i j : KlIndex) (ell N : Int) : R :=
  (q:R) * sum q (fun x => sum q fun y =>
    if x.Coprime q ∧ y.Coprime q ∧ (q:Int) ∣ slope q i j ell x y
    then E.e (intercept q i j N x y) else 0)

private def kl (E : AdditivePhase q R) (s t : Int) : R :=
  sum q fun x => if x.Coprime q then E.e (s*x + t*invRep q x) else 0

private theorem kl_eq (E : AdditivePhase q R) (s t : Int) : kl E s t = kloosterman E s t := by
  apply sum_congr
  intro x _
  split
  next hx => exact E.periodic ((show Cong q (s*x) (s*x) from rfl).add
    ((show Cong q t t from rfl).mul (invRep_agrees E.positive hx)))
  next => rfl

/-- The second Kloosterman sum has both signs reversed (complex conjugation).
The congruence and the prefactor remain valid at every positive composite modulus. -/
theorem paired_kloosterman_completion (E : AdditivePhase q R) (i j : KlIndex) (ell N : Int) :
    sum q (fun m => kloosterman E i.s (i.h*(N-m*i.k)) *
      kloosterman E (-j.s) (-(j.h*(N-m*j.k))) * E.e (ell*m)) = closedPair E i j ell N := by
  let F := fun (x y m : Nat) => if x.Coprime q ∧ y.Coprime q then
    E.e (intercept q i j N x y) * E.e (m * slope q i j ell x y) else 0
  calc
    _ = sum q (fun m => sum q fun x => sum q fun y => F x y m) := by
      apply sum_congr
      intro m _
      simp only [← kl_eq, kl, ← sum_scale_right]
      apply sum_congr
      intro x _
      rw [← sum_scale, ← sum_scale_right]
      apply sum_congr
      intro y _
      dsimp only [F]
      by_cases hx : x.Coprime q
      · rw [ite_eq_left hx]
        by_cases hy : y.Coprime q
        · rw [ite_eq_left hy, ite_eq_left ⟨hx,hy⟩, ← E.add, ← E.add, ← E.add]
          congr 1
          dsimp [intercept,slope]; grind
        · rw [ite_eq_right hy, ite_eq_right (fun h => hy h.2)]
          grind
      · rw [ite_eq_right hx, ite_eq_right (fun h : x.Coprime q ∧ y.Coprime q => hx h.1)]
        grind
    _ = sum q (fun x => sum q fun y => sum q fun m => F x y m) := by
      rw [sum_swap]
      exact sum_congr fun x _ => sum_swap _ _ _
    _ = _ := by
      unfold closedPair
      rw [← sum_scale]
      apply sum_congr
      intro x _
      rw [← sum_scale]
      apply sum_congr
      intro y _
      by_cases h : x.Coprime q ∧ y.Coprime q
      · simp only [F,ite_eq_left h,sum_scale,E.full]
        by_cases hh : (q:Int) ∣ slope q i j ell x y
        · rw [ite_eq_left hh, ite_eq_left ⟨h.1,h.2,hh⟩]; grind
        · rw [ite_eq_right hh, ite_eq_right (fun hv => hh hv.2.2)]; grind
      · have hh : ¬ (x.Coprime q ∧ y.Coprime q ∧ (q:Int) ∣ slope q i j ell x y) :=
          fun t => h ⟨t.1,t.2.1⟩
        simp only [F, ite_eq_right h, ite_eq_right hh, sum_zero, Semiring.mul_zero]

/-- Any additive conjugation reversing the phase gives precisely the signed conjugate sum. -/
theorem conjugate_kl (E : AdditivePhase q R) (bar : R → R) (zero : bar 0 = 0)
    (add : ∀ a b, bar (a+b) = bar a + bar b) (phase : ∀ t, bar (E.e t) = E.e (-t))
    (s t : Int) : bar (kloosterman E s t) = kloosterman E (-s) (-t) := by
  have distribute (n : Nat) (f : Nat → R) : bar (sum n f) = sum n (fun x => bar (f x)) := by
    induction n with
    | zero => exact zero
    | succ n ih => simp only [sum, add, ih]
  unfold kloosterman
  rw [distribute]
  apply sum_congr
  intro x _
  split
  next => rw [phase]; congr 1; grind
  next => exact zero

/-- Integer certificate for a constant zero phase on the selected fibre. -/
def zeroFibreCount (q : Nat) (i j : KlIndex) (ell : Int) : Int :=
  sum q fun x => sum q fun y =>
    if x.Coprime q ∧ y.Coprime q ∧ (q:Int) ∣ slope q i j ell x y then 1 else 0

theorem eval_zero_fibre (E : AdditivePhase q R) (i j : KlIndex) (ell N : Int)
    (cert : ∀ x y : Fin q, x.val.Coprime q → y.val.Coprime q →
      (q:Int) ∣ slope q i j ell x y → Cong q (intercept q i j N x y) 0) :
    closedPair E i j ell N = (q:R) * Int.cast (R := R) (zeroFibreCount q i j ell) := by
  unfold closedPair zeroFibreCount
  rw [cast_sum]
  congr 1
  apply sum_congr
  intro x hx
  rw [cast_sum]
  apply sum_congr
  intro y hy
  split
  next h => rw [E.periodic (cert ⟨x,hx⟩ ⟨y,hy⟩ h.1 h.2.1 h.2.2), E.zero, Ring.intCast_one]
  next => exact Ring.intCast_zero.symm

theorem diagonal_five (E : AdditivePhase 5 R) :
    closedPair E ⟨1,1,2⟩ ⟨3,2,2⟩ 0 12 = 20 := by
  rw [eval_zero_fibre E _ _ _ _ (by decide +kernel)]
  rw [show zeroFibreCount 5 ⟨1,1,2⟩ ⟨3,2,2⟩ 0 = 4 by decide +kernel]
  grind

theorem diagonal_seven (E : AdditivePhase 7 R) :
    closedPair E ⟨2,3,1⟩ ⟨1,1,6⟩ 0 14 = 42 := by
  rw [eval_zero_fibre E _ _ _ _ (by decide +kernel)]
  rw [show zeroFibreCount 7 ⟨2,3,1⟩ ⟨1,1,6⟩ 0 = 6 by decide +kernel]
  grind

end Dispersion
