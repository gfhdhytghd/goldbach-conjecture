import Std
import Init.Grind.Ordered.Field

namespace DeepBuchstabMinorant1Plus1.Bessel
open Std Lean.Grind

variable {K : Type} [Field K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def total {R : Type} [Zero R] [Add R] (xs : List Nat) (f : Nat → R) : R :=
  (xs.map f).sum

section Algebra
omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

theorem total_congr {s : List Nat} {f g : Nat → K} (eq : ∀ i ∈ s, f i = g i) :
    total s f = total s g := congrArg List.sum (List.map_congr_left eq)

@[simp] theorem total_nil (f : Nat → K) : total [] f = 0 := rfl
@[simp] theorem total_cons (i : Nat) (s : List Nat) (f : Nat → K) :
    total (i :: s) f = f i + total s f := by simp [total]

@[simp] theorem total_zero (s : List Nat) : total s (fun _ => (0 : K)) = 0 := by
  induction s <;> simp [*] <;> grind

theorem total_add (s : List Nat) (f g : Nat → K) :
    total s (fun i => f i + g i) = total s f + total s g := by
  induction s <;> simp [*] <;> grind

theorem total_mul (s : List Nat) (c : K) (f : Nat → K) :
    total s (fun i => c * f i) = c * total s f := by
  induction s <;> simp [*] <;> grind

theorem total_swap (s t : List Nat) (f : Nat → Nat → K) :
    total s (fun i => total t (f i)) = total t (fun j => total s (fun i => f i j)) := by
  induction s with
  | nil => simp
  | cons i s ih => simp only [total_cons, ih, total_add]

theorem total_point (s : List Nat) (nd : s.Nodup) (i : Nat) (f : Nat → K) :
    total s (fun j => if i=j then f j else 0) = if i ∈ s then f i else 0 := by
  induction s with
  | nil => simp
  | cons j s ih =>
    obtain ⟨hj,tailNd⟩ := List.nodup_cons.mp nd
    by_cases h : i = j
    · subst j; simp [ih tailNd, hj, Semiring.add_zero]
    · simp [h, ih tailNd] <;> grind

/-- Row coordinates of a finite realification of complex Fourier synthesis. -/
def coord (s : List Nat) (z : Nat → K) (c : Nat → Nat → K) (n : Nat) :=
  total s (fun i => z i * c n i)

def sqCoeff (s : List Nat) (z : Nat → K) (c t : Nat → Nat → K) (n : Nat) :=
  (coord s z c n)^2 + (coord s z t n)^2

def gram (rows : List Nat) (v : Nat → K) (c t : Nat → Nat → K) (i j : Nat) :=
  total rows (fun n => v n * (c n i*c n j + t n i*t n j))

/-- Exact finite kernel expansion before taking absolute values. -/
theorem gram_energy (rows s : List Nat) (v z : Nat → K) (c t : Nat → Nat → K) :
    total rows (fun n => v n * sqCoeff s z c t n) =
      total s (fun i => total s (fun j => z i*z j*gram rows v c t i j)) := by
  have single (a : Nat → Nat → K) (n : Nat) :
      total s (fun i => total s (fun j => z i*z j*(a n i*a n j))) = (coord s z a n)^2 := by
    unfold coord
    calc
      _ = total s (fun i => z i*a n i * total s (fun j => z j*a n j)) := by
        apply total_congr
        intro i _
        rw [← total_mul]
        exact total_congr (by intros; grind)
      _ = (total s (fun j => z j*a n j)) * total s (fun j => z j*a n j) := by
        rw [← total_mul]
        exact total_congr (by intros; grind)
      _ = _ := by grind
  calc
    _ = total rows (fun n => total s (fun i =>
        total s (fun j => v n * (z i*z j*(c n i*c n j + t n i*t n j))))) := by
      apply total_congr
      intro n _
      simp only [total_mul, sqCoeff, ← single]
      apply congrArg (fun k => v n*k)
      rw [← total_add]
      apply total_congr
      intro i _
      rw [← total_add]
      exact total_congr (by intros; grind)
    _ = _ := by
      rw [total_swap]
      apply total_congr
      intro i _
      rw [total_swap]
      apply total_congr
      intro j _
      unfold gram
      rw [← total_mul]
      exact total_congr (by intros; grind)

/-- Parseval for any finite grid with the stated character orthogonality and normalization. -/
theorem finite_parseval (rows s : List Nat) (nd : s.Nodup) (v z : Nat → K)
    (c t : Nat → Nat → K)
    (orth : ∀ i ∈ s, ∀ j ∈ s, gram rows v c t i j = if i=j then 1 else 0) :
    total rows (fun n => v n * sqCoeff s z c t n) = total s (fun i => (z i)^2) := by
  rw [gram_energy]
  apply total_congr
  intro i hi
  calc
    _ = total s (fun j => if i=j then (z j)^2 else 0) := by
      apply total_congr
      intro j hj
      rw [orth i hi j hj]
      by_cases e : i=j <;> simp [e] <;> grind
    _ = _ := by simp [total_point s nd, hi]

end Algebra

theorem total_le {s : List Nat} {f g : Nat → K} (le : ∀ i ∈ s, f i ≤ g i) :
    total s f ≤ total s g := by
  induction s with
  | nil => simp
  | cons i s ih =>
    have h := ih (fun j hj => le j (List.mem_cons_of_mem _ hj))
    have h₁ := le i (by simp)
    simp only [total_cons]
    grind

/-- Restrict orthonormal synthesis to the output rows, then use the
multiplier supremum. The input energy is integrated over its whole support. -/
theorem window_bessel (rows s : List Nat) (nd : s.Nodup) (keep : Nat → Bool)
    (v a b : Nat → K) (c t : Nat → Nat → K) (h₁ h₂ ε L : K)
    (weights : ∀ i ∈ rows, 0 ≤ v i)
    (orth : ∀ i ∈ s, ∀ j ∈ s, gram rows v c t i j = if i=j then 1 else 0)
    (sup : ∀ i ∈ s, (a i)^2 ≤ (h₁*ε)^2)
    (raw : total s (fun i => (b i)^2) ≤ h₂*L^2) :
    total rows (fun n => if keep n then v n*sqCoeff s (fun i => a i*b i) c t n else 0) ≤
      h₁^2*ε^2*h₂*L^2 := by
  have localized : total rows (fun n => if keep n then v n*sqCoeff s (fun i => a i*b i) c t n else 0) ≤
      total rows (fun n => v n*sqCoeff s (fun i => a i*b i) c t n) := by
    apply total_le
    intro i hi
    split
    · exact Std.le_refl _
    · apply OrderedRing.mul_nonneg (weights i hi)
      unfold sqCoeff
      have one := OrderedRing.sq_nonneg (a := coord s (fun j => a j*b j) c i)
      have two := OrderedRing.sq_nonneg (a := coord s (fun j => a j*b j) t i)
      grind
  rw [finite_parseval rows s nd v _ c t orth] at localized
  apply Std.le_trans localized
  have bound : total s (fun i => (a i*b i)^2) ≤ total s (fun i => (h₁*ε)^2*(b i)^2) := by
    apply total_le
    intro i hi
    have h := OrderedRing.mul_le_mul_of_nonneg_right (sup i hi) (OrderedRing.sq_nonneg (a := b i))
    grind
  rw [total_mul] at bound
  have wide := OrderedRing.mul_le_mul_of_nonneg_left raw (OrderedRing.sq_nonneg (a := h₁*ε))
  exact Std.le_trans bound (show _ ≤ h₁^2*ε^2*h₂*L^2 by grind)

end DeepBuchstabMinorant1Plus1.Bessel
