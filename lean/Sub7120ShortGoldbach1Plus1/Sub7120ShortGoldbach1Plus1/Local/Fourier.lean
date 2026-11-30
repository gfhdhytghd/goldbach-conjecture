import Std
import Init.Grind.Ordered.Field

namespace Sub7120ShortGoldbach1Plus1.Local
open Std Lean.Grind
attribute [local instance] Semiring.natCast

variable {K : Type} [CommRing K] [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K]

def total {R : Type} [Zero R] [Add R] (xs : List Nat) (f : Nat → R) : R := (xs.map f).sum

theorem total_le {xs : List Nat} {f g : Nat → K} (h : ∀ i ∈ xs, f i ≤ g i) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have hi := h i (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

omit [LE K] [LT K] [LawfulOrderLT K] [IsLinearOrder K] [OrderedRing K] in
theorem total_split (xs : List Nat) (f g : Nat → K) :
    total xs (fun i => 2 * (f i + g i)) = 2 * (total xs f + total xs g) := by
  induction xs with
  | nil => simp [total, Semiring.add_zero, Semiring.mul_zero]
  | cons i xs ih =>
    simp only [total, List.map_cons, List.sum_cons] at *
    grind

/-- The real inner product of complex Fourier functions can be taken as Re ∫ v conj(w).
Only the displayed inner-product laws and integer-frequency orthonormality are used. -/
structure FourierSpace (K : Type) [CommRing K] [LE K] where
  V : Type
  inner : V → V → K
  sub : V → V → V
  scale : K → V → V
  basis : Nat → V
  symmetric : ∀ u v, inner u v = inner v u
  sub_left : ∀ u v w, inner (sub u v) w = inner u w - inner v w
  scale_left : ∀ a u v, inner (scale a u) v = a * inner u v
  nonneg : ∀ u, 0 ≤ inner u u
  orthonormal : ∀ i j, inner (basis i) (basis j) = if i = j then 1 else 0

/-- Finite Bessel inequality by removing one orthogonal projection at a time. -/
theorem finite_bessel (s : FourierSpace K) (xs : List Nat) (hx : xs.Nodup) (v : s.V) :
    total xs (fun i => (s.inner v (s.basis i))^2) ≤ s.inner v v := by
  induction xs generalizing v with
  | nil => simpa [total] using s.nonneg v
  | cons i xs ih =>
    obtain ⟨hnot, htail⟩ := List.nodup_cons.mp hx
    let a := s.inner v (s.basis i)
    let u := s.sub v (s.scale a (s.basis i))
    have coord (j : Nat) : s.inner u (s.basis j) =
        s.inner v (s.basis j) - a * (if i = j then 1 else 0) := by
      rw [s.sub_left, s.scale_left, s.orthonormal]
    have ui : s.inner u (s.basis i) = 0 := by rw [coord]; dsimp [a]; grind
    have work := ih htail u
    have rest : total xs (fun j => (s.inner u (s.basis j))^2) =
        total xs (fun j => (s.inner v (s.basis j))^2) := by
      apply congrArg List.sum
      apply List.map_congr_left
      intro j hj
      have hij : i ≠ j := fun h => hnot (h ▸ hj)
      rw [coord]; simp [hij, Semiring.mul_zero]; grind
    have uv : s.inner u v = s.inner v v - a*a := by
      rw [s.sub_left, s.scale_left, s.symmetric (s.basis i) v]
    have norm : s.inner u u = s.inner v v - a*a := by
      calc
        s.inner u u = s.inner v u - a*s.inner (s.basis i) u := by rw [s.sub_left, s.scale_left]
        _ = _ := by rw [s.symmetric v u, s.symmetric (s.basis i) u, ui, uv]; grind
    rw [rest, norm] at work
    simp only [total, List.map_cons, List.sum_cons]
    change a^2 + total xs _ ≤ _
    grind

/-- An absolute error exceeding d contributes at least d² to the energy. -/
noncomputable def outliers (xs : List Nat) (f : Nat → K) (d : K) : List Nat := by
  classical
  exact xs.filter fun i => decide (f i < -d ∨ d < f i)

theorem outlier_charge (xs : List Nat) (f : Nat → K) {d : K} (hd : 0 ≤ d) :
    ((outliers xs f d).length : K) * d^2 ≤ total xs (fun i => (f i)^2) := by
  classical
  induction xs with
  | nil => simp [outliers, total, Semiring.natCast_zero, Semiring.zero_mul]
  | cons i xs ih =>
    by_cases h : f i < -d ∨ d < f i
    · have square : d^2 ≤ (f i)^2 := by
        rcases h with h | h
        · have := OrderedRing.mul_nonneg (a := -f i-d) (b := -f i+d) (by grind) (by grind)
          grind
        · have := OrderedRing.mul_nonneg (a := f i-d) (b := f i+d) (by grind) (by grind)
          grind
      simp [outliers, total, h, Semiring.natCast_succ] at ih ⊢
      grind
    · have := OrderedRing.sq_nonneg (a := f i)
      simp [outliers, total, h] at ih ⊢
      grind

end Sub7120ShortGoldbach1Plus1.Local
