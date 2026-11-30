import Std
import Init.Grind.Ordered.Field

namespace VectorSieveShort1Plus1
namespace Moment
open Std Lean.Grind

/-- A column specifies a subset of the moment factors containing this prime.
Its row count is the cardinality of that subset. Equal counts can occur several times. -/
structure Term where
  uses : Nat
  mass : Rat

def join (a b : Term) : Term := ⟨a.uses+b.uses,a.mass*b.mass⟩

def assignments : List (List Term) → List Term
  | [] => [⟨0,1⟩]
  | c :: cs => c.flatMap fun a => (assignments cs).map (join a)

def value (z : Rat) (xs : List Term) : Rat :=
  (xs.map fun t => t.mass*z^t.uses).sum

private theorem scaled (z : Rat) (a : Term) (xs : List Term) :
    value z (xs.map (join a)) = a.mass*z^a.uses * value z xs := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp only [List.map_cons, value, List.sum_cons, join, Semiring.pow_add] at *
    grind

theorem euler_factorization (z : Rat) (cols : List (List Term)) :
    value z (assignments cols) = (cols.map (value z)).prod := by
  induction cols with
  | nil => simp [assignments, value]; decide +kernel
  | cons c cs ih =>
    simp only [List.map_cons, List.prod_cons, assignments]
    rw [← ih]
    induction c with
    | nil => simp [value]
    | cons a c hc =>
      simp only [List.flatMap_cons, value, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons] at *
      have part := scaled z a (assignments cs)
      unfold value at part
      grind

private theorem nonnegative_assignments (cols : List (List Term))
    (h : ∀ c ∈ cols, ∀ t ∈ c, 0 ≤ t.mass) : ∀ t ∈ assignments cols, 0 ≤ t.mass := by
  induction cols with
  | nil => simp [assignments]; decide +kernel
  | cons c cs ih =>
    intro t ht
    obtain ⟨a,ha,rest⟩ := List.mem_flatMap.mp ht
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp rest
    exact OrderedRing.mul_nonneg (h c (by simp) a ha)
      (ih (fun col hc => h col (List.mem_cons_of_mem _ hc)) b hb)

private theorem tilt_list (z : Rat) (m : Nat) (hz : 1 ≤ z) (xs : List Term)
    (h : ∀ t ∈ xs, 0 ≤ t.mass) :
    z^m * (((xs.filter fun t => decide (m ≤ t.uses)).map Term.mass).sum) ≤ value z xs := by
  induction xs with
  | nil => simp [value]
  | cons a xs ih =>
    have ha := h a (by simp)
    have tail := ih (fun t ht => h t (by simp [ht]))
    by_cases use : m ≤ a.uses
    · have mono : z^m ≤ z^a.uses := by
        obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le use
        rw [hd, Semiring.pow_add]
        have oned : 1 ≤ z^d := by
          clear hd
          induction d with
          | zero => simp
          | succ j step =>
            rw [Semiring.pow_succ]
            have hmul := OrderedRing.mul_le_mul_of_nonneg_left hz (show 0 ≤ z^j by grind)
            grind
        have nonneg : 0 ≤ z^m := Rat.pow_nonneg (by grind)
        have hmul := OrderedRing.mul_le_mul_of_nonneg_left oned nonneg
        grind
      have cost := OrderedRing.mul_le_mul_of_nonneg_left mono ha
      simp [use, value] at tail ⊢
      grind
    · have term := OrderedRing.mul_nonneg ha (Rat.pow_nonneg (show 0 ≤ z by grind) (n := a.uses))
      simp [use, value] at tail ⊢
      grind

/-- The Euler-product bound for all terms with at least m incidences, after
discarding columns of size one. Each column list is supplied by the application. -/
theorem incidence_tilt (z : Rat) (m : Nat) (hz : 1 ≤ z) (cols : List (List Term))
    (h : ∀ c ∈ cols, ∀ t ∈ c, 0 ≤ t.mass) :
    z^m * ((((assignments cols).filter fun t => decide (m ≤ t.uses)).map Term.mass).sum)
      ≤ (cols.map (value z)).prod := by
  rw [← euler_factorization]
  exact tilt_list z m hz _ (nonnegative_assignments cols h)

end Moment
end VectorSieveShort1Plus1
