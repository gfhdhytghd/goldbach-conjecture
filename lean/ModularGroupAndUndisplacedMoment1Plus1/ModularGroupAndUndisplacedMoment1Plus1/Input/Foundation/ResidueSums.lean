prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.Arithmetic

namespace TrackQ
open Lean.Grind Dirichlet
variable {R : Type} [CommRing R]
attribute [local instance] Semiring.natCast Ring.intCast

theorem sum_const (n) (a : R) : sum n (fun _ => a) = (n : R) * a := by
  induction n <;> simp only [sum, Semiring.natCast_zero, Semiring.natCast_succ, *] <;> grind

theorem sum_pick {n i} (hi : i < n) (f : Nat → R) :
    sum n (fun j => if j = i then f j else 0) = f i := by
  simpa only [ite_eq_left hi] using
    (sum_congr (n := n) (f := fun j => if j = i then f j else 0)
      (g := fun j => if j = i then f i else 0) (fun j _ => by split <;> simp_all)).trans
        (sum_single n i (f i))

theorem sum_append (m n) (f : Nat → R) :
    sum (m+n) f = sum m f + sum n (fun j => f (m+j)) := by
  induction n <;> simp only [Nat.add_zero, sum, *] <;> grind

theorem sum_blocks (d t) (f : Nat → R) :
    sum (d*t) f = sum t (fun x => sum d (fun y => f (d*x+y))) := by
  induction t with
  | zero => simp [sum]
  | succ t ih => rw [Nat.mul_succ, sum_append, sum, ih]

theorem sum_multiples {d} (hd : 0 < d) (t) (f : Nat → R) :
    sum (d*t) (fun a => if d ∣ a then f a else 0) = sum t (fun x => f (d*x)) := by
  rw [sum_blocks]
  apply sum_congr
  intro x _
  apply Eq.trans _ (sum_pick hd (fun y => f (d*x+y)) |>.trans (by simp))
  apply sum_congr
  intro y hy
  have hh : d ∣ d*x+y ↔ y = 0 := by
    rw [← Nat.dvd_add_iff_right (Nat.dvd_mul_right d x)]
    exact ⟨fun h => by by_cases h' : y = 0 <;> first | assumption |
      have := Nat.le_of_dvd (by omega : 0 < y) h; omega, fun h => h ▸ Nat.dvd_zero _⟩
  simp only [hh]

theorem sum_bijection {m n} (f : Nat → R) (to inv : Nat → Nat)
    (ht : ∀ i < m, to i < n) (hi : ∀ j < n, inv j < m)
    (hit : ∀ i < m, inv (to i) = i) (hti : ∀ j < n, to (inv j) = j) :
    sum m (fun i => f (to i)) = sum n f := by
  calc
    _ = sum m (fun i => sum n (fun j => if j = to i then f j else 0)) :=
      sum_congr fun i h => (sum_pick (ht i h) f).symm
    _ = _ := sum_swap _ _ _
    _ = _ := by
      apply sum_congr
      intro j hj
      apply Eq.trans _ ((sum_single m (inv j) (f j)).trans (ite_eq_left (hi j hj)))
      apply sum_congr
      intro i h
      have hh : j = to i ↔ i = inv j :=
        ⟨fun e => e ▸ (hit i h).symm, fun e => e ▸ (hti j hj).symm⟩
      simp only [hh]

theorem divisor_flip {q} (hq : 0 < q) (f : Nat → Nat → R) :
    divisorSum q f = divisorSum q (fun d t => f t d) := by
  rw [product_sum hq, sum_swap, product_sum hq]
  apply sum_congr
  intro d _
  apply sum_congr
  intro t _
  simp only [Nat.mul_comm t d]

theorem unit_mask {q} (hq : 0 < q) (a) :
    (if a.Coprime q then (1 : R) else 0) =
      divisorSum q (fun d _ => if d ∣ a then muR d else 0) := by
  let g := Nat.gcd a q
  have hg : 0 < g := Nat.gcd_pos_of_pos_right a hq
  have he := moebius_mul_one_cast (R := R) hg
  change unitSeq g = _
  rw [← he]
  unfold conv divisorSum
  symm
  rw [sum_extend (m := g+1) _ (by have := Nat.gcd_le_right a hq; dsimp [g]; omega)]
  · apply sum_congr
    intro d _
    simp only [g, Nat.dvd_gcd_iff, Semiring.mul_one]
    split <;> split <;> simp_all <;> grind
  · intro d hd _
    have hh : ¬ (d ∣ q ∧ d ∣ a) := fun ⟨h₁,h₂⟩ => by
      have := Nat.le_of_dvd hg (Nat.dvd_gcd h₂ h₁); omega
    split <;> simp_all

/-- Möbius removal of a unit condition on a whole number of periods. -/
theorem sieve_lifts {g} (hg : 0 < g) (r) (f : Nat → R) :
    sum (g*r) (fun a => if a.Coprime g then f a else 0) =
    divisorSum g (fun d t => muR d * sum (t*r) (fun x => f (d*x))) := by
  calc
    _ = sum (g*r) (fun a => sum (g+1) fun d =>
        if 0 < d ∧ d ∣ g then (if d ∣ a then muR d * f a else 0) else 0) := by
      apply sum_congr
      intro a _
      have h := congrArg (· * f a) (unit_mask (R := R) hg a)
      simp only [divisorSum, ← sum_scale_right] at h
      apply Eq.trans _ (h.trans _)
      · split <;> grind
      · apply sum_congr
        intro d _
        split <;> (try split) <;> grind
    _ = _ := sum_swap _ _ _
    _ = _ := by
      apply sum_congr
      intro d _
      by_cases hd : 0 < d ∧ d ∣ g
      · simp only [hd]
        rw [← sum_scale]
        have hgr : g*r = d*((g/d)*r) := by rw [← Nat.mul_assoc, Nat.mul_div_cancel' hd.2]
        conv => lhs; rw [hgr]
        exact sum_multiples hd.1 _ (fun x => muR d * f x)
      · simp [hd]

end TrackQ
