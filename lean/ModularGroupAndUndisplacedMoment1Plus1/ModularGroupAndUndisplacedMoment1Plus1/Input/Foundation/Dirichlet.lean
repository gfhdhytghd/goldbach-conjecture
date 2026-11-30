prelude
import ModularGroupAndUndisplacedMoment1Plus1.Input.Foundation.FiniteSum

namespace TrackQ.Dirichlet
open Lean.Grind
variable {R : Type} [CommRing R]

/-- Positive divisors, with both the divisor and its complementary factor available. -/
def divisorSum (n : Nat) (F : Nat → Nat → R) :=
  sum (n+1) fun d => if 0 < d ∧ d ∣ n then F d (n/d) else 0

def conv (f g : Nat → R) (n : Nat) := divisorSum n fun d e => f d * g e

def unitSeq (n : Nat) : R := if n = 1 then 1 else 0

theorem divisor_congr {n : Nat} (hn : 0 < n) {F G : Nat → Nat → R}
    (h : ∀ d e, 0 < d → 0 < e → d*e = n → F d e = G d e) :
    divisorSum n F = divisorSum n G := by
  apply sum_congr
  intro d _
  split <;> rename_i hd
  · exact h d _ hd.1 (Nat.div_pos (Nat.le_of_dvd hn hd.2) hd.1)
      (Nat.mul_div_cancel' hd.2)
  · rfl

theorem product_sum {n : Nat} (hn : 0 < n) (F : Nat → Nat → R) :
    divisorSum n F = sum (n+1) (fun d => sum (n+1) fun e =>
      if d*e = n then F d e else 0) := by
  apply sum_congr
  intro d _
  by_cases hd : 0 < d ∧ d ∣ n
  · rw [ite_eq_left hd]
    have he : d*(n/d) = n := Nat.mul_div_cancel' hd.2
    have heq (e) : d*e = n ↔ e = n/d := by
      exact ⟨fun h => Nat.eq_of_mul_eq_mul_left hd.1 (h.trans he.symm), fun h => h ▸ he⟩
    have h := sum_single (n+1) (n/d) (F d (n/d))
    rw [ite_eq_left (by have := Nat.div_le_self n d; omega)] at h
    rw [← h]
    apply sum_congr
    intro e _
    by_cases hh : e = n/d
    · simp [hh, he]
    · simp [heq, hh]
  · simp only [hd, ite_false]
    symm
    apply Eq.trans _ (sum_zero (n+1))
    apply sum_congr
    intro e _
    have he : d*e ≠ n := by
      rintro rfl
      exact hd ⟨Nat.pos_of_mul_pos_right hn, Nat.dvd_mul_right ..⟩
    simp [he]

theorem conv_comm (f g : Nat → R) {n : Nat} (hn : 0 < n) :
    conv f g n = conv g f n := by
  simp only [conv, product_sum hn]
  rw [sum_swap]
  apply sum_congr
  intro e _
  apply sum_congr
  intro d _
  simp [CommSemiring.mul_comm]

theorem conv_congr {f g f' g' : Nat → R} {n} (hn : 0 < n)
    (h : ∀ d e, 0 < d → 0 < e → d*e = n → f d*g e = f' d*g' e) :
    conv f g n = conv f' g' n := divisor_congr hn h

theorem unit_conv (f : Nat → R) {n : Nat} (hn : 0 < n) :
    conv unitSeq f n = f n := by
  apply Eq.trans (b := sum (n+1) (fun d => if d = 1 then f n else 0))
  · apply sum_congr
    intro d _
    by_cases he : d = 1 <;> simp [he, unitSeq] <;> grind
  · simp [sum_single, hn]

theorem conv_add (f g h : Nat → R) (n) :
    conv f (fun d => g d + h d) n = conv f g n + conv f h n := by
  unfold conv divisorSum
  rw [← sum_add]
  apply sum_congr
  intro d _
  split <;> grind

private theorem expand_inner (f g h : Nat → R) {n : Nat} (hn : 0 < n) :
    conv f (conv g h) n = sum (n+1) (fun d => sum (n+1) fun e =>
      if 0 < d ∧ 0 < e ∧ d*e ∣ n then f d * g e * h (n/(d*e)) else 0) := by
  apply sum_congr
  intro d _
  by_cases hd : 0 < d ∧ d ∣ n
  · rw [ite_eq_left hd]
    simp only [conv, divisorSum]
    rw [← sum_scale]
    rw [sum_extend (m := n/d+1) (n := n+1) _ (by have := Nat.div_le_self n d; omega)]
    · apply sum_congr
      intro e _
      have heq : d*e ∣ n ↔ e ∣ n/d := (Nat.dvd_div_iff_mul_dvd hd.2).symm
      simp only [hd.1, true_and, heq]
      split <;> simp_all [Nat.div_div_eq_div_mul, Semiring.mul_assoc] <;> grind
    · intro e he _
      have hh : ¬ (0 < d ∧ 0 < e ∧ d*e ∣ n) := by
        rintro ⟨_, _, hh⟩
        have hdiv : e ∣ n/d := (Nat.dvd_div_iff_mul_dvd hd.2).2 (by simpa [Nat.mul_comm] using hh)
        have := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd hn hd.2) hd.1) hdiv
        omega
      simp [hh]
  · simp only [hd, ite_false]
    symm
    apply Eq.trans _ (sum_zero (n+1))
    apply sum_congr
    intro e _
    have hh : ¬ (0 < d ∧ 0 < e ∧ d*e ∣ n) := by
      rintro ⟨hpos, _, he⟩
      exact hd ⟨hpos, Nat.dvd_trans (Nat.dvd_mul_right ..) he⟩
    simp [hh]

theorem conv_left_comm (f g h : Nat → R) {n : Nat} (hn : 0 < n) :
    conv f (conv g h) n = conv g (conv f h) n := by
  rw [expand_inner _ _ _ hn, sum_swap, expand_inner _ _ _ hn]
  apply sum_congr
  intro e _
  apply sum_congr
  intro d _
  simp only [Nat.mul_comm d e, CommSemiring.mul_comm (f d) (g e)]
  by_cases hd : 0 < d <;> by_cases he : 0 < e <;> simp [hd, he]

theorem conv_assoc (f g h : Nat → R) {n} (hn : 0 < n) :
    conv (conv f g) h n = conv f (conv g h) n := by
  rw [conv_comm _ h hn, conv_left_comm _ f _ hn]
  apply conv_congr hn
  intro d e _ he _
  rw [conv_comm h g he]

end TrackQ.Dirichlet
