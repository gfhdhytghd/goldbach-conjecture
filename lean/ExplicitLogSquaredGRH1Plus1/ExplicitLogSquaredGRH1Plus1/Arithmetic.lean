import Std

namespace Nat
/-- Std-only specification of ordinary primality by all natural divisors. -/
def Prime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d : Nat, d ∣ n → d = 1 ∨ d = n

private theorem bounded_prime (n : Nat) :
    (2 ≤ n ∧ ∀ d : Fin (n+1), d.val ∣ n → d.val = 1 ∨ d.val = n) ↔ Prime n := by
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => ?_⟩
    have bound := Nat.le_of_dvd (by omega : 0 < n) hd
    exact h ⟨d, by omega⟩ hd
  · rintro ⟨hn, h⟩
    exact ⟨hn, fun d => h d.val⟩

instance (n : Nat) : Decidable (Prime n) := decidable_of_iff _ (bounded_prime n)
end Nat

namespace ExplicitLogSquaredGRH1Plus1

def Goldbach (N : Nat) : Prop := ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p + q = N

/-- At total 2n both deviations from n are equal. -/
def Centered (n H : Nat) : Prop :=
  ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2*n ∧ p ≤ n+H ∧ n ≤ p+H

theorem centered_iff_both (n H : Nat) : Centered n H ↔
    ∃ p q : Nat, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 2*n ∧
      p ≤ n+H ∧ n ≤ p+H ∧ q ≤ n+H ∧ n ≤ q+H := by
  constructor
  · rintro ⟨p, q, hp, hq, ht, ha, hb⟩
    exact ⟨p, q, hp, hq, ht, ha, hb, by omega, by omega⟩
  · rintro ⟨p, q, hp, hq, ht, ha, hb, _, _⟩
    exact ⟨p, q, hp, hq, ht, ha, hb⟩

theorem sixteen : Goldbach 16 ∧ ¬Centered 8 1 := by
  constructor
  · exact ⟨3, 13, by decide, by decide, by decide⟩
  · rintro ⟨p, q, hp, hq, ht, ha, hb⟩
    have e : ¬ Nat.Prime 8 := by decide
    have o : ¬ Nat.Prime 9 := by decide
    have cases : p = 8 ∨ p = 9 ∨ q = 9 := by omega
    rcases cases with h | h | h
    · exact e (h ▸ hp)
    · exact o (h ▸ hp)
    · exact o (h ▸ hq)

noncomputable def exceptional (N : Nat) : Bool :=
  @decide (4 ≤ N ∧ N % 2 = 0 ∧ ¬ Goldbach N) (Classical.propDecidable _)

theorem exceptional_spec (N : Nat) :
    exceptional N = true ↔ 4 ≤ N ∧ N % 2 = 0 ∧ ¬ Goldbach N := by
  classical
  simp [exceptional]

noncomputable def countTo (N : Nat) : Nat := (List.range (N+1)).countP exceptional

theorem count_split {a b : Nat} (h : a ≤ b) :
    countTo b = countTo a +
      ((List.range (b-a)).map (fun j => a+1+j)).countP exceptional := by
  unfold countTo
  have eq : b+1 = (a+1)+(b-a) := by omega
  rw [eq, List.range_add, List.countP_append]

theorem count_mono {a b : Nat} (h : a ≤ b) : countTo a ≤ countTo b := by
  have := count_split h
  omega

/-- Sum over a < n ≤ a + len, including the right endpoint. -/
def blockSum (a : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => blockSum a f n + f (a+n+1)

private theorem block_add (a len : Nat) (f g : Nat → Nat) :
    blockSum a (fun n => f n + g n) len = blockSum a f len + blockSum a g len := by
  induction len with
  | zero => rfl
  | succ i ih => simp only [blockSum, ih]; omega

theorem multiples_in_block (a len d w : Nat) :
    blockSum a (fun n => if d ∣ n then w else 0) len =
      w * ((a+len)/d - a/d) := by
  induction len with
  | zero => simp [blockSum]
  | succ i ih =>
    have hab : a/d ≤ (a+i)/d := Nat.div_le_div_right (by omega)
    rw [blockSum, ih, ← Nat.add_assoc, Nat.succ_div]
    split <;> rename_i h
    · have eq : (a+i)/d + 1 - a/d = ((a+i)/d - a/d) + 1 := by omega
      simp [eq, Nat.mul_succ]
    · simp

/-- Interchange the divisors and actual block targets, including d > a+len.
The list may repeat divisors when their weights are to be counted twice. -/
theorem block_divisor_identity (a len : Nat) (D : List Nat) (w : Nat → Nat) :
    blockSum a (fun n => (D.map fun d => if d ∣ n then w d else 0).sum) len =
      (D.map fun d => w d * ((a+len)/d - a/d)).sum := by
  induction D with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    induction len with
    | zero => rfl
    | succ i ih => simpa only [blockSum, Nat.add_zero] using ih
  | cons d D ih =>
    simp only [List.map_cons, List.sum_cons, block_add, multiples_in_block, ih]

noncomputable def centeredCount (N H : Nat) : Nat :=
  (List.range (N-N/2)).countP (fun i =>
    @decide (¬ Centered (N/2+1+i) H) (Classical.propDecidable _))

theorem centered_cardinality (N H : Nat) (hN : 4 ≤ N) :
    5*centeredCount N H ≤ 3*N := by
  have h : centeredCount N H ≤ N-N/2 := by
    unfold centeredCount
    simpa only [List.length_range] using
      (List.countP_le_length (l := List.range (N - N/2))
        (p := fun i => @decide (¬ Centered (N/2+1+i) H) (Classical.propDecidable _)))
  omega

end ExplicitLogSquaredGRH1Plus1
