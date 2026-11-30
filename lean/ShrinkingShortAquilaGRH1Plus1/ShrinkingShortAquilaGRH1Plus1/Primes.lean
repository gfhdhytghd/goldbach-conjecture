import Std

/-- The ordinary divisor definition. Init/Std does not provide Nat.Prime. -/
def Nat.Prime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

namespace Shrinking
def trialPrime (n : Nat) : Bool :=
  decide (2≤n) && ((List.range (n.sqrt+1)).all fun d => d<2 || n%d != 0)

theorem prime_of_trial {p : Nat} (h : trialPrime p=true) : Nat.Prime p := by
  have h2 : 2≤p := by simpa [trialPrime] using (Bool.and_eq_true_iff.mp h).1
  have all := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2
  have big {d : Nat} (h2d : 2≤d) (dv : d ∣ p) : p.sqrt<d := by
    by_cases small : d≤p.sqrt
    · have bad := all d (List.mem_range.mpr (by omega))
      simp [show ¬d<2 by omega,Nat.mod_eq_zero_of_dvd dv] at bad
    · omega
  refine ⟨h2,?_⟩
  rintro d ⟨k,eq⟩
  by_cases h1 : d=1
  · exact .inl h1
  by_cases h1k : k=1
  · right; simpa [h1k] using eq.symm
  have dp : 2≤d := by cases d <;> simp_all <;> omega
  have kp : 2≤k := by cases k <;> simp_all <;> omega
  have dl := big dp ⟨k,eq⟩
  have kl := big kp ⟨d,eq.trans (Nat.mul_comm d k)⟩
  have bound := Nat.mul_le_mul (show p.sqrt.succ≤d by omega) (show p.sqrt.succ≤k by omega)
  have := Nat.lt_succ_sqrt p
  omega

end Shrinking
