import BilinearParityBreak1Plus1.GridPhase
import BilinearParityBreak1Plus1.Simplex
import BilinearParityBreak1Plus1.WindowPhase
import BilinearParityBreak1Plus1.CycleBounds
import BilinearParityBreak1Plus1.Arithmetic

namespace BilinearParityBreak1Plus1

/-- Exact locus of equality of the two positivity tests on the ten-step grid. -/
theorem threshold_equivalence_iff {T lo hi : Nat} (level : 5 ≤ T ∧ T ≤ 9)
    (left : 1 ≤ lo) (right : hi ≤ 5) :
    ((grid 10 T lo hi).JointPositive ↔ (grid 10 T lo hi).Positive) ↔
      ¬ (T = 5 ∧ ((lo = 1 ∧ hi = 1) ∨ (lo = 3 ∧ hi = 3))) := by
  rw [GridPhase.joint_positive_iff level left right, GridPhase.positive_iff level left right]
  unfold GridPhase.detects1D
  omega

/-- Both exact optima refer to the same cutoff and the same Type II window. -/
theorem joint_separation :
    (grid 10 5 3 3).Minimum 0 ∧ (grid 10 5 3 3).JointPositive ∧
    ¬ ((grid 10 5 3 3).JointPositive ↔ (grid 10 5 3 3).Positive) := by
  refine ⟨Certificates.minimum5_3, ⟨54439/102400, by decide +kernel, Certificates.joint_minimum.2⟩,
    fun eq => ?_⟩
  have outside := (threshold_equivalence_iff (T := 5) (lo := 3) (hi := 3)
    (by decide) (by decide) (by decide)).1 eq
  exact outside ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩

/-- A positive arithmetic certificate on every even input gives the full 1+1 statement. -/
theorem strong_goldbach_of_certificates
    (certs : ∀ N : Nat, 4 ≤ N → 2 ∣ N → ∃ X g a b rows ref,
      ArithmeticCertificate N X g a b rows ref ∧ 0 < budget rows X ref) :
    ∀ N : Nat, 4 ≤ N → 2 ∣ N → ∃ p₁ p₂, Prime p₁ ∧ Prime p₂ ∧ N = p₁+p₂ := by
  intro N large even
  obtain ⟨_, _, _, _, _, _, C, pos⟩ := certs N large even
  exact typeI_plus_narrow_typeII_implies_1plus1_goldbach C pos

end BilinearParityBreak1Plus1
