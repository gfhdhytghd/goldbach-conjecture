import LiLiuSubspaceProjection1Plus1.Projection
import LiLiuSubspaceProjection1Plus1.Moments

namespace Window
open Std Lean.Grind
attribute [local instance] Semiring.natCast

theorem physical_center_iff {N p : Nat} (h : 2 ∣ N) :
    Centered N (N/6) p ↔ N≤3*p ∧ 3*p≤2*N := by
  obtain ⟨k,rfl⟩ := h
  unfold Centered
  omega

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

def GenuineWindow (N : Nat) := ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧
  (N≤3*p ∧ 3*p≤2*N) ∧ (N≤3*q ∧ 3*q≤2*N) ∧ Nat.Coprime p N ∧ Nat.Coprime q N

/-- The missing-prime indicator is forced past the operator threshold by the
actual von Mangoldt identity and the exact proper-power budget. -/
theorem centered_exception_count (xs : List Nat) (missing : Nat→Bool)
    (op hs Q main err L : Nat→R) (logarithm phi : Nat→Nat→R) {h budget : R}
    (pos : 0<h) (isEven : ∀ N∈xs, 2∣N)
    (absent : ∀ N∈xs, missing N=true → ¬GenuineWindow N)
    (logRange : ∀ N∈xs, ∀ p, Nat.Prime p → p≤N → 0≤logarithm N p ∧ logarithm N p≤L N)
    (weights : ∀ N∈xs, ∀ p, 0≤phi N p ∧ phi N p≤1)
    (identity : ∀ N∈xs, weightedNumerator N (N/6) (logarithm N) (phi N) =
      (N:R)*(main N-err N))
    (rayleigh : ∀ N∈xs, err N≤op N*Q N)
    (margin : ∀ N∈xs, h*op N<1 →
      ((2*((N.sqrt+1)*(N.log2+1)):Nat):R)*(L N)^2 < (N:R)*(main N-op N*Q N))
    (compare : ∀ N∈xs, op N≤hs N)
    (moment : totalOn xs (fun N => (hs N)^2)≤budget) :
    (xs.countP missing:R)≤h^2*budget := by
  apply shrinking_threshold_count xs missing op hs pos _ compare moment
  intro N mem hit
  apply Classical.byContradiction
  intro fail
  have strict : h*op N<1 := by grind
  have contradiction := absent N mem hit
  apply contradiction
  obtain ⟨p,q,pp,pq,eq,center,cp,cq⟩ := actual_centered_goldbach N (N/6)
    (logarithm N) (phi N) (logRange N mem) (weights N mem) (identity N mem)
    (rayleigh N mem) (margin N mem strict)
  have hp := (physical_center_iff (isEven N mem)).mp center
  exact ⟨p,q,pp,pq,eq,hp,by omega,cp,cq⟩

end Window
