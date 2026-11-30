import LiLiuEvenTraceClass1Plus1.Perturbation
import LiLiuEvenTraceClass1Plus1.Trials

namespace Window.Even.Cuts
open Quadrature

theorem fixed_base_iff {N n : Nat} (positive : 0<n) :
    mangoldtBase N n=n ↔ Nat.Coprime n N ∧ Nat.Prime n := by
  rw [mangoldtBase_spec positive]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun ⟨c,p⟩ => ⟨c,p,1,by decide,by simp⟩⟩

/-- Count genuine and proper-power ordered pairs on the upper half, then reflect. -/
def splitCount (t : Target) : Nat×Nat := Id.run do
  let n := t.modulus
  let mut good := 0
  let mut bad := 0
  let first := n/2+1
  for j in List.range' first (2*n/3+1-first) do
    let a := mangoldtBase n j
    let b := mangoldtBase n (n-j)
    if a≠0 ∧ b≠0 then
      if a=j ∧ b=n-j then good := good+2 else bad := bad+2
  return (good,bad)

set_option maxRecDepth 150000
set_option maxHeartbeats 0

theorem split_count_32768 : splitCount .dyadic=(156,10) := by decide +kernel
theorem split_count_33646 : splitCount .semiprime=(154,2) := by decide +kernel

theorem actual_log_ceiling (t : Target) : (logBox 2 t.modulus).hi < 11*unit 2 := by
  cases t <;> decide +kernel

/-- Compare the modulus-specific proper-power budget to the certified ground loss.
The lower bound for c*S is (1/20)*(13/10). -/
theorem arithmetic_budget_32768 :
    ((splitCount .dyadic).2:Rat)*11^2/32768 < (1-1/3)*(1/20)*(13/10) := by
  rw [split_count_32768]
  decide +kernel

theorem arithmetic_budget_33646 :
    ((splitCount .semiprime).2:Rat)*11^2/33646 < (1-1/7)*(1/20)*(13/10) := by
  rw [split_count_33646]
  decide +kernel

def Witness (N p q : Nat) := Nat.Prime p ∧ Nat.Prime q ∧ p+q=N ∧
  N<3*p ∧ 3*p<2*N ∧ N<3*q ∧ 3*q<2*N ∧ Nat.Coprime p N ∧ Nat.Coprime q N

theorem witness_32768 : Witness 32768 16249 16519 := by
  refine ⟨prime_of_trial (by decide +kernel),prime_of_trial (by decide +kernel),?_⟩
  decide +kernel

theorem witness_33646 : Witness 33646 16763 16883 := by
  refine ⟨prime_of_trial (by decide +kernel),prime_of_trial (by decide +kernel),?_⟩
  decide +kernel
end Window.Even.Cuts
