import ShortGap1Plus1RH
import Lean

open Lean ShortGap1Plus1RH

-- Detect rational-versus-integer coercion errors at actual sample positions.
example : primeTest 47 && !primeTest 49 && primeTest 2 := by decide +kernel
example : score 8 3 (5/2) > 0 := by decide +kernel
example : position 128 0 (8,0) = (17/2 : Rat) := by decide +kernel
example : trapezoid (1/2) = (128/127 : Rat) := by decide +kernel
example : poisson 1 = (4/5 : Rat) := by decide +kernel
example : (primeLog 16 2) = logSeries 16 (1/3) := by decide +kernel

#print RHShortIntervalGoal
#check every_short_interval_contains_1plus1_goldbach_of_moments
#print axioms every_short_interval_contains_1plus1_goldbach_of_moments
#print axioms sharp_scaled_iff_of_moments
#print axioms finite_moments_from_components
#print axioms poisson_fourier_quadrature
#print axioms truncated_zero_energy

run_cmd
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    if (`ShortGap1Plus1RH).isPrefixOf (privateToUserName name) then
      if info.isAxiom then throwError "custom axiom: {name}"
      if info.isTheorem then
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do throwError "{name} uses unapproved axiom {ax}"
        count := count + 1
  unless count > 0 do throwError "no package theorems found"
  logInfo m!"audited {count} theorem declarations (including generated lemmas)"
