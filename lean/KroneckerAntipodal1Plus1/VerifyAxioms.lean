import KroneckerAntipodal1Plus1
import Lean

open Lean KroneckerAntipodal1Plus1

#print axioms multiplicative_antipodal_rigidity
#print axioms weak_support_counterexample
#print axioms square_minus_one_excludes_odd
#print axioms coprime_product_conductor
#print axioms jacobi15_primitive
#print axioms true_prime_model_annihilation
#print axioms mixed_convolution_zero
#print axioms twisted_square
#print axioms half_selector_threshold
#print axioms low_conductor_bound_implies_strong_binary_goldbach

run_cmd
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    if (`KroneckerAntipodal1Plus1).isPrefixOf (privateToUserName name) then
      if info.isAxiom then throwError "Unexpected local axiom {name}"
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do throwError "{name} depends on {ax}"
      count := count + 1
  unless count > 0 do throwError "No package declarations found"
  logInfo m!"Transitive audit passed for {count} package declarations."
