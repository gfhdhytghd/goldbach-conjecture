import BuchstabSwitching1Plus1.Antipodal
import BuchstabSwitching1Plus1.Bridges
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open BuchstabSwitching1Plus1

#print axioms rough_dichotomy
#print axioms semiprime_not_prime
#print axioms prime_iff_rough_in_factor_window
#print axioms semiprime_iff_two_rough_factors
#print axioms sorted_factors_unique
#print axioms dual_switching_identities
#print axioms positive_switching_tests
#print axioms true_primes_of_positive
#print axioms parity_accounting
#print axioms positive_square_margin
#print axioms rational_margin_enclosure
#print axioms log_two_series_certificate
#print axioms Antipodal.full_support_off_center
#print axioms Antipodal.single_orbit_genuine_carrier
#print axioms Antipodal.sparse_counts
#print axioms Antipodal.midpoint_forces_monochromatic
#print axioms Antipodal.exact_sparse_witness
#print axioms Q22_count_lower
#print axioms rough_pair_count_lower
#print axioms Q22_positivity_implies_strong_goldbach_1plus1
#print axioms rough_pair_margin_implies_strong_goldbach_1plus1

-- Reject any other dependency even on a newly added public declaration.
open Lean in
run_cmd do
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in (← getEnv).constants.toList do
    if `BuchstabSwitching1Plus1 |>.isPrefixOf name then
      for dep in ← collectAxioms name do
        unless permitted.contains dep do throwError "{name} uses unexpected axiom {dep}"
      checked := checked + 1
  if checked == 0 then throwError "empty package audit"
  logInfo m!"Audited {checked} public package declarations and their transitive dependencies."
