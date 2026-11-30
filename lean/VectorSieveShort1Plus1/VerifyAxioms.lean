import VectorSieveShort1Plus1
import Lean

open VectorSieveShort1Plus1

#print axioms vector_sieve_convolution_lower
#print axioms harman_three_convolutions
#print axioms nonnegative_model_lower
#print axioms model_slack_identity
#print axioms cross_differences_upper
#print axioms coupled_vector_identity
#print axioms sparse_vector_loss
#print axioms model_block_vector_goldbach
#print axioms Witness770.ac4_counterexample
#print axioms localized_two_term_bessel_parseval
#print axioms buchstab_vector_margin
#print axioms buchstab_density_of_tagged_sums
#print axioms coupled_density_margin
#print axioms choose_dyadic_scale
#print axioms dyadic_7_120_of_model_estimates
#print axioms dyadic_13_225_of_model_estimates
#print axioms count_at_audited_scale
#print axioms concrete_window
#print axioms Moment.incidence_tilt

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut found : NameSet := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let modName := env.header.moduleNames[idx.toNat]!
    unless `VectorSieveShort1Plus1 |>.isPrefixOf modName do continue
    count := count+1
    for ax in ← collectAxioms n do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
      found := found.insert ax
  unless count > 0 do throwError "Empty package audit"
  logInfo m!"Audited {count} declarations. Transitive foundational axioms: {found.toArray.qsort Name.lt}"
