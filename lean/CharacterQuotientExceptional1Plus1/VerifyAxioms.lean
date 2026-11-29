import CharacterQuotientExceptional1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open CharacterQuotientExceptional1Plus1
#print axioms phase_orthogonal
#print axioms Character.product_eq_principal_iff
#print axioms Character.exists_conductor
#print axioms Character.conductor_unique
#print axioms Character.product_conductor_one_iff
#print axioms Character.primitive_product_iff
#print axioms Character.product_conductor_dvd_lcm
#print axioms Character.gauss_support
#print axioms gauss_parseval
#print axioms gauss_orthogonality
#print axioms weighted_gauss_cross
#print axioms weighted_major_energy
#print axioms exceptional_iff
#print axioms convolution_eq_powerMass
#print axioms joint_bessel
#print axioms joint_goldbach_transfer
#print axioms from_eventual_blocks
#print axioms joint_all_cutoffs
#print axioms smallGapBudget
#print axioms concrete_density_budgets
#print axioms box_padding_certificates
#print axioms cutoff_feasible
#print axioms cutoff_necessary
#print axioms schedule_ceiling
#print axioms rational_schedules
#print axioms li_printed_margin
#print axioms effective_957_transfer
#print axioms effective_942_transfer
#print axioms seven_tenths_transfer

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    unless `CharacterQuotientExceptional1Plus1 |>.isPrefixOf env.allImportedModuleNames[idx]! do continue
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} has unapproved dependency {dep}"
    count := count+1
  if count == 0 then throwError "empty package audit"
  logInfo m!"Checked transitive axioms of {count} package declarations."
