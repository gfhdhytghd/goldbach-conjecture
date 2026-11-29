import ConductorWeightedEffective1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open ConductorWeightedEffective1Plus1
#print axioms unequal_levels
#print axioms unequal_unit_conductors
#print axioms mismatch_dvd_product
#print axioms fixed_totient_decay
#print axioms fixed_ratio_decay
#print axioms stronger_power_fails
#print axioms major_expansion
#print axioms finite_cauchy
#print axioms MajorTerms.two_sided
#print axioms dyadic_weight
#print axioms repulsion_cofactor
#print axioms all_strips_feasible
#print axioms optimal_saving
#print axioms affine_saving_on_halves
#print axioms balanced_width
#print axioms requested_schedule_ceiling
#print axioms concrete_strips
#print axioms concrete_margins
#print axioms exponent_comparisons
#print axioms conditional_budget_arithmetic
#print axioms exceptional_iff
#print axioms convolution_eq_powerMass
#print axioms WeightedBlock.count
#print axioms effective_924_transfer
#print axioms effective_926_transfer

open Lean in
run_cmd do
  let env ← getEnv
  let packageName := `ConductorWeightedEffective1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[`ConductorWeightedEffective1Plus1.PrimePairs,
                    `ConductorWeightedEffective1Plus1.Aggregation,
                    `ConductorWeightedEffective1Plus1.Conductor,
                    `ConductorWeightedEffective1Plus1.Schedule,
                    `ConductorWeightedEffective1Plus1.WeightedArc]
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let modName := env.allImportedModuleNames[idx]!
    unless packageName.isPrefixOf modName do continue
    unless seen.contains modName do seen := seen.push modName
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do throwError "{decl} depends on {dep}"
    count := count+1
  for modName in required do
    unless seen.contains modName do throwError "No declarations audited for {modName}"
  logInfo m!"Checked transitive axioms of {count} package declarations."
