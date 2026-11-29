import TwoZoneZeroDensity1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open TwoZoneZeroDensity1Plus1
#print axioms four_fifths_counterexample
#print axioms piecewise_supremum
#print axioms weighted_supremum
#print axioms literal_left_supremum
#print axioms zero_mass_partition
#print axioms joint_box_certificate
#print axioms projected_optimum
#print axioms primePowerStripping
#print axioms construct_discard
#print axioms all_cutoffs
#print axioms all_field_cutoffs
#print axioms certified_page_bound
#print axioms certified_siegel_bound
#print axioms wide_page_transfer
#print axioms wide_siegel_transfer
#print axioms interior_page_transfer
#print axioms interior_siegel_transfer
#print axioms pintz_comparison
#print axioms pintz_from_threshold

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    unless `TwoZoneZeroDensity1Plus1 |>.isPrefixOf env.allImportedModuleNames[idx]! do continue
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} has unapproved dependency {dep}"
    count := count+1
  if count == 0 then throwError "empty package audit"
  logInfo m!"Checked transitive axioms of {count} package declarations."
