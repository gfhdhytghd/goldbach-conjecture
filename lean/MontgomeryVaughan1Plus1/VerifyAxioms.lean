import MontgomeryVaughan1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open MontgomeryVaughan1Plus1
#print axioms primitive24
#print axioms characterWord_period
#print axioms positive_character_polynomial
#print axioms no_real_zero_divisor24
#print axioms odd_euler_factor
#print axioms singularSeriesRatio
#print axioms count_even_multiples
#print axioms primePowerStripping
#print axioms siegelDichotomySplit
#print axioms dyadic_transfer
#print axioms all_cutoffs
#print axioms dyadic_all_X

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    unless `MontgomeryVaughan1Plus1 |>.isPrefixOf env.allImportedModuleNames[idx]! do continue
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} has unapproved dependency {dep}"
    count := count+1
  if count == 0 then throwError "empty package audit"
  logInfo m!"Checked transitive axioms of {count} package declarations."
