import SiegelZeroGoldbach1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open SiegelZeroGoldbach1Plus1
#print axioms negative_rough
#print axioms rough_pair_to_goldbach
#print axioms ramanujan_product_eq_ratio
#print axioms complete_signed_series
#print axioms zero_class
#print axioms doubling_class
#print axioms full_multiple
#print axioms direct_character_counterexamples
#print axioms even_counterexample_in_window
#print axioms mangoldt_prime_power
#print axioms primePowerStripping
#print axioms mangoldt_power_mass
#print axioms true_prime_mass_lower
#print axioms prime_pair_outside_congruences
#print axioms even_whole_window_iff
#print axioms even_coprime_six_window

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    unless `SiegelZeroGoldbach1Plus1 |>.isPrefixOf env.allImportedModuleNames[idx]! do continue
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} has unapproved dependency {dep}"
    count := count+1
  if count == 0 then throwError "empty package audit"
  logInfo m!"Checked transitive axioms of {count} package declarations."
