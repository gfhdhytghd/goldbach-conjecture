import GuthMaynardShort1Plus1
import Lean

open GuthMaynardShort1Plus1

#print axioms gm_maximum
#print axioms ih_maximum
#print axioms detector_switch_margin
#print axioms threshold_arithmetic
#print axioms product_threshold
#print axioms localized_scale_feasible
#print axioms finite_bessel
#print axioms prime_pair_weight_formula
#print axioms prime_power_stripping
#print axioms powerBudget_scaled
#print axioms lattice_floor
#print axioms local_mass_bound
#print axioms mean_square
#print axioms strip_and_count
#print axioms centered_short_goldbach
#print axioms unrestricted_short_goldbach
#print axioms unrestricted_candidate

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless `GuthMaynardShort1Plus1 |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let deps ← collectAxioms n
    for ax in deps do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
      used := used.insert ax
    count := count+1
  unless count > 0 do throwError "No package declarations found"
  logInfo m!"Audited {count} declarations. Transitive foundational axioms: {used.toArray.qsort Name.lt}"
