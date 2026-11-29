import BuchstabCenteredShort1Plus1
import Lean

open BuchstabCenteredShort1Plus1

#print axioms buchstab
#print axioms twoStep_identity
#print axioms arithmetic_minorant
#print axioms weight_le_prime
#print axioms Grid.witness_inside
#print axioms Grid.witness_inside_above
#print axioms Grid.limiting_corner
#print axioms Grid.base_cutoff_slack
#print axioms Grid.Certificate.grid_cost
#print axioms Grid.Certificate.positive_density_budget
#print axioms Grid.inverse_square_upper
#print axioms Grid.exact_density_budget
#print axioms EnergyBound.ofArcErrors
#print axioms centered_goldbach_of_energy

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  let mut modules : NameSet := {}
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless `BuchstabCenteredShort1Plus1 |>.isPrefixOf mod do continue
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} depends on {ax}"
      used := used.insert ax
    modules := modules.insert mod
    count := count+1
  for mod in #[`BuchstabCenteredShort1Plus1.Arithmetic, `BuchstabCenteredShort1Plus1.Grid,
      `BuchstabCenteredShort1Plus1.Polytope, `BuchstabCenteredShort1Plus1.Certificate,
      `BuchstabCenteredShort1Plus1.Darboux, `BuchstabCenteredShort1Plus1.Goldbach] do
    unless modules.contains mod do throwError "No declarations audited in {mod}"
  logInfo m!"Audited {count} declarations. Transitive foundations: {used.toArray.qsort Name.lt}"
