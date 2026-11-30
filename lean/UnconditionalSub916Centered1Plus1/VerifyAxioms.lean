import UnconditionalSub916Centered1Plus1
import Lean

#print axioms Sub916.reflect_center
#print axioms Sub916.genuine_minorization
#print axioms Sub916.primitive_orthogonal
#print axioms Sub916.parseval
#print axioms Sub916.convolution_energy
#print axioms Sub916.condition_identity
#print axioms Sub916.kp_zero
#print axioms Sub916.singleton_complete
#print axioms Sub916.budget_euler
#print axioms Sub916.progression_transfer
#print axioms Sub916.even_normalization
#print axioms Sub916.actual_budget
#print axioms Sub916.column_polynomial
#print axioms Sub916.euler_concentration
#print axioms Sub916.centered_concentration
#print axioms Sub916.centered_transfer
#print axioms Sub916.centered_goldbach
#print axioms UnconditionalSub916Centered1Plus1.weight_le_prime
#print axioms UnconditionalSub916Centered1Plus1.Grid.new_endpoint
#print axioms UnconditionalSub916Centered1Plus1.Grid.Certificate.grid_cost
#print axioms UnconditionalSub916Centered1Plus1.Grid.exact_density_budget
#print axioms UnconditionalSub916Centered1Plus1.Grid.buchstab_rational_caps

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `UnconditionalSub916Centered1Plus1
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut used : NameSet := {}
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless pkg.isPrefixOf mod do continue
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} depends on {ax}"
      used := used.insert ax
    seen := seen.insert mod
    count := count+1
  for mod in env.header.moduleNames do
    if pkg.isPrefixOf mod && mod != pkg && !seen.contains mod then
      throwError "No declaration audited in {mod}"
  for key in #[`UnconditionalSub916Centered1Plus1.Concentration,`UnconditionalSub916Centered1Plus1.Endpoint,`UnconditionalSub916Centered1Plus1.LocalDensity,
      `UnconditionalSub916Centered1Plus1.Circle,`UnconditionalSub916Centered1Plus1.Goldbach,`UnconditionalSub916Centered1Plus1.Euler,
      `UnconditionalSub916Centered1Plus1.Minorant,`UnconditionalSub916Centered1Plus1.Certificate,
      `UnconditionalSub916Centered1Plus1.Polytope,`UnconditionalSub916Centered1Plus1.Darboux] do
    unless seen.contains key do throwError "Missing module {key}"
  logInfo m!"Audited {count} declarations in {seen.size} modules. Transitive foundations: {used.toArray.qsort Name.lt}"
