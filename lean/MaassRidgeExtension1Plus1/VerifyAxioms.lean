import MaassRidgeExtension1Plus1
import Lean

open Lean

#print axioms AC1.optimal_joint
#print axioms AC1.general_level_threshold
#print axioms AC1.recombined_optimal
#print axioms AC1.zeta_spectral_threshold
#print axioms AC1.grand_spectral_threshold
#print axioms AC1.geometric_twist_gains
#print axioms AC1.example_certificates
#print axioms AC1.cyclic_parseval
#print axioms AC1.even_exceptional_bessel
#print axioms AC1.exceptional_three_quarters
#print axioms AC1.exact_ridge_split
#print axioms AC1.goldbach_exceptional_count
#print axioms AC1.strong_binary_goldbach_of_top

run_cmd
  let env ← getEnv
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  for (n, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless (`MaassRidgeExtension1Plus1).isPrefixOf (env.header.moduleNames[i]!) do continue
    if info.isAxiom then throwError "unexpected primitive assumption {n}"
    for ax in (← collectAxioms n) do
      unless allow.contains ax do throwError "{n} depends on {ax}"
    decls := decls + 1
    if info.isTheorem then theorems := theorems + 1
  unless theorems > 200 do throwError "incomplete package audit"
  logInfo m!"audited {decls} package declarations including {theorems} theorems"
