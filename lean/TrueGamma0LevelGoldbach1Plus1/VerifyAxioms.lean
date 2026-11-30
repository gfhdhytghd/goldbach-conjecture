import TrueGamma0LevelGoldbach1Plus1
import Lean

open Lean

#print axioms AH4.true_level_open
#print axioms AH4.in_both
#print axioms AH4.target_denominator_cut
#print axioms AH4.prime_split_exists
#print axioms AH4.fiber_crt
#print axioms AH4.fiber_crt_ramanujan
#print axioms AH4.principal_ramanujan
#print axioms AH4.ProjectedBand.conservation
#print axioms AH4.fiber_divisors
#print axioms AH4.integer_fiber
#print axioms AH4.Regions.lift_budgets
#print axioms AH4.kloosterman_fibers
#print axioms AH4.collapsed_selector
#print axioms AH4.Regions.complete_point_region
#print axioms AH4.Regions.complete_moment_region
#print axioms AH4.Regions.singleton_uniform
#print axioms AH4.Regions.uniform_low_conductor
#print axioms AH4.complete_outer_collapse
#print axioms AH4.strong_binary_goldbach_of_one_tag
#print axioms AH4.strong_binary_goldbach_of_congruence_region
#print axioms AH4.strong_binary_goldbach_of_low_conductor
#print axioms AH4.exceptional_genuine_pairs

private partial def checkSources (modules : Array Name) (parent : Name) (dir : System.FilePath) : IO Nat := do
  let mut count := 0
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      count := count + (← checkSources modules (parent.str entry.fileName) entry.path)
    else if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throw (IO.userError "missing file stem")
      let mod := parent.str stem
      unless modules.contains mod do throw (IO.userError s!"unaudited source module {mod}")
      count := count+1
  return count

run_cmd
  let env ← getEnv
  let pkg := `TrueGamma0LevelGoldbach1Plus1
  let count ← checkSources env.header.moduleNames pkg "TrueGamma0LevelGoldbach1Plus1"
  unless env.header.moduleNames.contains pkg do throwError "package root missing"
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (n, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless pkg.isPrefixOf env.header.moduleNames[i]! do continue
    if info.isAxiom then throwError "primitive package assumption {n}"
    for dep in ← collectAxioms n do
      unless allow.contains dep do throwError "{n} uses {dep}"
    declarations := declarations+1
    if info.isTheorem then theorems := theorems+1
  unless theorems > 200 do throwError "incomplete theorem audit"
  logInfo m!"checked {count+1} source modules, {declarations} declarations, {theorems} theorems"
