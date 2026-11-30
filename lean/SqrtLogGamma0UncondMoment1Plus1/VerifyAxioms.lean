import SqrtLogGamma0UncondMoment1Plus1
import Lean

open Lean
 
#print axioms AO5.eventual_subpoly
#print axioms AP5.Scale.below_ao5
#print axioms AP5.Scale.beats_polylog
#print axioms AP5.log_reserve
#print axioms AP5.divisor_local_majorant
#print axioms AP5.tuple_moments
#print axioms AP5.hybrid_tail_budget
#print axioms AP5.divisor_budget
#print axioms AP5.modular_group_partition
#print axioms AP5.moderate_prices
#print axioms AP5.jump_prices
#print axioms AP5.forced_expansion
#print axioms AP5.envelope_bound
#print axioms AP5.energy_dichotomy
#print axioms AP5.prime_pairs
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
  let pkg := `SqrtLogGamma0UncondMoment1Plus1
  let count ← checkSources env.header.moduleNames pkg "SqrtLogGamma0UncondMoment1Plus1"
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
  unless theorems > 0 do throwError "empty theorem audit"
  logInfo m!"checked {count+1} source modules, {declarations} declarations, {theorems} theorems"
