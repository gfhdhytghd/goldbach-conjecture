import CenteredTailCancellation1Plus1
import Lean

open Lean

#print axioms AE3.pole_transfer
#print axioms AE3.endpoint_transfer
#print axioms AE3.symmetric_transfer
#print axioms AE3.restricted_moebius_divisors
#print axioms AE3.pieceA_squareful
#print axioms AE3.pieceB_coefficient
#print axioms AE3.prime_coefficient
#print axioms AE3.prime_centered_row
#print axioms AE3.prime_four_errors
#print axioms AE3.centered_sample_pair
#print axioms AE3.physical_transfer
#print axioms AE3.strong_binary_goldbach_of_centered_tail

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
  let pkg := `CenteredTailCancellation1Plus1
  let count ← checkSources env.header.moduleNames pkg "CenteredTailCancellation1Plus1"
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
