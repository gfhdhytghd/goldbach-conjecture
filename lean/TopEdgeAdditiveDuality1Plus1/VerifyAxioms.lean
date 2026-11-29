import TopEdgeAdditiveDuality1Plus1
import Lean

open Lean

#print axioms AD2.exact_unit_fiber
#print axioms AD2.one_divisor_bessel
#print axioms AD2.fixed_product_pairing
#print axioms AD2.prime_tail_constant
#print axioms AD2.maskedII_prime_partition
#print axioms AD2.retained_long_prime_level
#print axioms AD2.expanded_long_prime_level
#print axioms AD2.character_patch
#print axioms AD2.dyadic_obstruction
#print axioms AD2.physical_partition
#print axioms AD2.retained_level_mask
#print axioms AD2.tail_squared
#print axioms AD2.two_prime_goldbach_of_signed
#print axioms AD2.two_prime_goldbach_of_energy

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
  let pkg := `TopEdgeAdditiveDuality1Plus1
  let count ← checkSources env.header.moduleNames pkg "TopEdgeAdditiveDuality1Plus1"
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
