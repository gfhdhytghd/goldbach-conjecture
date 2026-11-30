import DoublePrincipalLowLevel1Plus1
import Lean

open Lean


#print axioms AI2.finite_poisson
#print axioms AI2.finite_comb
#print axioms AI2.character_collisions
#print axioms AI2.mobius_single_lattice
#print axioms AI2.physical_lattice
#print axioms AI2.closed_selector
#print axioms AI2.mean_all_divisors
#print axioms AI2.MeanPacket.fromFourier
#print axioms AI2.centered_contraction
#print axioms AI2.tiny_endpoint
#print axioms AI2.Regions.rows
#print axioms AI2.Regions.high_envelope
#print axioms AI2.standalone_of_principal_frame
#print axioms AI2.strong_binary_goldbach_of_resummed_low
#print axioms AI2.exceptional_resummed
#print axioms AI2.exceptional_half_power
#print axioms AI2.Regions.free_prime_error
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
  let pkg := `DoublePrincipalLowLevel1Plus1
  let count ← checkSources env.header.moduleNames pkg "DoublePrincipalLowLevel1Plus1"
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
