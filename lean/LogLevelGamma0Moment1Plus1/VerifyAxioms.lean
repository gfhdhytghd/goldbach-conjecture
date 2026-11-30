import LogLevelGamma0Moment1Plus1
import Lean

open Lean


#print axioms AN5.eventual_sixteenth
#print axioms AN5.eventual_low
#print axioms AN5.eventual_thirtySecond
#print axioms AN5.Gram.even_column
#print axioms AN5.Gram.units_even
#print axioms AN5.Gram.gram_prefix
#print axioms AN5.Gram.off_diagonal
#print axioms AN5.Gram.diagonal
#print axioms AN5.Gram.one_prime
#print axioms AN5.Cofactor.forced_dilation
#print axioms AN5.Gram.physical_gram
#print axioms AN5.Gram.physical_off
#print axioms AN5.Gram.physical_diagonal
#print axioms AN5.Cofactor.smooth_lattice
#print axioms AN5.Residues.conjugate_nonzero
#print axioms AN5.Residues.transfer_probe
#print axioms AN5.LedgerOpt.gain_iff
#print axioms AN5.LedgerOpt.vertices
#print axioms AN5.LedgerOpt.primal_vertex
#print axioms AN5.LedgerOpt.clean_iff
#print axioms AN5.LedgerOpt.benchmarks
#print axioms AN5.LedgerOpt.high_rows
#print axioms AN5.LedgerOpt.beyond_sixteenth
#print axioms AN5.packet_moment_iff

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
  let pkg := `LogLevelGamma0Moment1Plus1
  let count ← checkSources env.header.moduleNames pkg "LogLevelGamma0Moment1Plus1"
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
