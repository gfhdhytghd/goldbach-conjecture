import RetainedLevelGoldbach1Plus1
import Lean

open Lean

#print axioms AH1.level_regroup
#print axioms AH1.long_prime_vanish
#print axioms AH1.fast_is_negative_prefix
#print axioms AH1.band_completion
#print axioms AH1.HighBand.stationary_eq
#print axioms AH1.exact_unit_fiber
#print axioms AH1.Powers.corner_iff
#print axioms AH1.Powers.sharp
#print axioms AH1.Powers.infimum
#print axioms AH1.decoupled_exceptions
#print axioms AH1.high_band_count
#print axioms AH1.strong_binary_goldbach_of_shrunk_corner
#print axioms AH1.strong_binary_goldbach_of_low_retained_ridge
#print axioms AH1.strong_binary_goldbach_of_matched_high_band
#print axioms AH1.missing_pair_fails_low
#print axioms AH1.goldbach_exceptional_of_decoupled_bessel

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
  let pkg := `RetainedLevelGoldbach1Plus1
  let count ← checkSources env.header.moduleNames pkg "RetainedLevelGoldbach1Plus1"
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
