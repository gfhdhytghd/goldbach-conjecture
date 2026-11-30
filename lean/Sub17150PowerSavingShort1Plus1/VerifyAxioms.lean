import Lean
import Sub17150PowerSavingShort1Plus1

open Lean in
run_cmd do
  let env ← getEnv
  let root := `Sub17150PowerSavingShort1Plus1
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`Nat.Prime, `Sub17150PowerSavingShort1Plus1.tripleProjection,
      `Sub17150PowerSavingShort1Plus1.fourProjection, `Sub17150PowerSavingShort1Plus1.fiveProjection,
      `Sub17150PowerSavingShort1Plus1.activeContact, `Sub17150PowerSavingShort1Plus1.detectorMargins,
      `Sub17150PowerSavingShort1Plus1.maskedWindow, `Sub17150PowerSavingShort1Plus1.maskedWindowWithLoss,
      `Sub17150PowerSavingShort1Plus1.genuineMissing] do
    unless env.contains n do throwError "missing declaration {n}"
  let mut count : Nat := 0
  let mut proofs : Nat := 0
  let mut used : Array Name := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless root.isPrefixOf env.allImportedModuleNames[idx]! do continue
    if info.isAxiom then throwError "unexpected assumption {n}"
    for dep in ← collectAxioms n do
      unless allowed.contains dep do throwError "{n} depends on {dep}"
      unless used.contains dep do used := used.push dep
    count := count + 1
    if info.isTheorem then proofs := proofs + 1
  unless proofs > 0 do throwError "empty audit"
  logInfo m!"Audited {count} declarations, including {proofs} theorems. Dependencies: {allowed.filter used.contains}."
