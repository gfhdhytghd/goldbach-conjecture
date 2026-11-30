import TwoScaleSubQuarter1Plus1
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let root := `TwoScaleSubQuarter1Plus1
  let expected := #[root, `TwoScaleSubQuarter1Plus1.Central, `TwoScaleSubQuarter1Plus1.Envelope,
    `TwoScaleSubQuarter1Plus1.Schedule, `TwoScaleSubQuarter1Plus1.Transfer]
  for mod in expected do
    unless env.header.moduleNames.contains mod do throwError "Missing package module {mod}"
  let mut count : Nat := 0
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless root.isPrefixOf mod do continue
    seen := seen.insert mod
    for dep in (← collectAxioms n) do
      unless #[`propext, `Classical.choice, `Quot.sound].contains dep do
        throwError "{n} in {mod} depends on {dep}"
      used := used.insert dep
    count := count+1
  for mod in expected do
    unless mod == root || seen.contains mod do throwError "Empty module {mod}"
  logInfo m!"Checked {count} declarations (including private and generated). Axioms: {used.toArray.qsort Name.lt}"
