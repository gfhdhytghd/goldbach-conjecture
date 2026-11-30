import WideArcPowerSaving1Plus1
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let root := `WideArcPowerSaving1Plus1
  let expected := #[root, `WideArcPowerSaving1Plus1.Windows, `WideArcPowerSaving1Plus1.Fourier,
    `WideArcPowerSaving1Plus1.Goldbach, `WideArcPowerSaving1Plus1.Transfer, `WideArcPowerSaving1Plus1.Schedule,
    `WideArcPowerSaving1Plus1.Localization, `WideArcPowerSaving1Plus1.Farey,
    `WideArcPowerSaving1Plus1.Gallagher]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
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
      unless allowed.contains dep do throwError "{mod} declaration {n} uses {dep}"
      used := used.insert dep
    count := count+1
  for mod in expected do
    unless mod == root || seen.contains mod do throwError "Empty package module {mod}"
  logInfo m!"Checked {count} package declarations, including generated and private declarations. Transitive dependencies: {used.toArray.qsort Name.lt}"
