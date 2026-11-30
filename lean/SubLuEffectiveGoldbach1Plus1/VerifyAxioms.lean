import SubLuEffectiveGoldbach1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `SubLuEffectiveGoldbach1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let required := #[`SubLuEffectiveGoldbach1Plus1.PrimePairs, `SubLuEffectiveGoldbach1Plus1.Aggregation,
    `SubLuEffectiveGoldbach1Plus1.Divisors, `SubLuEffectiveGoldbach1Plus1.Gram,
    `SubLuEffectiveGoldbach1Plus1.Transfer, `SubLuEffectiveGoldbach1Plus1.Schedule, `SubLuEffectiveGoldbach1Plus1.Localization,
    `SubLuEffectiveGoldbach1Plus1.RectangleData, `SubLuEffectiveGoldbach1Plus1.ZeroSum]
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.allImportedModuleNames[idx]!
    unless pkg.isPrefixOf modName do continue
    unless seen.contains modName do seen := seen.push modName
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
    count := count+1
  for modName in required do
    unless seen.contains modName do throwError "Empty audit for {modName}"
  logInfo m!"Audited {count} declarations in {seen.size} nonempty package modules."

#print axioms SubLuEffectiveGoldbach1Plus1.effective_sub_lu_goldbach_1plus1
#print axioms SubLuEffectiveGoldbach1Plus1.localized_high_theta_1plus1
#print axioms SubLuEffectiveGoldbach1Plus1.Rectangles.fixed_rectangle_certificate
