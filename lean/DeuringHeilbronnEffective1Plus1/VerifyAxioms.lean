import DeuringHeilbronnEffective1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `DeuringHeilbronnEffective1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #["Intervals", "Rectangle", "Schedule", "PrimePairs", "Aggregation",
    "Gram", "Transfer", "Localization"]
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.allImportedModuleNames[index]!
    unless pkg.isPrefixOf moduleName do continue
    unless seen.contains moduleName do seen := seen.push moduleName
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
    count := count+1
  for m in modules do
    unless seen.contains (.str pkg m) do throwError "Missing package module {m}"
  logInfo m!"Audited {count} declarations in {seen.size} nonempty package modules."

#print axioms DeuringHeilbronnEffective1Plus1.Intervals.decay_encloses_tail
#print axioms DeuringHeilbronnEffective1Plus1.Intervals.transform_encloses_tail
#print axioms DeuringHeilbronnEffective1Plus1.Rectangle.certificate_margin
#print axioms DeuringHeilbronnEffective1Plus1.Rectangle.fixed_rectangle_margin
#print axioms DeuringHeilbronnEffective1Plus1.Schedule.every_depth
#print axioms DeuringHeilbronnEffective1Plus1.ordinate_gram
#print axioms DeuringHeilbronnEffective1Plus1.effective_50_59_from_arcs
#print axioms DeuringHeilbronnEffective1Plus1.localized_high_theta_1plus1
