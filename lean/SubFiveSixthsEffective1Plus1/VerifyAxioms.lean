import SubFiveSixthsEffective1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `SubFiveSixthsEffective1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #["Intervals", "Rectangle", "Schedule", "PrimePairs", "Aggregation",
    "Gram", "Fourier", "Transfer", "Localization"]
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

#print axioms SubFiveSixthsEffective1Plus1.Intervals.decay_encloses_tail
#print axioms SubFiveSixthsEffective1Plus1.Intervals.transform_encloses_tail
#print axioms SubFiveSixthsEffective1Plus1.Rectangle.certificate_margin
#print axioms SubFiveSixthsEffective1Plus1.Rectangle.fixed_rectangle_margin
#print axioms SubFiveSixthsEffective1Plus1.Schedule.every_depth
#print axioms SubFiveSixthsEffective1Plus1.ordinate_gram
#print axioms SubFiveSixthsEffective1Plus1.effective_21_26_goldbach
#print axioms SubFiveSixthsEffective1Plus1.global_by_conductor
#print axioms SubFiveSixthsEffective1Plus1.localized_three_fifths
#print axioms SubFiveSixthsEffective1Plus1.FourierSpace.parseval
#print axioms SubFiveSixthsEffective1Plus1.disjoint_integral
#print axioms SubFiveSixthsEffective1Plus1.integrated_sector
#print axioms SubFiveSixthsEffective1Plus1.TierEnergy.bound
#print axioms SubFiveSixthsEffective1Plus1.Schedule.conductor_rates
