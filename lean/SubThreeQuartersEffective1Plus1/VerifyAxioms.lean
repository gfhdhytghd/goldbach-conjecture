import SubThreeQuartersEffective1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `SubThreeQuartersEffective1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #["Intervals","Rectangle","Schedule","LocalFactors","PrimePairs","Fourier","Localization","Aggregation","Transfer","Gram","Conductors"]
  let mut seen : Array Name := #[]
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let mod := env.allImportedModuleNames[index]!
    unless pkg.isPrefixOf mod do continue
    unless seen.contains mod do seen := seen.push mod
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
    count := count+1
  for m in modules do
    unless seen.contains (.str pkg m) do throwError "Missing module {m}"
  logInfo m!"Audited {count} declarations in {seen.size} nonempty modules."
#print axioms SubThreeQuartersEffective1Plus1.mem_exceptionalNumbers
#print axioms SubThreeQuartersEffective1Plus1.Rectangle.coset_rectangle
#print axioms SubThreeQuartersEffective1Plus1.Rectangle.all_first_defects
#print axioms SubThreeQuartersEffective1Plus1.Rectangle.small_first_gap
#print axioms SubThreeQuartersEffective1Plus1.Schedule.every_depth
#print axioms SubThreeQuartersEffective1Plus1.Schedule.decoupled_annulus
#print axioms SubThreeQuartersEffective1Plus1.Schedule.deep_annulus
#print axioms SubThreeQuartersEffective1Plus1.Schedule.core_overlap
#print axioms SubThreeQuartersEffective1Plus1.Schedule.deep_large_frequency
#print axioms SubThreeQuartersEffective1Plus1.Schedule.deep_small_frequency
#print axioms SubThreeQuartersEffective1Plus1.Schedule.window_depth
#print axioms SubThreeQuartersEffective1Plus1.LocalFactors.completed_kernel
#print axioms SubThreeQuartersEffective1Plus1.asymmetric_outer
#print axioms SubThreeQuartersEffective1Plus1.progression_sieve
#print axioms SubThreeQuartersEffective1Plus1.folded_fiber
#print axioms SubThreeQuartersEffective1Plus1.overlap_conductor
#print axioms SubThreeQuartersEffective1Plus1.global_51_70_from_analytic_inputs
#print axioms SubThreeQuartersEffective1Plus1.localized_sub34

#print axioms SubThreeQuartersEffective1Plus1.Conductors.linear_conductors
#print axioms SubThreeQuartersEffective1Plus1.Schedule.folded_annulus
#print axioms SubThreeQuartersEffective1Plus1.Schedule.window_annulus

#print axioms SubThreeQuartersEffective1Plus1.Schedule.quarter_price_range
#print axioms SubThreeQuartersEffective1Plus1.Schedule.saturated_depth
#print axioms SubThreeQuartersEffective1Plus1.Schedule.window_second_sample
