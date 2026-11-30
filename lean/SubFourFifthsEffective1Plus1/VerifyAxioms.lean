import SubFourFifthsEffective1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `SubFourFifthsEffective1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let modules := #["Intervals","Rectangle","Schedule","LocalFactors","PrimePairs","Fourier","Localization","Aggregation","Transfer","Clusters","Gram"]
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

#print axioms SubFourFifthsEffective1Plus1.Rectangle.fixed_rectangle_margin
#print axioms SubFourFifthsEffective1Plus1.Schedule.every_depth
#print axioms SubFourFifthsEffective1Plus1.Schedule.local_open_shallow
#print axioms SubFourFifthsEffective1Plus1.LocalFactors.primitive_27_witness
#print axioms SubFourFifthsEffective1Plus1.LocalFactors.completed_kernel
#print axioms SubFourFifthsEffective1Plus1.mem_exceptionalNumbers
#print axioms SubFourFifthsEffective1Plus1.convolution_eq_powerMass
#print axioms SubFourFifthsEffective1Plus1.asymmetric_outer
#print axioms SubFourFifthsEffective1Plus1.Clusters.grouped_square
#print axioms SubFourFifthsEffective1Plus1.global_15_19_from_analytic_inputs
#print axioms SubFourFifthsEffective1Plus1.localized_three_fifths
#print axioms SubFourFifthsEffective1Plus1.Schedule.deep_progression_depth
#print axioms SubFourFifthsEffective1Plus1.Schedule.deep_regular_sup
#print axioms SubFourFifthsEffective1Plus1.Schedule.adaptive_endpoints
#print axioms SubFourFifthsEffective1Plus1.Schedule.two_tier_window_sample
#print axioms SubFourFifthsEffective1Plus1.localized_wider_windows
#print axioms SubFourFifthsEffective1Plus1.progression_sieve
