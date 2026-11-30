import SubSevenTenthsEffective1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let root := `SubSevenTenthsEffective1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let expected := #["PrimePairs","Intervals","Detectors","PriceBounds","RectangleData","Bands","Rectangle",
    "Schedule","Orbit","Overlap","Gram","Fourier","Aggregation","Transfer","Localization","Goldbach"]
  let mut modules : Array Name := #[]
  let mut count : Nat := 0
  for (name,_) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let modName := env.allImportedModuleNames[index]!
    unless root.isPrefixOf modName do continue
    unless modules.contains modName do modules := modules.push modName
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "{name} depends on {dep}"
    count := count+1
  for m in expected do
    unless modules.contains (.str root m) do throwError "Missing audited module {m}"
  logInfo m!"Audited {count} declarations in {modules.size} nonempty library modules."
#print axioms SubSevenTenthsEffective1Plus1.mem_exceptionalNumbers
#print axioms SubSevenTenthsEffective1Plus1.Detectors.fixed_mul_encloses
#print axioms SubSevenTenthsEffective1Plus1.Detectors.fixed_div_encloses
#print axioms SubSevenTenthsEffective1Plus1.Detectors.fixed_root_bound
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.profiles_checked
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.row_ceiling
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.all_first_defects
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.every_lighter_tail
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.damping_comparison
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.lighter_all_first_defects
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.major_from_rectangle
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.count_kernel_moments
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.count_kernel_curvature
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.tiny_chord
#print axioms SubSevenTenthsEffective1Plus1.Rectangle.paired_chord
#print axioms SubSevenTenthsEffective1Plus1.Schedule.folded_annulus
#print axioms SubSevenTenthsEffective1Plus1.Schedule.crowded_sector
#print axioms SubSevenTenthsEffective1Plus1.Schedule.numerator_mean
#print axioms SubSevenTenthsEffective1Plus1.Schedule.middle_saturation
#print axioms SubSevenTenthsEffective1Plus1.Schedule.vaughan_frontier
#print axioms SubSevenTenthsEffective1Plus1.Schedule.heath_brown_crossing
#print axioms SubSevenTenthsEffective1Plus1.Schedule.orbital_exponents
#print axioms SubSevenTenthsEffective1Plus1.Schedule.deep_small_frequency
#print axioms SubSevenTenthsEffective1Plus1.Schedule.deep_large_frequency
#print axioms SubSevenTenthsEffective1Plus1.Orbit.projected_energy
#print axioms SubSevenTenthsEffective1Plus1.Orbit.congruence_filter
#print axioms SubSevenTenthsEffective1Plus1.Orbit.bilinear_bill
#print axioms SubSevenTenthsEffective1Plus1.Schedule.window_ring
#print axioms SubSevenTenthsEffective1Plus1.Schedule.window_depth
#print axioms SubSevenTenthsEffective1Plus1.Overlap.weight
#print axioms SubSevenTenthsEffective1Plus1.global_two_prime_902_1303
#print axioms SubSevenTenthsEffective1Plus1.global_two_prime_by_zero_test
#print axioms SubSevenTenthsEffective1Plus1.final_damping_rates
#print axioms SubSevenTenthsEffective1Plus1.uniform_gap_two_prime_902_1303
#print axioms SubSevenTenthsEffective1Plus1.real_gap_test
#print axioms SubSevenTenthsEffective1Plus1.uniform_gap_window
#print axioms SubSevenTenthsEffective1Plus1.uniform_gap_window_rates
#print axioms SubSevenTenthsEffective1Plus1.localized_from_analytic_inputs
#print axioms SubSevenTenthsEffective1Plus1.local_two_prime_83_125
