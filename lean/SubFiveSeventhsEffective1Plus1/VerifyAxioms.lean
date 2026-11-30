import SubFiveSeventhsEffective1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let root := `SubFiveSeventhsEffective1Plus1
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let expected := #["PrimePairs","Intervals","Detectors","RectangleData","Bands","Rectangle",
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
#print axioms SubFiveSeventhsEffective1Plus1.mem_exceptionalNumbers
#print axioms SubFiveSeventhsEffective1Plus1.Rectangle.profiles_checked
#print axioms SubFiveSeventhsEffective1Plus1.Rectangle.row_ceiling
#print axioms SubFiveSeventhsEffective1Plus1.Rectangle.all_first_defects
#print axioms SubFiveSeventhsEffective1Plus1.Rectangle.tiny_chord
#print axioms SubFiveSeventhsEffective1Plus1.Rectangle.paired_chord
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.folded_annulus
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.crowded_sector
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.numerator_mean
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.orbital_exponents
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.deep_small_frequency
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.deep_large_frequency
#print axioms SubFiveSeventhsEffective1Plus1.Orbit.projected_energy
#print axioms SubFiveSeventhsEffective1Plus1.Orbit.congruence_filter
#print axioms SubFiveSeventhsEffective1Plus1.Orbit.bilinear_bill
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.window_ring
#print axioms SubFiveSeventhsEffective1Plus1.Schedule.window_depth
#print axioms SubFiveSeventhsEffective1Plus1.Overlap.weight
#print axioms SubFiveSeventhsEffective1Plus1.global_713_1000
#print axioms SubFiveSeventhsEffective1Plus1.real_gap_test
#print axioms SubFiveSeventhsEffective1Plus1.global_7_10
#print axioms SubFiveSeventhsEffective1Plus1.uniform_gap_window
#print axioms SubFiveSeventhsEffective1Plus1.uniform_gap_window_rates
#print axioms SubFiveSeventhsEffective1Plus1.localized_from_analytic_inputs
