import Sub55CenteredGoldbach1Plus1
import Lean

#print axioms Sub55CenteredGoldbach1Plus1.Levels.power_sound
#print axioms Sub55CenteredGoldbach1Plus1.Levels.combined_surplus
#print axioms Sub55CenteredGoldbach1Plus1.Levels.every_profile_row
#print axioms Sub55CenteredGoldbach1Plus1.Levels.trilinear_test
#print axioms Sub55CenteredGoldbach1Plus1.Levels.fourlinear_test
#print axioms Sub55CenteredGoldbach1Plus1.Grid.gamma_strip_audit
#print axioms Sub55CenteredGoldbach1Plus1.Grid.parameters_exact
#print axioms Sub55CenteredGoldbach1Plus1.Buchstab.fine_envelope
#print axioms Sub55CenteredGoldbach1Plus1.Buchstab.bracket_envelope
#print axioms Sub55CenteredGoldbach1Plus1.Buchstab.supplemental
#print axioms Sub55CenteredGoldbach1Plus1.Grid.Certificate.grid_cost
#print axioms Sub55CenteredGoldbach1Plus1.Grid.Certificate.positive_budget
#print axioms Sub55CenteredGoldbach1Plus1.weight_le_prime
#print axioms AJ3.physical_minorant
#print axioms AJ3.centered_from_certificate
#print axioms AJ3.pairs_distinct
#print axioms AJ3.every_counted_pair
#print axioms AJ3.interval_exception_count
#print axioms AJ3.whole_interval_from_certificate
#print axioms AJ3.centered_power_windows
#print axioms Sub55CenteredGoldbach1Plus1.Levels.continuous_strip
#print axioms Sub55CenteredGoldbach1Plus1.Levels.sharp_edge
#print axioms Sub55CenteredGoldbach1Plus1.Coupled.joint_surplus
#print axioms Sub55CenteredGoldbach1Plus1.Obstruction.arbitrary_powers
#print axioms Sub55CenteredGoldbach1Plus1.TerminalRegion.terminal_brackets
#print axioms Sub55CenteredGoldbach1Plus1.Quadrature.terminal_chord
#print axioms Sub55CenteredGoldbach1Plus1.Quadrature.high_offset_alias

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `Sub55CenteredGoldbach1Plus1
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut used : NameSet := {}
  let mut seen : NameSet := {}
  let mut audited : Nat := 0
  for (decl, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless pkg.isPrefixOf mod do continue
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} depends on {ax}"
      used := used.insert ax
    seen := seen.insert mod
    audited := audited+1
  for mod in env.header.moduleNames do
    if pkg.isPrefixOf mod && mod != pkg && !seen.contains mod then
      throwError "No declaration audited in {mod}"
  for mod in #[`Sub55CenteredGoldbach1Plus1.PhysicalTransfer,`Sub55CenteredGoldbach1Plus1.ProfileSound,`Sub55CenteredGoldbach1Plus1.LevelSemantics,
      `Sub55CenteredGoldbach1Plus1.Product,`Sub55CenteredGoldbach1Plus1.FastProfiles,`Sub55CenteredGoldbach1Plus1.Envelope,`Sub55CenteredGoldbach1Plus1.RangeBounds,
      `Sub55CenteredGoldbach1Plus1.ResidualBounds,`Sub55CenteredGoldbach1Plus1.Minorant,`Sub55CenteredGoldbach1Plus1.Certificate,
      `Sub55CenteredGoldbach1Plus1.Grid,`Sub55CenteredGoldbach1Plus1.Concentration,`Sub55CenteredGoldbach1Plus1.Circle,
      `Sub55CenteredGoldbach1Plus1.PowerWindows,`Sub55CenteredGoldbach1Plus1.SliceData,`Sub55CenteredGoldbach1Plus1.IntervalCount,`Sub55CenteredGoldbach1Plus1.CoupledSound,
      `Sub55CenteredGoldbach1Plus1.ContinuousStrip,`Sub55CenteredGoldbach1Plus1.TerminalRegion,`Sub55CenteredGoldbach1Plus1.Quadrature] do
    unless seen.contains mod do throwError "Missing module {mod}"
  logInfo m!"Audited {audited} declarations in {seen.size} modules. Transitive foundations: {used.toArray.qsort Name.lt}"
