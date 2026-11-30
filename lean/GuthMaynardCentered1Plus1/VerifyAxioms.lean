import GuthMaynardCentered1Plus1
import Lean

#print axioms GuthMaynardCentered1Plus1.Levels.power_sound
#print axioms GuthMaynardCentered1Plus1.Levels.combined_surplus
#print axioms GuthMaynardCentered1Plus1.Levels.every_profile_row
#print axioms GuthMaynardCentered1Plus1.Levels.trilinear_test
#print axioms GuthMaynardCentered1Plus1.Levels.fourlinear_test
#print axioms GuthMaynardCentered1Plus1.Grid.gamma_strip_audit
#print axioms GuthMaynardCentered1Plus1.Grid.parameters_exact
#print axioms GuthMaynardCentered1Plus1.Buchstab.fine_envelope
#print axioms GuthMaynardCentered1Plus1.Buchstab.bracket_envelope
#print axioms GuthMaynardCentered1Plus1.Buchstab.supplemental
#print axioms GuthMaynardCentered1Plus1.Grid.Certificate.grid_cost
#print axioms GuthMaynardCentered1Plus1.Grid.Certificate.positive_budget
#print axioms GuthMaynardCentered1Plus1.weight_le_prime
#print axioms AH3.physical_minorant
#print axioms AH3.centered_from_certificate

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `GuthMaynardCentered1Plus1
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
  for mod in #[`GuthMaynardCentered1Plus1.PhysicalTransfer,`GuthMaynardCentered1Plus1.ProfileSound,`GuthMaynardCentered1Plus1.LevelSemantics,
      `GuthMaynardCentered1Plus1.Product,`GuthMaynardCentered1Plus1.FastProfiles,`GuthMaynardCentered1Plus1.Envelope,`GuthMaynardCentered1Plus1.RangeBounds,
      `GuthMaynardCentered1Plus1.ResidualBounds,`GuthMaynardCentered1Plus1.Minorant,`GuthMaynardCentered1Plus1.Certificate,
      `GuthMaynardCentered1Plus1.Grid,`GuthMaynardCentered1Plus1.Concentration,`GuthMaynardCentered1Plus1.Circle] do
    unless seen.contains mod do throwError "Missing module {mod}"
  logInfo m!"Audited {audited} declarations in {seen.size} modules. Transitive foundations: {used.toArray.qsort Name.lt}"
