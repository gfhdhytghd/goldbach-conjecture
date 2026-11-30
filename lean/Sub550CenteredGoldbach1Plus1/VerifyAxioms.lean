import Sub550CenteredGoldbach1Plus1
import Lean

#print axioms AO2.Profile.entry_covers_strip
#print axioms AO2.Profile.entry_affine_surplus
#print axioms AO2.Profile.cell_cover_mass
#print axioms AO2.Profile.estimate_le_limb
#print axioms AO2.Profile.cell_stationary
#print axioms AO2.Profile.stationary_sound
#print axioms AO2.Profile.lookup_corners
#print axioms AO2.Profile.affine_rectangle
#print axioms AO2.Profile.jutila_lower
#print axioms AO2.Profile.gm_long_lower
#print axioms AO2.Profile.gm_all_lengths
#print axioms AO2.Quadrature.terminal_chord
#print axioms AO2.Obstruction.terminal_monomial
#print axioms AO2.Obstruction.terminal_density
#print axioms AO2.Obstruction.terminal_triangle
#print axioms AO2Transfer.prime_divisor_test
#print axioms AO2Transfer.mem_orderedPairs
#print axioms AO2Transfer.ordered_nodup
#print axioms AO2.Published.Certificate.root_repriced
#print axioms AO2.Preprint.Certificate.root_repriced
#print axioms AO2.Published.finite_certificate
#print axioms AO2.Preprint.finite_certificate
#print axioms AO2.Diagnostic.certified_excess
#print axioms AO2.Diagnostic.necessary_saving
#print axioms AO2.Published.supplemental_disjoint
#print axioms AO2.Published.centered_power_windows
#print axioms AO2.Preprint.centered_power_windows
#print axioms AO2.Published.ordered_power_windows
#print axioms AO2.Published.endpoint_ordered_counts
#print axioms AO2.Preprint.endpoint_ordered_counts
#print axioms AO2.Preprint.ordered_power_windows
#print axioms AO2.Published.certified_ordered_power_windows
#print axioms AO2.Preprint.certified_ordered_power_windows

open Lean in
run_cmd do
  let env ← getEnv
  let pkg := `Sub550CenteredGoldbach1Plus1
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : NameSet := {}
  let mut used : NameSet := {}
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless pkg.isPrefixOf mod do continue
    for ax in ← collectAxioms name do
      unless allowed.contains ax do throwError "{name} uses {ax}"
      used := used.insert ax
    seen := seen.insert mod
    count := count+1
  for mod in #[`Sub550CenteredGoldbach1Plus1.Preprint.Transfer,
      `Sub550CenteredGoldbach1Plus1.Diagnostic.Certificate,`Sub550CenteredGoldbach1Plus1.Diagnostic.Grid,
      `Sub550CenteredGoldbach1Plus1.Published.Transfer,`Sub550CenteredGoldbach1Plus1.Preprint.Certificate,
      `Sub550CenteredGoldbach1Plus1.Published.Certificate,`Sub550CenteredGoldbach1Plus1.Profile,
      `Sub550CenteredGoldbach1Plus1.ProfileSound,`Sub550CenteredGoldbach1Plus1.LargeValueTransfer,`Sub550CenteredGoldbach1Plus1.Coverage,`Sub550CenteredGoldbach1Plus1.Fractional,
      `Sub550CenteredGoldbach1Plus1.Envelope,`Sub550CenteredGoldbach1Plus1.FiniteTransfer,
      `Sub550CenteredGoldbach1Plus1.PrimeCounts,`Sub550CenteredGoldbach1Plus1.OrderedPairs] do
    unless seen.contains mod do throwError "Missing declarations from {mod}"
  logInfo m!"Audited {count} declarations in {seen.size} modules. Foundations {used.toArray.qsort Name.lt}"
