import SubQuarterLowLevelGamma01Plus1
import Lean

open Lean


#print axioms AI2.finite_poisson
#print axioms AI2.finite_comb
#print axioms AI2.character_collisions
#print axioms AI2.mobius_single_lattice
#print axioms AI2.physical_lattice
#print axioms AI2.closed_selector
#print axioms AI2.mean_all_divisors
#print axioms AI2.MeanPacket.fromFourier
#print axioms AI2.centered_contraction
#print axioms AI2.tiny_endpoint
#print axioms AI2.Regions.rows
#print axioms AI2.Regions.high_envelope
#print axioms AI2.standalone_of_principal_frame
#print axioms AI2.strong_binary_goldbach_of_resummed_low
#print axioms AI2.exceptional_resummed
#print axioms AI2.exceptional_half_power
#print axioms AI2.Regions.free_prime_error
#print axioms AM5.Power.rows_paid
#print axioms AM5.Power.optimal_for_cut
#print axioms AM5.Power.zero_infimum
#print axioms AM5.Power.clean_infimum
#print axioms AM5.Power.proper_cap_ceiling
#print axioms AM5.Power.proper_supremum
#print axioms AM5.Power.benchmark
#print axioms AM5.Power.volume_rows
#print axioms AM5.Power.composite_tail
#print axioms AM5.Comb.harmonic_ramanujan
#print axioms AM5.Comb.finite_part
#print axioms AM5.Comb.squarefree_composite_volume
#print axioms AM5.signed_divisors
#print axioms AM5.Moments.matched_coupling
#print axioms AM5.Moments.subcubic_iff
#print axioms AM5.Moments.ternary_energy
#print axioms AM5.packet_moment_iff
#print axioms AM5.opposite_small_moduli
#print axioms AM5.pair_from_low_level_arithmetic
#print axioms AM5.Moments.transfer_lower
#print axioms AM5.fourier_term
#print axioms AM5.eventual_two_primes
private partial def checkSources (modules : Array Name) (parent : Name) (dir : System.FilePath) : IO Nat := do
  let mut count := 0
  for entry in ← dir.readDir do
    if ← entry.path.isDir then
      count := count + (← checkSources modules (parent.str entry.fileName) entry.path)
    else if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throw (IO.userError "missing file stem")
      let mod := parent.str stem
      unless modules.contains mod do throw (IO.userError s!"unaudited source module {mod}")
      count := count+1
  return count

run_cmd
  let env ← getEnv
  let pkg := `SubQuarterLowLevelGamma01Plus1
  let count ← checkSources env.header.moduleNames pkg "SubQuarterLowLevelGamma01Plus1"
  unless env.header.moduleNames.contains pkg do throwError "package root missing"
  let allow := #[`propext, `Classical.choice, `Quot.sound]
  let mut declarations : Nat := 0
  let mut theorems : Nat := 0
  for (n, info) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless pkg.isPrefixOf env.header.moduleNames[i]! do continue
    if info.isAxiom then throwError "primitive package assumption {n}"
    for dep in ← collectAxioms n do
      unless allow.contains dep do throwError "{n} uses {dep}"
    declarations := declarations+1
    if info.isTheorem then theorems := theorems+1
  unless theorems > 0 do throwError "empty theorem audit"
  logInfo m!"checked {count+1} source modules, {declarations} declarations, {theorems} theorems"
