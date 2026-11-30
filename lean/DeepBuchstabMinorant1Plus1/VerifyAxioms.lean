import DeepBuchstabMinorant1Plus1
import Lean

open DeepBuchstabMinorant1Plus1

#print axioms weight_le_prime
#print axioms Grid.Certificate.grid_cost
#print axioms Grid.ordinary_inside
#print axioms Grid.jutila_inside
#print axioms Grid.steering_crossing
#print axioms Grid.activated_negative_slab
#print axioms Grid.activated_outside_ordinary
#print axioms Grid.correction_inside
#print axioms Grid.four_slabs_cover
#print axioms Grid.exact_density_budget
#print axioms Packet.cyclic_packet_energy
#print axioms Packet.block_dft
#print axioms Packet.bessel_factor_attained
#print axioms Packet.raw_deviation
#print axioms Packet.exact_overlap
#print axioms Packet.global_budget
#print axioms Bessel.window_bessel
#print axioms Cyclic.packet_transform
#print axioms Cyclic.block_mask
#print axioms Cyclic.packet_energy
#print axioms Packet.projection_cap
#print axioms centered_nine_sixteenths

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext,`Classical.choice,`Quot.sound]
  let mut used : NameSet := {}
  let mut seen : NameSet := {}
  let mut count : Nat := 0
  for (decl,_) in env.constants.toList do
    let some idx := env.getModuleIdxFor? decl | continue
    let mod := env.header.moduleNames[idx.toNat]!
    unless `DeepBuchstabMinorant1Plus1 |>.isPrefixOf mod do continue
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do throwError "{decl} depends on {ax}"
      used := used.insert ax
    seen := seen.insert mod
    count := count+1
  for mod in env.header.moduleNames do
    if `DeepBuchstabMinorant1Plus1 |>.isPrefixOf mod then
      unless mod == `DeepBuchstabMinorant1Plus1 || seen.contains mod do
        throwError "No declaration examined for {mod}"
  unless seen.contains `DeepBuchstabMinorant1Plus1.Goldbach &&
      seen.contains `DeepBuchstabMinorant1Plus1.Packet &&
      seen.contains `DeepBuchstabMinorant1Plus1.Cyclic &&
      seen.contains `DeepBuchstabMinorant1Plus1.Tiles.T00 do
    throwError "Missing application or certificate module"
  logInfo m!"Audited {count} declarations in {seen.size} modules. Transitive foundations: {used.toArray.qsort Name.lt}"
