import Lean
import ShrinkingShortAquilaGRH1Plus1
open Lean
#print axioms Shrinking.Fejer.progression_identity
#print axioms Shrinking.Fejer.inversion
#print axioms Shrinking.Fejer.fejer_mass
#print axioms Shrinking.Blocks.label_in_heavy_block
#print axioms Shrinking.Blocks.absorb_labels
#print axioms Shrinking.Blocks.spike_diagonal
#print axioms Shrinking.Fredholm.infinite_zero
#print axioms Shrinking.Fredholm.disc_free
#print axioms Shrinking.Fredholm.atom_segment
#print axioms Shrinking.PrimeDeterminant.segment_iff_primes
#print axioms Shrinking.PrimeDeterminant.allow_diagonal
#print axioms Shrinking.Bench.pair
#print axioms Shrinking.Bench.both_pencils
#print axioms Shrinking.Bench.ground_pencil
#print axioms Shrinking.Bench.transfer
#print axioms Shrinking.Bench.schur_bounds
run_cmd
  let env ← getEnv
  let root := `ShrinkingShortAquilaGRH1Plus1
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut used : Array Name := #[]
  let mut count : Nat := 0
  let mut publicProofs : Nat := 0
  let mut privateProofs : Nat := 0
  for (name, info) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? name then
      if root.isPrefixOf env.header.moduleNames[idx.toNat]! then
        if info.isAxiom then throwError "unexpected assumption {name}"
        for axName in ← collectAxioms name do
          unless allowed.contains axName do throwError "{name} depends on {axName}"
          unless used.contains axName do used := used.push axName
        count := count + 1
        if info.isTheorem then
          if isPrivateName name then privateProofs := privateProofs + 1
          else publicProofs := publicProofs + 1
  unless publicProofs>0 && privateProofs>0 do throwError "empty public or private theorem audit"
  logInfo m!"Audited {count} declarations, {publicProofs} public and {privateProofs} private theorem declarations, including generated theorems. Dependencies: {used}."
