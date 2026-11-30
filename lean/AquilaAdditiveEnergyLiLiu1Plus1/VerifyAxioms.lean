import Lean
import AquilaAdditiveEnergyLiLiu1Plus1

open Lean
#print axioms Aquila.prime_and_drop
#print axioms Aquila.Energy.fourth_moment
#print axioms Aquila.Energy.nonconstant_frequency
#print axioms Aquila.Energy.riesz_constant_coefficient
#print axioms Aquila.Energy.histogram_cauchy
#print axioms Aquila.Matrix.finite_schur
#print axioms Aquila.multimode_cut
#print axioms Aquila.Spectrum.all_partial_tails
#print axioms Aquila.Finite.rational_pencil_psd
#print axioms Aquila.Fine.prime_with_fine_drop
#print axioms Aquila.four_examples

run_cmd
  let env ← getEnv
  let root := `AquilaAdditiveEnergyLiLiu1Plus1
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
