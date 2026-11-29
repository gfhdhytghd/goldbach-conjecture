import LowFreqKuznetsovRH1Plus1
import Lean

open Lean

#print axioms AB1.simultaneous_mask
#print axioms AB1.masked_completion
#print axioms AB1.fixed_width_optimal
#print axioms AB1.multiplier_mask
#print axioms AB1.vaughan_divisor_sum
#print axioms AB1.mangoldt_piece
#print axioms AB1.exponent_certificate
#print axioms AB1.low_frequency_saving
#print axioms AB1.maass_ridge_square
#print axioms AB1.no_holomorphic_saddle
#print axioms AB1.physical_split
#print axioms AB1.strong_binary_goldbach_of_ridge

run_cmd
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    let n := privateToUserName name
    if [`AB1, `TrackQ, `Dispersion].any (·.isPrefixOf n) then
      if info.isAxiom then throwError "unexpected primitive assumption {name}"
      for ax in (← collectAxioms name) do
        unless allowed.contains ax do throwError "{name} depends on {ax}"
      if info.isTheorem then count := count + 1
  unless count > 0 do throwError "empty audit"
  logInfo m!"audited all package declarations, including {count} theorems"
