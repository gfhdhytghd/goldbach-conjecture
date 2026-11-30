import Lean
import SubThirdTowerFreeCenteredGRH1Plus1
open Lean
#print axioms SubThird.Fredholm.infinite_zero
#print axioms SubThird.Fredholm.disc_free
#print axioms SubThird.Fredholm.atom_segment
#print axioms SubThird.PrimeDeterminant.segment_iff_primes
#print axioms SubThird.Bench.pair
#print axioms SubThird.Bench.both_pencils
#print axioms SubThird.Bench.ground_pencil
#print axioms SubThird.Bench.transfer
#print axioms SubThird.Bench.schur_bounds
#print axioms SubThird.MatrixChecks.signed_diagonalization
#print axioms SubThird.Closest.minimal
#print axioms SubThird.Closest.no_interior_at_fifteen
#print axioms SubThird.Closest.power_seventeen
#print axioms SubThird.Bench.negative_axis_and_budget
#print axioms SubThird.ThinStrip.rank_one
#print axioms SubThird.ThinStrip.unwrap
#print axioms SubThird.Budgets.moment_barrier
#print axioms SubThird.Budgets.endpoint_checks
#print axioms SubThird.Budgets.comparisons
#print axioms SubThird.Closest.power_eighteen
#print axioms SubThird.Closest.composite_center
run_cmd
  let env ← getEnv
  let root := `SubThirdTowerFreeCenteredGRH1Plus1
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
