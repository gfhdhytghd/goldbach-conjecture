import Lean
import SubSqrtCenteredGRH1Plus1
open Lean
#print axioms SubSqrt.Fredholm.infinite_zero
#print axioms SubSqrt.Fredholm.disc_free
#print axioms SubSqrt.Fredholm.atom_segment
#print axioms SubSqrt.PrimeDeterminant.segment_iff_primes
#print axioms SubSqrt.Bench.pair
#print axioms SubSqrt.Bench.both_pencils
#print axioms SubSqrt.Bench.ground_pencil
#print axioms SubSqrt.Bench.transfer
#print axioms SubSqrt.Bench.schur_bounds
#print axioms SubSqrt.Exponents.positive
#print axioms SubSqrt.Exponents.budget
#print axioms SubSqrt.Exponents.fast_refinement_budget
#print axioms SubSqrt.Exponents.short_budget
#print axioms SubSqrt.Exponents.supercritical
#print axioms SubSqrt.Factors.classify
#print axioms SubSqrt.Factors.classify_near_half
#print axioms SubSqrt.Factors.triple
#print axioms SubSqrt.Windows.ground_scale
#print axioms SubSqrt.Windows.simultaneous
#print axioms SubSqrt.Windows.discs
#print axioms SubSqrt.Windows.prime_segments
#print axioms SubSqrt.MatrixChecks.signed_diagonalization
#print axioms SubSqrt.Closest.minimal
#print axioms SubSqrt.Closest.no_interior_at_fifteen
#print axioms SubSqrt.Closest.power_seventeen
#print axioms SubSqrt.Bench.negative_axis_and_budget
run_cmd
  let env ← getEnv
  let root := `SubSqrtCenteredGRH1Plus1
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
