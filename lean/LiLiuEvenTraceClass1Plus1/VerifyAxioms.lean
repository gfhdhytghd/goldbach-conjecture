import Lean
import LiLiuEvenTraceClass1Plus1

open Lean
#print axioms Window.Even.Elementary.elementary_cuts
#print axioms Window.Even.rank_two_polarization
#print axioms Window.Even.rank_two_cost
#print axioms Window.Even.finite_nuclear_sum
#print axioms Window.Even.nuclear_all_even
#print axioms Window.Even.midpoint_atom_zero
#print axioms Window.Even.Geometry.projection_spec
#print axioms Window.Even.Geometry.finiteEvenSpace
#print axioms Window.Even.EnergySpace.selfadjoint
#print axioms Window.Even.difference_psd
#print axioms Window.Even.zero_sieve_top
#print axioms Window.Even.finite_counterexample_cuts
#print axioms Window.Even.schur_lower
#print axioms Window.Even.GroundModel.two_way
#print axioms Window.Even.uniform_contraction_iff
#print axioms Window.Even.exact_ground_dichotomy
#print axioms Window.Even.open_prime_extraction
#print axioms Window.Even.Cuts.dyadic_signed_cut
#print axioms Window.Even.Cuts.semiprime_signed_cut
#print axioms Window.Even.Cuts.ratio_32768
#print axioms Window.Even.Cuts.ratio_33646
#print axioms Window.Even.Fredholm.zero_iff_reciprocal
#print axioms Window.Even.Fredholm.ordinary_first_coefficient
#print axioms Window.Even.Fredholm.disk_32768
#print axioms Window.Even.Fredholm.disk_33646
#print axioms Window.Even.Cuts.det_one_32768
#print axioms Window.Even.Cuts.det_one_33646
#print axioms Window.Even.Cuts.arithmetic_budget_32768
#print axioms Window.Even.Cuts.arithmetic_budget_33646
#print axioms Window.Even.Cuts.witness_32768
#print axioms Window.Even.Cuts.witness_33646

run_cmd
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut all : Nat := 0
  let mut publicProofs : Nat := 0
  let mut privateProofs : Nat := 0
  let mut used : Array Name := #[]
  for (name, info) in (← getEnv).constants.toList do
    let shown := privateToUserName name
    if Name.isPrefixOf `Window shown || Name.isPrefixOf `Nat.Prime shown then
      if info.isAxiom then throwError "unexpected assumption {name}"
      for dependency in ← collectAxioms name do
        unless allowed.contains dependency do throwError "{name} depends on {dependency}"
        unless used.contains dependency do used := used.push dependency
      all := all+1
      if info.isTheorem then
        if isPrivateName name then privateProofs := privateProofs+1
        else publicProofs := publicProofs+1
  unless publicProofs>0 && privateProofs>0 do throwError "incomplete theorem audit"
  logInfo m!"Audited {all} declarations. Theorem declarations: {publicProofs} public, {privateProofs} private (includes generated theorems). Axioms used: {used}."
