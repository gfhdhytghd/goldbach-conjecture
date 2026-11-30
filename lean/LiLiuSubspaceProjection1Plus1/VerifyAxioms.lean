import Lean
import LiLiuSubspaceProjection1Plus1

open Lean

#print axioms Window.preimage_support
#print axioms Window.compression_form
#print axioms Window.window_no_period
#print axioms Window.box_no_period
#print axioms Window.dyadic_cover
#print axioms Window.Sieve.selberg_finite_upper
#print axioms Window.Sieve.goldbach_harmonic_sieve
#print axioms Window.Sieve.scalar_sieve
#print axioms Window.Sieve.all_even_natural
#print axioms Window.Sieve.natural_step_operator
#print axioms Window.Quadrature.signed_cell_square
#print axioms Window.trial_prime_iff
#print axioms Window.variational_to_primes
#print axioms Window.cumulative_bilinear
#print axioms Window.Variational.eigenvalue_bracket
#print axioms Window.finite_op_le_hs_sq
#print axioms Window.Quadrature.dyadic_grid
#print axioms Window.Quadrature.semiprime_grid
#print axioms Window.Quadrature.hs_32768
#print axioms Window.Quadrature.hs_33646
#print axioms Window.Fredholm.zero_iff_factor
#print axioms Window.Fredholm.critical_line_32768
#print axioms Window.Fredholm.critical_line_33646
#print axioms Window.common_box_moment
#print axioms Window.centered_exception_count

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
