import KuznetsovKloosterman1Plus1
import Lean

open Lean

#print axioms AA1.complementary_split
#print axioms AA1.circle_minus_off
#print axioms AA1.critical_h_minus
#print axioms AA1.m_only_dispersion
#print axioms AA1.lcm_completion
#print axioms AA1.window_completion
#print axioms AA1.coprime_factorization
#print axioms AA1.coprime_unit_zero
#print axioms AA1.strong_binary_goldbach_of_cross

run_cmd
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    let decl := privateToUserName name
    if [`AA1, `TrackQ, `Dispersion].any (·.isPrefixOf decl) then
      if info.isAxiom then throwError "unexpected axiom {name}"
      if info.isTheorem then
        for ax in (← collectAxioms name) do
          unless allowed.contains ax do throwError "{name} depends on {ax}"
        count := count+1
  unless count > 0 do throwError "no theorem declarations found"
  logInfo m!"audited {count} theorem declarations, including the local arithmetic foundation"
