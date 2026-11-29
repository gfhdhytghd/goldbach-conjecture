import RoughChowlaGoldbach1Plus1.Bridges
import RoughChowlaGoldbach1Plus1.Averaging
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open RoughChowlaGoldbach1Plus1

#print axioms rough_dichotomy
#print axioms bigOmega_mul
#print axioms liouville_mul
#print axioms signed_partition
#print axioms master_identities
#print axioms rho_bounds
#print axioms quadratic_threshold
#print axioms bv_quadratic_positive
#print axioms ordered_root_isolation
#print axioms root_isolation
#print axioms ratio_count_lower
#print axioms target_mean_square
#print axioms measured_tail_implies_strong_goldbach
#print axioms bv_rough_chowla_implies_strong_goldbach

open Lean Elab Command in
elab "#audit_rough_chowla" : command => do
  let env ← getEnv
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let publicName := (privateToUserName? name).getD name
    if `RoughChowlaGoldbach1Plus1 |>.isPrefixOf publicName then
      for dep in ← collectAxioms name do
        unless permitted.contains dep do throwError "{name} depends on unexpected axiom {dep}"
      checked := checked + 1
  if checked == 0 then throwError "empty package audit"
  logInfo m!"Audited {checked} package declarations and their transitive dependencies."

#audit_rough_chowla
