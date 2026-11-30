import Lean
import LiLiuHardyOperator1Plus1

open Lean

#print axioms LiLiu.Fourier.odd_character_orthogonality
#print axioms LiLiu.Fourier.odd_modulus
#print axioms LiLiu.central_form_identity
#print axioms LiLiu.Certificate.small_step_margin
#print axioms LiLiu.Certificate.small_step_exceptional
#print axioms LiLiu.centered_fourth_power
#print axioms LiLiu.Certificate.table_valid
#print axioms LiLiu.Certificate.mangoldtBase_spec
#print axioms LiLiu.half_box_no_period
#print axioms LiLiu.cross_rectangle
#print axioms LiLiu.Certificate.mixed_lower_checked
#print axioms LiLiu.Certificate.dyadic_exceptional_zeros
#print axioms LiLiu.halfspace_iff_norm
#print axioms LiLiu.quaternion_zero_dictionary
#print axioms LiLiu.hardy_convolution
#print axioms LiLiu.actual_centered_goldbach

run_cmd
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for (name, info) in (← getEnv).constants.toList do
    let shown := privateToUserName name
    if Name.isPrefixOf `LiLiu shown || shown == `Nat.Prime then
      if info.isAxiom then throwError "unexpected assumption {name}"
      if info.isTheorem || shown == `Nat.Prime then
        for dependency in ← collectAxioms name do
          unless allowed.contains dependency do throwError "{name} depends on {dependency}"
        count := count+1
  unless count>0 do throwError "empty theorem audit"
  logInfo m!"Audited {count} declarations, including private lemmas and Nat.Prime."
