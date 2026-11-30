import Sub38PubSub370RoughChowla1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let mod := env.header.moduleNames[idx.toNat]!
    if `Sub38PubSub370RoughChowla1Plus1 |>.isPrefixOf mod then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do throwError "{name} uses {dep}"
      checked := checked + 1
  if checked == 0 then throwError "Empty module audit"
  logInfo m!"Audited {checked} declarations by defining module, including private and generated names."
