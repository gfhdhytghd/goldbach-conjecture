import UniversalSiegelWindow1Plus1
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open UniversalSiegelWindow1Plus1
#print axioms QuadraticValues.lam_multiplicative
#print axioms QuadraticValues.weight_ge_mangoldt
#print axioms QuadraticValues.weight_semiprime
#print axioms QuadraticValues.parity_lock_multiplicity
#print axioms QuadraticValues.locked_on_cancellation
#print axioms prime_square_count
#print axioms QuadraticValues.rough_partition
#print axioms QuadraticValues.sharp_rough_extraction
#print axioms expanding_siegel_window
#print axioms universal_expanding_window
#print axioms universal_longer_window

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut counts : Std.TreeMap String Nat := {}
  let mut checked : Std.HashSet Name := {}
  for (name, _) in env.constants.toList do
    let some i := env.getModuleIdxFor? name | continue
    let mod := env.allImportedModuleNames[i]!
    unless `UniversalSiegelWindow1Plus1 |>.isPrefixOf mod do continue
    for dep in ← collectAxioms name do
      unless allowed.contains dep do throwError "{name} uses {dep}"
    checked := checked.insert name
    counts := counts.insert mod.toString (counts.getD mod.toString 0 + 1)
  -- Prevent an incomplete root import from passing an audit of just one file.
  for m in ["Weights", "Rough", "PrimeMass", "Congruence", "Residues", "Extraction", "Window", "Universal"] do
    unless counts.contains ("UniversalSiegelWindow1Plus1." ++ m) do throwError "missing module {m}"
  -- Compare the scanned environment to the serialized inventory, including
  -- private declarations which are never referenced by an exported theorem.
  for mod in env.allImportedModuleNames do
    unless `UniversalSiegelWindow1Plus1 |>.isPrefixOf mod do continue
    let file ← findOLean mod
    let files := #[file, OLeanLevel.server.adjustFileName file, OLeanLevel.private.adjustFileName file]
    let parts ← readModuleDataParts files
    let some part := parts.back? | throwError "empty object inventory for {mod}"
    for name in part.1.constNames do
      unless checked.contains name do throwError "unchecked declaration {name} in {mod}"
  logInfo m!"Audited {counts.toList.map Prod.snd |>.sum} declarations across {counts.size} nonempty modules."
