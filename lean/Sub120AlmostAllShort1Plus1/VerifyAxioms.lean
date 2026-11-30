import Sub120AlmostAllShort1Plus1
import Lean
open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for required in #[`Nat.prime_iff_divisors,
      `Sub120AlmostAllShort1Plus1.almost_all_window,
      `Sub120AlmostAllShort1Plus1.almost_all_harman_window,
      `Sub120AlmostAllShort1Plus1.Dispersion.finite_fourier_energy,
      `Sub120AlmostAllShort1Plus1.Certificates.all_leaf_cells,
      `Sub120AlmostAllShort1Plus1.Certificates.full_binary_cover,
      `Sub120AlmostAllShort1Plus1.Certificates.full_ceiling,
      `Sub120AlmostAllShort1Plus1.Certificates.alternate_cells] do
    unless env.contains required do throwError "missing audited declaration {required}"
  let mut decls : Nat := 0
  let mut theorems : Nat := 0
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    unless (`Sub120AlmostAllShort1Plus1).isPrefixOf env.allImportedModuleNames[idx]! do continue
    let deps ← collectAxioms name
    for dep in deps do
      unless allowed.contains dep do throwError "unexpected dependency {dep} in {name}"
    decls := decls+1
    if info.isTheorem then theorems := theorems+1
  logInfo m!"Checked {theorems} theorems and all {decls} package declarations."
