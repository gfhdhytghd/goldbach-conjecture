import Sub21400AlmostAllShort1Plus1
import Lean

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[`Nat.prime_iff_divisors, `Sub21400AlmostAllShort1Plus1.masked_rows,
      `Sub21400AlmostAllShort1Plus1.transfer_exception_count, `Sub21400AlmostAllShort1Plus1.quarter_energy,
      `Sub21400AlmostAllShort1Plus1.Buchstab.refined_derivative_enclosure,
      `Sub21400AlmostAllShort1Plus1.all_monomials, `Sub21400AlmostAllShort1Plus1.profiles_checked,
      `Sub21400AlmostAllShort1Plus1.amplified_lower, `Sub21400AlmostAllShort1Plus1.published_switch,
      `Sub21400AlmostAllShort1Plus1.preprint_switch] do
    unless env.contains n do throwError "missing {n}"
  let mut count : Nat := 0
  let mut theorems : Nat := 0
  let mut used : Array Name := #[]
  for (n, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless (`Sub21400AlmostAllShort1Plus1).isPrefixOf env.allImportedModuleNames[idx]! do continue
    for dep in ← collectAxioms n do
      unless allowed.contains dep do throwError "unexpected dependency {dep} in {n}"
      unless used.contains dep do used := used.push dep
    count := count+1
    if info.isTheorem then theorems := theorems+1
  logInfo m!"Checked all {count} declarations, including {theorems} theorems. Axioms: {allowed.filter used.contains}"
