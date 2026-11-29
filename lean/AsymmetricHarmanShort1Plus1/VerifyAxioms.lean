import AsymmetricHarmanShort1Plus1
import Lean

open AsymmetricHarmanShort1Plus1

#print axioms asymmetric_convolution
#print axioms symmetric_counterexample
#print axioms finite_bessel
#print axioms finite_parseval
#print axioms asymmetric_minor_arc_cauchy_parseval
#print axioms complex_bessel
#print axioms asymmetric_bessel_parseval
#print axioms integral_product_cap
#print axioms localized_asymmetric_bound
#print axioms prime_power_stripping
#print axioms prime_mass_from_minorant
#print axioms minor_energy
#print axioms count_true_primes
#print axioms choose_dyadic_scale
#print axioms centered_17_30_of_arc_estimates
#print axioms restricted_7_55_of_arc_estimates
#print axioms unrestricted_7_55_of_arc_estimates
#print axioms bh_factor_range_obstruction
#print axioms bh_limiting_type_II_range
#print axioms exponent_certificates
#print axioms no_mrt_dyadic_scale_at_11_90

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut used : NameSet := {}
  for (n, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    unless `AsymmetricHarmanShort1Plus1 |>.isPrefixOf env.header.moduleNames[idx.toNat]! do continue
    let deps ← collectAxioms n
    for ax in deps do
      unless allowed.contains ax do throwError "{n} depends on {ax}"
      used := used.insert ax
    count := count+1
  unless count > 0 do throwError "No package declarations found"
  logInfo m!"Audited {count} declarations. Transitive foundational axioms: {used.toArray.qsort Name.lt}"
