import SubOneFortiethShort1Plus1

/- The audit term mentions each named public definition and theorem in the nine
   library modules. The dependency traversal visits these constants and all
   their transitive proof dependencies. The guard fails if the union changes. -/
namespace AN8Audit

private theorem includeDecl {α : Sort u} (_ : α) (rest : True) : True := rest

open SubOneFortiethShort1Plus1 in
set_option maxRecDepth 2000 in
theorem publicDeclarations : True :=
  includeDecl (@Nat.Prime) <|
  includeDecl (@prime_iff) <|
  includeDecl (@prime_factor) <|
  includeDecl (@prime_dvd_mul) <|
  includeDecl (@goldbach) <|
  includeDecl (@Rough) <|
  includeDecl (@sift) <|
  includeDecl (@rough_succ) <|
  includeDecl (@rough_quotient) <|
  includeDecl (@term) <|
  includeDecl (@sift_step) <|
  includeDecl (@strip) <|
  includeDecl (@loss) <|
  includeDecl (@debit) <|
  includeDecl (@pairCredit) <|
  includeDecl (@buchstab) <|
  includeDecl (@second_branch) <|
  includeDecl (@two_step) <|
  includeDecl (@detection) <|
  includeDecl (@prime_minorant) <|
  includeDecl (@selected) <|
  includeDecl (@selected_le) <|
  includeDecl (@band) <|
  includeDecl (@triple) <|
  includeDecl (@deepPath) <|
  includeDecl (@deep) <|
  includeDecl (@longWeight) <|
  includeDecl (@shortWeight) <|
  includeDecl (@pointwise_weights) <|
  includeDecl (@long_expansion) <|
  includeDecl (@Cubature.Cell) <|
  includeDecl (@Cubature.cells) <|
  includeDecl (@Cubature.mem_cells) <|
  includeDecl (@Cubature.coverage) <|
  includeDecl (@Cubature.extra) <|
  includeDecl (@Cubature.numerator) <|
  includeDecl (@Cubature.denominator) <|
  includeDecl (@Cubature.units) <|
  includeDecl (@Cubature.certificate) <|
  includeDecl (@Cubature.cell_envelope) <|
  includeDecl (@Cubature.mesh_factors) <|
  includeDecl (@Cubature.principal_margins) <|
  includeDecl (@Cubature.comparison_transfer) <|
  includeDecl (@Regions.short_power_band) <|
  includeDecl (@Regions.short_endpoints) <|
  includeDecl (@Regions.bhp_comparisons) <|
  includeDecl (@Regions.audited_product_table) <|
  includeDecl (@Regions.strict_product) <|
  includeDecl (@Regions.watt_short) <|
  includeDecl (@Regions.watt_long) <|
  includeDecl (@Regions.triple_leaf) <|
  includeDecl (@Regions.six_leaf) <|
  includeDecl (@Regions.gm) <|
  includeDecl (@Regions.gm_short) <|
  includeDecl (@Regions.gm_long) <|
  includeDecl (@Regions.portfolio) <|
  includeDecl (@Regions.balanced_short) <|
  includeDecl (@Regions.balanced_long) <|
  includeDecl (@Regions.feasible_scales) <|
  includeDecl (@Regions.breakpoints) <|
  includeDecl (@Regions.qualitative_long_slack) <|
  includeDecl (@Regions.leaf_mass_arithmetic) <|
  includeDecl (@summands) <|
  includeDecl (@mem_summands) <|
  includeDecl (@distinct_summands) <|
  includeDecl (@reps) <|
  includeDecl (@represented) <|
  includeDecl (@mass) <|
  includeDecl (@energy) <|
  includeDecl (@rich) <|
  includeDecl (@truncated_moment) <|
  includeDecl (@positive_proportion) <|
  includeDecl (@window) <|
  includeDecl (@window_spec) <|
  includeDecl (@WindowMoments) <|
  includeDecl (@every_window) <|
  includeDecl (@consecutive_gap) <|
  includeDecl (@hit) <|
  includeDecl (@hit_prime) <|
  includeDecl (@reflected_count_le) <|
  includeDecl (@transpose) <|
  includeDecl (@first_moment_of_shifts) <|
  includeDecl (@moments_from_prime_rows) <|
  includeDecl (@same_block) <|
  includeDecl (@redPrime) <|
  includeDecl (@bluePrime) <|
  includeDecl (@reflected_exclusion) <|
  includeDecl (@stagePrime) <|
  includeDecl (@unrestricted_exclusion) <|
  includeDecl (@shortAt) <|
  includeDecl (@signed_hit) <|
  includeDecl (@reflected_exceptions) <|
  includeDecl (@SieveBlock) <|
  includeDecl (@block_first_moment) <|
  includeDecl (@tiled_first_moment) <|
  includeDecl (@moments_from_signed_blocks) <|
  True.intro

/-- info: 'AN8Audit.publicDeclarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms publicDeclarations

#print axioms publicDeclarations

end AN8Audit
