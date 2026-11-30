import Sub325SignedMellinShort1Plus1

namespace AO4Audit
open Sub325SignedMellinShort1Plus1

example : ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 4 :=
  hasPair_iff.mp (by decide +kernel)

example : exceptions 10 20 = 0 := by decide +kernel
example : rationalFloor 32 (2/5) = 4 := by decide +kernel

private def reference {α : Sort u} (_ : α) : Unit := ()

/-- Keep every public named theorem in the transitive dependency closure. -/
def publicProofs : List Unit := [
  reference @Sub325SignedMellinShort1Plus1.absolute_schedule_projection,
  reference @Sub325SignedMellinShort1Plus1.annular_middle,
  reference @Sub325SignedMellinShort1Plus1.annular_total,
  reference @Sub325SignedMellinShort1Plus1.at_least_three,
  reference @Sub325SignedMellinShort1Plus1.at_most_five,
  reference @Sub325SignedMellinShort1Plus1.b_process_scales,
  reference @Sub325SignedMellinShort1Plus1.benchmark_membership,
  reference @Sub325SignedMellinShort1Plus1.bin_pair_count,
  reference @Sub325SignedMellinShort1Plus1.block_count_from_energies,
  reference @Sub325SignedMellinShort1Plus1.block_transfer,
  reference @Sub325SignedMellinShort1Plus1.central_density_contact,
  reference @Sub325SignedMellinShort1Plus1.central_endpoints,
  reference @Sub325SignedMellinShort1Plus1.central_middle,
  reference @Sub325SignedMellinShort1Plus1.classify_box,
  reference @Sub325SignedMellinShort1Plus1.closed_endpoint,
  reference @Sub325SignedMellinShort1Plus1.closed_failure_point,
  reference @Sub325SignedMellinShort1Plus1.common_dual_pair,
  reference @Sub325SignedMellinShort1Plus1.complementary_reflection,
  reference @Sub325SignedMellinShort1Plus1.complete_triple_cover,
  reference @Sub325SignedMellinShort1Plus1.conditional_two_prime_floor_bound,
  reference @Sub325SignedMellinShort1Plus1.conditional_two_prime_power_bound,
  reference @Sub325SignedMellinShort1Plus1.conditional_two_prime_transfer,
  reference @Sub325SignedMellinShort1Plus1.count_charge,
  reference @Sub325SignedMellinShort1Plus1.covariance_diagonals,
  reference @Sub325SignedMellinShort1Plus1.covariance_terms,
  reference @Sub325SignedMellinShort1Plus1.critical_witness,
  reference @Sub325SignedMellinShort1Plus1.cross_bin_necessary,
  reference @Sub325SignedMellinShort1Plus1.density_base,
  reference @Sub325SignedMellinShort1Plus1.diagonal,
  reference @Sub325SignedMellinShort1Plus1.distinct_reduced_spacing,
  reference @Sub325SignedMellinShort1Plus1.empty_sparse_list,
  reference @Sub325SignedMellinShort1Plus1.exceptions_append,
  reference @Sub325SignedMellinShort1Plus1.exceptions_mono,
  reference @Sub325SignedMellinShort1Plus1.field_power_transfer,
  reference @Sub325SignedMellinShort1Plus1.five_cell,
  reference @Sub325SignedMellinShort1Plus1.fixed_mode_criterion,
  reference @Sub325SignedMellinShort1Plus1.floorPower_unique,
  reference @Sub325SignedMellinShort1Plus1.four_cell,
  reference @Sub325SignedMellinShort1Plus1.four_factor_pairs,
  reference @Sub325SignedMellinShort1Plus1.four_mode_criterion,
  reference @Sub325SignedMellinShort1Plus1.fourier_pairing_budget,
  reference @Sub325SignedMellinShort1Plus1.hasPair_iff,
  reference @Sub325SignedMellinShort1Plus1.honest_witness,
  reference @Sub325SignedMellinShort1Plus1.isPrime_iff,
  reference @Sub325SignedMellinShort1Plus1.localization_optimum,
  reference @Sub325SignedMellinShort1Plus1.lower_edge_fifth,
  reference @Sub325SignedMellinShort1Plus1.mem_window,
  reference @Sub325SignedMellinShort1Plus1.minor_approximation,
  reference @Sub325SignedMellinShort1Plus1.missing_iff,
  reference @Sub325SignedMellinShort1Plus1.missing_mass,
  reference @Sub325SignedMellinShort1Plus1.mixed_three,
  reference @Sub325SignedMellinShort1Plus1.mobius_small,
  reference @Sub325SignedMellinShort1Plus1.multiple_count_exact,
  reference @Sub325SignedMellinShort1Plus1.no_split_iff,
  reference @Sub325SignedMellinShort1Plus1.occupied_bin,
  reference @Sub325SignedMellinShort1Plus1.progression_discard,
  reference @Sub325SignedMellinShort1Plus1.rate_le_target,
  reference @Sub325SignedMellinShort1Plus1.rate_pos,
  reference @Sub325SignedMellinShort1Plus1.ratio_spacing,
  reference @Sub325SignedMellinShort1Plus1.rationalFloor_spec,
  reference @Sub325SignedMellinShort1Plus1.reduced_ratio_square_budget,
  reference @Sub325SignedMellinShort1Plus1.residual_five_mass,
  reference @Sub325SignedMellinShort1Plus1.residual_four_mass,
  reference @Sub325SignedMellinShort1Plus1.residual_three_mass,
  reference @Sub325SignedMellinShort1Plus1.schedule_projection,
  reference @Sub325SignedMellinShort1Plus1.schedule_target,
  reference @Sub325SignedMellinShort1Plus1.sharp_local_budget,
  reference @Sub325SignedMellinShort1Plus1.short_schedule,
  reference @Sub325SignedMellinShort1Plus1.signed_bin_example,
  reference @Sub325SignedMellinShort1Plus1.signed_witness,
  reference @Sub325SignedMellinShort1Plus1.smooth_pair,
  reference @Sub325SignedMellinShort1Plus1.smooth_pair_jutila,
  reference @Sub325SignedMellinShort1Plus1.sparse_modes_empty,
  reference @Sub325SignedMellinShort1Plus1.stationary_equation,
  reference @Sub325SignedMellinShort1Plus1.sums_append,
  reference @Sub325SignedMellinShort1Plus1.sums_range,
  reference @Sub325SignedMellinShort1Plus1.sweep_dominates_fixed,
  reference @Sub325SignedMellinShort1Plus1.sweep_three_costs,
  reference @Sub325SignedMellinShort1Plus1.three_cell,
  reference @Sub325SignedMellinShort1Plus1.tiled_count,
  reference @Sub325SignedMellinShort1Plus1.tiny_group,
  reference @Sub325SignedMellinShort1Plus1.total_congr,
  reference @Sub325SignedMellinShort1Plus1.total_cons,
  reference @Sub325SignedMellinShort1Plus1.total_nil,
  reference @Sub325SignedMellinShort1Plus1.total_zero,
  reference @Sub325SignedMellinShort1Plus1.triple_elimination,
  reference @Sub325SignedMellinShort1Plus1.triple_partition,
  reference @Sub325SignedMellinShort1Plus1.triple_strict,
  reference @Sub325SignedMellinShort1Plus1.two_prime_from_energies,
  reference @Sub325SignedMellinShort1Plus1.typeII,
  reference @Sub325SignedMellinShort1Plus1.window_covariance_identity,
  reference @Sub325SignedMellinShort1Plus1.window_mass,
  reference @Sub325SignedMellinShort1Plus1.zero_mem_sums,
]

/-- info: 'AO4Audit.publicProofs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms publicProofs

#print axioms publicProofs

end AO4Audit
