import SubEighthPowerSaving1Plus1

namespace SubEighthAudit

open SubEighthPowerSaving1Plus1

example : hasPair 4 = true ∧ hasPair 6 = true ∧ missing 9 = false ∧
    exceptions 2 30 = 0 := by decide +kernel

example : rationalFloor 16 (1/2) = 4 ∧ rationalFloor 31 (2/5) = 3 ∧
    rationalFloor 32 (2/5) = 4 := by decide +kernel

private def reference {α : Sort u} (_ : α) : Unit := ()

/-- Combined transitive dependencies of all public named theorems. -/
def certificates : List Unit := [
  reference @SubEighthPowerSaving1Plus1.balanced_triple_tangent,
  reference @SubEighthPowerSaving1Plus1.benchmarks,
  reference @SubEighthPowerSaving1Plus1.block_transfer,
  reference @SubEighthPowerSaving1Plus1.central_bulk,
  reference @SubEighthPowerSaving1Plus1.central_character_slope,
  reference @SubEighthPowerSaving1Plus1.chord_coordinate,
  reference @SubEighthPowerSaving1Plus1.chord_factor,
  reference @SubEighthPowerSaving1Plus1.chord_width,
  reference @SubEighthPowerSaving1Plus1.classify_box,
  reference @SubEighthPowerSaving1Plus1.cleared_derivative_rate,
  reference @SubEighthPowerSaving1Plus1.closed_failure_point,
  reference @SubEighthPowerSaving1Plus1.complementary_reflection,
  reference @SubEighthPowerSaving1Plus1.complete_triple_cover,
  reference @SubEighthPowerSaving1Plus1.conductor_ratio,
  reference @SubEighthPowerSaving1Plus1.count_charge,
  reference @SubEighthPowerSaving1Plus1.covariance_diagonals,
  reference @SubEighthPowerSaving1Plus1.covariance_terms,
  reference @SubEighthPowerSaving1Plus1.critical_witness,
  reference @SubEighthPowerSaving1Plus1.derivative_numerators,
  reference @SubEighthPowerSaving1Plus1.detector_margins,
  reference @SubEighthPowerSaving1Plus1.diagonal,
  reference @SubEighthPowerSaving1Plus1.distinct_reduced_spacing,
  reference @SubEighthPowerSaving1Plus1.exceptions_append,
  reference @SubEighthPowerSaving1Plus1.exceptions_mono,
  reference @SubEighthPowerSaving1Plus1.field_joint_threshold,
  reference @SubEighthPowerSaving1Plus1.field_power_transfer,
  reference @SubEighthPowerSaving1Plus1.first_moment_scaling,
  reference @SubEighthPowerSaving1Plus1.floorPower_unique,
  reference @SubEighthPowerSaving1Plus1.four_factor_pairs,
  reference @SubEighthPowerSaving1Plus1.hasPair_iff,
  reference @SubEighthPowerSaving1Plus1.high_phase_cover,
  reference @SubEighthPowerSaving1Plus1.hyperbola_dimensions,
  reference @SubEighthPowerSaving1Plus1.isPrime_iff,
  reference @SubEighthPowerSaving1Plus1.joint_gap,
  reference @SubEighthPowerSaving1Plus1.joint_threshold,
  reference @SubEighthPowerSaving1Plus1.localization_optimum,
  reference @SubEighthPowerSaving1Plus1.low_middle,
  reference @SubEighthPowerSaving1Plus1.low_offset_counterexample,
  reference @SubEighthPowerSaving1Plus1.low_outer_strips,
  reference @SubEighthPowerSaving1Plus1.mem_window,
  reference @SubEighthPowerSaving1Plus1.minor_approximation,
  reference @SubEighthPowerSaving1Plus1.missing_conductor_factor,
  reference @SubEighthPowerSaving1Plus1.missing_iff,
  reference @SubEighthPowerSaving1Plus1.missing_mass,
  reference @SubEighthPowerSaving1Plus1.multiple_count_exact,
  reference @SubEighthPowerSaving1Plus1.occupied_bin,
  reference @SubEighthPowerSaving1Plus1.old_triple_removed,
  reference @SubEighthPowerSaving1Plus1.order_large,
  reference @SubEighthPowerSaving1Plus1.order_six_cover,
  reference @SubEighthPowerSaving1Plus1.ordered_physical_cover,
  reference @SubEighthPowerSaving1Plus1.ordinary_dual_sixth,
  reference @SubEighthPowerSaving1Plus1.outer_bulk_margin,
  reference @SubEighthPowerSaving1Plus1.physical_bilinear,
  reference @SubEighthPowerSaving1Plus1.physical_rate_range,
  reference @SubEighthPowerSaving1Plus1.poisson_budgets,
  reference @SubEighthPowerSaving1Plus1.product_defect,
  reference @SubEighthPowerSaving1Plus1.progression_discard,
  reference @SubEighthPowerSaving1Plus1.quintuple_boundary,
  reference @SubEighthPowerSaving1Plus1.quintuple_other_tests,
  reference @SubEighthPowerSaving1Plus1.rate_le_target,
  reference @SubEighthPowerSaving1Plus1.rate_pos,
  reference @SubEighthPowerSaving1Plus1.ratio_spacing,
  reference @SubEighthPowerSaving1Plus1.rationalFloor_spec,
  reference @SubEighthPowerSaving1Plus1.reduced_ratio_square_budget,
  reference @SubEighthPowerSaving1Plus1.scales,
  reference @SubEighthPowerSaving1Plus1.schedule_target,
  reference @SubEighthPowerSaving1Plus1.sharp_local_budget,
  reference @SubEighthPowerSaving1Plus1.short_bulk,
  reference @SubEighthPowerSaving1Plus1.short_range,
  reference @SubEighthPowerSaving1Plus1.signed_model_lower,
  reference @SubEighthPowerSaving1Plus1.small_mixed_lower,
  reference @SubEighthPowerSaving1Plus1.smooth_pair,
  reference @SubEighthPowerSaving1Plus1.smooth_pair_jutila,
  reference @SubEighthPowerSaving1Plus1.strict_low_offset_counterexample,
  reference @SubEighthPowerSaving1Plus1.tangent_coefficient,
  reference @SubEighthPowerSaving1Plus1.tangent_count,
  reference @SubEighthPowerSaving1Plus1.tiled_count,
  reference @SubEighthPowerSaving1Plus1.tiny_group,
  reference @SubEighthPowerSaving1Plus1.total_congr,
  reference @SubEighthPowerSaving1Plus1.total_cons,
  reference @SubEighthPowerSaving1Plus1.total_nil,
  reference @SubEighthPowerSaving1Plus1.total_zero,
  reference @SubEighthPowerSaving1Plus1.triple_elimination,
  reference @SubEighthPowerSaving1Plus1.triple_partition,
  reference @SubEighthPowerSaving1Plus1.triple_strict,
  reference @SubEighthPowerSaving1Plus1.two_prime_floor_bound,
  reference @SubEighthPowerSaving1Plus1.two_prime_power_bound,
  reference @SubEighthPowerSaving1Plus1.two_prime_transfer,
  reference @SubEighthPowerSaving1Plus1.typeII,
  reference @SubEighthPowerSaving1Plus1.window_covariance_identity,
  reference @SubEighthPowerSaving1Plus1.zero_mixed_lower]

/-- info: 'SubEighthAudit.certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certificates

#print axioms certificates

end SubEighthAudit
