import Sub320PowerSaving1Plus1

namespace Sub320Audit

open Sub320PowerSaving1Plus1

example : hasPair 4 = true ∧ hasPair 6 = true ∧ missing 9 = false ∧
    exceptions 2 30 = 0 := by decide +kernel

example : rationalFloor 16 (1/2) = 4 ∧ rationalFloor 31 (2/5) = 3 ∧
    rationalFloor 32 (2/5) = 4 := by decide +kernel

private def reference {α : Sort u} (_ : α) : Unit := ()

/-- Combined transitive dependencies of all public named theorems. -/
def certificates : List Unit := [
  reference @Sub320PowerSaving1Plus1.balanced_triple_tangent,
  reference @Sub320PowerSaving1Plus1.cleared_derivative_rate,
  reference @Sub320PowerSaving1Plus1.tangent_count,
  reference @Sub320PowerSaving1Plus1.active_face,
  reference @Sub320PowerSaving1Plus1.benchmarks,
  reference @Sub320PowerSaving1Plus1.block_transfer,
  reference @Sub320PowerSaving1Plus1.central_bulk,
  reference @Sub320PowerSaving1Plus1.certified_quad,
  reference @Sub320PowerSaving1Plus1.certified_triple,
  reference @Sub320PowerSaving1Plus1.classify_box,
  reference @Sub320PowerSaving1Plus1.conductor_ratio,
  reference @Sub320PowerSaving1Plus1.continuous_moment,
  reference @Sub320PowerSaving1Plus1.count_charge,
  reference @Sub320PowerSaving1Plus1.derivative_numerators,
  reference @Sub320PowerSaving1Plus1.detector_margins,
  reference @Sub320PowerSaving1Plus1.diagonal,
  reference @Sub320PowerSaving1Plus1.dual_length,
  reference @Sub320PowerSaving1Plus1.eighth_moment_face,
  reference @Sub320PowerSaving1Plus1.exact_intersection,
  reference @Sub320PowerSaving1Plus1.exceptions_append,
  reference @Sub320PowerSaving1Plus1.exceptions_mono,
  reference @Sub320PowerSaving1Plus1.field_joint_threshold,
  reference @Sub320PowerSaving1Plus1.field_power_transfer,
  reference @Sub320PowerSaving1Plus1.field_quad_cover,
  reference @Sub320PowerSaving1Plus1.field_triple_cover,
  reference @Sub320PowerSaving1Plus1.floorPower_unique,
  reference @Sub320PowerSaving1Plus1.hasPair_iff,
  reference @Sub320PowerSaving1Plus1.high_phase_cover,
  reference @Sub320PowerSaving1Plus1.hyperbola_dimensions,
  reference @Sub320PowerSaving1Plus1.isPrime_iff,
  reference @Sub320PowerSaving1Plus1.joint_gap,
  reference @Sub320PowerSaving1Plus1.joint_threshold,
  reference @Sub320PowerSaving1Plus1.localization_optimum,
  reference @Sub320PowerSaving1Plus1.low_classical,
  reference @Sub320PowerSaving1Plus1.low_gm_large,
  reference @Sub320PowerSaving1Plus1.low_gm_small,
  reference @Sub320PowerSaving1Plus1.low_middle,
  reference @Sub320PowerSaving1Plus1.low_offset_counterexample,
  reference @Sub320PowerSaving1Plus1.low_outer_strips,
  reference @Sub320PowerSaving1Plus1.mem_window,
  reference @Sub320PowerSaving1Plus1.minor_approximation,
  reference @Sub320PowerSaving1Plus1.missing_conductor_factor,
  reference @Sub320PowerSaving1Plus1.missing_iff,
  reference @Sub320PowerSaving1Plus1.missing_mass,
  reference @Sub320PowerSaving1Plus1.multiple_count_exact,
  reference @Sub320PowerSaving1Plus1.order_large,
  reference @Sub320PowerSaving1Plus1.order_six_cover,
  reference @Sub320PowerSaving1Plus1.ordered_physical_cover,
  reference @Sub320PowerSaving1Plus1.paid_losses,
  reference @Sub320PowerSaving1Plus1.physical_bilinear,
  reference @Sub320PowerSaving1Plus1.physical_rate_range,
  reference @Sub320PowerSaving1Plus1.poisson_budgets,
  reference @Sub320PowerSaving1Plus1.product_defect,
  reference @Sub320PowerSaving1Plus1.progression_discard,
  reference @Sub320PowerSaving1Plus1.quad_cover,
  reference @Sub320PowerSaving1Plus1.quad_high,
  reference @Sub320PowerSaving1Plus1.quad_pointwise,
  reference @Sub320PowerSaving1Plus1.quintuple_boundary,
  reference @Sub320PowerSaving1Plus1.quintuple_other_tests,
  reference @Sub320PowerSaving1Plus1.rate_le_target,
  reference @Sub320PowerSaving1Plus1.rate_pos,
  reference @Sub320PowerSaving1Plus1.rationalFloor_spec,
  reference @Sub320PowerSaving1Plus1.scales,
  reference @Sub320PowerSaving1Plus1.schedule_target,
  reference @Sub320PowerSaving1Plus1.sharp_local_budget,
  reference @Sub320PowerSaving1Plus1.short_bulk,
  reference @Sub320PowerSaving1Plus1.short_range,
  reference @Sub320PowerSaving1Plus1.signed_model_lower,
  reference @Sub320PowerSaving1Plus1.small_mixed_lower,
  reference @Sub320PowerSaving1Plus1.smooth_pair,
  reference @Sub320PowerSaving1Plus1.smooth_pair_jutila,
  reference @Sub320PowerSaving1Plus1.smooth_pointwise,
  reference @Sub320PowerSaving1Plus1.strict_low_offset_counterexample,
  reference @Sub320PowerSaving1Plus1.tangent_coefficient,
  reference @Sub320PowerSaving1Plus1.tiled_count,
  reference @Sub320PowerSaving1Plus1.tiny_group,
  reference @Sub320PowerSaving1Plus1.total_congr,
  reference @Sub320PowerSaving1Plus1.total_cons,
  reference @Sub320PowerSaving1Plus1.total_nil,
  reference @Sub320PowerSaving1Plus1.total_zero,
  reference @Sub320PowerSaving1Plus1.triple_cover,
  reference @Sub320PowerSaving1Plus1.triple_high,
  reference @Sub320PowerSaving1Plus1.triple_middle,
  reference @Sub320PowerSaving1Plus1.two_prime_floor_bound,
  reference @Sub320PowerSaving1Plus1.two_prime_power_bound,
  reference @Sub320PowerSaving1Plus1.two_prime_transfer,
  reference @Sub320PowerSaving1Plus1.typeII,
  reference @Sub320PowerSaving1Plus1.zero_mixed_lower]

/-- info: 'Sub320Audit.certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certificates

#print axioms certificates

end Sub320Audit
