import SubSixthPowerSaving1Plus1

namespace SubSixthAudit

example : SubSixthPowerSaving1Plus1.rationalFloor 16 (1/2) = 4 ∧
    SubSixthPowerSaving1Plus1.rationalFloor 31 (2/5) = 3 ∧
    SubSixthPowerSaving1Plus1.rationalFloor 32 (2/5) = 4 := by decide +kernel

private def reference {α : Sort u} (_ : α) : Unit := ()

/-- Check the combined transitive dependencies of every named public proof.
The fresh module checker separately checks private and generated declarations. -/
def certificates : List Unit := [
  reference @SubSixthPowerSaving1Plus1.active_face,
  reference @SubSixthPowerSaving1Plus1.balanced_physical_obstruction,
  reference @SubSixthPowerSaving1Plus1.benchmarks,
  reference @SubSixthPowerSaving1Plus1.block_transfer,
  reference @SubSixthPowerSaving1Plus1.certified_quad,
  reference @SubSixthPowerSaving1Plus1.certified_triple,
  reference @SubSixthPowerSaving1Plus1.classify_box,
  reference @SubSixthPowerSaving1Plus1.conductor_ratio,
  reference @SubSixthPowerSaving1Plus1.continuous_moment,
  reference @SubSixthPowerSaving1Plus1.count_charge,
  reference @SubSixthPowerSaving1Plus1.detector_margins,
  reference @SubSixthPowerSaving1Plus1.diagonal,
  reference @SubSixthPowerSaving1Plus1.dual_length,
  reference @SubSixthPowerSaving1Plus1.eighth_derivative,
  reference @SubSixthPowerSaving1Plus1.exact_intersection,
  reference @SubSixthPowerSaving1Plus1.exceptions_append,
  reference @SubSixthPowerSaving1Plus1.exceptions_mono,
  reference @SubSixthPowerSaving1Plus1.field_old_long_edge,
  reference @SubSixthPowerSaving1Plus1.field_short_bulk,
  reference @SubSixthPowerSaving1Plus1.field_total,
  reference @SubSixthPowerSaving1Plus1.hasPair_iff,
  reference @SubSixthPowerSaving1Plus1.isPrime_iff,
  reference @SubSixthPowerSaving1Plus1.joint_gap,
  reference @SubSixthPowerSaving1Plus1.joint_threshold,
  reference @SubSixthPowerSaving1Plus1.localization_optimum,
  reference @SubSixthPowerSaving1Plus1.low_classical,
  reference @SubSixthPowerSaving1Plus1.low_gm_large,
  reference @SubSixthPowerSaving1Plus1.low_gm_small,
  reference @SubSixthPowerSaving1Plus1.mem_window,
  reference @SubSixthPowerSaving1Plus1.minor_approximation,
  reference @SubSixthPowerSaving1Plus1.missing_conductor_factor,
  reference @SubSixthPowerSaving1Plus1.missing_iff,
  reference @SubSixthPowerSaving1Plus1.missing_mass,
  reference @SubSixthPowerSaving1Plus1.multiple_count_exact,
  reference @SubSixthPowerSaving1Plus1.paid_losses,
  reference @SubSixthPowerSaving1Plus1.physical_charge,
  reference @SubSixthPowerSaving1Plus1.physical_grouping,
  reference @SubSixthPowerSaving1Plus1.physical_lengths,
  reference @SubSixthPowerSaving1Plus1.product_defect,
  reference @SubSixthPowerSaving1Plus1.progression_discard,
  reference @SubSixthPowerSaving1Plus1.quad_cover,
  reference @SubSixthPowerSaving1Plus1.quad_high,
  reference @SubSixthPowerSaving1Plus1.quad_pointwise,
  reference @SubSixthPowerSaving1Plus1.rate_le_target,
  reference @SubSixthPowerSaving1Plus1.rate_pos,
  reference @SubSixthPowerSaving1Plus1.scales,
  reference @SubSixthPowerSaving1Plus1.schedule_target,
  reference @SubSixthPowerSaving1Plus1.sharp_local_budget,
  reference @SubSixthPowerSaving1Plus1.short_range,
  reference @SubSixthPowerSaving1Plus1.short_slopes,
  reference @SubSixthPowerSaving1Plus1.signed_model_lower,
  reference @SubSixthPowerSaving1Plus1.small_mixed_lower,
  reference @SubSixthPowerSaving1Plus1.smooth_pair,
  reference @SubSixthPowerSaving1Plus1.smooth_pair_jutila,
  reference @SubSixthPowerSaving1Plus1.smooth_pointwise,
  reference @SubSixthPowerSaving1Plus1.tiled_count,
  reference @SubSixthPowerSaving1Plus1.tiny_group,
  reference @SubSixthPowerSaving1Plus1.total_congr,
  reference @SubSixthPowerSaving1Plus1.triple_cover,
  reference @SubSixthPowerSaving1Plus1.triple_high,
  reference @SubSixthPowerSaving1Plus1.triple_middle,
  reference @SubSixthPowerSaving1Plus1.two_prime_power_bound,
  reference @SubSixthPowerSaving1Plus1.two_prime_transfer,
  reference @SubSixthPowerSaving1Plus1.typeII,
  reference @SubSixthPowerSaving1Plus1.total_nil,
  reference @SubSixthPowerSaving1Plus1.total_cons,
  reference @SubSixthPowerSaving1Plus1.total_zero,
  reference @SubSixthPowerSaving1Plus1.old_long_with_this_minor,
  reference @SubSixthPowerSaving1Plus1.short_slope_switches,
  reference @SubSixthPowerSaving1Plus1.conductor_height_density,
  reference @SubSixthPowerSaving1Plus1.rationalFloor_spec,
  reference @SubSixthPowerSaving1Plus1.floorPower_unique,
  reference @SubSixthPowerSaving1Plus1.two_prime_floor_bound,
  reference @SubSixthPowerSaving1Plus1.field_power_transfer,
  reference @SubSixthPowerSaving1Plus1.zero_mixed_lower]

/-- info: 'SubSixthAudit.certificates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms certificates

#print axioms certificates

end SubSixthAudit
