import Sub325FactoredDualShort1Plus1

namespace AN4Audit
open Sub325FactoredDualShort1Plus1

example : (∃ p q, Nat.Prime p ∧ Nat.Prime q ∧ p+q=4) :=
  hasPair_iff.mp (by decide +kernel)
example : missing 9 = false ∧ exceptions 2 30 = 0 := by decide +kernel
example : rationalFloor 32 (2/5) = 4 := by decide +kernel
example : ¬ LongTests (List.replicate 5 (1/5)) [] (57/100) (1/8) :=
  no_four_way_cover (by decide +kernel) (by decide +kernel) (by decide +kernel)
example :
    1419*(133*135)=1432*(128*139)+1 ∧
    (2^35 / 2^14 : Rat)*(1419/(128*139)-1432/(133*135))=16384/2495745 ∧
    (16384/2495745 : Rat)<1/64 := by decide +kernel

private def reference {α : Sort u} (_ : α) : Unit := ()

/-- Each library theorem occurs as an argument. The transitive audit thus
includes the proofs of private lemmas used by the public declarations. -/
def publicProofs : List Unit := [
  reference @Sub325FactoredDualShort1Plus1.bin_pair_count,
  reference @Sub325FactoredDualShort1Plus1.block_transfer,
  reference @Sub325FactoredDualShort1Plus1.candidate_saving_range,
  reference @Sub325FactoredDualShort1Plus1.candidate_scales,
  reference @Sub325FactoredDualShort1Plus1.central_middle,
  reference @Sub325FactoredDualShort1Plus1.cgl_base_ratio,
  reference @Sub325FactoredDualShort1Plus1.classify_box,
  reference @Sub325FactoredDualShort1Plus1.closed_failure_point,
  reference @Sub325FactoredDualShort1Plus1.coherent_bin_charge,
  reference @Sub325FactoredDualShort1Plus1.coherent_charge,
  reference @Sub325FactoredDualShort1Plus1.complementary_reflection,
  reference @Sub325FactoredDualShort1Plus1.complete_triple_cover,
  reference @Sub325FactoredDualShort1Plus1.conditional_two_prime_floor_bound,
  reference @Sub325FactoredDualShort1Plus1.conditional_two_prime_power_bound,
  reference @Sub325FactoredDualShort1Plus1.conditional_two_prime_transfer,
  reference @Sub325FactoredDualShort1Plus1.count_charge,
  reference @Sub325FactoredDualShort1Plus1.covariance_diagonals,
  reference @Sub325FactoredDualShort1Plus1.covariance_terms,
  reference @Sub325FactoredDualShort1Plus1.critical_witness,
  reference @Sub325FactoredDualShort1Plus1.crossover_and_large_offset,
  reference @Sub325FactoredDualShort1Plus1.detector_constants,
  reference @Sub325FactoredDualShort1Plus1.diagonal,
  reference @Sub325FactoredDualShort1Plus1.distinct_reduced_spacing,
  reference @Sub325FactoredDualShort1Plus1.equality_witness,
  reference @Sub325FactoredDualShort1Plus1.exceptions_append,
  reference @Sub325FactoredDualShort1Plus1.exceptions_mono,
  reference @Sub325FactoredDualShort1Plus1.factored_exponents,
  reference @Sub325FactoredDualShort1Plus1.field_power_transfer,
  reference @Sub325FactoredDualShort1Plus1.fixed_split_obstruction,
  reference @Sub325FactoredDualShort1Plus1.floorPower_unique,
  reference @Sub325FactoredDualShort1Plus1.four_factor_pairs,
  reference @Sub325FactoredDualShort1Plus1.hasPair_iff,
  reference @Sub325FactoredDualShort1Plus1.high_derivative_budget,
  reference @Sub325FactoredDualShort1Plus1.isPrime_iff,
  reference @Sub325FactoredDualShort1Plus1.joint_necessary_boundary,
  reference @Sub325FactoredDualShort1Plus1.joint_scalar_threshold,
  reference @Sub325FactoredDualShort1Plus1.localization_optimum,
  reference @Sub325FactoredDualShort1Plus1.low_middle,
  reference @Sub325FactoredDualShort1Plus1.low_middle_max,
  reference @Sub325FactoredDualShort1Plus1.low_outer,
  reference @Sub325FactoredDualShort1Plus1.mem_window,
  reference @Sub325FactoredDualShort1Plus1.minor_approximation,
  reference @Sub325FactoredDualShort1Plus1.missing_iff,
  reference @Sub325FactoredDualShort1Plus1.missing_mass,
  reference @Sub325FactoredDualShort1Plus1.multiple_count_exact,
  reference @Sub325FactoredDualShort1Plus1.no_four_way_cover,
  reference @Sub325FactoredDualShort1Plus1.occupied_bin,
  reference @Sub325FactoredDualShort1Plus1.order_large,
  reference @Sub325FactoredDualShort1Plus1.order_seven_size_cover,
  reference @Sub325FactoredDualShort1Plus1.progression_discard,
  reference @Sub325FactoredDualShort1Plus1.quintuple_no_split,
  reference @Sub325FactoredDualShort1Plus1.quintuple_uncovered,
  reference @Sub325FactoredDualShort1Plus1.rate_le_target,
  reference @Sub325FactoredDualShort1Plus1.rate_pos,
  reference @Sub325FactoredDualShort1Plus1.ratio_spacing,
  reference @Sub325FactoredDualShort1Plus1.rationalFloor_spec,
  reference @Sub325FactoredDualShort1Plus1.reduced_ratio_square_budget,
  reference @Sub325FactoredDualShort1Plus1.schedule_target,
  reference @Sub325FactoredDualShort1Plus1.seventh_uncovered,
  reference @Sub325FactoredDualShort1Plus1.sharp_local_budget,
  reference @Sub325FactoredDualShort1Plus1.short_bulk_slopes,
  reference @Sub325FactoredDualShort1Plus1.smooth_pair,
  reference @Sub325FactoredDualShort1Plus1.smooth_pair_jutila,
  reference @Sub325FactoredDualShort1Plus1.split_feasibility,
  reference @Sub325FactoredDualShort1Plus1.stationary_charges,
  reference @Sub325FactoredDualShort1Plus1.stationary_remainder,
  reference @Sub325FactoredDualShort1Plus1.sublist_sum_mem,
  reference @Sub325FactoredDualShort1Plus1.tiled_count,
  reference @Sub325FactoredDualShort1Plus1.tiny_group,
  reference @Sub325FactoredDualShort1Plus1.total_congr,
  reference @Sub325FactoredDualShort1Plus1.total_cons,
  reference @Sub325FactoredDualShort1Plus1.total_nil,
  reference @Sub325FactoredDualShort1Plus1.total_zero,
  reference @Sub325FactoredDualShort1Plus1.triple_elimination,
  reference @Sub325FactoredDualShort1Plus1.triple_partition,
  reference @Sub325FactoredDualShort1Plus1.triple_strict,
  reference @Sub325FactoredDualShort1Plus1.typeII,
  reference @Sub325FactoredDualShort1Plus1.window_covariance_identity]

/-- info: 'AN4Audit.publicProofs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms publicProofs

#print axioms publicProofs

end AN4Audit
