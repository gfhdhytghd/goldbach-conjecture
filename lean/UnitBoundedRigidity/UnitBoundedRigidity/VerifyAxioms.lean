import UnitBoundedRigidity.CorrelatedTwoSieve
import UnitBoundedRigidity.UnitBoundedGoldbach

/-! Transitive kernel dependencies of all explicitly declared public theorems. -/

-- Basic
#print axioms UnitBoundedRigidity.square_nonneg
#print axioms UnitBoundedRigidity.abs_le_iff
#print axioms UnitBoundedRigidity.Site.h_pos
#print axioms UnitBoundedRigidity.Site.h_relation
#print axioms UnitBoundedRigidity.Mask.value_empty
#print axioms UnitBoundedRigidity.Mask.g_empty
#print axioms UnitBoundedRigidity.Mask.h_empty
#print axioms UnitBoundedRigidity.Mask.mu_empty
#print axioms UnitBoundedRigidity.Mask.g_pos
#print axioms UnitBoundedRigidity.Mask.h_pos
#print axioms UnitBoundedRigidity.Mask.mu_sign
#print axioms UnitBoundedRigidity.Mask.value_join_ge
#print axioms UnitBoundedRigidity.Mask.join_comm
#print axioms UnitBoundedRigidity.Mask.total_congr
#print axioms UnitBoundedRigidity.Mask.total_add
#print axioms UnitBoundedRigidity.Mask.total_scale
#print axioms UnitBoundedRigidity.Mask.total_zero
#print axioms UnitBoundedRigidity.Mask.total_swap
#print axioms UnitBoundedRigidity.Mask.total_mono
#print axioms UnitBoundedRigidity.Mask.total_nonneg
#print axioms UnitBoundedRigidity.Mask.term_le_total
#print axioms UnitBoundedRigidity.Mask.subSum_empty
#print axioms UnitBoundedRigidity.Mask.above_empty
#print axioms UnitBoundedRigidity.Mask.subSum_scale
#print axioms UnitBoundedRigidity.Mask.above_scale
#print axioms UnitBoundedRigidity.Mask.above_add
#print axioms UnitBoundedRigidity.Mask.above_inc
#print axioms UnitBoundedRigidity.Mask.subSum_inc
#print axioms UnitBoundedRigidity.Mask.inc_meet
#print axioms UnitBoundedRigidity.Mask.inc_value_le
#print axioms UnitBoundedRigidity.Mask.above_supported
#print axioms UnitBoundedRigidity.Mask.signed_inversion
#print axioms UnitBoundedRigidity.Mask.independentMass_nonneg
#print axioms UnitBoundedRigidity.Mask.independentMass_total
#print axioms UnitBoundedRigidity.Mask.total_mul_right

-- Squarefree
#print axioms UnitBoundedRigidity.value_pos
#print axioms UnitBoundedRigidity.value_dvd_product
#print axioms UnitBoundedRigidity.Prime.coprime_of_not_dvd
#print axioms UnitBoundedRigidity.prime_coprime_product
#print axioms UnitBoundedRigidity.flags_of_value
#print axioms UnitBoundedRigidity.value_of_flags
#print axioms UnitBoundedRigidity.divisor_bijection
#print axioms UnitBoundedRigidity.value_meet
#print axioms UnitBoundedRigidity.value_join
#print axioms UnitBoundedRigidity.incidence_flags

-- SelbergLambda2
#print axioms UnitBoundedRigidity.mobius_inversion_g_h
#print axioms UnitBoundedRigidity.selberg_quadratic_diagonalization
#print axioms UnitBoundedRigidity.normalizer_pos
#print axioms UnitBoundedRigidity.optimal_normalized
#print axioms UnitBoundedRigidity.optimal_supported
#print axioms UnitBoundedRigidity.optimal_coordinates
#print axioms UnitBoundedRigidity.selberg_constrained_minimum
#print axioms UnitBoundedRigidity.selberg_weight_formula
#print axioms UnitBoundedRigidity.selberg_weights_le_one
#print axioms UnitBoundedRigidity.selberg_pointwise_sieve_bound
#print axioms UnitBoundedRigidity.selberg_independent_mean
#print axioms UnitBoundedRigidity.optimal_independent_mean
#print axioms UnitBoundedRigidity.selberg_weight_formula_arithmetic
#print axioms UnitBoundedRigidity.integerSieve_eq_flagSieve
#print axioms UnitBoundedRigidity.selberg_sieve_on_large_prime

-- CorrelatedTwoSieve
#print axioms UnitBoundedRigidity.TwoFlag.local_conditioning
#print axioms UnitBoundedRigidity.TwoFlag.local_atom
#print axioms UnitBoundedRigidity.TwoFlag.finite_prime_conditioning
#print axioms UnitBoundedRigidity.TwoFlag.residueMass_total
#print axioms UnitBoundedRigidity.TwoFlag.finite_conditioned_expectation
#print axioms UnitBoundedRigidity.TwoFlag.correlated_two_sieve_bound
#print axioms UnitBoundedRigidity.TwoFlag.correlated_optimal_sieves

-- Interval
#print axioms UnitBoundedRigidity.InInterval.reflect
#print axioms UnitBoundedRigidity.interval_congr
#print axioms UnitBoundedRigidity.interval_reflect
#print axioms UnitBoundedRigidity.interval_add
#print axioms UnitBoundedRigidity.interval_sub
#print axioms UnitBoundedRigidity.interval_scale
#print axioms UnitBoundedRigidity.interval_mono
#print axioms UnitBoundedRigidity.interval_nonneg
#print axioms UnitBoundedRigidity.interval_single
#print axioms UnitBoundedRigidity.small_interval_cap

-- UnitBoundedGoldbach
#print axioms UnitBoundedRigidity.representation_difference
#print axioms UnitBoundedRigidity.endpoint_l1_rigidity
#print axioms UnitBoundedRigidity.principal_char_composite_divisibility
#print axioms UnitBoundedRigidity.unit_bounded_goldbach_loss_bound
#print axioms UnitBoundedRigidity.principal_weighted_composites
#print axioms UnitBoundedRigidity.goldbach_with_principal_test
#print axioms UnitBoundedRigidity.optimal_sieve_goldbach_preservation
