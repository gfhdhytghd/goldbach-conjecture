import BilinearParityBreak1Plus1.Master

/-! Kernel dependencies of every public theorem in this library. -/
namespace BilinearParityBreak1Plus1

-- Basic
#print axioms sum_congr
#print axioms sum_mono
#print axioms sum_zero
#print axioms sum_add
#print axioms mul_sum
#print axioms sum_mul
#print axioms sum_swap

-- Geometry
#print axioms Geometry.mass_append
#print axioms Geometry.crossing
#print axioms Geometry.hits_of_crossing
#print axioms Geometry.anchored_half_gap
#print axioms Geometry.anchored_width_vanishes
#print axioms Geometry.arity_bound

-- Simplex
#print axioms Simplex.cycle_cancels
#print axioms Simplex.marked_cycle_cancels
#print axioms Simplex.four_rough_impossible
#print axioms Simplex.no_two_next_to_giant
#print axioms Simplex.triple_density
#print axioms Simplex.triple_dual
#print axioms Simplex.singleton_price_legal
#print axioms Simplex.corrected_prime_zero

-- WindowPhase and CycleBounds
#print axioms WindowPhase.lattice_hit
#print axioms WindowPhase.optimal_half
#print axioms WindowPhase.optimal_four_sevenths
#print axioms WindowPhase.optimal_three_fifths
#print axioms WindowPhase.optimal_two_thirds
#print axioms WindowPhase.optimal_three_quarters
#print axioms WindowPhase.optimal_four_fifths
#print axioms WindowPhase.optimal_nine_tenths
#print axioms CycleBounds.all_levels
#print axioms CycleBounds.Triple.log_certificates
#print axioms CycleBounds.Triple.uniform_margin

-- FactorLP
#print axioms window_iff
#print axioms FiniteLP.transpose
#print axioms FiniteLP.dualIdentity
#print axioms FiniteLP.weakDuality
#print axioms FiniteLP.positive_iff_of_minimum
#print axioms FiniteLP.certifiedMinimum
#print axioms patterns_mono
#print axioms window_mono
#print axioms grid_primal_restrict
#print axioms grid_positive_mono
#print axioms residual_eq
#print axioms minimum_of_slackness

-- Joint
#print axioms FiniteLP.form_transpose
#print axioms FiniteLP.form_tensor
#print axioms FiniteLP.sum_sub'
#print axioms FiniteLP.form_sub
#print axioms FiniteLP.form_nonneg
#print axioms FiniteLP.surplus_identity
#print axioms FiniteLP.joint_lower
#print axioms FiniteLP.kernel_scale
#print axioms FiniteLP.joint_row_primal
#print axioms FiniteLP.joint_lower_of_one_dimensional
#print axioms FiniteLP.joint_witness
#print axioms grid_joint_positive_mono

-- Certificates
#print axioms Certificates.minimum5_3
#print axioms Certificates.minimum6_3
#print axioms Certificates.minimum5_5
#print axioms Certificates.minimum6_5
#print axioms Certificates.four_sevenths_shifted_zero
#print axioms Certificates.two_thirds_shifted_positive
#print axioms Certificates.four_sevenths_anchored_positive
#print axioms Certificates.two_thirds_anchored_positive
#print axioms Certificates.joint_minimum

-- GridPhase
#print axioms GridPhase.minimum5_1
#print axioms GridPhase.minimum5_2
#print axioms GridPhase.minimum5_4
#print axioms GridPhase.minimum6_1
#print axioms GridPhase.empty8_zero
#print axioms GridPhase.empty9_one
#print axioms GridPhase.joint5_1_positive
#print axioms GridPhase.empty8_joint_zero
#print axioms GridPhase.positive_iff
#print axioms GridPhase.joint_positive_iff
#print axioms GridPhase.shape_phase

-- Arithmetic
#print axioms prime_iff_divisors
#print axioms arithmetic_lower_bound
#print axioms typeI_plus_narrow_typeII_implies_1plus1_goldbach
#print axioms Example32.pointwise
#print axioms Example32.discrepancies
#print axioms Example32.admissible
#print axioms Example32.budgets
#print axioms Example32.goldbach

-- Master
#print axioms threshold_equivalence_iff
#print axioms joint_separation
#print axioms strong_goldbach_of_certificates

end BilinearParityBreak1Plus1
