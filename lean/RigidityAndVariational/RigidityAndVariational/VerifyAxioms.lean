import RigidityAndVariational.SelbergRigidity
import RigidityAndVariational.RitzOrderedField
import RigidityAndVariational.AntipodalObstruction

/-! Transitive kernel axiom audit of all public theorems in the package. -/

-- FiniteSum
#print axioms TrackL.sum_congr
#print axioms TrackL.sum_zero
#print axioms TrackL.sum_add
#print axioms TrackL.sum_sub
#print axioms TrackL.sum_scale
#print axioms TrackL.sum_scale_right
#print axioms TrackL.sum_swap
#print axioms TrackL.sum_single
#print axioms TrackL.sum_extend
#print axioms TrackL.sum_nonneg
#print axioms TrackL.sum_mono
#print axioms TrackL.square_nonneg

-- Dirichlet
#print axioms TrackL.Dirichlet.divisor_congr
#print axioms TrackL.Dirichlet.conv_comm
#print axioms TrackL.Dirichlet.conv_congr
#print axioms TrackL.Dirichlet.unit_conv
#print axioms TrackL.Dirichlet.conv_add
#print axioms TrackL.Dirichlet.conv_left_comm
#print axioms TrackL.Dirichlet.conv_assoc

-- PrimePowers
#print axioms TrackL.Selberg.Prime.divisors
#print axioms TrackL.Selberg.Prime.coprime
#print axioms TrackL.Selberg.exists_prime_factor
#print axioms TrackL.Selberg.prime_induction
#print axioms TrackL.Selberg.power_bounds
#print axioms TrackL.Selberg.vonMangoldt_one
#print axioms TrackL.Selberg.factorWeight_one
#print axioms TrackL.Selberg.vonMangoldt_off_powers
#print axioms TrackL.Selberg.vonMangoldt_prime_power
#print axioms TrackL.Selberg.factorWeight_prime_mul
#print axioms TrackL.Selberg.factorWeight_mul
#print axioms TrackL.Selberg.divisor_vonMangoldt

-- SelbergRigidity
#print axioms TrackL.Selberg.moebius_mul_one
#print axioms TrackL.Selberg.moebius_mul_one_cast
#print axioms TrackL.Selberg.vonMangoldt_mul_one
#print axioms TrackL.Selberg.selberg_symmetry_identity
#print axioms TrackL.Selberg.selberg_uniqueness
#print axioms TrackL.Selberg.selberg_uniqueness_nat
#print axioms TrackL.Selberg.doubled_semiprime_residual
#print axioms TrackL.Selberg.omega_selberg_symmetry
#print axioms TrackL.Selberg.zero_index_counterexample

-- FiberSquares
#print axioms TrackL.Maynard.marginal_at
#print axioms TrackL.Maynard.J_as_fiber_squares
#print axioms TrackL.Maynard.fiberSquares_nonneg
#print axioms TrackL.Maynard.fiber_square_identity
#print axioms TrackL.Maynard.fiber_square_positivity
#print axioms TrackL.Maynard.fiber_energy_bound
#print axioms TrackL.Maynard.maynard_tao_ceiling
#print axioms TrackL.Maynard.maynard_tao_ceiling_all
#print axioms TrackL.Maynard.sizedAxis_unit
#print axioms TrackL.Maynard.two_dimensional_ceiling
#print axioms TrackL.Maynard.typeII_schur_gap

-- QuadraticForms
#print axioms TrackL.Ritz.form_congr
#print axioms TrackL.Ritz.form_add
#print axioms TrackL.Ritz.form_scale
#print axioms TrackL.Ritz.gram_form
#print axioms TrackL.Ritz.form_sub
#print axioms TrackL.Ritz.lin_comp
#print axioms TrackL.Ritz.sum_head
#print axioms TrackL.Ritz.component_le_sum
#print axioms TrackL.Ritz.rat_sq_nonneg
#print axioms TrackL.Ritz.bidiagonal_squares

-- RitzCheck
#print axioms TrackL.Ritz.monomial_basis_complete
#print axioms TrackL.Ritz.of_allBelow
#print axioms TrackL.Ritz.moment_certificate

-- RitzGram
#print axioms TrackL.Ritz.weightedDot_spec
#print axioms TrackL.Ritz.tail_val
#print axioms TrackL.Ritz.exact_entries
#print axioms TrackL.Ritz.mass_gram
#print axioms TrackL.Ritz.energy_gram

-- RitzBasisChecks
#print axioms TrackL.Ritz.basis_inverse_certificate
#print axioms TrackL.Ritz.exchange_sectors

-- RitzBasis
#print axioms TrackL.Ritz.inverse_entries
#print axioms TrackL.Ritz.reconstruct
#print axioms TrackL.Ritz.analyze_synth

-- RitzLDLChecks
#print axioms TrackL.Ritz.diagonal_certificate
#print axioms TrackL.Ritz.off_diagonal_certificate
#print axioms TrackL.Ritz.sector_boundary
#print axioms TrackL.Ritz.strict_margin
#print axioms TrackL.Ritz.test_coordinates
#print axioms TrackL.Ritz.test_integer_certificate
#print axioms TrackL.Ritz.test_forms

-- MaynardTaoCeiling
#print axioms TrackL.Ritz.mass_positive
#print axioms TrackL.Ritz.two_exchange_blocks
#print axioms TrackL.Ritz.ldl_congruence
#print axioms TrackL.Ritz.uniform_gap
#print axioms TrackL.Ritz.ritz_quotient_upper
#print axioms TrackL.Ritz.lower_test_vector
#print axioms TrackL.Ritz.lambda12_is_supremum
#print axioms TrackL.Ritz.degree12_rational_bracket

-- RitzOrderedField
#print axioms TrackL.Ritz.degree12_ordered_field_bracket

-- AntipodalObstruction
#print axioms TrackL.Antipodal.cubeMean_const
#print axioms TrackL.Antipodal.cubeMean_coordinate
#print axioms TrackL.Antipodal.singleton_unchanged
#print axioms TrackL.Antipodal.midpoint_zero
#print axioms TrackL.Antipodal.antipodal_pair_zero
#print axioms TrackL.Antipodal.antipodal_convolution_zero
#print axioms TrackL.Antipodal.antipodal_pointwise_mean
#print axioms TrackL.CrossTerm.three_lengths
#print axioms TrackL.CrossTerm.hilbert_cross_term
#print axioms TrackL.CrossTerm.dot_cross_expansion
#print axioms TrackL.CrossTerm.dot_cauchy
#print axioms TrackL.CrossTerm.inner_product_cross_term
#print axioms TrackL.CrossTerm.opposite_ray_equality
#print axioms TrackL.CrossTerm.negative_multiple_sharp
