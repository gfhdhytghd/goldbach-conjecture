import Sub7120ShortGoldbach1Plus1

/- The inventory is selected by defining module, including generated private names.
The external inventory pass uses the pinned compiler's environment. Each entry below
occurs in the expression whose transitive dependencies the guarded command checks. -/
namespace TrackAudit
set_option maxRecDepth 8192
private def reference {α : Sort u} (_ : α) : Unit := ()

open Lean in
macro "trackRefs" nameRoot:str names:str : term => do
  let mut entries := #[]
  for tagged in names.getString.splitOn " " do
    let mono := !tagged.endsWith "*"
    let suffix := if mono then tagged else (tagged.dropEnd 1).toString
    let mut name := Name.anonymous
    for part in (nameRoot.getString ++ suffix).splitOn "." do
      name := if let some i := part.toNat? then name.num i else name.str part
    let decl := mkIdent name
    let e ← if mono then `(reference @$decl) else `(reference @$decl.{0})
    entries := entries.push e
  `([$entries,*])

noncomputable def inventory : List (List Unit) := [
  trackRefs "Lean.Grind.OrderedRing." "congr_simp*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature." "Point Triangle aMin area bMin cell_enclosure certificate certified",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature." "child_areas children cost cover cover_at_depth denom densityFloor densityFloor_exact",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature." "enclosed_at inside inside_root instDecidableEqTriangle leaves mid product_enclosure root",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.Triangle." "_sizeOf_1 _sizeOf_inst a b c casesOn* ctorIdx mk",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.Triangle." "noConfusion* noConfusionType* rec* recOn*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.Triangle.mk." "_flat_ctor inj injEq noConfusion* sizeOf_spec",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.aMin." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.area." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.bMin." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.cell_enclosure." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.certificate." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.child_areas." "_proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.children." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.cover." "_proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.densityFloor_exact." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.enclosed_at." "_proof_1_1 _proof_1_2 _proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.inside_root." "_proof_1_2 _proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.instDecidableEqTriangle." "decEq",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.instDecidableEqTriangle.decEq." "_proof_1 _proof_2 _proof_3 _proof_4 match_1*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.leaves." "_f _sunfold eq_1 eq_2 match_1*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.mid." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.product_enclosure." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5",
  trackRefs "Sub7120ShortGoldbach1Plus1.Cubature.root." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local." "FourierSpace LocalPair PositiveIntegral coefficientEnergy complex_bessel finite_bessel finite_parseval imCoeff",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local." "integral_product_cap localized_asymmetric_bound localized_two_term_bessel_parseval outlier_charge outliers reCoeff synthesis total",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local." "total_le total_split",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.FourierSpace." "V _sizeOf_1 _sizeOf_inst basis casesOn* ctorIdx inner mk",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.FourierSpace." "noConfusion* noConfusionType* nonneg orthonormal rec* recOn* scale scale_left",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.FourierSpace." "sub sub_left symmetric",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.FourierSpace.mk." "_flat_ctor inj injEq noConfusion* sizeOf_spec",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.LocalPair." "T _sizeOf_1 _sizeOf_inst cap casesOn* compatible ctorIdx distinct",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.LocalPair." "energy_le fourier integ kernel kernelPos localNorm localPos localShort",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.LocalPair." "long longAbs longMass longNorm longOK longPos mk multiplier",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.LocalPair." "near nearOK noConfusion* noConfusionType* rec* recOn* restrictLong short",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.LocalPair." "shortAbs shortGlobal shortNorm shortOK shortPos subset support weight",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.LocalPair.mk." "_flat_ctor inj injEq noConfusion* sizeOf_spec",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.PositiveIntegral." "_sizeOf_1 _sizeOf_inst add casesOn* ctorIdx mk monotone noConfusion*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.PositiveIntegral." "noConfusionType* rec* recOn* smul sum valid valid_mul valid_plus",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.PositiveIntegral." "valid_scale valid_sq",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.PositiveIntegral.mk." "_flat_ctor inj injEq noConfusion* sizeOf_spec",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.complex_bessel." "_proof_1_5 _proof_1_6",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.finite_bessel." "_proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.finite_parseval." "_proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.imCoeff." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.integral_product_cap." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.localized_asymmetric_bound." "_proof_1_1 _proof_1_2 _proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.localized_two_term_bessel_parseval." "_proof_1_1 _proof_1_2 _proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.outlier_charge." "_proof_1_10 _proof_1_11 _proof_1_12 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7 _proof_1_8",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.outlier_charge." "_proof_1_9",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.outliers." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.reCoeff." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.synthesis." "_f _sunfold eq_1 eq_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.total." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.total_le." "_proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Local.total_split." "_proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1." "Prime Rough binary_prime_multiplicity buchstab evenTargets exists_prime_divisor finite_moment_bound genuineWeight",
  trackRefs "Sub7120ShortGoldbach1Plus1." "instDecidablePrime instDecidableRough mem_primeSummands moment normalization_margin normalizedWeight normalizedWeight_mass normalizedWeight_minorant",
  trackRefs "Sub7120ShortGoldbach1Plus1." "normalized_mean positive_proportion primeIndicator primeSum primeSum_le primeSum_sub primeSummands primeSummands_nodup",
  trackRefs "Sub7120ShortGoldbach1Plus1." "prime_iff_rough_below_square rawTotal rich scale scaledWeight scaled_minorant scaled_support sift",
  trackRefs "Sub7120ShortGoldbach1Plus1." "sites truncated truncated_le_prime truncated_rough_support twoStep twoStep_identity twoStep_minorant",
  trackRefs "Sub7120ShortGoldbach1Plus1.Prime." "divisors",
  trackRefs "Sub7120ShortGoldbach1Plus1.Prime.divisors." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions." "balanced_obstruction conductor_height density_log_budget guth_maynard_box one_eleventh one_tenth powerTests threshold_products",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions." "two_twentyfirsts",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.balanced_obstruction." "_proof_1_1 _proof_1_2 _proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.conductor_height." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.density_log_budget." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.guth_maynard_box." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.one_eleventh." "_proof_1_1 _proof_1_10 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.one_eleventh." "_proof_1_8 _proof_1_9",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.one_tenth." "_proof_1_1 _proof_1_10 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.one_tenth." "_proof_1_8 _proof_1_9",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.threshold_products." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.two_twentyfirsts." "_proof_1_1 _proof_1_10 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7",
  trackRefs "Sub7120ShortGoldbach1Plus1.Regions.two_twentyfirsts." "_proof_1_8 _proof_1_9",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "Factors Family Sandwich Single affine_permutation bucket bucket_nonnegative class_filter",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "coefficient condition_identity conditioned divides_product divisor_identity divisors envelope even_density_nat",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "even_normalization even_pow finiteDecidable good goodCount good_count incomplete_period ker",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "ker_append ker_cons ker_eq_mod ker_nil kernel_mass kp kp_mass kp_zero",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "le_mag localCount mag mag_markov mag_mul mag_nonneg mag_sum momentBudget",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "moment_bound momentsDecidable neg_le_mag normalizer normalizer_phi phi phi_positive pow_mono",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "pow_pos_or_zero power_expansion progression_markov progression_transfer rect_period row rowCap rowPeriod",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "rowProd rowProd_append row_envelope sadd samples sandwich_row_bounds sappend scongr",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "scons sconst sfilter sflat singleton_complete singleton_period sle smap",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "smul snil snonneg sperm spoint sswap stable_mod star",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel." "starRow sumOn survives szero transferDecidable tuple_members tuples unitAt",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.Family." "casesOn* coprime distinct large mk positive rec* recOn*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.Family." "squarefree",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.Family.mk." "_flat_ctor",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.Sandwich." "casesOn* lower mk norm_nonnegative normalization positive rec* recOn*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.Sandwich." "upper",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.Sandwich.mk." "_flat_ctor",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.affine_permutation." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.class_filter." "_simp_1_2* _simp_1_3 _simp_1_4*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.coefficient." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.condition_identity." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.conditioned." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.divisor_identity." "_proof_1_5 _proof_1_6 _proof_1_7 _proof_1_8",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.divisors." "_f _sunfold eq_1 eq_2 match_1*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.envelope." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.even_density_nat." "_proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.even_normalization." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.even_pow." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.good." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.goodCount." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.good_count." "_proof_1_5 _proof_1_6 _proof_1_7 _simp_1_3*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.incomplete_period." "_proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.ker." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.ker_append." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.kernel_mass." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.kp." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.kp_mass." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7 _proof_1_8",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.kp_mass." "_proof_1_9",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.kp_zero." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_7 _proof_1_8 _proof_1_9 _simp_1_6*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.le_mag." "_proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.localCount." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.mag." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.mag_mul." "_proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7 _proof_1_8 _proof_1_9",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.mag_nonneg." "_proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.mag_sum." "_proof_1_3 _proof_1_4 _proof_1_5",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.moment_bound." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.neg_le_mag." "_proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.normalizer." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.normalizer_phi." "_proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.phi." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.phi_positive." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.pow_pos_or_zero." "_proof_1_2 _proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.power_expansion." "_proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.progression_transfer." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.rect_period." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.row." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.rowPeriod." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.rowProd." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.rowProd_append." "_proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sadd." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.samples." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sandwich_row_bounds." "_proof_1_1 _proof_1_2 _proof_1_6",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sappend." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sconst." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sfilter." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.singleton_complete." "_proof_1_1 _proof_1_2 _proof_1_4 _proof_1_6 _proof_1_8 _proof_1_9 _simp_1_3*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.singleton_period." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sle." "_proof_1_2 _proof_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.smul." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sperm." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.spoint." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.sumOn." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.survives." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.szero." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.tuples." "_f _sunfold eq_1 eq_2 match_1*",
  trackRefs "Sub7120ShortGoldbach1Plus1.Wheel.unitAt." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.buchstab." "_proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6",
  trackRefs "Sub7120ShortGoldbach1Plus1.finite_moment_bound." "_proof_1_3 _proof_1_4 _proof_1_5",
  trackRefs "Sub7120ShortGoldbach1Plus1.genuineWeight." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.instDecidablePrime." "_proof_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.instDecidableRough." "_proof_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.mem_primeSummands." "_proof_1_10 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7 _proof_1_8 _proof_1_9 _simp_1_2*",
  trackRefs "Sub7120ShortGoldbach1Plus1.mem_primeSummands." "_simp_1_3",
  trackRefs "Sub7120ShortGoldbach1Plus1.moment." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.normalization_margin." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.normalizedWeight." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.normalizedWeight_mass." "_proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.normalized_mean." "_proof_1_1 _proof_1_2",
  trackRefs "Sub7120ShortGoldbach1Plus1.positive_proportion." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.primeIndicator." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.primeSum." "_f _sunfold eq_1 eq_2 match_1*",
  trackRefs "Sub7120ShortGoldbach1Plus1.primeSum_le." "_proof_1_1 _proof_1_4 _proof_1_5 _proof_1_6",
  trackRefs "Sub7120ShortGoldbach1Plus1.primeSum_sub." "_proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.primeSummands." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.prime_iff_rough_below_square." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.rich." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.scaledWeight." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.scaled_minorant." "_proof_1_3 _proof_1_4",
  trackRefs "Sub7120ShortGoldbach1Plus1.sift." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.truncated." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.truncated_le_prime." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_6",
  trackRefs "Sub7120ShortGoldbach1Plus1.truncated_rough_support." "_proof_1_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.twoStep." "eq_1",
  trackRefs "Sub7120ShortGoldbach1Plus1.twoStep_identity." "_proof_1_2",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1." "lower_of_rough primeSum_empty primeSum_vanish prime_dvd_product rough_div_self rough_factor rough_next rough_of_prime",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1." "sift_step split_composite",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1.lower_of_rough." "_proof_1_1 _proof_1_2",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1.primeSum_empty." "_proof_1_3 _proof_1_4",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1.rough_div_self." "_proof_1_1 _proof_1_2",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1.rough_next." "_proof_1_3 _proof_1_4 _proof_1_5 match_1_1",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1.rough_of_prime." "_proof_1_1 _proof_1_2",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1.sift_step." "_simp_1_2",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Buchstab.0.Sub7120ShortGoldbach1Plus1.split_composite." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Cubature.0.Sub7120ShortGoldbach1Plus1.Cubature." "convex_lower",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Cubature.0.Sub7120ShortGoldbach1Plus1.Cubature.convex_lower." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4 _proof_1_5",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Local.Energy.0.Sub7120ShortGoldbach1Plus1.Local." "mem_modes modes modes_nodup synthesis_orthogonal",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Local.Energy.0.Sub7120ShortGoldbach1Plus1.Local.mem_modes." "_simp_1_3*",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Local.Energy.0.Sub7120ShortGoldbach1Plus1.Local.modes." "_f _sunfold eq_1 eq_2 match_1*",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Local.Energy.0.Sub7120ShortGoldbach1Plus1.Local.modes_nodup." "_proof_1_6 _proof_1_7 _simp_1_3* _simp_1_4* _simp_1_5",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Local.Energy.0.Sub7120ShortGoldbach1Plus1.Local.synthesis_orthogonal." "_proof_1_3 _proof_1_4",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Multiplicity.0.Sub7120ShortGoldbach1Plus1." "double_product",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Multiplicity.0.Sub7120ShortGoldbach1Plus1.double_product." "_proof_1_1 _proof_1_2",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Regions.0.Sub7120ShortGoldbach1Plus1.Regions." "large_power",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Regions.0.Sub7120ShortGoldbach1Plus1.Regions.large_power." "_proof_1_1 _proof_1_2 _proof_1_3",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.LocalDensity.0.Sub7120ShortGoldbach1Plus1.Wheel." "goodInd ind_sum local_sum telescope_odd",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.LocalDensity.0.Sub7120ShortGoldbach1Plus1.Wheel.goodInd." "eq_1",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.LocalDensity.0.Sub7120ShortGoldbach1Plus1.Wheel.ind_sum." "_proof_1_1",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.LocalDensity.0.Sub7120ShortGoldbach1Plus1.Wheel.local_sum." "_proof_1_1 _proof_1_10 _proof_1_11 _proof_1_12 _proof_1_13 _proof_1_14 _proof_1_15 _proof_1_16",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.LocalDensity.0.Sub7120ShortGoldbach1Plus1.Wheel.local_sum." "_proof_1_17 _proof_1_18 _proof_1_19 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7 _proof_1_8",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.LocalDensity.0.Sub7120ShortGoldbach1Plus1.Wheel.telescope_odd." "_proof_1_3 _proof_1_4 _proof_1_5 _proof_1_6 _proof_1_7 _proof_1_8 _proof_1_9",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.Periods.0.Sub7120ShortGoldbach1Plus1.Wheel." "affine_inj_le",
  trackRefs "_private.Sub7120ShortGoldbach1Plus1.Wheel.Periods.0.Sub7120ShortGoldbach1Plus1.Wheel.affine_inj_le." "_proof_1_1 _proof_1_2 _proof_1_3 _proof_1_4"]

example : inventory.flatten.length = 718 := rfl

/-- info: 'TrackAudit.inventory' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms inventory

open Lean in
macro "diagnoseDecl" s:str : command => do
  let mut nm := Name.anonymous
  for piece in s.getString.splitOn "." do
    nm := if let some n := piece.toNat? then nm.num n else nm.str piece
  `(#print axioms $(mkIdent nm))

/-- info: 'Sub7120ShortGoldbach1Plus1.Cubature.leaves._unsafe_rec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
diagnoseDecl "Sub7120ShortGoldbach1Plus1.Cubature.leaves._unsafe_rec"
/-- info: 'Sub7120ShortGoldbach1Plus1.Local.synthesis._unsafe_rec' does not depend on any axioms -/
#guard_msgs in
diagnoseDecl "Sub7120ShortGoldbach1Plus1.Local.synthesis._unsafe_rec"
/-- info: 'Sub7120ShortGoldbach1Plus1.Wheel.divisors._unsafe_rec' does not depend on any axioms -/
#guard_msgs in
diagnoseDecl "Sub7120ShortGoldbach1Plus1.Wheel.divisors._unsafe_rec"
/-- info: 'Sub7120ShortGoldbach1Plus1.Wheel.tuples._unsafe_rec' does not depend on any axioms -/
#guard_msgs in
diagnoseDecl "Sub7120ShortGoldbach1Plus1.Wheel.tuples._unsafe_rec"
/-- info: 'Sub7120ShortGoldbach1Plus1.primeSum._unsafe_rec' depends on axioms: [propext] -/
#guard_msgs in
diagnoseDecl "Sub7120ShortGoldbach1Plus1.primeSum._unsafe_rec"
/-- info: '_private.Sub7120ShortGoldbach1Plus1.Local.Energy.0.Sub7120ShortGoldbach1Plus1.Local.modes._unsafe_rec' does not depend on any axioms -/
#guard_msgs in
diagnoseDecl "_private.Sub7120ShortGoldbach1Plus1.Local.Energy.0.Sub7120ShortGoldbach1Plus1.Local.modes._unsafe_rec"

end TrackAudit
