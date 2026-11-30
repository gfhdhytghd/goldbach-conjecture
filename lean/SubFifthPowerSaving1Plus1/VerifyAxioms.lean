import SubFifthPowerSaving1Plus1

/- This audit uses the built-in dependency printer and the macro facilities of Init.
The manifest of constants below includes auxiliary definitions, the structure's
generated API and the private declarations. The macro discovers public proof terms of
the pinned compiler with hasDecl. Private auxiliaries use their full names. -/
namespace SubFifthAudit

set_option maxRecDepth 8192

private def reference {α : Sort u} (_ : α) : Unit := ()

open Lean in
macro "auditNames" nameRoot:str names:str : term => do
  let mut terms := #[]
  for raw in names.getString.splitOn " " do
    let oneLevel := raw.endsWith "*"
    let short := if oneLevel then (raw.dropEnd 1).toString else raw
    let mut nm := Name.anonymous
    for part in (nameRoot.getString ++ short).splitOn "." do
      nm := if let some v := part.toNat? then nm.num v else nm.str part
    let entry ← if oneLevel then `(reference @$(mkIdent nm).{0}) else `(reference @$(mkIdent nm))
    terms := terms.push entry
    for i in [1:17] do
      let aux := nm.str ("_proof_1_" ++ toString i)
      if ← Macro.hasDecl aux then
        terms := terms.push (← `(reference @$(mkIdent aux)))
  `([$terms,*])

-- A star selects universe zero explicitly for a universe-polymorphic constant.
def declarations : List (List Unit) := [
  auditNames "_private.SubFifthPowerSaving1Plus1.Envelope.0.SubFifthPowerSaving1Plus1." "clear_den endpoint_of_sign",
  auditNames "_private.SubFifthPowerSaving1Plus1.MinorArcs.0.SubFifthPowerSaving1Plus1." "filter_sum sum_floor",
  auditNames "Lean.Grind.OrderedRing." "congr_simp*",
  auditNames "SubFifthPowerSaving1Plus1." "annular_schedule ArcBlock balanced_obstruction benchmarks block_range block_transfer",
  auditNames "SubFifthPowerSaving1Plus1." "blockExponent boundary classify_box conductor_ratio count_charge critical_line d3_budget",
  auditNames "SubFifthPowerSaving1Plus1." "d4_budget decomposition_ranges density_at_half detector_margins diagonal difference_identity",
  auditNames "SubFifthPowerSaving1Plus1." "dual_length exceptions exceptions_append exceptions_mono exceptions.eq_1 field_maximum",
  auditNames "SubFifthPowerSaving1Plus1." "field_outer field_rectangle floorPower geometry Goldbach hasPair hasPair_iff",
  auditNames "SubFifthPowerSaving1Plus1." "hasPair_iff._simp_1_2* hasPair_iff._simp_1_3 hasPair_iff._simp_1_4 hasPair.eq_1 high_endpoint",
  auditNames "SubFifthPowerSaving1Plus1." "interior_maximum isPrime isPrime_iff isPrime_iff._simp_1_2* isPrime_iff._simp_1_3 isPrime.eq_1",
  auditNames "SubFifthPowerSaving1Plus1." "joint_gap localization_optimum long_middle_strips low_endpoint mem_window mem_window._simp_1_2",
  auditNames "SubFifthPowerSaving1Plus1." "minor_approximation missing missing_conductor_factor missing_iff missing_iff._simp_1_2",
  auditNames "SubFifthPowerSaving1Plus1." "missing_iff._simp_1_3 missing_mass missing.eq_1 montgomery multiple_count_exact multipleCount",
  auditNames "SubFifthPowerSaving1Plus1." "multipleCount.eq_1 near_one_strip normalized_range outer_margin peripheral Prime primeMass",
  auditNames "SubFifthPowerSaving1Plus1." "product_defect progression_discard rate rate_pos rectangle replacement_slopes",
  auditNames "SubFifthPowerSaving1Plus1." "sharp_balanced_budget sharp_local_budget short_budget short_strips shortScale signed_model_lower",
  auditNames "SubFifthPowerSaving1Plus1." "slack small_mixed_lower smooth_pair smooth_pair_jutila square_identity subquarter_threshold",
  auditNames "SubFifthPowerSaving1Plus1." "tangent_identity tiled_count tiny_group total total_congr total_cons total_nil total_zero",
  auditNames "SubFifthPowerSaving1Plus1." "total.eq_1 two_prime_power_bound two_prime_transfer typeII uniform_margin window window.eq_1",
  auditNames "SubFifthPowerSaving1Plus1." "zero_mixed_lower",
  auditNames "SubFifthPowerSaving1Plus1.ArcBlock." "_sizeOf_1 _sizeOf_inst annulus casesOn* center centralLower ctorIdx discards drop energy far gap",
  auditNames "SubFifthPowerSaving1Plus1.ArcBlock." "higherPowers identity mk mk._flat_ctor mk.inj mk.injEq mk.noConfusion* mk.sizeOf_spec",
  auditNames "SubFifthPowerSaving1Plus1.ArcBlock." "noConfusion* noConfusionType* positive powerCost rec* recOn* signedAnnulus support weights",
  auditNames "_private.SubFifthPowerSaving1Plus1.Envelope.0.SubFifthPowerSaving1Plus1." "clear_den._proof_1_1 endpoint_of_sign._proof_1_1 endpoint_of_sign._proof_1_2",
  auditNames "_private.SubFifthPowerSaving1Plus1.MinorArcs.0.SubFifthPowerSaving1Plus1." "filter_sum._proof_1_1 filter_sum._proof_1_2 filter_sum._proof_1_3 sum_floor._proof_1_1"]

example : declarations.flatten.length = 335 := rfl

/-- info: 'SubFifthAudit.declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms declarations

#eval IO.println s!"Checked {declarations.flatten.length} declarations. Axioms: [propext, Classical.choice, Quot.sound]"

end SubFifthAudit
