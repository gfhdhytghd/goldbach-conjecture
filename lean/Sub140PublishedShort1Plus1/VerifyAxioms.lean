import Sub140PublishedShort1Plus1

namespace AO8Audit
open Sub140PublishedShort1Plus1 Sub140PublishedShort1Plus1.Certificate

private theorem includeDecl {α : Sort u} (_ : α) (h : True) : True := h

theorem publicDeclarations : True :=
  includeDecl (@prime_iff) <|
  includeDecl (@reverse_residual) <|
  includeDecl (@prime_ledger) <|
  includeDecl (@sound_minorant) <|
  includeDecl (@small_prime_band) <|
  includeDecl (@guth_maynard_inverse) <|
  includeDecl (@jutila_three_inverse) <|
  includeDecl (@classical_inverse) <|
  includeDecl (@watt_monotone) <|
  includeDecl (@comparison_margins) <|
  includeDecl (@local_long_slacks) <|
  includeDecl (@rounding) <|
  includeDecl (@min_chord) <|
  includeDecl (@omega_upper_sound) <|
  includeDecl (@complete_replay) <|
  includeDecl (@inward_replay) <|
  includeDecl (@sum_ledger) <|
  includeDecl (@short_count) <|
  includeDecl (@verifiedDebit_sum) <|
  includeDecl (@prime_count_from_branches) <|
  includeDecl (@tile_mass) <|
  includeDecl (@tiles_mass) <|
  includeDecl (@ScaleInputs.of_sieve) <|
  includeDecl (@rational_prime_pairs_and_gaps) <|
  includeDecl (@prime_pairs_and_gaps) <|
  True.intro

/-- info: 'AO8Audit.publicDeclarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms publicDeclarations

#print axioms publicDeclarations

end AO8Audit
