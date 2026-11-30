import Sub143PublishedShortGoldbach1Plus1

namespace AP8Audit
open Sub143PublishedShortGoldbach1Plus1 Sub143PublishedShortGoldbach1Plus1.Cert

private theorem useDecl {α : Sort u} (_ : α) (rest : True) : True := rest

theorem declarations : True :=
  useDecl (@prime_iff) <| useDecl (@pruned_loss) <| useDecl (@reverse_residual) <|
  useDecl (@selectedReverse_le) <| useDecl (@selectedFourth_le) <| useDecl (@prime_ledger) <|
  useDecl (@sound_minorant) <| useDecl (@small_prime_band) <| useDecl (@band0_checked) <|
  useDecl (@band1_checked) <| useDecl (@min_chord) <| useDecl (@watt_monotone) <|
  useDecl (@triangle_debit) <| useDecl (@outward_rounding) <| useDecl (@log_two_knots) <| useDecl (@weak_duality) <| useDecl (@enclose_step) <| useDecl (@knot_enclosure) <|
  useDecl (@packed_rows) <| useDecl (@compactPrisms_eq) <| useDecl (@auditFaces_eq) <| useDecl (@complete_replay) <| useDecl (@verifiedDebit_sum) <|
  useDecl (@rational_margins) <| useDecl (@prime_count_from_branches) <| useDecl (@tile_mass) <|
  useDecl (@ScaleInputs.of_sieve) <| useDecl (@rational_prime_pairs_and_gaps) <|
  useDecl (@prime_pairs_and_gaps) True.intro

/-- info: 'AP8Audit.declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms declarations

#print axioms declarations
end AP8Audit
