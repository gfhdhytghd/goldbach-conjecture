import Sub140PublishedShort1Plus1.Replay
import Sub140PublishedShort1Plus1.ShortCount

namespace Sub140PublishedShort1Plus1.Certificate

private theorem match5 (a0 a1 a2 a3 a4 : Option Nat) (n0 n1 n2 n3 n4 : Nat)
    (h : [(a0 == some n0), (a1 == some n1), (a2 == some n2), (a3 == some n3), (a4 == some n4)].all id = true) :
    [a0, a1, a2, a3, a4] = [n0, n1, n2, n3, n4].map some := by
  simp only [List.all_cons, List.all_nil, id_eq, Bool.and_eq_true, beq_iff_eq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  subst_vars
  rfl

private theorem match8 (a0 a1 a2 a3 a4 a5 a6 a7 : Option Nat) (n0 n1 n2 n3 n4 n5 n6 n7 : Nat)
    (h : [(a0 == some n0), (a1 == some n1), (a2 == some n2), (a3 == some n3), (a4 == some n4), (a5 == some n5), (a6 == some n6), (a7 == some n7)].all id = true) :
    [a0, a1, a2, a3, a4, a5, a6, a7] = [n0, n1, n2, n3, n4, n5, n6, n7].map some := by
  simp only [List.all_cons, List.all_nil, id_eq, Bool.and_eq_true, beq_iff_eq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  subst_vars
  rfl

private def rows0 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 390 strips0),
   (stripTotal polygonTable boundsTable 406 strips1),
   (stripTotal polygonTable boundsTable 422 strips2),
   (stripTotal polygonTable boundsTable 438 strips3),
   (stripTotal polygonTable boundsTable 454 strips4),
   (stripTotal polygonTable boundsTable 470 strips5),
   (stripTotal polygonTable boundsTable 486 strips6),
   (stripTotal polygonTable boundsTable 502 strips7)]
private theorem rows0_verified : rows0 = [581014, 1342289, 2931808, 5083284, 6200263, 7775722, 10393781, 11983818].map some :=
  match8
    (stripTotal polygonTable boundsTable 390 strips0)
    (stripTotal polygonTable boundsTable 406 strips1)
    (stripTotal polygonTable boundsTable 422 strips2)
    (stripTotal polygonTable boundsTable 438 strips3)
    (stripTotal polygonTable boundsTable 454 strips4)
    (stripTotal polygonTable boundsTable 470 strips5)
    (stripTotal polygonTable boundsTable 486 strips6)
    (stripTotal polygonTable boundsTable 502 strips7)
    581014 1342289 2931808 5083284 6200263 7775722 10393781 11983818 sweep0_checked

private def rows1 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 518 strips8),
   (stripTotal polygonTable boundsTable 534 strips9),
   (stripTotal polygonTable boundsTable 550 strips10),
   (stripTotal polygonTable boundsTable 566 strips11),
   (stripTotal polygonTable boundsTable 582 strips12),
   (stripTotal polygonTable boundsTable 598 strips13),
   (stripTotal polygonTable boundsTable 614 strips14),
   (stripTotal polygonTable boundsTable 630 strips15)]
private theorem rows1_verified : rows1 = [14464182, 19193697, 22935727, 26974415, 35496831, 35975519, 35927556, 37019661].map some :=
  match8
    (stripTotal polygonTable boundsTable 518 strips8)
    (stripTotal polygonTable boundsTable 534 strips9)
    (stripTotal polygonTable boundsTable 550 strips10)
    (stripTotal polygonTable boundsTable 566 strips11)
    (stripTotal polygonTable boundsTable 582 strips12)
    (stripTotal polygonTable boundsTable 598 strips13)
    (stripTotal polygonTable boundsTable 614 strips14)
    (stripTotal polygonTable boundsTable 630 strips15)
    14464182 19193697 22935727 26974415 35496831 35975519 35927556 37019661 sweep1_checked

private def rows2 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 646 strips16),
   (stripTotal polygonTable boundsTable 662 strips17),
   (stripTotal polygonTable boundsTable 678 strips18),
   (stripTotal polygonTable boundsTable 694 strips19),
   (stripTotal polygonTable boundsTable 710 strips20),
   (stripTotal polygonTable boundsTable 726 strips21),
   (stripTotal polygonTable boundsTable 742 strips22),
   (stripTotal polygonTable boundsTable 758 strips23)]
private theorem rows2_verified : rows2 = [37916997, 36858993, 35585281, 34877138, 25836463, 23294641, 22377405, 22165908].map some :=
  match8
    (stripTotal polygonTable boundsTable 646 strips16)
    (stripTotal polygonTable boundsTable 662 strips17)
    (stripTotal polygonTable boundsTable 678 strips18)
    (stripTotal polygonTable boundsTable 694 strips19)
    (stripTotal polygonTable boundsTable 710 strips20)
    (stripTotal polygonTable boundsTable 726 strips21)
    (stripTotal polygonTable boundsTable 742 strips22)
    (stripTotal polygonTable boundsTable 758 strips23)
    37916997 36858993 35585281 34877138 25836463 23294641 22377405 22165908 sweep2_checked

private def rows3 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 774 strips24),
   (stripTotal polygonTable boundsTable 790 strips25),
   (stripTotal polygonTable boundsTable 806 strips26),
   (stripTotal polygonTable boundsTable 822 strips27),
   (stripTotal polygonTable boundsTable 838 strips28),
   (stripTotal polygonTable boundsTable 854 strips29),
   (stripTotal polygonTable boundsTable 870 strips30),
   (stripTotal polygonTable boundsTable 886 strips31)]
private theorem rows3_verified : rows3 = [21844790, 22057211, 22074950, 24655696, 27987482, 29218309, 28031054, 25985446].map some :=
  match8
    (stripTotal polygonTable boundsTable 774 strips24)
    (stripTotal polygonTable boundsTable 790 strips25)
    (stripTotal polygonTable boundsTable 806 strips26)
    (stripTotal polygonTable boundsTable 822 strips27)
    (stripTotal polygonTable boundsTable 838 strips28)
    (stripTotal polygonTable boundsTable 854 strips29)
    (stripTotal polygonTable boundsTable 870 strips30)
    (stripTotal polygonTable boundsTable 886 strips31)
    21844790 22057211 22074950 24655696 27987482 29218309 28031054 25985446 sweep3_checked

private def rows4 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 902 strips32),
   (stripTotal polygonTable boundsTable 918 strips33),
   (stripTotal polygonTable boundsTable 934 strips34),
   (stripTotal polygonTable boundsTable 950 strips35),
   (stripTotal polygonTable boundsTable 966 strips36),
   (stripTotal polygonTable boundsTable 982 strips37),
   (stripTotal polygonTable boundsTable 998 strips38),
   (stripTotal polygonTable boundsTable 1014 strips39)]
private theorem rows4_verified : rows4 = [22973078, 21429876, 19048641, 16848175, 14993165, 13251358, 11723315, 10194446].map some :=
  match8
    (stripTotal polygonTable boundsTable 902 strips32)
    (stripTotal polygonTable boundsTable 918 strips33)
    (stripTotal polygonTable boundsTable 934 strips34)
    (stripTotal polygonTable boundsTable 950 strips35)
    (stripTotal polygonTable boundsTable 966 strips36)
    (stripTotal polygonTable boundsTable 982 strips37)
    (stripTotal polygonTable boundsTable 998 strips38)
    (stripTotal polygonTable boundsTable 1014 strips39)
    22973078 21429876 19048641 16848175 14993165 13251358 11723315 10194446 sweep4_checked

private def rows5 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 1030 strips40),
   (stripTotal polygonTable boundsTable 1046 strips41),
   (stripTotal polygonTable boundsTable 1062 strips42),
   (stripTotal polygonTable boundsTable 1078 strips43),
   (stripTotal polygonTable boundsTable 1094 strips44),
   (stripTotal polygonTable boundsTable 1110 strips45),
   (stripTotal polygonTable boundsTable 1126 strips46),
   (stripTotal polygonTable boundsTable 1142 strips47)]
private theorem rows5_verified : rows5 = [8037181, 7248191, 9934601, 10440610, 10003516, 9305661, 8583760, 7889799].map some :=
  match8
    (stripTotal polygonTable boundsTable 1030 strips40)
    (stripTotal polygonTable boundsTable 1046 strips41)
    (stripTotal polygonTable boundsTable 1062 strips42)
    (stripTotal polygonTable boundsTable 1078 strips43)
    (stripTotal polygonTable boundsTable 1094 strips44)
    (stripTotal polygonTable boundsTable 1110 strips45)
    (stripTotal polygonTable boundsTable 1126 strips46)
    (stripTotal polygonTable boundsTable 1142 strips47)
    8037181 7248191 9934601 10440610 10003516 9305661 8583760 7889799 sweep5_checked

private def rows6 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 1158 strips48),
   (stripTotal polygonTable boundsTable 1174 strips49),
   (stripTotal polygonTable boundsTable 1190 strips50),
   (stripTotal polygonTable boundsTable 1206 strips51),
   (stripTotal polygonTable boundsTable 1222 strips52),
   (stripTotal polygonTable boundsTable 1238 strips53),
   (stripTotal polygonTable boundsTable 1254 strips54),
   (stripTotal polygonTable boundsTable 1270 strips55)]
private theorem rows6_verified : rows6 = [7194922, 6484220, 5904519, 5581564, 5807919, 5997951, 6138592, 6452481].map some :=
  match8
    (stripTotal polygonTable boundsTable 1158 strips48)
    (stripTotal polygonTable boundsTable 1174 strips49)
    (stripTotal polygonTable boundsTable 1190 strips50)
    (stripTotal polygonTable boundsTable 1206 strips51)
    (stripTotal polygonTable boundsTable 1222 strips52)
    (stripTotal polygonTable boundsTable 1238 strips53)
    (stripTotal polygonTable boundsTable 1254 strips54)
    (stripTotal polygonTable boundsTable 1270 strips55)
    7194922 6484220 5904519 5581564 5807919 5997951 6138592 6452481 sweep6_checked

private def rows7 : List (Option Nat) :=
  [(stripTotal polygonTable boundsTable 1286 strips56),
   (stripTotal polygonTable boundsTable 1302 strips57),
   (stripTotal polygonTable boundsTable 1318 strips58),
   (stripTotal polygonTable boundsTable 1334 strips59),
   (stripTotal polygonTable boundsTable 1350 strips60)]
private theorem rows7_verified : rows7 = [5661812, 4408036, 3159555, 1914865, 672460].map some :=
  match5
    (stripTotal polygonTable boundsTable 1286 strips56)
    (stripTotal polygonTable boundsTable 1302 strips57)
    (stripTotal polygonTable boundsTable 1318 strips58)
    (stripTotal polygonTable boundsTable 1334 strips59)
    (stripTotal polygonTable boundsTable 1350 strips60)
    5661812 4408036 3159555 1914865 672460 sweep7_checked

def verifiedDebits : List Nat :=
  (rows0 ++ rows1 ++ rows2 ++ rows3 ++ rows4 ++ rows5 ++ rows6 ++ rows7).map (fun v => v.getD 1000000001)

theorem verifiedDebits_eq : verifiedDebits = chunkCosts := by
  rw [verifiedDebits, rows0_verified, rows1_verified, rows2_verified, rows3_verified, rows4_verified, rows5_verified, rows6_verified, rows7_verified]
  decide +kernel

theorem verifiedDebit_sum : verifiedDebits.sum = 982331600 := by
  rw [verifiedDebits_eq]
  exact complete_replay.2.2.2.2.2.2.2.2.2.2.1

end Sub140PublishedShort1Plus1.Certificate

namespace Sub140PublishedShort1Plus1
open Certificate

/-- Each comparison is oriented according to the sign of its Buchstab term. -/
structure SignedComparison where
  reference : Rat
  short : Rat
  error : Rat

private theorem sumComparison (rows : List SignedComparison)
    (h : ∀ b ∈ rows, b.reference ≤ b.short+b.error) :
    (rows.map (·.reference)).sum ≤ (rows.map (·.short)).sum + (rows.map (·.error)).sum := by
  induction rows with
  | nil => simp only [List.map_nil, List.sum_nil]; decide +kernel
  | cons a l ih =>
    have ha := h a (by simp)
    have hl := ih (fun b hb => h b (by simp [hb]))
    simp only [List.map_cons, List.sum_cons]
    grind

inductive DebitBounds (norm : Rat) : List Rat → List Nat → Prop
  | nil : DebitBounds norm [] []
  | cons {a : Rat} {n : Nat} {rest : List Rat} {units : List Nat} :
      a≤norm*(n:Rat)/1000000000 → DebitBounds norm rest units →
      DebitBounds norm (a::rest) (n::units)

/-- Each rational upper sum has the corresponding integer certificate entry. -/
private theorem sumDebits {values : List Rat} {units : List Nat} {norm : Rat}
    (h : DebitBounds norm values units) :
    values.sum ≤ norm*(units.sum:Rat)/1000000000 := by
  induction h with
  | nil => simp only [List.sum_nil]; grind
  | cons h hs ih =>
    simp only [List.sum_cons, Rat.natCast_add]
    grind

/-- Analytic inputs for one good start. Per-strip majorants and each signed
comparison are provided separately. The total numerical budget is a deduction. -/
structure AnalyticRow (U h : Nat) where
  select : Selector
  z : Nat
  steps : Nat
  reference : List Nat
  norm : Rat
  ratio : Rat
  norm_pos : 0<norm
  ratio_nonneg : 0≤ratio
  rangeReference : inSieveRange z steps reference
  rangeShort : inSieveRange z steps (window U h)
  pnt : norm*(999/1000) ≤ ratio*((reference.filter (fun n => decide n.Prime)).length : Rat)
  debitPieces : List Rat
  referenceLoss : ratio*(lostSum select z steps reference : Rat) ≤ debitPieces.sum+norm/1000
  debitBounds : DebitBounds norm debitPieces verifiedDebits
  branches : List SignedComparison
  signedReference : ratio*(sieveSum select z steps reference : Rat) = (branches.map (·.reference)).sum
  signedShort : (sieveSum select z steps (window U h) : Rat) = (branches.map (·.short)).sum
  branchComparison : ∀ b ∈ branches, b.reference ≤ b.short+b.error
  precision : (branches.map (·.error)).sum ≤ norm/1000

def AnalyticRow.toCompared {U h : Nat} (r : AnalyticRow U h) : ComparedRow U h where
  select := r.select
  z := r.z
  steps := r.steps
  reference := r.reference
  norm := r.norm
  ratio := r.ratio
  norm_pos := r.norm_pos
  ratio_nonneg := r.ratio_nonneg
  rangeReference := r.rangeReference
  rangeShort := r.rangeShort
  pnt := r.pnt
  debit := by
    have hi := sumDebits r.debitBounds
    rw [verifiedDebit_sum] at hi
    have he := r.referenceLoss
    grind
  compare := by
    rw [r.signedReference, r.signedShort]
    have hs := sumComparison r.branches r.branchComparison
    have he := r.precision
    grind

theorem prime_count_from_branches {U h : Nat} (r : AnalyticRow U h) :
    r.norm/100 ≤ ((primeList U h).length : Rat) := short_count r.toCompared

end Sub140PublishedShort1Plus1

