import Sub140PublishedShort1Plus1.ReplayData

namespace Sub140PublishedShort1Plus1.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def heightChecks : Prop :=
  [(shape0.all checkProfile == true),
   (shape1.all checkProfile == true),
   (shape2.all checkProfile == true),
   (shape3.all checkProfile == true),
   (shape4.all checkProfile == true),
   (shape5.all checkProfile == true),
   (shape6.all checkProfile == true),
   (shape7.all checkProfile == true),
   (shape8.all checkProfile == true),
   (shape9.all checkProfile == true),
   (shape10.all checkProfile == true),
   (shape11.all checkProfile == true),
   (shape12.all checkProfile == true),
   (shape13.all checkProfile == true),
   (shape14.all checkProfile == true),
   (shape15.all checkProfile == true),
   (shape16.all checkProfile == true),
   (shape17.all checkProfile == true)].all id = true

theorem heightChecks_checked : heightChecks := by
  have h0 : shape0.all checkProfile = true := by decide +kernel
  have h1 : shape1.all checkProfile = true := by decide +kernel
  have h2 : shape2.all checkProfile = true := by decide +kernel
  have h3 : shape3.all checkProfile = true := by decide +kernel
  have h4 : shape4.all checkProfile = true := by decide +kernel
  have h5 : shape5.all checkProfile = true := by decide +kernel
  have h6 : shape6.all checkProfile = true := by decide +kernel
  have h7 : shape7.all checkProfile = true := by decide +kernel
  have h8 : shape8.all checkProfile = true := by decide +kernel
  have h9 : shape9.all checkProfile = true := by decide +kernel
  have h10 : shape10.all checkProfile = true := by decide +kernel
  have h11 : shape11.all checkProfile = true := by decide +kernel
  have h12 : shape12.all checkProfile = true := by decide +kernel
  have h13 : shape13.all checkProfile = true := by decide +kernel
  have h14 : shape14.all checkProfile = true := by decide +kernel
  have h15 : shape15.all checkProfile = true := by decide +kernel
  have h16 : shape16.all checkProfile = true := by decide +kernel
  have h17 : shape17.all checkProfile = true := by decide +kernel
  simp only [heightChecks, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17]
  decide +kernel

def innerChecks : Prop :=
  [(checkInners 0 inner0 == true),
   (checkInners 8 inner1 == true),
   (checkInners 16 inner2 == true),
   (checkInners 24 inner3 == true),
   (checkInners 32 inner4 == true),
   (checkInners 40 inner5 == true),
   (checkInners 48 inner6 == true),
   (checkInners 56 inner7 == true),
   (checkInners 64 inner8 == true),
   (checkInners 72 inner9 == true),
   (checkInners 80 inner10 == true),
   (checkInners 88 inner11 == true),
   (checkInners 96 inner12 == true),
   (checkInners 104 inner13 == true),
   (checkInners 112 inner14 == true),
   (checkInners 120 inner15 == true),
   (checkInners 128 inner16 == true)].all id = true

theorem innerChecks_checked : innerChecks := by
  have h0 : checkInners 0 inner0 = true := by decide +kernel
  have h1 : checkInners 8 inner1 = true := by decide +kernel
  have h2 : checkInners 16 inner2 = true := by decide +kernel
  have h3 : checkInners 24 inner3 = true := by decide +kernel
  have h4 : checkInners 32 inner4 = true := by decide +kernel
  have h5 : checkInners 40 inner5 = true := by decide +kernel
  have h6 : checkInners 48 inner6 = true := by decide +kernel
  have h7 : checkInners 56 inner7 = true := by decide +kernel
  have h8 : checkInners 64 inner8 = true := by decide +kernel
  have h9 : checkInners 72 inner9 = true := by decide +kernel
  have h10 : checkInners 80 inner10 = true := by decide +kernel
  have h11 : checkInners 88 inner11 = true := by decide +kernel
  have h12 : checkInners 96 inner12 = true := by decide +kernel
  have h13 : checkInners 104 inner13 = true := by decide +kernel
  have h14 : checkInners 112 inner14 = true := by decide +kernel
  have h15 : checkInners 120 inner15 = true := by decide +kernel
  have h16 : checkInners 128 inner16 = true := by decide +kernel
  simp only [innerChecks, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16]
  decide +kernel

def sweep0 : Prop :=
  [(stripTotal polygonTable boundsTable 390 strips0 == some 581014),
   (stripTotal polygonTable boundsTable 406 strips1 == some 1342289),
   (stripTotal polygonTable boundsTable 422 strips2 == some 2931808),
   (stripTotal polygonTable boundsTable 438 strips3 == some 5083284),
   (stripTotal polygonTable boundsTable 454 strips4 == some 6200263),
   (stripTotal polygonTable boundsTable 470 strips5 == some 7775722),
   (stripTotal polygonTable boundsTable 486 strips6 == some 10393781),
   (stripTotal polygonTable boundsTable 502 strips7 == some 11983818)].all id = true

theorem sweep0_checked : sweep0 := by
  have h0 : stripTotal polygonTable boundsTable 390 strips0 = some 581014 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 406 strips1 = some 1342289 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 422 strips2 = some 2931808 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 438 strips3 = some 5083284 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 454 strips4 = some 6200263 := by decide +kernel
  have h5 : stripTotal polygonTable boundsTable 470 strips5 = some 7775722 := by decide +kernel
  have h6 : stripTotal polygonTable boundsTable 486 strips6 = some 10393781 := by decide +kernel
  have h7 : stripTotal polygonTable boundsTable 502 strips7 = some 11983818 := by decide +kernel
  simp only [sweep0, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def sweep1 : Prop :=
  [(stripTotal polygonTable boundsTable 518 strips8 == some 14464182),
   (stripTotal polygonTable boundsTable 534 strips9 == some 19193697),
   (stripTotal polygonTable boundsTable 550 strips10 == some 22935727),
   (stripTotal polygonTable boundsTable 566 strips11 == some 26974415),
   (stripTotal polygonTable boundsTable 582 strips12 == some 35496831),
   (stripTotal polygonTable boundsTable 598 strips13 == some 35975519),
   (stripTotal polygonTable boundsTable 614 strips14 == some 35927556),
   (stripTotal polygonTable boundsTable 630 strips15 == some 37019661)].all id = true

theorem sweep1_checked : sweep1 := by
  have h0 : stripTotal polygonTable boundsTable 518 strips8 = some 14464182 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 534 strips9 = some 19193697 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 550 strips10 = some 22935727 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 566 strips11 = some 26974415 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 582 strips12 = some 35496831 := by decide +kernel
  have h5 : stripTotal polygonTable boundsTable 598 strips13 = some 35975519 := by decide +kernel
  have h6 : stripTotal polygonTable boundsTable 614 strips14 = some 35927556 := by decide +kernel
  have h7 : stripTotal polygonTable boundsTable 630 strips15 = some 37019661 := by decide +kernel
  simp only [sweep1, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def sweep2 : Prop :=
  [(stripTotal polygonTable boundsTable 646 strips16 == some 37916997),
   (stripTotal polygonTable boundsTable 662 strips17 == some 36858993),
   (stripTotal polygonTable boundsTable 678 strips18 == some 35585281),
   (stripTotal polygonTable boundsTable 694 strips19 == some 34877138),
   (stripTotal polygonTable boundsTable 710 strips20 == some 25836463),
   (stripTotal polygonTable boundsTable 726 strips21 == some 23294641),
   (stripTotal polygonTable boundsTable 742 strips22 == some 22377405),
   (stripTotal polygonTable boundsTable 758 strips23 == some 22165908)].all id = true

theorem sweep2_checked : sweep2 := by
  have h0 : stripTotal polygonTable boundsTable 646 strips16 = some 37916997 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 662 strips17 = some 36858993 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 678 strips18 = some 35585281 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 694 strips19 = some 34877138 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 710 strips20 = some 25836463 := by decide +kernel
  have h5 : stripTotal polygonTable boundsTable 726 strips21 = some 23294641 := by decide +kernel
  have h6 : stripTotal polygonTable boundsTable 742 strips22 = some 22377405 := by decide +kernel
  have h7 : stripTotal polygonTable boundsTable 758 strips23 = some 22165908 := by decide +kernel
  simp only [sweep2, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def sweep3 : Prop :=
  [(stripTotal polygonTable boundsTable 774 strips24 == some 21844790),
   (stripTotal polygonTable boundsTable 790 strips25 == some 22057211),
   (stripTotal polygonTable boundsTable 806 strips26 == some 22074950),
   (stripTotal polygonTable boundsTable 822 strips27 == some 24655696),
   (stripTotal polygonTable boundsTable 838 strips28 == some 27987482),
   (stripTotal polygonTable boundsTable 854 strips29 == some 29218309),
   (stripTotal polygonTable boundsTable 870 strips30 == some 28031054),
   (stripTotal polygonTable boundsTable 886 strips31 == some 25985446)].all id = true

theorem sweep3_checked : sweep3 := by
  have h0 : stripTotal polygonTable boundsTable 774 strips24 = some 21844790 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 790 strips25 = some 22057211 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 806 strips26 = some 22074950 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 822 strips27 = some 24655696 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 838 strips28 = some 27987482 := by decide +kernel
  have h5 : stripTotal polygonTable boundsTable 854 strips29 = some 29218309 := by decide +kernel
  have h6 : stripTotal polygonTable boundsTable 870 strips30 = some 28031054 := by decide +kernel
  have h7 : stripTotal polygonTable boundsTable 886 strips31 = some 25985446 := by decide +kernel
  simp only [sweep3, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def sweep4 : Prop :=
  [(stripTotal polygonTable boundsTable 902 strips32 == some 22973078),
   (stripTotal polygonTable boundsTable 918 strips33 == some 21429876),
   (stripTotal polygonTable boundsTable 934 strips34 == some 19048641),
   (stripTotal polygonTable boundsTable 950 strips35 == some 16848175),
   (stripTotal polygonTable boundsTable 966 strips36 == some 14993165),
   (stripTotal polygonTable boundsTable 982 strips37 == some 13251358),
   (stripTotal polygonTable boundsTable 998 strips38 == some 11723315),
   (stripTotal polygonTable boundsTable 1014 strips39 == some 10194446)].all id = true

theorem sweep4_checked : sweep4 := by
  have h0 : stripTotal polygonTable boundsTable 902 strips32 = some 22973078 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 918 strips33 = some 21429876 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 934 strips34 = some 19048641 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 950 strips35 = some 16848175 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 966 strips36 = some 14993165 := by decide +kernel
  have h5 : stripTotal polygonTable boundsTable 982 strips37 = some 13251358 := by decide +kernel
  have h6 : stripTotal polygonTable boundsTable 998 strips38 = some 11723315 := by decide +kernel
  have h7 : stripTotal polygonTable boundsTable 1014 strips39 = some 10194446 := by decide +kernel
  simp only [sweep4, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def sweep5 : Prop :=
  [(stripTotal polygonTable boundsTable 1030 strips40 == some 8037181),
   (stripTotal polygonTable boundsTable 1046 strips41 == some 7248191),
   (stripTotal polygonTable boundsTable 1062 strips42 == some 9934601),
   (stripTotal polygonTable boundsTable 1078 strips43 == some 10440610),
   (stripTotal polygonTable boundsTable 1094 strips44 == some 10003516),
   (stripTotal polygonTable boundsTable 1110 strips45 == some 9305661),
   (stripTotal polygonTable boundsTable 1126 strips46 == some 8583760),
   (stripTotal polygonTable boundsTable 1142 strips47 == some 7889799)].all id = true

theorem sweep5_checked : sweep5 := by
  have h0 : stripTotal polygonTable boundsTable 1030 strips40 = some 8037181 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 1046 strips41 = some 7248191 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 1062 strips42 = some 9934601 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 1078 strips43 = some 10440610 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 1094 strips44 = some 10003516 := by decide +kernel
  have h5 : stripTotal polygonTable boundsTable 1110 strips45 = some 9305661 := by decide +kernel
  have h6 : stripTotal polygonTable boundsTable 1126 strips46 = some 8583760 := by decide +kernel
  have h7 : stripTotal polygonTable boundsTable 1142 strips47 = some 7889799 := by decide +kernel
  simp only [sweep5, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def sweep6 : Prop :=
  [(stripTotal polygonTable boundsTable 1158 strips48 == some 7194922),
   (stripTotal polygonTable boundsTable 1174 strips49 == some 6484220),
   (stripTotal polygonTable boundsTable 1190 strips50 == some 5904519),
   (stripTotal polygonTable boundsTable 1206 strips51 == some 5581564),
   (stripTotal polygonTable boundsTable 1222 strips52 == some 5807919),
   (stripTotal polygonTable boundsTable 1238 strips53 == some 5997951),
   (stripTotal polygonTable boundsTable 1254 strips54 == some 6138592),
   (stripTotal polygonTable boundsTable 1270 strips55 == some 6452481)].all id = true

theorem sweep6_checked : sweep6 := by
  have h0 : stripTotal polygonTable boundsTable 1158 strips48 = some 7194922 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 1174 strips49 = some 6484220 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 1190 strips50 = some 5904519 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 1206 strips51 = some 5581564 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 1222 strips52 = some 5807919 := by decide +kernel
  have h5 : stripTotal polygonTable boundsTable 1238 strips53 = some 5997951 := by decide +kernel
  have h6 : stripTotal polygonTable boundsTable 1254 strips54 = some 6138592 := by decide +kernel
  have h7 : stripTotal polygonTable boundsTable 1270 strips55 = some 6452481 := by decide +kernel
  simp only [sweep6, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def sweep7 : Prop :=
  [(stripTotal polygonTable boundsTable 1286 strips56 == some 5661812),
   (stripTotal polygonTable boundsTable 1302 strips57 == some 4408036),
   (stripTotal polygonTable boundsTable 1318 strips58 == some 3159555),
   (stripTotal polygonTable boundsTable 1334 strips59 == some 1914865),
   (stripTotal polygonTable boundsTable 1350 strips60 == some 672460)].all id = true

theorem sweep7_checked : sweep7 := by
  have h0 : stripTotal polygonTable boundsTable 1286 strips56 = some 5661812 := by decide +kernel
  have h1 : stripTotal polygonTable boundsTable 1302 strips57 = some 4408036 := by decide +kernel
  have h2 : stripTotal polygonTable boundsTable 1318 strips58 = some 3159555 := by decide +kernel
  have h3 : stripTotal polygonTable boundsTable 1334 strips59 = some 1914865 := by decide +kernel
  have h4 : stripTotal polygonTable boundsTable 1350 strips60 = some 672460 := by decide +kernel
  simp only [sweep7, h0, h1, h2, h3, h4]
  decide +kernel

def chunkCosts : List Nat := [581014, 1342289, 2931808, 5083284, 6200263, 7775722, 10393781, 11983818, 14464182, 19193697, 22935727, 26974415, 35496831, 35975519, 35927556, 37019661, 37916997, 36858993, 35585281, 34877138, 25836463, 23294641, 22377405, 22165908, 21844790, 22057211, 22074950, 24655696, 27987482, 29218309, 28031054, 25985446, 22973078, 21429876, 19048641, 16848175, 14993165, 13251358, 11723315, 10194446, 8037181, 7248191, 9934601, 10440610, 10003516, 9305661, 8583760, 7889799, 7194922, 6484220, 5904519, 5581564, 5807919, 5997951, 6138592, 6452481, 5661812, 4408036, 3159555, 1914865, 672460]

def fullReplay : Prop := heightChecks ∧ innerChecks ∧ sweep0 ∧ sweep1 ∧ sweep2 ∧ sweep3 ∧ sweep4 ∧ sweep5 ∧ sweep6 ∧ sweep7 ∧ chunkCosts.sum = 982331600 ∧ 982331600 + 17668400 = 1000000000

theorem complete_replay : fullReplay :=
  ⟨heightChecks_checked, innerChecks_checked, sweep0_checked, sweep1_checked, sweep2_checked, sweep3_checked, sweep4_checked, sweep5_checked, sweep6_checked, sweep7_checked, by decide +kernel, by decide +kernel⟩

end Sub140PublishedShort1Plus1.Certificate
