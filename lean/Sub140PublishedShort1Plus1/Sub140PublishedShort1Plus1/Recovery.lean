import Sub140PublishedShort1Plus1.Check

namespace Sub140PublishedShort1Plus1.Certificate

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The prime-residual integral of each interior retained sheet. Products of
upper endpoints give a lower Riemann sum for its density 1/(x*y*(1-x-y)). -/
def inward (x y : Nat) : Nat :=
  if x<391 || y<x+2 || 4096<x+2+2*(y+2) then 0 else
  let one := 1000000000*4*4096/((x+2)*(y+2)*(4096-x-y))
  (if (sheetBounds x y (y+2) 0).pUpper≤2048 then one else 0) +
    (if (sheetBounds x y (y+2) 1).pUpper≤2048 then one else 0)

def creditStrip (x y : Nat) : List Nat → Nat
  | stop::code::rest => Id.run do
    let mut credit := 0
    if 1024≤code then
      for j in [:(stop-y)/2] do
        credit := credit + inward x (y+2*j)
    return credit + creditStrip x stop rest
  | _ => 0

def creditTotal (x : Nat) : List (List Nat) → Nat
  | [] => 0
  | row::rest => creditStrip x x row + creditTotal (x+2) rest

def credit0 : Prop :=
  [(creditTotal 390 strips0 == 86542342),
   (creditTotal 406 strips1 == 82304319),
   (creditTotal 422 strips2 == 62166441),
   (creditTotal 438 strips3 == 51667088),
   (creditTotal 454 strips4 == 43314112),
   (creditTotal 470 strips5 == 37533457),
   (creditTotal 486 strips6 == 30705583),
   (creditTotal 502 strips7 == 27951978)].all id = true

theorem credit0_checked : credit0 := by
  have h0 : creditTotal 390 strips0 = 86542342 := by decide +kernel
  have h1 : creditTotal 406 strips1 = 82304319 := by decide +kernel
  have h2 : creditTotal 422 strips2 = 62166441 := by decide +kernel
  have h3 : creditTotal 438 strips3 = 51667088 := by decide +kernel
  have h4 : creditTotal 454 strips4 = 43314112 := by decide +kernel
  have h5 : creditTotal 470 strips5 = 37533457 := by decide +kernel
  have h6 : creditTotal 486 strips6 = 30705583 := by decide +kernel
  have h7 : creditTotal 502 strips7 = 27951978 := by decide +kernel
  simp only [credit0, h0, h1, h2, h3, h4, h5, h6, h7]
  decide +kernel

def credit1 : Prop :=
  [(creditTotal 518 strips8 == 26455899),
   (creditTotal 534 strips9 == 21767594),
   (creditTotal 550 strips10 == 20317283),
   (creditTotal 566 strips11 == 19514404),
   (creditTotal 582 strips12 == 18710312),
   (creditTotal 598 strips13 == 18340617),
   (creditTotal 614 strips14 == 18127782),
   (creditTotal 630 strips15 == 16681588)].all id = true

theorem credit1_checked : credit1 := by
  have h8 : creditTotal 518 strips8 = 26455899 := by decide +kernel
  have h9 : creditTotal 534 strips9 = 21767594 := by decide +kernel
  have h10 : creditTotal 550 strips10 = 20317283 := by decide +kernel
  have h11 : creditTotal 566 strips11 = 19514404 := by decide +kernel
  have h12 : creditTotal 582 strips12 = 18710312 := by decide +kernel
  have h13 : creditTotal 598 strips13 = 18340617 := by decide +kernel
  have h14 : creditTotal 614 strips14 = 18127782 := by decide +kernel
  have h15 : creditTotal 630 strips15 = 16681588 := by decide +kernel
  simp only [credit1, h8, h9, h10, h11, h12, h13, h14, h15]
  decide +kernel

def credit2 : Prop :=
  [(creditTotal 646 strips16 == 14550766),
   (creditTotal 662 strips17 == 14249360),
   (creditTotal 678 strips18 == 14180658),
   (creditTotal 694 strips19 == 14281084),
   (creditTotal 710 strips20 == 20396847),
   (creditTotal 726 strips21 == 22602268),
   (creditTotal 742 strips22 == 23555337),
   (creditTotal 758 strips23 == 23164852)].all id = true

theorem credit2_checked : credit2 := by
  have h16 : creditTotal 646 strips16 = 14550766 := by decide +kernel
  have h17 : creditTotal 662 strips17 = 14249360 := by decide +kernel
  have h18 : creditTotal 678 strips18 = 14180658 := by decide +kernel
  have h19 : creditTotal 694 strips19 = 14281084 := by decide +kernel
  have h20 : creditTotal 710 strips20 = 20396847 := by decide +kernel
  have h21 : creditTotal 726 strips21 = 22602268 := by decide +kernel
  have h22 : creditTotal 742 strips22 = 23555337 := by decide +kernel
  have h23 : creditTotal 758 strips23 = 23164852 := by decide +kernel
  simp only [credit2, h16, h17, h18, h19, h20, h21, h22, h23]
  decide +kernel

def credit3 : Prop :=
  [(creditTotal 774 strips24 == 22885747),
   (creditTotal 790 strips25 == 22168890),
   (creditTotal 806 strips26 == 21077668),
   (creditTotal 822 strips27 == 18046014),
   (creditTotal 838 strips28 == 15488794),
   (creditTotal 854 strips29 == 13566300),
   (creditTotal 870 strips30 == 12811616),
   (creditTotal 886 strips31 == 12855259)].all id = true

theorem credit3_checked : credit3 := by
  have h24 : creditTotal 774 strips24 = 22885747 := by decide +kernel
  have h25 : creditTotal 790 strips25 = 22168890 := by decide +kernel
  have h26 : creditTotal 806 strips26 = 21077668 := by decide +kernel
  have h27 : creditTotal 822 strips27 = 18046014 := by decide +kernel
  have h28 : creditTotal 838 strips28 = 15488794 := by decide +kernel
  have h29 : creditTotal 854 strips29 = 13566300 := by decide +kernel
  have h30 : creditTotal 870 strips30 = 12811616 := by decide +kernel
  have h31 : creditTotal 886 strips31 = 12855259 := by decide +kernel
  simp only [credit3, h24, h25, h26, h27, h28, h29, h30, h31]
  decide +kernel

def credit4 : Prop :=
  [(creditTotal 902 strips32 == 13830055),
   (creditTotal 918 strips33 == 13972765),
   (creditTotal 934 strips34 == 15051765),
   (creditTotal 950 strips35 == 16098857),
   (creditTotal 966 strips36 == 16928558),
   (creditTotal 982 strips37 == 17713450),
   (creditTotal 998 strips38 == 18383204),
   (creditTotal 1014 strips39 == 19050912)].all id = true

theorem credit4_checked : credit4 := by
  have h32 : creditTotal 902 strips32 = 13830055 := by decide +kernel
  have h33 : creditTotal 918 strips33 = 13972765 := by decide +kernel
  have h34 : creditTotal 934 strips34 = 15051765 := by decide +kernel
  have h35 : creditTotal 950 strips35 = 16098857 := by decide +kernel
  have h36 : creditTotal 966 strips36 = 16928558 := by decide +kernel
  have h37 : creditTotal 982 strips37 = 17713450 := by decide +kernel
  have h38 : creditTotal 998 strips38 = 18383204 := by decide +kernel
  have h39 : creditTotal 1014 strips39 = 19050912 := by decide +kernel
  simp only [credit4, h32, h33, h34, h35, h36, h37, h38, h39]
  decide +kernel

def credit5 : Prop :=
  [(creditTotal 1030 strips40 == 19690242),
   (creditTotal 1046 strips41 == 18869914),
   (creditTotal 1062 strips42 == 14643006),
   (creditTotal 1078 strips43 == 12618636),
   (creditTotal 1094 strips44 == 11593342),
   (creditTotal 1110 strips45 == 10856284),
   (creditTotal 1126 strips46 == 10167952),
   (creditTotal 1142 strips47 == 9474958)].all id = true

theorem credit5_checked : credit5 := by
  have h40 : creditTotal 1030 strips40 = 19690242 := by decide +kernel
  have h41 : creditTotal 1046 strips41 = 18869914 := by decide +kernel
  have h42 : creditTotal 1062 strips42 = 14643006 := by decide +kernel
  have h43 : creditTotal 1078 strips43 = 12618636 := by decide +kernel
  have h44 : creditTotal 1094 strips44 = 11593342 := by decide +kernel
  have h45 : creditTotal 1110 strips45 = 10856284 := by decide +kernel
  have h46 : creditTotal 1126 strips46 = 10167952 := by decide +kernel
  have h47 : creditTotal 1142 strips47 = 9474958 := by decide +kernel
  simp only [credit5, h40, h41, h42, h43, h44, h45, h46, h47]
  decide +kernel

def credit6 : Prop :=
  [(creditTotal 1158 strips48 == 8804022),
   (creditTotal 1174 strips49 == 8168184),
   (creditTotal 1190 strips50 == 7419980),
   (creditTotal 1206 strips51 == 6432984),
   (creditTotal 1222 strips52 == 4915168),
   (creditTotal 1238 strips53 == 3446162),
   (creditTotal 1254 strips54 == 2037436),
   (creditTotal 1270 strips55 == 466446)].all id = true

theorem credit6_checked : credit6 := by
  have h48 : creditTotal 1158 strips48 = 8804022 := by decide +kernel
  have h49 : creditTotal 1174 strips49 = 8168184 := by decide +kernel
  have h50 : creditTotal 1190 strips50 = 7419980 := by decide +kernel
  have h51 : creditTotal 1206 strips51 = 6432984 := by decide +kernel
  have h52 : creditTotal 1222 strips52 = 4915168 := by decide +kernel
  have h53 : creditTotal 1238 strips53 = 3446162 := by decide +kernel
  have h54 : creditTotal 1254 strips54 = 2037436 := by decide +kernel
  have h55 : creditTotal 1270 strips55 = 466446 := by decide +kernel
  simp only [credit6, h48, h49, h50, h51, h52, h53, h54, h55]
  decide +kernel

def credit7 : Prop :=
  [(creditTotal 1286 strips56 == 0),
   (creditTotal 1302 strips57 == 0),
   (creditTotal 1318 strips58 == 0),
   (creditTotal 1334 strips59 == 0),
   (creditTotal 1350 strips60 == 0)].all id = true

theorem credit7_checked : credit7 := by
  have h56 : creditTotal 1286 strips56 = 0 := by decide +kernel
  have h57 : creditTotal 1302 strips57 = 0 := by decide +kernel
  have h58 : creditTotal 1318 strips58 = 0 := by decide +kernel
  have h59 : creditTotal 1334 strips59 = 0 := by decide +kernel
  have h60 : creditTotal 1350 strips60 = 0 := by decide +kernel
  simp only [credit7, h56, h57, h58, h59, h60]
  decide +kernel

def dimensions : Prop :=
  [(strips0.length == 8),
   (strips1.length == 8),
   (strips2.length == 8),
   (strips3.length == 8),
   (strips4.length == 8),
   (strips5.length == 8),
   (strips6.length == 8),
   (strips7.length == 8),
   (strips8.length == 8),
   (strips9.length == 8),
   (strips10.length == 8),
   (strips11.length == 8),
   (strips12.length == 8),
   (strips13.length == 8),
   (strips14.length == 8),
   (strips15.length == 8),
   (strips16.length == 8),
   (strips17.length == 8),
   (strips18.length == 8),
   (strips19.length == 8),
   (strips20.length == 8),
   (strips21.length == 8),
   (strips22.length == 8),
   (strips23.length == 8),
   (strips24.length == 8),
   (strips25.length == 8),
   (strips26.length == 8),
   (strips27.length == 8),
   (strips28.length == 8),
   (strips29.length == 8),
   (strips30.length == 8),
   (strips31.length == 8),
   (strips32.length == 8),
   (strips33.length == 8),
   (strips34.length == 8),
   (strips35.length == 8),
   (strips36.length == 8),
   (strips37.length == 8),
   (strips38.length == 8),
   (strips39.length == 8),
   (strips40.length == 8),
   (strips41.length == 8),
   (strips42.length == 8),
   (strips43.length == 8),
   (strips44.length == 8),
   (strips45.length == 8),
   (strips46.length == 8),
   (strips47.length == 8),
   (strips48.length == 8),
   (strips49.length == 8),
   (strips50.length == 8),
   (strips51.length == 8),
   (strips52.length == 8),
   (strips53.length == 8),
   (strips54.length == 8),
   (strips55.length == 8),
   (strips56.length == 8),
   (strips57.length == 8),
   (strips58.length == 8),
   (strips59.length == 8),
   (strips60.length == 8),
   (inner0.length == 8),
   (inner1.length == 8),
   (inner2.length == 8),
   (inner3.length == 8),
   (inner4.length == 8),
   (inner5.length == 8),
   (inner6.length == 8),
   (inner7.length == 8),
   (inner8.length == 8),
   (inner9.length == 8),
   (inner10.length == 8),
   (inner11.length == 8),
   (inner12.length == 8),
   (inner13.length == 8),
   (inner14.length == 8),
   (inner15.length == 8),
   (inner16.length == 1),
   (profiles.length == 137),
   (390+2*488 == 1366),
   (3*1366 ≥ 4096)].all id = true

theorem dimensions_checked : dimensions := by unfold dimensions; decide +kernel

def credits : List Nat := [86542342, 82304319, 62166441, 51667088, 43314112, 37533457, 30705583, 27951978, 26455899, 21767594, 20317283, 19514404, 18710312, 18340617, 18127782, 16681588, 14550766, 14249360, 14180658, 14281084, 20396847, 22602268, 23555337, 23164852, 22885747, 22168890, 21077668, 18046014, 15488794, 13566300, 12811616, 12855259, 13830055, 13972765, 15051765, 16098857, 16928558, 17713450, 18383204, 19050912, 19690242, 18869914, 14643006, 12618636, 11593342, 10856284, 10167952, 9474958, 8804022, 8168184, 7419980, 6432984, 4915168, 3446162, 2037436, 466446, 0, 0, 0, 0, 0]

def recoveryReplay : Prop := dimensions ∧ credit0 ∧ credit1 ∧ credit2 ∧ credit3 ∧ credit4 ∧ credit5 ∧ credit6 ∧ credit7 ∧ credits.sum = 1148616541

theorem inward_replay : recoveryReplay :=
  ⟨dimensions_checked, credit0_checked, credit1_checked, credit2_checked, credit3_checked, credit4_checked, credit5_checked, credit6_checked, credit7_checked, by decide +kernel⟩

end Sub140PublishedShort1Plus1.Certificate
