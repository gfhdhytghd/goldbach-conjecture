import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.NM0000
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.NM0001
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.NM0002
import Sub550CenteredGoldbach1Plus1.Diagnostic.Rows.NM0003
import Sub550CenteredGoldbach1Plus1.Dispatch
namespace AO2.Diagnostic
open AO2.Profile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable def nmPick4b0 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<8640 then nmE0 else nmE2)
noncomputable def nmPick4b1 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<7680 then nmE0 else (if _x2<12480 then nmE1 else (if _x0<7920 then nmPick4b0 _x0 _x1 _x2 _x3 else nmE1)))
noncomputable def nmPick4b2 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x2<13680 then (if _x0<7920 then (if _x1<8400 then nmE3 else nmE4) else nmE5) else nmE6)
noncomputable def nmPick4b3 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<7920 then nmE10 else nmE11)
noncomputable def nmPick4b4 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<7680 then (if _x0<7440 then nmE7 else nmE8) else (if _x1<9360 then nmE9 else (if _x1<9840 then nmE10 else nmPick4b3 _x0 _x1 _x2 _x3)))
noncomputable def nmPick4b5 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<8400 then nmE16 else nmE17)
noncomputable def nmPick4b6 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x2<12000 then (if _x2<11760 then nmE14 else nmE15) else (if _x1<8640 then (if _x0<8400 then nmPick4b5 _x0 _x1 _x2 _x3 else nmE17) else nmE18))
noncomputable def nmPick4b7 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x2<11280 then nmE21 else nmE19)
noncomputable def nmPick4b8 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<10080 then (if _x0<8640 then nmE19 else nmE21) else nmE19)
noncomputable def nmPick4b9 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<9360 then (if _x0<8640 then (if _x2<11520 then nmE19 else nmE20) else nmE21) else (if _x1<9600 then (if _x0<8400 then nmE20 else nmPick4b7 _x0 _x1 _x2 _x3) else (if _x0<8400 then nmE22 else nmPick4b8 _x0 _x1 _x2 _x3)))
noncomputable def nmPick4b10 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<8160 then (if _x1<8880 then (if _x2<12960 then nmPick4b1 _x0 _x1 _x2 _x3 else nmPick4b2 _x0 _x1 _x2 _x3) else (if _x2<13200 then nmPick4b4 _x0 _x1 _x2 _x3 else nmE12)) else (if _x2<11040 then nmE13 else (if _x1<9120 then nmPick4b6 _x0 _x1 _x2 _x3 else nmPick4b9 _x0 _x1 _x2 _x3)))
noncomputable def nmPick4 (_x0 _x1 _x2 _x3 : Nat) : Entry near := nmPick4b10 _x0 _x1 _x2 _x3
noncomputable def nmPick5b0 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<8400 then nmE26 else nmE27)
noncomputable def nmPick5b1 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6960 then (if _x2<7200 then nmE28 else nmE25) else nmE25)
noncomputable def nmPick5b2 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6720 then (if _x2<7200 then nmE23 else nmE24) else (if _x3<7920 then nmE25 else (if _x0<6240 then nmPick5b0 _x0 _x1 _x2 _x3 _x4 else nmPick5b1 _x0 _x1 _x2 _x3 _x4)))
noncomputable def nmPick5b3 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x0<6720 then (if _x1<6960 then (if _x2<6960 then nmE29 else nmE30) else nmE25) else nmE25)
noncomputable def nmPick5b4 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7680 then nmE32 else nmE33)
noncomputable def nmPick5b5 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6720 then (if _x2<7920 then (if _x1<6480 then nmE31 else nmPick5b4 _x0 _x1 _x2 _x3 _x4) else (if _x1<6480 then nmE34 else nmE35)) else (if _x2<7680 then nmE36 else (if _x3<8160 then nmE37 else nmE38)))
noncomputable def nmPick5b6 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6480 then (if _x3<8880 then nmE40 else nmE41) else (if _x2<6960 then nmE42 else nmE43))
noncomputable def nmPick5b7 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7680 then (if _x3<9120 then nmE45 else nmE46) else nmE47)
noncomputable def nmPick5b8 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7920 then (if _x1<6720 then (if _x3<8880 then nmE44 else nmPick5b7 _x0 _x1 _x2 _x3 _x4) else nmE36) else nmE48)
noncomputable def nmPick5b9 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6480 then nmE41 else nmE42)
noncomputable def nmPick5b10 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6480 then nmE49 else nmE42)
noncomputable def nmPick5b11 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7440 then (if _x3<9600 then (if _x1<6480 then nmE41 else nmE42) else (if _x3<9840 then nmPick5b9 _x0 _x1 _x2 _x3 _x4 else nmPick5b10 _x0 _x1 _x2 _x3 _x4)) else nmE46)
noncomputable def nmPick5b12 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<12960 then (if _x1<6000 then nmE50 else nmE51) else nmE52)
noncomputable def nmPick5b13 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<8400 then (if _x1<8160 then nmE53 else nmE54) else (if _x1<8640 then nmE55 else nmE56))
noncomputable def nmPick5b14 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<8160 then nmE58 else nmE59)
noncomputable def nmPick5b15 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<13200 then (if _x0<9360 then (if _x1<7680 then nmPick5b12 _x0 _x1 _x2 _x3 _x4 else nmPick5b13 _x0 _x1 _x2 _x3 _x4) else nmE57) else (if _x3<13920 then (if _x1<7200 then nmPick5b14 _x0 _x1 _x2 _x3 _x4 else nmE59) else nmE60))
noncomputable def nmPick5b16 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<8640 then (if _x2<7440 then (if _x0<6480 then nmPick5b2 _x0 _x1 _x2 _x3 _x4 else nmPick5b3 _x0 _x1 _x2 _x3 _x4) else (if _x0<6000 then nmPick5b5 _x0 _x1 _x2 _x3 _x4 else nmE39)) else (if _x3<9360 then (if _x2<7440 then nmPick5b6 _x0 _x1 _x2 _x3 _x4 else nmPick5b8 _x0 _x1 _x2 _x3 _x4) else (if _x3<10320 then nmPick5b11 _x0 _x1 _x2 _x3 _x4 else nmPick5b15 _x0 _x1 _x2 _x3 _x4)))
noncomputable def nmPick5 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := nmPick5b16 _x0 _x1 _x2 _x3 _x4
noncomputable def nmEntry (xs : List Nat) : Option (Entry near) := match xs with
  | [_x0,_x1,_x2,_x3] => some (nmPick4 _x0 _x1 _x2 _x3)
  | [_x0,_x1,_x2,_x3,_x4] => some (nmPick5 _x0 _x1 _x2 _x3 _x4)
  | _ => none
noncomputable def nmOK (xs : List Nat) : Bool := (nmEntry xs).any (matchesEntry xs)
theorem nmOK_sound (xs : List Nat) (ok : nmOK xs=true) :
    ∃ e : Entry near, matchesEntry xs e=true ∧ check near e.lengths e.proof=true := by
  unfold nmOK at ok
  cases eq : nmEntry xs with
  | none => simp [eq] at ok
  | some e => exact ⟨e,by simpa [eq] using ok,e.checked⟩
end AO2.Diagnostic
