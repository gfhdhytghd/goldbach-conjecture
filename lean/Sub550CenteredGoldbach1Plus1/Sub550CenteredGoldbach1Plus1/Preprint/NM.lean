import Sub550CenteredGoldbach1Plus1.Preprint.Rows.NM0000
import Sub550CenteredGoldbach1Plus1.Preprint.Rows.NM0001
import Sub550CenteredGoldbach1Plus1.Preprint.Rows.NM0002
import Sub550CenteredGoldbach1Plus1.Dispatch
namespace AO2.Preprint
open AO2.Profile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable def nmPick4b0 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<8640 then nmE4 else nmE5)
noncomputable def nmPick4b1 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<8400 then nmE3 else (if _x0<7680 then nmE4 else (if _x0<7920 then nmPick4b0 _x0 _x1 _x2 _x3 else nmE5)))
noncomputable def nmPick4b2 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<7440 then (if _x0<7200 then nmE6 else nmE3) else nmE7)
noncomputable def nmPick4b3 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<7680 then (if _x0<7440 then (if _x1<10320 then nmE8 else nmE9) else nmE10) else nmE11)
noncomputable def nmPick4b4 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x2<12000 then (if _x0<8880 then (if _x2<11280 then nmE0 else nmE1) else nmE2) else (if _x1<9120 then (if _x2<13440 then nmPick4b1 _x0 _x1 _x2 _x3 else nmPick4b2 _x0 _x1 _x2 _x3) else (if _x2<13200 then nmPick4b3 _x0 _x1 _x2 _x3 else nmE8)))
noncomputable def nmPick4 (_x0 _x1 _x2 _x3 : Nat) : Entry near := nmPick4b4 _x0 _x1 _x2 _x3
noncomputable def nmPick5b0 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6720 then nmE13 else (if _x3<7920 then nmE14 else nmE15))
noncomputable def nmPick5b1 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<7920 then nmE17 else nmE18)
noncomputable def nmPick5b2 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<7200 then nmE18 else nmE17)
noncomputable def nmPick5b3 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7680 then (if _x1<6720 then nmE16 else (if _x1<6960 then nmPick5b1 _x0 _x1 _x2 _x3 _x4 else nmPick5b2 _x0 _x1 _x2 _x3 _x4)) else (if _x1<6720 then nmE19 else nmE20))
noncomputable def nmPick5b4 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6720 then nmE13 else nmE14)
noncomputable def nmPick5b5 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x0<6480 then (if _x1<6960 then (if _x1<6720 then nmE21 else nmE22) else nmE22) else (if _x1<6960 then (if _x0<6720 then nmPick5b4 _x0 _x1 _x2 _x3 _x4 else nmE14) else nmE14))
noncomputable def nmPick5b6 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6480 then (if _x1<6240 then nmE23 else (if _x2<7200 then nmE24 else nmE25)) else (if _x2<7200 then (if _x2<6960 then nmE26 else nmE27) else nmE28))
noncomputable def nmPick5b7 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7920 then (if _x1<6240 then (if _x3<8640 then nmE29 else nmE30) else nmE31) else (if _x2<8160 then (if _x3<8640 then nmE29 else nmE30) else nmE29))
noncomputable def nmPick5b8 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7440 then (if _x1<6240 then nmE32 else nmE33) else nmE30)
noncomputable def nmPick5b9 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<8400 then nmE35 else nmE36)
noncomputable def nmPick5b10 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<7680 then nmE38 else nmE39)
noncomputable def nmPick5b11 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<12960 then (if _x3<11760 then (if _x1<6240 then nmE32 else nmE33) else (if _x3<12480 then nmE34 else nmPick5b9 _x0 _x1 _x2 _x3 _x4)) else (if _x3<13920 then (if _x1<7200 then nmE37 else nmPick5b10 _x0 _x1 _x2 _x3 _x4) else nmE37))
noncomputable def nmPick5b12 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<8400 then (if _x2<7200 then (if _x0<6480 then nmE12 else nmPick5b0 _x0 _x1 _x2 _x3 _x4) else (if _x0<6240 then nmPick5b3 _x0 _x1 _x2 _x3 _x4 else nmPick5b5 _x0 _x1 _x2 _x3 _x4)) else (if _x3<9120 then (if _x2<7440 then nmPick5b6 _x0 _x1 _x2 _x3 _x4 else nmPick5b7 _x0 _x1 _x2 _x3 _x4) else (if _x3<9840 then nmPick5b8 _x0 _x1 _x2 _x3 _x4 else nmPick5b11 _x0 _x1 _x2 _x3 _x4)))
noncomputable def nmPick5 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := nmPick5b12 _x0 _x1 _x2 _x3 _x4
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
end AO2.Preprint
