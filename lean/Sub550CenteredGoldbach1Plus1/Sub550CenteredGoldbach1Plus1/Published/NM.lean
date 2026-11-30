import Sub550CenteredGoldbach1Plus1.Published.Rows.NM0000
import Sub550CenteredGoldbach1Plus1.Published.Rows.NM0001
import Sub550CenteredGoldbach1Plus1.Dispatch
namespace AO2.Published
open AO2.Profile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable def nmPick4b0 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<8640 then (if _x1<9600 then nmE0 else (if _x0<8400 then nmE1 else nmE0)) else nmE2)
noncomputable def nmPick4b1 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<9840 then nmE4 else (if _x1<10080 then nmE4 else (if _x1<10320 then nmE4 else nmE5)))
noncomputable def nmPick4b2 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x1<8880 then (if _x2<12240 then nmE6 else nmE7) else (if _x0<8400 then nmE8 else nmE6))
noncomputable def nmPick4b3 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x0<7200 then nmE9 else nmE10)
noncomputable def nmPick4b4 (_x0 _x1 _x2 _x3 : Nat) : Entry near := (if _x2<11520 then (if _x0<8880 then (if _x1<9360 then nmE0 else nmPick4b0 _x0 _x1 _x2 _x3) else nmE3) else (if _x2<13200 then (if _x0<7920 then nmPick4b1 _x0 _x1 _x2 _x3 else nmPick4b2 _x0 _x1 _x2 _x3) else (if _x1<8880 then nmPick4b3 _x0 _x1 _x2 _x3 else nmE11)))
noncomputable def nmPick4 (_x0 _x1 _x2 _x3 : Nat) : Entry near := nmPick4b4 _x0 _x1 _x2 _x3
noncomputable def nmPick5b0 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6720 then nmE12 else (if _x2<7200 then nmE13 else nmE14))
noncomputable def nmPick5b1 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<6480 then nmE17 else (if _x1<6720 then nmE18 else nmE19))
noncomputable def nmPick5b2 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7920 then nmE20 else (if _x2<8160 then (if _x3<8400 then nmE20 else nmE21) else (if _x3<8400 then nmE20 else nmE21)))
noncomputable def nmPick5b3 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x2<7200 then nmE22 else nmE23)
noncomputable def nmPick5b4 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x1<7920 then nmE26 else nmE27)
noncomputable def nmPick5b5 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<9840 then nmE24 else (if _x3<10560 then (if _x3<10320 then nmE24 else nmE25) else (if _x0<9360 then nmPick5b4 _x0 _x1 _x2 _x3 _x4 else nmE28)))
noncomputable def nmPick5b6 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := (if _x3<8160 then (if _x2<7440 then (if _x0<6480 then nmPick5b0 _x0 _x1 _x2 _x3 _x4 else nmE15) else (if _x1<6720 then nmE12 else nmE16)) else (if _x3<8640 then (if _x2<7440 then nmPick5b1 _x0 _x1 _x2 _x3 _x4 else nmPick5b2 _x0 _x1 _x2 _x3 _x4) else (if _x3<9360 then nmPick5b3 _x0 _x1 _x2 _x3 _x4 else nmPick5b5 _x0 _x1 _x2 _x3 _x4)))
noncomputable def nmPick5 (_x0 _x1 _x2 _x3 _x4 : Nat) : Entry near := nmPick5b6 _x0 _x1 _x2 _x3 _x4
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
end AO2.Published
