import Sub550CenteredGoldbach1Plus1.Published.Rows.HS0000
import Sub550CenteredGoldbach1Plus1.Dispatch
namespace AO2.Published
open AO2.Profile
set_option maxRecDepth 100000
set_option maxHeartbeats 0
noncomputable def hsPick3 (_x0 _x1 _x2 : Nat) : Entry far := hsE0
noncomputable def hsEntry (xs : List Nat) : Option (Entry far) := match xs with
  | [_x0,_x1,_x2] => some (hsPick3 _x0 _x1 _x2)
  | _ => none
noncomputable def hsOK (xs : List Nat) : Bool := (hsEntry xs).any (matchesEntry xs)
theorem hsOK_sound (xs : List Nat) (ok : hsOK xs=true) :
    ∃ e : Entry far, matchesEntry xs e=true ∧ check far e.lengths e.proof=true := by
  unfold hsOK at ok
  cases eq : hsEntry xs with
  | none => simp [eq] at ok
  | some e => exact ⟨e,by simpa [eq] using ok,e.checked⟩
end AO2.Published
