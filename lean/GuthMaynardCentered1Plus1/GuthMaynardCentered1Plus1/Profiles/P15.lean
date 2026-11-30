import GuthMaynardCentered1Plus1.Profiles

namespace GuthMaynardCentered1Plus1.Levels
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem p720 : ∀ j : Fin 48, rowOK (20*(720+j.val)) time bands 0 (vectors[720+j.val]!) = true := by decide +kernel

end GuthMaynardCentered1Plus1.Levels
