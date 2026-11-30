import GuthMaynardCentered1Plus1.Profiles

namespace GuthMaynardCentered1Plus1.Levels
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem p576 : ∀ j : Fin 48, rowOK (20*(576+j.val)) time bands 0 (vectors[576+j.val]!) = true := by decide +kernel

end GuthMaynardCentered1Plus1.Levels
