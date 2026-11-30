import GuthMaynardCentered1Plus1.Profiles

namespace GuthMaynardCentered1Plus1.Levels
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem p144 : ∀ j : Fin 48, rowOK (20*(144+j.val)) time bands 0 (vectors[144+j.val]!) = true := by decide +kernel

end GuthMaynardCentered1Plus1.Levels
