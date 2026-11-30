import Sub55CenteredGoldbach1Plus1.Profiles

namespace Sub55CenteredGoldbach1Plus1.Levels
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem p288 : ∀ j : Fin 48, rowOK (20*(288+j.val)) time bands 0 (vectors[288+j.val]!) = true := by decide +kernel

end Sub55CenteredGoldbach1Plus1.Levels
