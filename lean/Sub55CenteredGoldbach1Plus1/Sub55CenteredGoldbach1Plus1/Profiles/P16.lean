import Sub55CenteredGoldbach1Plus1.Profiles

namespace Sub55CenteredGoldbach1Plus1.Levels
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem p768 : ∀ j : Fin 48, rowOK (20*(768+j.val)) time bands 0 (vectors[768+j.val]!) = true := by decide +kernel

end Sub55CenteredGoldbach1Plus1.Levels
