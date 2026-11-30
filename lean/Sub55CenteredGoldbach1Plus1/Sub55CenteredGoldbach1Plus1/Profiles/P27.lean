import Sub55CenteredGoldbach1Plus1.Profiles

namespace Sub55CenteredGoldbach1Plus1.Levels
set_option maxHeartbeats 0
set_option maxRecDepth 20000

theorem p1296 : ∀ j : Fin 43, rowOK (20*(1296+j.val)) time bands 0 (vectors[1296+j.val]!) = true := by decide +kernel

end Sub55CenteredGoldbach1Plus1.Levels
