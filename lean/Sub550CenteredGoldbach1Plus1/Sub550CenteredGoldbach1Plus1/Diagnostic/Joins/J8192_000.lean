import Sub550CenteredGoldbach1Plus1.Diagnostic.Joins.J4096_000
import Sub550CenteredGoldbach1Plus1.Diagnostic.Tiles.B0096
import Sub550CenteredGoldbach1Plus1.Diagnostic.Tiles.B0844
import Sub550CenteredGoldbach1Plus1.Diagnostic.Tiles.B1048
namespace AO2.Diagnostic.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable def t16 : Checked 5999 5999 8192 := join (by decide) t64 t65 t66 t67
noncomputable def t18 : Checked 14191 5999 8192 := join (by decide) t72 t73 t74 t75
noncomputable def t19 : Checked 14191 14191 8192 := join (by decide) t76 t77 t78 t79
noncomputable def t24 : Checked 22383 5999 8192 := join (by decide) t96 t97 t98 t99
noncomputable def t25 : Checked 22383 14191 8192 := join (by decide) t100 t101 t102 t103
end AO2.Diagnostic.Certificate
