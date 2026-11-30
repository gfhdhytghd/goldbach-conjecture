import Sub550CenteredGoldbach1Plus1.Diagnostic.Joins.J32768_000
namespace AO2.Diagnostic.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable def grid : Checked z z rootWidth := t1
theorem root_exact : grid.value=1032510089690 := rfl
theorem root_repriced : cost z z rootWidth grid.plan=some grid.value := grid.checked
theorem strict_cutoff_iff (n : Nat) : z+scale<2*n ↔ 33000≤n := by unfold z scale; omega
theorem root_exceeds : unit<grid.value := by rw [root_exact]; decide
end AO2.Diagnostic.Certificate
