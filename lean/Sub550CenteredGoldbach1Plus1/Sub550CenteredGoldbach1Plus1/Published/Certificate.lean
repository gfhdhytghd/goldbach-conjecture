import Sub550CenteredGoldbach1Plus1.Published.Joins.J32768_000
namespace AO2.Published.Certificate
set_option maxHeartbeats 0
set_option maxRecDepth 100000
noncomputable def grid : Checked z z rootWidth := t1
theorem root_exact : grid.value=999984659101 := rfl
theorem root_repriced : cost z z rootWidth grid.plan=some grid.value := grid.checked
theorem strict_cutoff_iff (n : Nat) : z+scale<2*n ↔ 33147≤n := by unfold z scale; omega
theorem root_less : grid.value<unit := by rw [root_exact]; decide
end AO2.Published.Certificate
