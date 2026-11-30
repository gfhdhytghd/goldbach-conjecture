import Sub55CenteredGoldbach1Plus1.Levels
namespace Sub55CenteredGoldbach1Plus1.Obstruction
open Levels

/-- n counts length eighths, with repetitions allowed. In particular this
tests every power of every subproduct and every nonnegative integer monomial. -/
theorem all_monomials (n : Nat) {τ : Rat} (time : 9/20 ≤ τ) :
    LevelBounds ((n:Rat)/8) τ (3/10) (3*(n:Rat)/80) := by
  by_cases big : 4 ≤ n
  · have h := Rat.natCast_le_natCast.mpr big
    have long : (3/10:Rat) ≤ 2*(3*(n:Rat)/80) := by grind
    exact ⟨.inl long,.inl long,.inl long⟩
  · have h := Rat.natCast_le_natCast.mpr (show n≤3 by omega)
    exact ⟨.inr (by grind),.inr (by grind),.inr (.inr (by grind))⟩

/-- The exact endpoint obstruction persists on a relative open
neighborhood for theta = 1099/2000. Deficits stay fixed throughout it. -/
theorem perturbed_monomials (n : Nat) {p τ : Rat}
    (time : 901/2000 ≤ τ) (upper : p ≤ (n:Rat)*(1/8+1/10000)) :
    LevelBounds p τ (3/10) (3*(n:Rat)/80) := by
  by_cases big : 4 ≤ n
  · have h := Rat.natCast_le_natCast.mpr big
    have long : (3/10:Rat) ≤ 2*(3*(n:Rat)/80) := by grind
    exact ⟨.inl long,.inl long,.inl long⟩
  · have h := Rat.natCast_le_natCast.mpr (show n≤3 by omega)
    exact ⟨.inr (by grind),.inr (by grind),.inr (.inr (by grind))⟩

def monomial (powers eighths : List Nat) : Nat :=
  ((powers.zip eighths).map (fun (k,w) => k*w)).sum

theorem arbitrary_powers (ks ws : List Nat) {τ : Rat} (h : 9/20≤τ) :
    LevelBounds ((monomial ks ws:Rat)/8) τ (3/10) (3*(monomial ks ws:Rat)/80) :=
  all_monomials _ h

def deficits (ws : List Nat) : List Rat := ws.map fun (w : Nat) => 3*(w:Rat)/80

theorem fixed_mass (ws : List Nat) : (deficits ws).sum = 3*(ws.sum:Rat)/80 := by
  induction ws with
  | nil => decide +kernel
  | cons a t ih =>
    change 3*(a:Rat)/80 + (deficits t).sum = _
    rw [ih,List.sum_cons,Rat.natCast_add]
    grind

theorem no_strict_surplus (ws : List Nat) (total : ws.sum=8) :
    ¬(3/10:Rat) < (deficits ws).sum := by rw [fixed_mass,total]; decide +kernel

/-- Each word totals one. The last two words also have a subgroup of
length exactly 1/2, strictly inside the far Type II interval. -/
theorem endpoint_examples :
    [3,3,2].sum = 8 ∧ [1,1,1,2,3].sum = 8 ∧
    [1,1,1,1,1,1,2].sum = 8 ∧ (9/20:Rat)<(1+3)/8 ∧ ((1+3)/8:Rat)<11/20 :=
  by decide +kernel

/-- At sub-0.55 the obstruction can be strictly inside l < 1/4.
Two length 1201/3200 factors and one length 399/1600 factor are tested
at all monomials. a counts copies of the first two, b of the third. -/
theorem inner_strip (a b : Nat) :
    LevelBounds ((a:Rat)*(1201/3200)+(b:Rat)*(399/1600)) (901/2000) (3/10)
      ((a:Rat)*(9/80)+(b:Rat)*(3/40)) := by
  by_cases big : 4≤3*a+2*b
  · have h := Rat.natCast_le_natCast.mpr big
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at h
    have long : (3/10:Rat) ≤ 2*((a:Rat)*(9/80)+(b:Rat)*(3/40)) := by grind
    exact ⟨.inl long,.inl long,.inl long⟩
  · have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold LevelBounds <;> decide +kernel

theorem inner_strip_data :
    (2*(1201/3200)+399/1600 : Rat)=1 ∧ (399/1600:Rat)<1/4 ∧
    (2*(9/80)+3/40:Rat)=3/10 := by decide +kernel

end Sub55CenteredGoldbach1Plus1.Obstruction
