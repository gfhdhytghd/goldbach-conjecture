namespace AD2

/-- All coordinates are integer multiples of one common rational mesh.
'h' is the exponent 1/2 in mesh units. The result is twice the excess over 1. -/
def twiceBandExcess (h a l p z : Int) (useRH retainUnits : Bool) : Int :=
  let gain := if retainUnits then z else max 0 (z-l)
  let speed := p + max 0 (p-h)
  let elementary := min (2*l-gain) (speed-2*gain)
  if useRH then min elementary (speed+p-a-gain) else elementary

def twiceCharacterExcess (h a l p z : Int) (retainUnits : Bool) : Int :=
  let gain := if retainUnits then z else max 0 (z-l)
  min (twiceBandExcess h a l p z true retainUnits) (max (l-gain) (2*l-a))

theorem character_patch : twiceCharacterExcess 64 66 32 80 48 true = -2 ∧
    twiceCharacterExcess 64 66 32 80 48 false = 16 := by decide

theorem expanded_saving_iff (h a l p z eta : Int) :
    twiceBandExcess h a l p z true false < -(2*eta) ↔ let gain := max 0 (z-l)
    let speed := p + max 0 (p-h)
    2*l+2*eta < gain ∨ speed+2*eta < 2*gain ∨ speed+p-a+2*eta < gain := by
  simp only [twiceBandExcess, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem unit_edge_frontier {h a p z : Int} (speed : 0 ≤ p ∧ p ≤ h) (level : 0 ≤ z) :
    twiceBandExcess h a 0 p z true false = min (min 0 (p-z)) (2*p-a) - z ∧
    twiceBandExcess h a 0 p z false false = min 0 (p-z) - z := by
  simp only [twiceBandExcess, Bool.false_eq_true, ite_false, ite_true]
  omega

/-- On a dyadic Möbius factor A=N^alpha the scalar window has some admissible
speed exactly when alpha+2*beta<1. 'h' is half of the total exponent. -/
theorem scalar_window_exists {h a b l : Int} (sumAB : a+b = h+l) (nonneg : 0 ≤ h) :
    (∃ p : Int, l ≤ p ∧ p ≤ l+h ∧ 2*p < a) ↔ a+2*b < 2*h := by
  constructor
  · rintro ⟨p,hp,_,ha⟩; omega
  · intro hab; exact ⟨l,by omega,by omega,by omega⟩

theorem long_mangoldt_no_scalar {h a b l p : Int}
    (sumAB : a+b = h+l) (positive : 0 ≤ a) (long : h ≤ b) (active : l ≤ p) : a ≤ 2*p := by
  omega

theorem ridge_witness : twiceBandExcess 64 32 0 64 0 true false = 0 ∧
    twiceBandExcess 64 66 32 32 0 true false = -2 := by decide

theorem sparse_level_example : twiceBandExcess 64 32 0 16 48 false false = -80 := by decide

end AD2
