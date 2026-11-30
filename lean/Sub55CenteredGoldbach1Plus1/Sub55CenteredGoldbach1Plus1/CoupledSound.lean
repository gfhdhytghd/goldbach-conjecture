import Sub55CenteredGoldbach1Plus1.Product
import Sub55CenteredGoldbach1Plus1.CoupledLookup

namespace Sub55CenteredGoldbach1Plus1.Coupled
open Levels

theorem audit_band (knots : List Nat) {start j : Nat} {runs : List Run}
    (ha : audit knots start runs = true) (lo : start≤j) (hi : j<bands) :
    ∃ d, balancedCover knots.length d = true ∧ d.multiplicity*den < fare (blobs knots d) j := by
  induction runs generalizing start with
  | nil =>
    simp [audit] at ha
    omega
  | cons h rest ih =>
    simp only [audit,Bool.and_eq_true,List.all_eq_true,List.mem_range] at ha
    by_cases z : j<h.stop
    · refine ⟨h.dual, ha.1.1.2, ?_⟩
      have b := ha.1.2 (j-start) (by omega)
      simpa [show start+(j-start)=j by omega] using b
    · exact ih ha.2 (by omega)

private theorem next_incidence (ms : List Nat) (i : Nat) :
    incidence i (ms.map (·/2)) = incidence (i+1) ms := by
  induction ms with
  | nil => rfl
  | cons h t ih =>
    simp only [incidence,List.map_cons,List.filter_cons] at *
    rw [Nat.testBit_div_two]
    split <;> simp_all

private theorem sum_select_cons (x : Rat) (xs : List Rat) (ms : List Nat) :
    (ms.map (selectRat (x::xs))).sum =
      (incidence 0 ms : Rat)*x + ((ms.map (·/2)).map (selectRat xs)).sum := by
  induction ms with
  | nil => simp [incidence]; grind
  | cons m rest ih =>
    have nc : incidence 0 (m::rest) = (if m.testBit 0 then 1 else 0) + incidence 0 rest := by
      simp only [incidence,List.filter_cons]
      split <;> simp <;> omega
    simp only [List.map_cons,List.sum_cons,nc]
    rw [ih]
    change (if m.testBit 0 then x else 0) + selectRat xs (m/2) + _ = _
    split <;> simp_all only [↓reduceIte,Nat.zero_add,Rat.natCast_add,Rat.natCast_ofNat] <;> grind

theorem fractional_cover (xs : List Rat) (ms : List Nat) (d : Nat)
    (uniform : ∀ i, i<xs.length → incidence i ms=d) :
    (ms.map (selectRat xs)).sum = (d:Rat)*xs.sum := by
  induction xs generalizing ms with
  | nil =>
    have hz : (ms.map (selectRat [])).sum=0 := by
      clear uniform
      induction ms <;> simp_all [selectRat] <;> grind
    simp [hz]
  | cons x xs ih =>
    rw [sum_select_cons,uniform 0 (by simp)]
    rw [ih (ms.map (·/2))]
    · simp only [List.sum_cons]; grind
    · intro i hi
      rw [next_incidence]
      exact uniform (i+1) (by simp; omega)

private theorem sum_budgets (ms : List Nat) (q : Nat → Nat) (D : Nat → Rat) (r : Rat)
    (pay : ∀ m∈ms, (q m:Rat)*r ≤ 120000*D m) :
    (((ms.map q).sum:Nat):Rat)*r ≤ 120000*(ms.map D).sum := by
  induction ms with
  | nil => simp
  | cons m rest ih =>
    have first := pay m (by simp)
    have tail := ih (fun n hn => pay n (by simp [hn]))
    simp only [List.map_cons,List.sum_cons,Rat.natCast_add]
    grind

/-- Every paid subset is the product of those original factors, on the
same ordinate set. Multiplicities cannot count any deficit twice for free. -/
theorem joint_surplus {knots : List Nat} {deficits : List Rat} {j : Nat} {r : Rat}
    (known : accepts knots = true) (size : deficits.length=knots.length) (band : Band j r)
    (inputs : ∀ m, Inputs (240*selectNat knots m) r (selectRat deficits m)) :
    r < deficits.sum := by
  obtain ⟨t,eq⟩ := accepts_checked known
  have a := t.checked
  rw [←eq] at a
  obtain ⟨d,inc,gain⟩ := audit_band knots a (Nat.zero_le _) band.valid
  simp only [balancedCover,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    beq_iff_eq] at inc
  have uniform := fractional_cover deficits d.masks d.multiplicity (by simpa [size] using inc.2)
  let q := fun m => digit (three (240*selectNat knots m)) j
  have num : d.multiplicity*120000 < (d.masks.map q).sum := by
    simpa [den,fare,blobs,q,List.map_map,Function.comp_def] using gain
  have lower := Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr num) band.positive
  have upper := sum_budgets d.masks q (selectRat deficits) r
    (fun m _ => three_budget band (inputs m))
  rw [uniform] at upper
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at lower
  have dp := Rat.natCast_pos.mpr inc.1
  apply Rat.lt_of_mul_lt_mul_left (c:=((d.multiplicity:Rat)*120000)) _ (by grind)
  grind

end Sub55CenteredGoldbach1Plus1.Coupled
