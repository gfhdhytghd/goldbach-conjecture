import Sub55CenteredGoldbach1Plus1.RangeBounds

namespace Sub55CenteredGoldbach1Plus1.Buchstab
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem finite_good : ∀ i : Fin 225, high (64+i.val)≤1000000 := by decide +kernel
private theorem anchor_good : ∀ i : Fin 161,
    64000000≤left (128+i.val) ∧ right (128+i.val)≤1000000*(((128+i.val:Nat):Rat)-64) ∧
    7*high (128+i.val)≤4000000 := by decide +kernel

theorem value_le_one {j : Nat} (hj : 64≤j) {t : Rat} (t0 : 0≤t) (t1 : t≤1)
    {q : Rat} (hq : value j t q) : q≤1000000 := by
  have h := (fine_envelope j hj t t0 t1).2 q hq
  have check := finite_good ⟨min 288 j-64,by omega⟩
  simp only [show 64+(min 288 j-64)= min 288 j by omega,high,row,
    show min 288 (min 288 j)=min 288 j by omega] at check
  exact Rat.le_trans h check

private theorem residual_anchors {j : Nat} (hj : 128≤j) :
    64000000≤left j ∧ right j≤1000000*((j:Rat)-64) ∧ 7*high j≤4000000 := by
  by_cases cut : j≤288
  · have h := anchor_good ⟨j-128,by omega⟩
    simpa only [show 128+(j-128)=j by omega] using h
  · have bigger : 288≤(j:Rat) := Rat.natCast_le_natCast.mpr (by omega : 288≤j)
    have eq : row j=row 288 := by simp only [row,Nat.min_eq_left (by omega : 288≤j),Nat.min_self]
    have lowTail : low 288=560688 := by decide +kernel
    have highTail : high 288=561664 := by decide +kernel
    have eqh : high j=high 288 := congrArg (fun v : Row => (v.hi:Rat)) eq
    simp only [left,right,show ¬j<288 by omega,↓reduceIte,eqh,lowTail,highTail]
    grind

/-- Three extra density inequalities used by the quadrature. The cut values
are in millionths. The last implication includes the terminal-prime credit. -/
theorem supplemental {j : Nat} (hj : 128≤j) {t : Rat} (t0 : 0≤t) (t1 : t≤1) :
    (∀ q, value j t q → 7*q≤4000000 ∧ ((j:Rat)+t)*q≤1000000*((j:Rat)+t-64)) ∧
    (∀ q, ((j:Rat)+t)*q<64000000 → value j t q) := by
  have a := residual_anchors hj
  have mv := mass_and_value j (by omega) t t0 t1
  have hh := finite_good ⟨min 288 (j-64)-64,by omega⟩
  simp only [show 64+(min 288 (j-64)-64)= min 288 (j-64) by omega,high,row,
    show min 288 (min 288 (j-64))=min 288 (j-64) by omega] at hh
  have lag : lagH j≤1000000 := by
    simp only [lagH,show ¬j<128 by omega,↓reduceIte]
    exact hh
  have lower : 0≤lagL j := by
    simp only [lagL,show ¬j<128 by omega,↓reduceIte,low]
    exact Rat.natCast_nonneg
  have H := Rat.mul_le_mul_of_nonneg_left lag t0
  have J := Rat.mul_nonneg t0 lower
  constructor
  · intro q test
    have cut := mv.2.2 q test
    have massUpper := mv.1.2 (((j:Rat)+t)*q) test
    grind
  · intro q below
    change mass j t (((j:Rat)+t)*q)
    apply mv.1.1
    grind

end Sub55CenteredGoldbach1Plus1.Buchstab
