import Sub55CenteredGoldbach1Plus1.Envelope

namespace Sub55CenteredGoldbach1Plus1.Buchstab
set_option maxHeartbeats 0
set_option maxRecDepth 20000

private theorem fast_rows : ∀ i : Fin 225, fastLo (64+i.val)=(row (64+i.val)).lo ∧
    fastHi (64+i.val)=(row (64+i.val)).hi := by decide +kernel

private def grows (a b : Nat) : Prop := a<b →
    minOn (64+a) (64+b)≤minOn (64+a) (63+b) ∧ maxOn (64+a) (63+b)≤maxOn (64+a) (64+b)
private instance (a b : Nat) : Decidable (grows a b) := by unfold grows; infer_instance

private theorem extension_check : ∀ a b : Fin 225, grows a.val b.val := by decide +kernel

theorem range_rows {lo j hi : Nat} (first : 64≤lo) (lt : lo≤j) (jt : j≤hi) (last : hi≤288) :
    minOn lo hi ≤ (row j).lo ∧ (row j).hi ≤ maxOn lo hi := by
  induction hi with
  | zero => omega
  | succ hi ih =>
    by_cases eq : j=hi+1
    · have e := fast_rows ⟨j-64,by omega⟩
      simp only [show 64+(j-64)=j by omega] at e
      subst j
      unfold minOn maxOn
      omega
    · have prev := ih (by omega) (by omega)
      have ext := extension_check ⟨lo-64,by omega⟩ ⟨hi+1-64,by omega⟩ (by change lo-64<hi+1-64; omega)
      simp only [show 64+(lo-64)=lo by omega,show 64+(hi+1-64)=hi+1 by omega,
        show 63+(hi+1-64)=hi by omega] at ext
      exact ⟨Nat.le_trans ext.1 prev.1,Nat.le_trans prev.2 ext.2⟩

theorem bracket_envelope {lo j hi : Nat} (first : 64≤lo) (lt : lo≤min 288 j)
    (jt : min 288 j≤hi) (last : hi≤288) {t : Rat} (t0 : 0≤t) (t1 : t≤1) :
    Within (value j t) (minOn lo hi:Rat) (maxOn lo hi:Rat) := by
  have r := range_rows first lt jt last
  have same : row (min 288 j)=row j := by simp [row]
  rw [same] at r
  exact weaken (fine_envelope j (by omega) t t0 t1)
    (Rat.natCast_le_natCast.mpr r.1) (Rat.natCast_le_natCast.mpr r.2)

end Sub55CenteredGoldbach1Plus1.Buchstab
