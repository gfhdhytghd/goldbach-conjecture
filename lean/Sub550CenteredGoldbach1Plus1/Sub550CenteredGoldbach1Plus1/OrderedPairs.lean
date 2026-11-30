import Sub550CenteredGoldbach1Plus1.PowerWindows

namespace AO2Transfer

def orderedPairs (n H : Nat) := (allCentered n H).map fun p => (p,n-p)

theorem mem_orderedPairs {p q n H : Nat} : (p,q)∈orderedPairs n H ↔
    Nat.Prime p ∧ Nat.Prime q ∧ p+q=n ∧
    (2*(p:Int)-(n:Int)).natAbs≤2*H ∧ (2*(q:Int)-(n:Int)).natAbs≤2*H := by
  constructor
  · intro h
    obtain ⟨a,ha,e⟩ := List.mem_map.mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨b,ap,bp,ab,ac,bc⟩ := mem_allCentered.mp ha
    have hq : b=q := by omega
    exact ⟨e.1 ▸ ap,hq ▸ bp,by omega,e.1 ▸ ac,hq ▸ bc⟩
  · rintro ⟨a,b,s,u,v⟩
    exact List.mem_map.mpr ⟨p,mem_allCentered.mpr ⟨q,a,b,s.symm,u,v⟩,by simp [show n-p=q by omega]⟩

theorem ordered_count (n H : Nat) : (orderedPairs n H).length=(allCentered n H).length :=
  List.length_map _

theorem ordered_nodup (n H : Nat) : (orderedPairs n H).Nodup :=
  List.Pairwise.map (fun p : Nat => (p,n-p))
    (fun _ _ different equal => different (congrArg Prod.fst equal)) (distinct_allCentered n H)

theorem swap_ordered {n H p q : Nat} (h : (p,q)∈orderedPairs n H) : (q,p)∈orderedPairs n H := by
  obtain ⟨a,b,e,c,d⟩ := mem_orderedPairs.mp h
  exact mem_orderedPairs.mpr ⟨b,a,by omega,d,c⟩

def orderedAt (lower den n d : Nat) : Prop :=
  ∃ M>0, ∀ A, ∃ C>0, ∃ x₀, ∀ x≥x₀, ∀ H, rangeAt lower den n d x H →
    (deficient x H (representationFloor x H M)).length*(logSize x)^A≤C*H ∧
    ∀ N, x<N → N≤x+H → N%2=0 → N∉deficient x H (representationFloor x H M) →
      representationFloor x H M≤(orderedPairs N H).length ∧ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧
        p+q=N ∧ (2*(p:Int)-(N:Int)).natAbs≤2*H ∧ (2*(q:Int)-(N:Int)).natAbs≤2*H

theorem ordered_of_centered {lower den n d : Nat} (result : centeredAt lower den n d) :
    orderedAt lower den n d := by
  obtain ⟨M,m,h⟩ := result
  refine ⟨M,m,?_⟩
  intro A
  obtain ⟨C,c,x₀,u⟩ := h A
  refine ⟨C,c,x₀,?_⟩
  intro x hx H width
  obtain ⟨small,good⟩ := u x hx H width
  refine ⟨small,?_⟩
  intro N l r parity outside
  obtain ⟨count,p,q,hp,hq,add,lc,rc⟩ := good N l r parity outside
  exact ⟨by simpa only [ordered_count] using count,p,q,hp,hq,add.symm,lc,rc⟩

/-- Discard the shorter windows while keeping the multiplicity constant and
all logarithmic exceptional-set estimates for the remaining widths. -/
theorem ordered_higher {lower higher den n d : Nat} (le : lower≤higher)
    (result : orderedAt lower den n d) : orderedAt higher den n d := by
  obtain ⟨M,positive,all⟩ := result
  refine ⟨M,positive,?_⟩
  intro A
  obtain ⟨C,c,x₀,estimates⟩ := all A
  refine ⟨C,c,x₀+1,?_⟩
  intro x hx H range
  obtain ⟨hd,hdn,lowerBound,size,upper⟩ := range
  have dBound := Nat.le_trans (Nat.mul_le_mul_right d le) lowerBound
  have power := Nat.pow_le_pow_right (show 0<x by omega) le
  exact estimates x (by omega) H ⟨hd,hdn,dBound,Nat.lt_of_le_of_lt power size,upper⟩

/-- At the endpoint the two integer powers select exactly the floor of the
rational power. The bound counts each ordered pair once. -/
def orderedEndpoint (numerator denominator : Nat) : Prop :=
  ∃ M>0, ∀ A, ∃ C>0, ∃ x₀, ∀ x≥x₀, ∀ H,
    H^denominator≤x^numerator → x^numerator<(H+1)^denominator →
    (deficient x H (representationFloor x H M)).length*(logSize x)^A≤C*H ∧
    ∀ N, x<N → N≤x+H → N%2=0 → N∉deficient x H (representationFloor x H M) →
      representationFloor x H M≤(orderedPairs N H).length ∧ ∃ p q, Nat.Prime p ∧ Nat.Prime q ∧
        p+q=N ∧ (2*(p:Int)-(N:Int)).natAbs≤2*H ∧ (2*(q:Int)-(N:Int)).natAbs≤2*H

theorem endpoint_of_ordered {s d : Nat} (den : 0<d) (upper : s<d) (result : orderedAt s d s d) :
    orderedEndpoint s d := by
  obtain ⟨M,hm,input⟩ := result
  refine ⟨M,hm,?_⟩
  intro A
  obtain ⟨C,hC,x₀,windows⟩ := input A
  exact ⟨C,hC,x₀,fun x hx H lo hi => windows x hx H ⟨den,upper,Nat.le_of_eq (Nat.mul_comm s d),hi,lo⟩⟩

end AO2Transfer
