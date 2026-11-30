import Sub55CenteredGoldbach1Plus1.ProfileSound
import Sub55CenteredGoldbach1Plus1.FastProfiles

namespace Sub55CenteredGoldbach1Plus1.Levels

/-- Cardinality and deficits are in the same units as the length exponents. -/
structure Band (j : Nat) (r : Rat) : Prop where
  valid : j<bands
  lower : ((j*step:Nat):Rat)≤r
  upper : r≤((min ((j+1)*step) time:Nat):Rat)
  positive : 0<r

def Inputs (length : Nat) (r d : Rat) : Prop :=
  0≤d ∧ ∀ k : Nat, 0<k → k≤12 → LevelBounds ((k:Rat)*(length:Rat)) (time:Rat) r ((k:Rat)*d)

private structure Paid (blob j : Nat) (r d : Rat) : Prop where
  cap : ∀ i, i<bands → digit blob i≤60000
  budget : (digit blob j:Rat)*r≤120000*d

private theorem pay_vec {length rounded j : Nat} {r d : Rat} (hb : Band j r)
    (h : 20*(min rounded maxLength/20)≤length) (facts : Inputs length r d) :
    Paid (vec rounded) j r d := by
  have idx : min rounded maxLength/20<1339 := by unfold maxLength; omega
  have row := every_profile_row (min rounded maxLength/20) idx
  constructor
  · intro i hi
    exact digit_cap hi row
  · apply row_budget hb.valid row facts.1 hb.lower hb.upper
    intro k kp kk
    have len := Rat.natCast_le_natCast.mpr h
    exact longer_polynomial (Rat.mul_le_mul_of_nonneg_left len Rat.natCast_nonneg) (facts.2 k kp kk)

private theorem pay_three {m j : Nat} {r d : Rat} (hb : Band j r) (facts : Inputs m r d) :
    Paid (three m) j r d := by
  have eq := three_matches ⟨min (m/60) 446,by omega⟩
  unfold three
  rw [eq]
  exact pay_vec hb (by change 20*(min (60*min (m/60) 446) maxLength/20)≤m; omega) facts

theorem three_budget {m j : Nat} {r d : Rat} (hb : Band j r) (facts : Inputs m r d) :
    (digit (three m) j:Rat)*r≤120000*d := (pay_three hb facts).budget

private theorem pay_four {m j : Nat} {r d : Rat} (hb : Band j r) (facts : Inputs m r d) :
    Paid (four m) j r d := by
  have eq := four_matches ⟨min (m/1000) 27,by omega⟩
  unfold four
  rw [eq]
  exact pay_vec hb (by change 20*(min (1000*min (m/1000) 27) maxLength/20)≤m; omega) facts

theorem trilinear_test {l m n j : Nat} {r a b c : Rat} (hb : Band j r)
    (passage : enough (three l+three m+three n)=true)
    (ha : Inputs l r a) (hm : Inputs m r b) (hn : Inputs n r c) : r<a+b+c := by
  have u := pay_three hb ha
  have v := pay_three hb hm
  have w := pay_three hb hn
  rw [enough_eq] at passage
  have gain := combined_surplus (a:=three l) (b:=three m) (c:=three n) (d:=0) hb.valid
    (fun i hi => ⟨u.cap i hi,v.cap i hi,w.cap i hi,by simp [digit]⟩)
    (by simpa using passage) hb.positive u.budget v.budget w.budget
    (D:=0) (by simp [digit])
  simpa only [Rat.add_zero] using gain

theorem fourlinear_test {l m n p j : Nat} {r a b c d : Rat} (hb : Band j r)
    (passage : enough (four l+four m+four n+four p)=true)
    (hl : Inputs l r a) (hm : Inputs m r b) (hn : Inputs n r c) (hp : Inputs p r d) :
    r<a+b+c+d := by
  have u := pay_four hb hl
  have v := pay_four hb hm
  have w := pay_four hb hn
  have z := pay_four hb hp
  rw [enough_eq] at passage
  exact combined_surplus hb.valid (fun i hi => ⟨u.cap i hi,v.cap i hi,w.cap i hi,z.cap i hi⟩)
    passage hb.positive u.budget v.budget w.budget z.budget

end Sub55CenteredGoldbach1Plus1.Levels
