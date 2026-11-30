import Sub550CenteredGoldbach1Plus1.Levels

namespace AO2.Obstruction
open AO2.Levels

/-- At the landmark the full translated catalogue is feasible on an open
set of three-prime terminal words. This includes every mixed monomial. -/
theorem terminal_monomial (a b c : Rat) (ha : a≤11/32) (hb : b≤11/32) (hc : c≤11/32)
    (i j k : Nat) :
    let p := (i:Rat)*a+(j:Rat)*b+(k:Rat)*c
    let v := ((i+j+k:Nat):Rat)/10
    let r : Rat := 3/10
    let h : Rat := 9/20
    Bounds p h r v ∧ GM p h r v ∧
      (∀ n : Nat, r≤2*v ∨ r≤h+(n:Rat)*(8*v-2*p)) ∧
      (5*h≤6*p → r≤2*v) := by
  dsimp only
  by_cases large : 2≤i+j+k
  · have hn := Rat.natCast_le_natCast.mpr large
    have h : (3:Rat)/10≤2*(((i+j+k:Nat):Rat)/10) := by grind
    exact ⟨⟨.inl h,.inl h,fun _ => .inl h⟩,.inl h,fun _ => .inl h,fun _ => h⟩
  · have opts : (i=0 ∧ j=0 ∧ k=0) ∨ (i=1 ∧ j=0 ∧ k=0) ∨
        (i=0 ∧ j=1 ∧ k=0) ∨ (i=0 ∧ j=0 ∧ k=1) := by omega
    have single (x : Rat) (hx : x≤11/32) :
        Bounds x (9/20) (3/10) (1/10) ∧ GM x (9/20) (3/10) (1/10) ∧
        (∀ n : Nat, (3:Rat)/10≤2*(1/10) ∨ 3/10≤9/20+(n:Rat)*(8*(1/10)-2*x)) ∧
        (5*((9:Rat)/20)≤6*x → (3:Rat)/10≤2*(1/10)) := by
      refine ⟨⟨.inr (by grind),.inr (by grind),fun _ => .inr (.inr (by grind))⟩,
              .inr (.inr (by grind)),?_,by grind⟩
      intro n
      have nn := Rat.mul_nonneg (Rat.natCast_nonneg (a:=n)) (show 0≤8*(1/10:Rat)-2*x by grind)
      exact .inr (by grind)
    rcases opts with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
    · refine ⟨⟨.inr (by grind),.inr (by grind),fun _ => .inr (.inr (by grind))⟩,
          .inr (.inr (by grind)),fun _ => .inr (by grind),by grind⟩
    · simpa [Rat.zero_add,Rat.add_zero] using single a ha
    · simpa [Rat.zero_add,Rat.add_zero] using single b hb
    · simpa [Rat.zero_add,Rat.add_zero] using single c hc

theorem terminal_geometry (a b c : Rat) (sum : a+b+c=1)
    (ha : a≤11/32) (hb : b≤11/32) (hc : c≤11/32) :
    5/16≤a ∧ 5/16≤b ∧ 5/16≤c ∧ a+b>1/2 ∧ a+3*b>1 ∧
    11/20<a+b ∧ 11/20<a+c ∧ 11/20<b+c ∧
    (1:Rat)/10+1/10+1/10+((9:Rat)/20-9/20)/2=3/10 := by grind

theorem terminal_short_limb (a b c : Rat) (ha : a≤11/32) (hb : b≤11/32) (hc : c≤11/32)
    (i j k : Nat) :
    let v := ((i+j+k:Nat):Rat)/10
    let p := (i:Rat)*a+(j:Rat)*b+(k:Rat)*c
    (3:Rat)/10≤2*v ∨ 5*(3/10:Rat)≤5*(9/20)-8*p+20*v := by
  dsimp only
  by_cases many : 2≤i+j+k
  · have h := Rat.natCast_le_natCast.mpr many
    left
    grind
  · have opts : (i=0 ∧ j=0 ∧ k=0) ∨ (i=1 ∧ j=0 ∧ k=0) ∨
        (i=0 ∧ j=1 ∧ k=0) ∨ (i=0 ∧ j=0 ∧ k=1) := by omega
    rcases opts with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
      right <;> grind

/-- Product bound on the ordered simplex. Writing x=a-b and y=c-b
leaves the positive terms 9 b ((x-y)^2+xy) and (x+y)^3. -/
theorem terminal_density {a b c : Rat} (sum : a+b+c=1) (positive : 0<b)
    (first : b≤a) (last : b≤c) : 27≤1/(a*b*c) := by
  let x := a-b
  let y := c-b
  have hx : 0≤x := by dsimp [x]; grind
  have hy : 0≤y := by dsimp [y]; grind
  have square : 0≤(x-y)*(x-y) := by
    by_cases sign : 0≤x-y
    · exact Rat.mul_nonneg sign sign
    · have opposite : 0≤y-x := by grind
      have := Rat.mul_nonneg opposite opposite
      grind
  have xy := Rat.mul_nonneg hx hy
  have gain := Rat.mul_nonneg (Rat.le_of_lt positive) (show 0≤(x-y)*(x-y)+x*y by grind)
  have add : 0≤x+y := by grind
  have cube := Rat.mul_nonneg (Rat.mul_nonneg add add) add
  have identity : (a+b+c)^3-27*(a*b*c)=9*(b*((x-y)*(x-y)+x*y))+(x+y)*(x+y)*(x+y) := by
    dsimp [x,y]
    grind
  rw [sum] at identity
  have upper : 27*(a*b*c)≤1 := by grind
  have prod := Rat.mul_pos (Rat.mul_pos (show 0<a by grind) positive) (show 0<c by grind)
  have cancel := Rat.inv_mul_cancel (a:=a*b*c) (show a*b*c≠0 by grind)
  apply Rat.le_of_mul_le_mul_left (c:=a*b*c) _ prod
  grind

theorem terminal_triangle {a b c : Rat} (sum : a+b+c=1) :
    (11/32-a)+(11/32-b)+(11/32-c)=1/32 ∧ ((1/32:Rat)^2/2)/3=1/6144 ∧
    ((1/32:Rat)^2/2)/3*27=9/2048 := by constructor <;> first | grind | decide

end AO2.Obstruction
