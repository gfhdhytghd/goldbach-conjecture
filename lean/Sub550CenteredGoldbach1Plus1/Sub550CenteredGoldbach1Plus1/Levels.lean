import Std

namespace AO2.Levels

/-- The conductor is included in h = log_X(q U). The third CGL term
is dominated by the fourth under the displayed size guards. -/
structure Bounds (p h r v : Rat) : Prop where
  mv : r≤2*v ∨ r≤h-p+2*v
  hx : r≤2*v ∨ r≤h-2*p+6*v
  cgl : 2*h<3*p → r≤2*v ∨ r≤h/2-p+4*v ∨ r≤h-8*p/5+4*v

theorem conductor_term {k p h : Rat} (hk : 0≤k) (kmax : k≤h/4) (hp : 2*h<3*p) :
    h+k/3-2*p ≤ h-8*p/5 := by grind

/-- A single row supplies one certified deficit; finite covers may use
different powers and different limbs at different heights. -/
theorem deficit {p h r v z : Rat} (b : Bounds p h r v) (cap : 2*z≤r)
    (w : (2*z≤r+p-h) ∨ (6*z≤r+2*p-h) ∨
         (2*h<3*p ∧ 8*z≤2*r+2*p-h ∧ 20*z≤5*r+8*p-5*h)) : z≤v := by
  rcases w with a | a | ⟨hp,ha,hb⟩
  · rcases b.mv with x|x <;> grind
  · rcases b.hx with x|x <;> grind
  · rcases b.cgl hp with x|x|x <;> grind

theorem gauss_stationary_gain {t h k bandwidth : Rat} (hh : h=k+bandwidth) :
    k/2+(bandwidth-t)/2=(h-t)/2 := by grind

theorem dirichlet_balance {s k beta : Rat}
    (kmax : k≤s-1/2) (approximation : k+beta≤1/2-s) :
    k+(1-s)≤1/2 ∧ k+beta+s≤1/2 := by grind

theorem hybrid_surplus {h t r a b c A B C : Rat}
    (ha : a≤A) (hb : b≤B) (hc : c≤C) (pass : r<a+b+c+(h-t)/2) :
    r<A+B+C+(h-t)/2 := by grind

/-- In the full translated range even a granted twelfth-moment estimate
with cost four times the time exponent adds no constraint to the fourth
moment and the Weyl supremum. Here v is a log-amplitude of L(1/2+it). -/
theorem twelfth_redundant {r v t : Rat} (fourth : r+4*v≤4*t/3) (weyl : v≤t/3) :
    r+12*v≤4*t := by grind

def GM (p t r v : Rat) : Prop :=
  r≤2*v ∨ r≤4*v-2*p/5 ∨ r≤t+4*v-8*p/5

/-- Every powered mixed subproduct on the AJ3 limiting line still obeys
the newer CGL inequality, including its long-polynomial improvement. -/
theorem mixed_boundary {t : Rat} (ltime : 24/55≤t) (_htime : t≤9/20) (a b : Nat) :
    let p := (a:Rat)*(5*t/6)+(b:Rat)*(1-5*t/3)
    let v := (a:Rat)*(t/4)+(b:Rat)*(t/6)
    Bounds p t (2*t/3) v ∧ GM p t (2*t/3) v := by
  dsimp only
  by_cases many : 4≤3*a+2*b
  · have hn := Rat.natCast_le_natCast.mpr many
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at hn
    have hm := Rat.mul_le_mul_of_nonneg_right hn (show 0≤t by grind)
    have h : 2*t/3≤2*((a:Rat)*(t/4)+(b:Rat)*(t/6)) := by grind
    exact ⟨⟨.inl h,.inl h,fun _ => .inl h⟩,.inl h⟩
  · have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      constructor <;> first | (constructor <;> grind) | (unfold GM; grind)

theorem smooth_boundary {t : Rat} (h : 24/55≤t) :
    2*t/3=4*t/3-2*(5*t/6)+4*(t/4) ∧
    2*t/3≤4*t/3-2*(1-5*t/3)+4*(t/6) ∧ 2*(t/4)+t/6=2*t/3 := by grind

/-- The common time term of Jutila's (1.2) and (1.4) survives
every integer choice of moment on the equality chamber. -/
theorem jutila_boundary {t : Rat} (ht : 24/55≤t) (a b j : Nat) :
    let p := (a:Rat)*(5*t/6)+(b:Rat)*(1-5*t/3)
    let v := (a:Rat)*(t/4)+(b:Rat)*(t/6)
    2*t/3≤2*v ∨ 2*t/3≤t+(j:Rat)*(8*v-2*p) := by
  dsimp only
  by_cases many : 4≤3*a+2*b
  · have hn := Rat.natCast_le_natCast.mpr many
    simp only [Rat.natCast_add,Rat.natCast_mul,Rat.natCast_ofNat] at hn
    have hm := Rat.mul_le_mul_of_nonneg_right hn (show 0≤t by grind)
    left; grind
  · have cases : (a=0 ∧ b=0) ∨ (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) := by omega
    right
    have z : 0≤(j:Rat) := Rat.natCast_nonneg
    have small : 0≤(j:Rat)*(8*(t/6)-2*(1-5*t/3)) := Rat.mul_nonneg z (by grind)
    have big : 0≤(j:Rat)*(8*(t/4)-2*(5*t/6)) := Rat.mul_nonneg z (by grind)
    rcases cases with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> grind

end AO2.Levels
