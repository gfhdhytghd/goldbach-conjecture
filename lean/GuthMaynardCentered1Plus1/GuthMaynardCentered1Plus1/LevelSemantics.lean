import GuthMaynardCentered1Plus1.Grid
import GuthMaynardCentered1Plus1.ProfileAudit

namespace GuthMaynardCentered1Plus1.Levels

set_option maxHeartbeats 1000000

private theorem nat_upper (x y : Nat) (h : x≤y) : (x:Rat)≤(y:Rat) := Rat.natCast_le_natCast.mpr h

/-- Interpolation of a machine witness. Here d is the exponent deficit of the
original polynomial. Its k-th power has length exponent k*m and deficit k*d. -/
theorem power_sound {m τ lo hi q k : Nat} (kp : 0<k)
    (ok : validPower m τ lo hi q k=true) {r d : Rat} (rl : (lo:Rat)≤r) (rh : r≤(hi:Rat))
    (lv : LevelBounds ((k:Rat)*(m:Rat)) (τ:Rat) r ((k:Rat)*d)) :
    (q:Rat)*r ≤ 120000*d := by
  have castK := Rat.natCast_pos.mpr kp
  let f : Rat := (k:Rat)*(q:Rat)/120000
  have eq : 120000*f=(k:Rat)*(q:Rat) := by unfold f; grind
  have ok' := ok
  simp only [validPower,Bool.and_eq_true,den] at ok'
  have p := nat_upper _ _ (of_decide_eq_true ok'.1)
  simp only [Rat.natCast_mul,Rat.natCast_ofNat] at p
  have plateau : 2*f≤1 := by grind
  have rp : 0≤r := Rat.le_trans Rat.natCast_nonneg rl
  apply Rat.le_of_mul_le_mul_left (c:=(k:Rat)) _ castK
  suffices gain : f*r≤(k:Rat)*d by
    have g := Rat.mul_le_mul_of_nonneg_left gain (show (0:Rat)≤120000 by decide)
    calc
      (k:Rat)*((q:Rat)*r) = (120000*f)*r := by rw [eq]; grind
      _ ≤ (k:Rat)*(120000*d) := by grind
  apply inverse_bound rl rh rp plateau lv
  by_cases zero : lo=0
  · simp only [zero,beq_self_eq_true,↓reduceIte] at ok'
    have tight := nat_upper _ _ (Nat.le_of_lt (of_decide_eq_true ok'.2))
    simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at tight
    apply Or.inr; apply Or.inl
    have z1 := Rat.mul_le_mul_of_nonneg_right plateau (show (0:Rat)≤(hi:Rat) from Rat.natCast_nonneg)
    rw [zero]
    simp only [show ((0:Nat):Rat)=0 from rfl,Rat.mul_zero]
    grind
  · simp only [beq_iff_eq,zero,↓reduceIte,Bool.or_eq_true,Bool.and_eq_true] at ok'
    have eqL := congrArg (· * (lo:Rat)) eq
    have eqH := congrArg (· * (hi:Rat)) eq
    rcases ok'.2 with (⟨x,y⟩ | ⟨x,y⟩) | ⟨⟨x,y⟩,⟨z,w⟩⟩
    · apply Or.inl
      have a := nat_upper _ _ (of_decide_eq_true x)
      have b := nat_upper _ _ (of_decide_eq_true y)
      simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at a b
      constructor <;> apply Rat.le_of_mul_le_mul_left (c:=120000) _ (by decide) <;> grind
    · apply Or.inr; apply Or.inl
      have a := nat_upper _ _ (of_decide_eq_true x)
      have b := nat_upper _ _ (of_decide_eq_true y)
      simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at a b
      constructor <;> apply Rat.le_of_mul_le_mul_left (c:=120000) _ (by decide) <;> grind
    · apply Or.inr; apply Or.inr
      have a := nat_upper _ _ (of_decide_eq_true x)
      have b := nat_upper _ _ (of_decide_eq_true y)
      have c := nat_upper _ _ (of_decide_eq_true z)
      have e := nat_upper _ _ (of_decide_eq_true w)
      simp only [Rat.natCast_mul,Rat.natCast_add,Rat.natCast_ofNat] at a b c e
      refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> apply Rat.le_of_mul_le_mul_left (c:=120000) _ (by decide) <;> grind

theorem longer_polynomial {p m τ r v : Rat} (h : m≤p) (lv : LevelBounds p τ r v) :
    LevelBounds m τ r v := by unfold LevelBounds at *; grind

end GuthMaynardCentered1Plus1.Levels

namespace GuthMaynardCentered1Plus1.Grid
set_option maxHeartbeats 0
set_option maxRecDepth 20000

def firstLength (r : Nat) := (2*tau-(r+60))/2
def gammaCell (r m : Nat) := basicNarrow ⟨m,m+60⟩ ⟨scale-(m+r+120),scale-(m+r)⟩ ⟨r,r+60⟩
def gammaStrip (r : Nat) : Bool :=
  let start := firstLength r
  let count := ((scale-r)/2-start)/60+1
  (List.range count).all fun i => gammaCell r (start+60*i)

theorem gamma_strip_audit : ∀ i : Fin ((gammaEnd-gammaStart)/60),
    gammaStrip (gammaStart+60*i.val)=true := by decide +kernel

theorem parameters_exact :
    (window:Rat)/scale=2773/5000 ∧ (z:Rat)/scale=131/1200 ∧
    (gammaEnd:Rat)/scale=51/200 ∧ small gammaStart=true ∧ z+scale<2*window ∧
    (21/40:Rat)<2773/5000 ∧ (2773/5000:Rat)<208/375 ∧ (208/375:Rat)<5/9 ∧ (5/9:Rat)<67/120 ∧
    (67/120:Rat)<19/34 ∧ (19/34:Rat)<14/25 := by decide +kernel

end GuthMaynardCentered1Plus1.Grid
