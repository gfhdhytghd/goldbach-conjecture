import Std

namespace Sub38PubSub370RoughChowla1Plus1

/-- Integrate 1/(1-x) by tagged rational sums. -/
def density (x : Rat) : Rat := 1/(1-x)

inductive Tagged (mesh : Rat) : Rat → Rat → Rat → Prop where
  | cell {a b tag : Rat} (l : a ≤ tag) (r : tag ≤ b) (width : b-a ≤ mesh) :
      Tagged mesh a b ((b-a)*density tag)
  | join {a b c v w : Rat} : Tagged mesh a b v → Tagged mesh b c w →
      Tagged mesh a c (v+w)

theorem Tagged.ordered {d a b v} (p : Tagged d a b v) : a ≤ b := by
  induction p <;> grind

theorem Tagged.exists_uniform {d step : Rat} (hs : 0 ≤ step) (hd : step ≤ d) (n : Nat) :
    ∃ v, Tagged d 0 ((n : Rat)*step) v := by
  induction n with
  | zero =>
    exact ⟨_, .cell (tag := 0) (by decide) (by simp) (by simp; grind)⟩
  | succ n ih =>
    obtain ⟨v,p⟩ := ih
    refine ⟨_, p.join (.cell (tag := (n : Rat)*step) (by exact Rat.le_refl) ?_ ?_)⟩ <;>
      rw [Rat.natCast_add] <;> grind

/-- A concrete uniform partition exists for the mesh used by the root checks. -/
def mesh : Rat := 1/10^23

theorem Tagged.exists_model {x : Rat} (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    ∃ v, Tagged mesh 0 x v := by
  let n : Nat := 10^23
  have hn : (n:Rat) = 10^23 := by decide +kernel
  have hpos : (0:Rat) < 10^23 := by decide +kernel
  have hs : 0 ≤ x/(n:Rat) := Rat.mul_nonneg hx (Rat.le_of_lt (Rat.inv_pos.mpr (hn ▸ hpos)))
  have hd : x/(n:Rat) ≤ mesh := by
    rw [hn]
    apply Rat.le_of_mul_le_mul_right (c := 10^23) _ hpos
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hpos)]
    have : mesh*(10^23:Rat) = 1 := by decide +kernel
    grind
  have e : (n:Rat)*(x/(n:Rat)) = x := by
    rw [Rat.mul_comm, Rat.div_mul_cancel (by rw [hn]; grind)]
  simpa only [e] using Tagged.exists_uniform hs hd n

def geometric (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => geometric x n + x^n

def logPartial (x : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => logPartial x n + x^(n+1)/((n:Rat)+1)

theorem geometric_eq (x : Rat) (n : Nat) :
    (1-x)*geometric x n = 1-x^n := by
  induction n with
  | zero => simp [geometric]; grind
  | succ n ih => rw [geometric,Rat.mul_add,ih,Rat.pow_succ]; grind

private theorem density_clear {x : Rat} (hx : x ≤ 1/2) : density x*(1-x) = 1 :=
  Rat.div_mul_cancel (by grind)

private theorem density_mono {x y : Rat} (h : x ≤ y) (hy : y ≤ 1/2) :
    density x ≤ density y := by
  have px : 0 < 1-x := by grind
  have py : 0 < 1-y := by grind
  have dy : 0 ≤ density y := by exact Rat.le_of_lt (by simpa [density,Rat.div_def] using Rat.inv_pos.mpr py)
  apply Rat.le_of_mul_le_mul_right (c := 1-x) _ px
  rw [density_clear (Rat.le_trans h hy)]
  have := Rat.mul_le_mul_of_nonneg_left (show 1-y ≤ 1-x by grind) dy
  rw [density_clear hy] at this
  exact this

private theorem density_sandwich {x : Rat} (hx : 0 ≤ x) (hy : x ≤ 1/2) (n : Nat) :
    geometric x n ≤ density x ∧ density x ≤ geometric x n + 2*x^n := by
  have pos : 0 < 1-x := by grind
  have he := geometric_eq x n
  have hp := Rat.pow_nonneg (n := n) hx
  have hm := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ 2*(1-x) by grind) hp
  have hc := density_clear hy
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := 1-x) _ pos <;> grind

/-- Endpoint rectangle bounds for the integral of a monomial. -/
private theorem power_gap {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    (b-a)*a^n*((n:Rat)+1) ≤ b^(n+1)-a^(n+1) ∧
    b^(n+1)-a^(n+1) ≤ (b-a)*b^n*((n:Rat)+1) := by
  induction n with
  | zero => simp; grind
  | succ n ih =>
    have hb := Rat.le_trans ha hab
    have ba : 0 ≤ b-a := by grind
    have pm (j : Nat) : a^j ≤ b^j := by
      induction j with
      | zero => simp
      | succ j hj =>
        simp only [Rat.pow_succ]
        exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right hj ha)
          (Rat.mul_le_mul_of_nonneg_left hab (Rat.pow_nonneg hb))
    have pp := pm (n+1)
    have hlo := Rat.mul_le_mul_of_nonneg_left ih.1 ha
    have hhi := Rat.mul_le_mul_of_nonneg_left ih.2 hb
    have extra := Rat.mul_le_mul_of_nonneg_left pp ba
    rw [Rat.natCast_add]
    simp only [Rat.pow_succ] at *
    grind

theorem monomial_gap {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    (b-a)*a^n ≤ b^(n+1)/((n:Rat)+1)-a^(n+1)/((n:Rat)+1) ∧
    b^(n+1)/((n:Rat)+1)-a^(n+1)/((n:Rat)+1) ≤ (b-a)*b^n := by
  have pn := Rat.natCast_nonneg (a := n)
  have pos : (0:Rat) < (n:Rat)+1 := by grind
  have h := power_gap ha hab n
  have ea := Rat.div_mul_cancel (a := a^(n+1)) (Rat.ne_of_gt pos)
  have eb := Rat.div_mul_cancel (a := b^(n+1)) (Rat.ne_of_gt pos)
  constructor <;> apply Rat.le_of_mul_le_mul_right (c := (n:Rat)+1) _ pos <;> grind

private theorem poly_gap {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    (b-a)*geometric a n ≤ logPartial b n-logPartial a n ∧
    logPartial b n-logPartial a n ≤ (b-a)*geometric b n := by
  induction n with
  | zero => simp [logPartial,geometric]; grind
  | succ n ih =>
    have := monomial_gap ha hab n
    simp only [logPartial,geometric]
    grind

def majorant (x : Rat) (n : Nat) := logPartial x n + 2*(x^(n+1)/((n:Rat)+1))

private theorem cell_bounds {a b : Rat} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1/2) (n : Nat) :
    (b-a)*density a ≤ majorant b n-majorant a n ∧
    logPartial b n-logPartial a n ≤ (b-a)*density b := by
  have ha' := density_sandwich ha (Rat.le_trans hab hb) n
  have hb' := density_sandwich (Rat.le_trans ha hab) hb n
  have d : 0 ≤ b-a := by grind
  have hlo := Rat.mul_le_mul_of_nonneg_left ha'.2 d
  have hhi := Rat.mul_le_mul_of_nonneg_left hb'.1 d
  have a₁ := (monomial_gap ha hab n).1
  have b₁ := poly_gap ha hab n
  unfold majorant
  grind

/-- The mesh errors telescope over arbitrary tagged subdivisions. -/
theorem tagged_taylor {d a b val : Rat} (p : Tagged d a b val) (ha : 0 ≤ a) (hb : b ≤ 1/2) (n : Nat) :
    logPartial b n-logPartial a n-d*(density b-density a) ≤ val ∧
    val ≤ majorant b n-majorant a n+d*(density b-density a) := by
  induction p with
  | @cell a b tag l r width =>
    have ab := Rat.le_trans l r
    have mono := density_mono ab hb
    have sub := Rat.mul_le_mul_of_nonneg_right width (show 0 ≤ density b-density a by grind)
    have low := Rat.mul_le_mul_of_nonneg_left (density_mono l (Rat.le_trans r hb)) (show 0 ≤ b-a by grind)
    have hi := Rat.mul_le_mul_of_nonneg_left (density_mono r hb) (show 0 ≤ b-a by grind)
    have h := cell_bounds ha ab hb n
    grind
  | join p q ih jh =>
    have hl := ih ha (Rat.le_trans q.ordered hb)
    have hr := jh (Rat.le_trans ha p.ordered) hb
    grind

private theorem log_zero (n : Nat) : logPartial 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [logPartial,ih,Rat.pow_succ,Rat.zero_add,Rat.div_def]

theorem tagged_log_box {x val} (hx : 0 ≤ x) (hx' : x ≤ 1/2)
    (h : Tagged mesh 0 x val) (n : Nat) :
    logPartial x n-mesh ≤ val ∧ val ≤ logPartial x n + 2*x^(n+1)+mesh := by
  have bounds := tagged_taylor h Rat.le_refl hx' n
  have m := density_mono hx' (by decide +kernel)
  have hz : density 0 = 1 := by decide +kernel
  have hh : density (1/2) = 2 := by decide +kernel
  have pos : 0 ≤ mesh := by decide +kernel
  have small := Rat.mul_le_mul_of_nonneg_left (show density x-density 0 ≤ 1 by grind) pos
  have pn := Rat.natCast_nonneg (a := n)
  have pp := Rat.pow_nonneg (n := n+1) hx
  have den : 0 < (n:Rat)+1 := by grind
  have le := Rat.mul_le_mul_of_nonneg_left (show (1:Rat) ≤ (n:Rat)+1 by grind) pp
  have tail : x^(n+1)/((n:Rat)+1) ≤ x^(n+1) := by
    apply Rat.le_of_mul_le_mul_right (c := (n:Rat)+1) _ den
    rw [Rat.div_mul_cancel (Rat.ne_of_gt den)]
    grind
  have z : majorant 0 n = 0 := by simp [majorant,log_zero,Rat.pow_succ,Rat.div_def,Rat.zero_add]
  rw [z,log_zero,majorant] at bounds
  grind

end Sub38PubSub370RoughChowla1Plus1
