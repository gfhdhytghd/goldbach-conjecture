import RigidityAndVariational.RitzCheck
import RigidityAndVariational.QuadraticForms

namespace TrackL.Ritz
open Data

def zval (xs : List Int) (i : Nat) : Rat := (xs.getD i 0 : Int)
def coeff (k i : Nat) := zval (feature i) k
def coords (v : Vec) (k : Nat) := lin 91 (coeff k) v

theorem weightedDot_spec (w xs ys : List Int) :
    (weightedDot w xs ys : Rat) =
      sum w.length (fun k => zval w k * zval xs k * zval ys k) := by
  induction w generalizing xs ys with
  | nil => rfl
  | cons a w ih =>
    cases xs <;> cases ys <;>
      simp [weightedDot,zval,sum_head,ih] <;> decide +kernel

theorem tail_val (xs : List Int) (k : Nat) : zval xs.tail k = zval xs (k+1) := by
  cases xs <;> simp [zval]

private theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (by omega) ih

private theorem unscale {a b s : Rat} (hs : s ≠ 0) (h : a*s = b*s) : a=b := by
  have hh := congrArg (· / s) h
  simpa only [Rat.mul_div_cancel hs] using hh

private theorem single_moment {m : FractionN} {z : Int}
    (pos : 0 < m.den) (h : z * m.den = (scale*m.num : Nat)) :
    (scale : Rat)*m.val = (z : Rat) := by
  have hn : (m.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr pos)
  apply unscale hn
  have he := congrArg (fun a : Int => (a : Rat)) h
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul] at he
  rw [FractionN.val,Rat.mul_assoc,Rat.div_mul_cancel hn,← he]

private theorem two_moments {h k : FractionN} {z : Int}
    (hp : 0 < h.den) (kp : 0 < k.den)
    (eq : z*(h.den*k.den : Nat) = (scale*(h.num*k.den+k.num*h.den) : Nat)) :
    (scale : Rat)*(h.val+k.val) = (z : Rat) := by
  have hn := Rat.ne_of_gt (Rat.natCast_pos.mpr hp)
  have kn := Rat.ne_of_gt (Rat.natCast_pos.mpr kp)
  have hc₁ : h.val*(h.den : Rat) = (h.num : Rat) := Rat.div_mul_cancel hn
  have hc₂ : k.val*(k.den : Rat) = (k.num : Rat) := Rat.div_mul_cancel kn
  have he := congrArg (fun a : Int => (a : Rat)) eq
  simp only [Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_mul,Rat.natCast_add] at he
  apply unscale (s := (h.den : Rat)*(k.den : Rat)) (by
    exact Rat.ne_of_gt (Rat.mul_pos (Rat.natCast_pos.mpr hp) (Rat.natCast_pos.mpr kp)))
  rw [he, ← hc₁, ← hc₂]
  grind

theorem exact_entries {i j : Nat} (hi : i < 91) (hj : j < 91) :
    (scale : Rat)*massEntry i j = (zmass i j : Rat) ∧
    (scale : Rat)*energyEntry i j = (zenergy i j : Rat) := by
  have h := moment_certificate i hi j hj
  simp only [entryOK,Bool.and_eq_true,beq_iff_eq] at h
  exact ⟨single_moment (fact_pos _) h.1, two_moments
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (fact_pos _))
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (fact_pos _)) h.2⟩

def beta := zval massDiag
def alpha := zval energyDiag
def gamma := zval energyOff

theorem mass_gram (v : Vec) : (scale : Rat) * form 91 massEntry v =
    sum 91 (fun k => beta k * (coords v k)^2) := by
  rw [← form_scale]
  have eq := form_congr (n := 91) (A := fun i j => (scale : Rat)*massEntry i j)
    (B := gram 91 beta coeff coeff) v (fun i hi j hj =>
      (exact_entries hi hj).1.trans (weightedDot_spec massDiag (feature i) (feature j)))
  rw [eq,gram_form]
  apply sum_congr
  intro k _
  unfold coords
  grind

private theorem zero_after {xs : List Int} {k : Nat} (h : xs.length ≤ k) : zval xs k = 0 := by
  simp [zval,List.getD_eq_getElem?_getD,List.getElem?_eq_none h]

theorem energy_gram (v : Vec) : (scale : Rat) * form 91 energyEntry v =
    sum 91 (fun k => alpha k * (coords v k)^2) +
    2 * sum 90 (fun k => gamma k * coords v k * coords v (k+1)) := by
  let next := fun k => coeff (k+1)
  have eq (i j) (hi : i < 91) (hj : j < 91) : (scale : Rat)*energyEntry i j =
      (gram 25 alpha coeff coeff i j + gram 24 gamma coeff next i j) +
       gram 24 gamma next coeff i j := by
    rw [(exact_entries hi hj).2]
    simp only [zenergy,Rat.intCast_add,weightedDot_spec,tail_val]
    rfl
  rw [← form_scale,form_congr v (fun i hi j hj => eq i j hi hj),
      form_add,form_add,gram_form,gram_form,gram_form]
  rw [sum_extend (m := 25) (n := 91) (fun k => alpha k*(coords v k)^2) (by decide) (by
        intro i hi _; rw [show alpha i=0 from zero_after (by exact hi),Rat.zero_mul]),
      sum_extend (m := 24) (n := 90) (fun k => gamma k*coords v k*coords v (k+1)) (by decide) (by
        intro i hi _; rw [show gamma i=0 from zero_after (by exact hi),Rat.zero_mul,Rat.zero_mul])]
  have hd := sum_congr (n := 25) (f := fun k => alpha k*lin 91 (coeff k) v*lin 91 (coeff k) v)
    (g := fun k => alpha k*(coords v k)^2) (fun _ _ => by unfold coords; grind)
  have hc := sum_congr (n := 24) (f := fun k => gamma k*lin 91 (next k) v*lin 91 (coeff k) v)
    (g := fun k => gamma k*coords v k*coords v (k+1)) (fun _ _ => by dsimp [next,coords]; grind)
  rw [hd,hc]
  exact (show ∀ x y : Rat, x+y+y=x+2*y by intro x y; grind) _ _

end TrackL.Ritz
