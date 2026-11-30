import Std
import Init.Grind.Ordered.Field

namespace AO2.Quadrature

/-- Secant domination for the reciprocal measure on a positive axis. -/
theorem reciprocal_chord {l r h : Rat} (lr : l≤r) (rh : r≤h) :
    (h-l)*l*h ≤ r*((h-r)*h+(r-l)*l) := by
  have gain := Rat.mul_nonneg
    (Rat.mul_nonneg (show 0≤h-l by grind) (show 0≤h-r by grind))
    (show 0≤r-l by grind)
  grind

theorem reciprocal_drop {l h : Rat} (positive : 0<l) (hi : l≤h) :
    (1/l-1/h)*(l*h)=h-l := by
  have hl : l≠0 := by grind
  have hh : h≠0 := by grind
  have a := Rat.inv_mul_cancel (a:=l) hl
  have b := Rat.inv_mul_cancel (a:=h) hh
  grind

/-- Cross-multiplied secant bound for the reciprocal quadratic density
1/(r*(c-r)). The two endpoint values can therefore be averaged on an
entire slab. Mixed prime/rough slabs retain the uniform old bound. -/
theorem terminal_chord {l r h c : Rat} (lp : 0<l) (lr : l≤r) (rh : r≤h) (hc : h<c) :
    (h-l)*l*(c-l)*h*(c-h) ≤ r*(c-r)*((h-r)*h*(c-h)+(r-l)*l*(c-l)) := by
  have rp : 0≤r := by grind
  have hp : 0≤h := by grind
  have cp : 0<c := by grind
  have u := Rat.mul_nonneg (Rat.mul_nonneg (show 0≤c-r by grind) (show 0≤c-l by grind)) (show 0≤c-h by grind)
  have v := Rat.mul_nonneg (Rat.mul_nonneg rp (Rat.le_of_lt lp)) hp
  have w := Rat.mul_nonneg (Rat.mul_nonneg (show 0≤h-l by grind) (show 0≤r-l by grind)) (show 0≤h-r by grind)
  have pos := Rat.mul_nonneg w (show 0≤(c-r)*(c-l)*(c-h)+r*l*h by grind)
  apply Rat.le_of_mul_le_mul_left (c:=c) _ cp
  grind

/-- Distinct integer numerators in the comparison of two rational centres
differ by at least one. This form allows real applications by clearing the
denominators in the triangle inequality first. -/
theorem renewed_denominator {a b q v : Int} {A B : Rat}
    (distinct : a*v≠b*q) (lower : -(A+B)≤((a*v-b*q : Int):Rat))
    (upper : ((a*v-b*q : Int):Rat)≤A+B) : 1≤A+B := by
  by_cases h : 1≤a*v-b*q
  · have t := Rat.intCast_le_intCast.mpr h
    grind
  · have le : a*v-b*q≤ -1 := by omega
    have t := Rat.intCast_le_intCast.mpr le
    grind

/-- With x=u^20, beta=1/u^4 lies strictly between x^(-1/4) and
x^(-1/10), yet the multiplier u^4 gives an exact integer phase. -/
theorem high_offset_alias {u : Nat} (big : 1<u) :
    u^2<u^4 ∧ u^4<u^5 ∧ (u^4)%(u^4)=0 := by
  exact ⟨Nat.pow_lt_pow_right big (by decide),Nat.pow_lt_pow_right big (by decide),Nat.mod_self _⟩

/-- Either outward estimator suffices when covered subrectangles are summed. -/
theorem upper_selected {actual raw terminal : Rat}
    (upperRaw : actual≤raw) (upperTerminal : actual≤terminal) (preferRaw : Bool) :
    actual≤(if preferRaw then raw else terminal) := by cases preferRaw <;> assumption

theorem upper_subdivision {a b c d A B C D : Rat}
    (ha : a≤A) (hb : b≤B) (hc : c≤C) (hd : d≤D) : a+b+c+d≤A+B+C+D := by grind

end AO2.Quadrature

namespace AO2.Intervals

/-- A supplemental word must lie in every half-open interval of the box.
An unexamined terminal suffix may have arbitrary length. -/
def inBox {α : Type} (lo hi : α→Nat) : List α → List Nat → Prop
  | [],_ => True
  | _::_,[] => False
  | a::as,x::xs => lo a≤x ∧ x<hi a ∧ inBox lo hi as xs

theorem disjoint_of_separated {α : Type} (lo hi : α→Nat) (as bs : List α)
    (separated : (as.zip bs).any (fun (a,b) => hi a≤lo b || hi b≤lo a)=true)
    (word : List Nat) (left : inBox lo hi as word) (right : inBox lo hi bs word) : False := by
  induction as generalizing bs word with
  | nil => simp at separated
  | cons a as ih =>
    cases bs with
    | nil => simp at separated
    | cons b bs =>
      cases word with
      | nil => exact left
      | cons x xs =>
        obtain ⟨la,ha,l⟩ := left
        obtain ⟨lb,hb,r⟩ := right
        simp only [List.zip_cons_cons,List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at separated
        rcases separated with (s|s)|s
        · omega
        · omega
        · exact ih bs s xs l r

end AO2.Intervals
