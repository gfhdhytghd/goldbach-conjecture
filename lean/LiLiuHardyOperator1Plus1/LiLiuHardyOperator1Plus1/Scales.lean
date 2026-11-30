import LiLiuHardyOperator1Plus1.Bounds

namespace LiLiu
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The local product after separating zeta(1+w); x represents p^(-w). -/
theorem euler_factor {p x : R} (hp : 2<p) :
    (1+x/(p-2))*(1-x/p)=1+(2*x-x^2)/(p*(p-2)) := by
  have d : p-2≠0 := by grind
  have n : p≠0 := by grind
  have d' : p*(p-2)≠0 := by grind
  grind

theorem pole_factor_unremoved {p : R} (hp : 2<p) :
    (1-1/(p-1)^2)*(1+1/(p-2))*(1-1/p)=1 := by
  have d : p-2≠0 := by grind
  have n : p≠0 := by grind
  have z := OrderedRing.mul_pos (show 0<p-1 by grind) (show 0<p-1 by grind)
  have s : (p-1)^(2:Nat)≠0 := by
    intro h
    have he : (p-1)*(p-1)=0 := by simpa [Semiring.pow_succ, Semiring.pow_zero, Semiring.one_mul] using h
    rw [he] at z
    exact Std.lt_irrefl z
  grind

theorem pole_factor_removed {p : R} (hp : 2<p) :
    (1-1/(p-1)^2)*((p-1)/(p-2))*(1-1/p)=1 := by
  have h := pole_factor_unremoved hp
  have d : p-2≠0 := by grind
  have : (p-1)/(p-2)=1+1/(p-2) := by grind
  grind

theorem pole_factor_two : (2:R)*(1-1/2)=1 := by grind

/-- Squaring the centered radius threshold at the actual delta scale.
No restriction on an unweighted representation count is used here. -/
theorem centered_fourth_power {N L S H A C delta : R} (hn : 0<N) (hs : 0<S)
    (ha : 0≤A) (hc : 0≤C) (hd : 0≤delta) (scale : N*delta^2=S*L^3)
    (width : (A*C)^2*N^3*L^3 < S*H^4) : A*C*delta < S*(H/N)^2 := by
  have npos := OrderedRing.mul_pos hn hn
  have acp := OrderedRing.mul_nonneg ha hc
  have lhs := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg acp hd) (Std.le_of_lt npos)
  have rhs := OrderedRing.mul_nonneg (Std.le_of_lt hs) (OrderedRing.sq_nonneg (a:=H))
  have eq := congrArg (fun z => (A*C)^2*N^3*z) scale
  have lt := OrderedRing.mul_lt_mul_of_pos_left width hs
  have cmp : A*C*delta*(N*N) < S*H^2 := by
    apply Classical.byContradiction
    intro bad
    have diff := OrderedRing.mul_nonneg (a:=A*C*delta*(N*N)-S*H^2)
      (b:=A*C*delta*(N*N)+S*H^2) (by grind) (by grind)
    grind
  have nz : N≠0 := by grind
  have e : (H/N)^2*(N*N)=H^2 := by grind
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_le_mul_of_nonneg_right (show S*(H/N)^2≤A*C*delta by grind)
    (Std.le_of_lt npos)
  have ee := congrArg (S*·) e
  grind

end LiLiu
