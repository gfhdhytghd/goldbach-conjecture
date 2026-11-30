import Std

namespace Aquila
open Std Lean.Grind

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- The exact Schur complement, evaluated on a head vector. The tail variable
is translated by the solution of the strictly positive tail normal equation. -/
theorem schur_iff {U V : Type} (form : U → V → R) (head : U → R)
    (tail : V → R) (shift : U → V → V) (cancel : U → V)
    (complete : ∀ x y, form x y = head x + tail (shift x y))
    (positive : ∀ v, 0 ≤ tail v) (attains : ∀ x, tail (shift x (cancel x)) = 0) :
    (∀ x y, 0 ≤ form x y) ↔ ∀ x, 0 ≤ head x := by
  constructor
  · intro h x
    have hh := h x (cancel x)
    rw [complete, attains] at hh
    grind only
  · intro h x y
    rw [complete]
    have := positive (shift x y)
    have := h x
    grind only

/-- Quadratic nonnegativity including zero diagonal entries. -/
theorem psd_pair {a b z : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (det : z^2 ≤ a*b) :
    0 ≤ a+2*z+b := by
  by_cases h : a=0
  · have s := OrderedRing.sq_nonneg (a:=z)
    have : z=0 := by grind
    grind only
  · have pos : 0<a := by grind
    have sq := OrderedRing.sq_nonneg (a:=a+z)
    apply Classical.byContradiction
    intro bad
    have := OrderedRing.mul_lt_mul_of_pos_left (show a+2*z+b<0 by grind) pos
    grind only

/-- Sharp universal block penalty for arbitrary rank. m is x* M_K x, h is
y* B_tail y, t is ||y||² and z is the real part of the off-block pairing. -/
theorem block_penalty {m h t z b δ : R} (hm : 0≤m) (hh : 0≤h) (ht : 0≤t)
    (hb : 0≤b) (hd : 0<δ) (htail : h≤b*t) (hGram : z^2≤m*h) :
    δ*m ≤ (δ+b)*(m+2*z+h+δ*t) := by
  have s0 : 0≤δ+b := by grind
  have d0 : 0≤δ := Std.le_of_lt hd
  have mt := OrderedRing.mul_nonneg hb hm
  have dt := OrderedRing.mul_nonneg d0 ht
  have bt := OrderedRing.mul_nonneg s0 (show 0≤h+δ*t by grind)
  have aux := OrderedRing.mul_nonneg d0 (show 0≤b*t-h by grind)
  have aux' := OrderedRing.mul_nonneg hm (show 0≤b*(h+δ*t)-(δ+b)*h by grind only)
  have aux'' := OrderedRing.mul_nonneg s0 (show 0≤b*m*(h+δ*t)-(δ+b)*h*m by grind only)
  have gram := OrderedRing.mul_nonneg (OrderedRing.sq_nonneg (a:=δ+b))
                       (show 0≤m*h-z^2 by grind only)
  have det : ((δ+b)*z)^2 ≤ (b*m)*((δ+b)*(h+δ*t)) := by grind only
  have := psd_pair mt bt det
  grind only

/-- A K-mode threshold test, with independently typed head and tail vectors. -/
theorem multimode_cut {U V : Type} {b δ : R}
    (head mass : U → R) (tail norm : V → R) (cross : U → V → R)
    (hb : 0≤b) (hd : 0<δ) (hm : ∀ x, 0≤mass x)
    (ht : ∀ y, 0≤norm y) (hh : ∀ y, 0≤tail y ∧ tail y≤b*norm y)
    (gram : ∀ x y, (cross x y)^2≤mass x*tail y)
    (test : ∀ x, 0≤(δ+b)*head x+δ*mass x) (x : U) (y : V) :
    0≤head x+mass x+2*cross x y+tail y+δ*norm y := by
  have := block_penalty (hm x) (hh y).1 (ht y) hb hd (hh y).2 (gram x y)
  have := test x
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_lt_mul_of_pos_left
    (show head x+mass x+2*cross x y+tail y+δ*norm y<0 by grind) (show 0<δ+b by grind)
  grind only

/-- Removing K lower bounds on leading eigenvalues from an upper trace bound. -/
theorem trace_remainder {total mass remaining next : R}
    (account : mass+remaining≤total) (h : next≤remaining) : next≤total-mass := by grind

/-- A positive lower comparison of the same order forbids a fourth-power
eigenvalue upper bound uniformly in the index. -/
theorem incompatible_rates {c C k mu : R} (large : C<c*k^2)
    (low : c≤mu*k^2) (high : mu*k^4≤C) : False := by
  have := OrderedRing.mul_nonneg (show 0≤mu*k^2-c by grind) (OrderedRing.sq_nonneg (a:=k))
  grind only

/-- Local cell elimination in the interpolation proof.
v² bounds the residual mass and D is the energy available for it. -/
theorem bubble_schur {a b e t : R} (ht : 0<t) (hsmall : t<1) (budget : b^2≤t*e) :
    (1-t)*(a+b)^2 ≤ a^2+(1-t)*e := by
  have sq := OrderedRing.sq_nonneg (a:=t*a-(1-t)*b)
  have aux := OrderedRing.mul_nonneg (show 0≤1-t by grind) (show 0≤t*e-b^2 by grind)
  apply Classical.byContradiction
  intro bad
  have := OrderedRing.mul_lt_mul_of_pos_left (show a^2+(1-t)*e < (1-t)*(a+b)^2 by grind) ht
  grind only
end Aquila
