import LiLiuSubspaceProjection1Plus1.Moments

namespace Window.Variational

/-- (last term, partial sum) of the even shooting solution at z=1/3. -/
def endpointSeries (eigenvalue : Rat) : Nat→Rat×Rat
  | 0 => (1,1)
  | k+1 =>
    let j : Rat := 2*(k:Rat)
    let previous := endpointSeries eigenvalue k
    let next := -previous.1*(j*(j+1)+eigenvalue)/(9*(j+1)*(j+2))
    (next,previous.2+next)

theorem tail_ratio (j eigenvalue : Rat) (j0 : 80≤j) (lm : 0≤eigenvalue ∧ eigenvalue≤26) :
    0≤j*(j+1)+eigenvalue ∧ 8*(j*(j+1)+eigenvalue)≤9*(j+1)*(j+2) := by
  have := Rat.mul_nonneg (show 0≤j by grind) (show 0≤j by grind)
  grind

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem eigenvalue_bracket :
    let left := endpointSeries (23508308449/1000000000) 40
    let right := endpointSeries (23508308450/1000000000) 40
    left.1.abs < 7*left.2 ∧ 7*right.2 < -right.1.abs := by decide +kernel

end Window.Variational

namespace Window
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Finite signed measures, actual arithmetic atoms included. In the
continuum identity each vertical and horizontal tail is the inverse image
of the prescribed smooth F. -/
theorem cumulative_bilinear {A X Y : Type} (atoms : List A) (xs : List X) (ys : List Y)
    (mass : A→R) (left : A→X→R) (right : A→Y→R) (f : X→R) (g : Y→R) :
    totalOn xs (fun x => totalOn ys (fun y => totalOn atoms
      (fun a => mass a*(f x*left a x)*(g y*right a y)))) =
    totalOn atoms (fun a => mass a * totalOn xs (fun x => f x*left a x) *
      totalOn ys (fun y => g y*right a y)) := by
  simp only [sum_swap ys atoms,sum_scale]
  rw [sum_swap xs atoms]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  let B := totalOn ys (fun y => g y*right a y)
  change totalOn xs (fun x => mass a*(f x*left a x)*B)=mass a*totalOn xs (fun x => f x*left a x)*B
  have eq (x : X) : mass a*(f x*left a x)*B=(mass a*B)*(f x*left a x) := by grind only
  simp only [eq,sum_scale]; grind only

end Window
