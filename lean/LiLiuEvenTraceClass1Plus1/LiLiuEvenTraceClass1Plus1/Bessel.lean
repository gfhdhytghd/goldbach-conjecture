import LiLiuEvenTraceClass1Plus1.Nuclear

namespace Window.Even
open Std Lean.Grind
variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

/-- Bessel bound on the absolute eigenvalue sum of any finite subsystem.
The two tables are coordinates of the two unit kernel vectors. The signs may
be chosen separately for every diagonal entry and every piece of the measure. -/
theorem finite_nuclear_sum {A J : Type} (atoms : List A) (modes : List J)
    (cost orient : A→R) (sign mu : J→R) (u v : A→J→R)
    (costPos : ∀ a∈atoms, 0≤cost a)
    (orientation : ∀ a∈atoms, orient a=1 ∨ orient a= -1)
    (modeSign : ∀ j∈modes, sign j=1 ∨ sign j= -1)
    (besselU : ∀ a∈atoms, totalOn modes (fun j => (u a j)^2)≤1)
    (besselV : ∀ a∈atoms, totalOn modes (fun j => (v a j)^2)≤1)
    (diagonal : ∀ j∈modes, mu j=totalOn atoms (fun a => cost a*(orient a*u a j*v a j))) :
    totalOn modes (fun j => sign j*mu j) ≤ totalOn atoms cost := by
  have exchange : totalOn modes (fun j => sign j*mu j) =
      totalOn atoms (fun a => totalOn modes (fun j => sign j*(cost a*(orient a*u a j*v a j)))) := by
    rw [sum_swap]
    apply congrArg List.sum
    apply List.map_congr_left
    intro j hj
    rw [diagonal j hj,sum_scale]
  rw [exchange]
  apply sum_le
  intro a ha
  let term := fun j => sign j*(cost a*(orient a*u a j*v a j))
  have each j (hj : j∈modes) :
      2*term j≤cost a*((u a j)^2+(v a j)^2) := by
    have plus := OrderedRing.sq_nonneg (a:=u a j+v a j)
    have minus := OrderedRing.sq_nonneg (a:=u a j-v a j)
    have step : 2*(sign j*(orient a*u a j*v a j))≤(u a j)^2+(v a j)^2 := by
      rcases orientation a ha with ho | ho <;> rcases modeSign j hj with hs | hs <;>
        rw [hs,ho] <;> grind only
    have := OrderedRing.mul_le_mul_of_nonneg_left step (costPos a ha)
    dsimp [term]; grind only
  have bound := sum_le modes each
  rw [sum_scale,sum_scale,sum_add] at bound
  have bu := besselU a ha
  have bv := besselV a ha
  have avg : totalOn modes (fun j => (u a j)^2)+totalOn modes (fun j => (v a j)^2)≤2 := by grind only
  have := OrderedRing.mul_le_mul_of_nonneg_left avg (costPos a ha)
  change totalOn modes term≤cost a
  grind only

end Window.Even
