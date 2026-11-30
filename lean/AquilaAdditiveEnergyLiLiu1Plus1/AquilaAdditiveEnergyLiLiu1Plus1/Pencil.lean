import AquilaAdditiveEnergyLiLiu1Plus1.Schur
import AquilaAdditiveEnergyLiLiu1Plus1.Primes

namespace Aquila.Pencil
open Std Lean.Grind

abbrev Rows := List (Rat × Rat)

def form (rows : Rows) (x : Nat→Rat) : Rat :=
  match rows with
  | [] => 0
  | (d,c)::rest => d*(x 0)^2 + 2*c*x 0*x 1 + form rest (fun n => x (n+1))

def down (q : Rat) : Rat := (((q*1000000000).floor : Int) : Rat)/1000000000

theorem down_le (q : Rat) : down q ≤ q := by
  have := Rat.floor_le (q*1000000000)
  unfold down
  grind

/-- Directed LDL recursion. Only strictly positive lower pivots pass. -/
def check : Rows → Rat → Bool
  | [], old => decide (old≤0)
  | (d,c)::rest, old =>
    let pivot := down (d-old)
    if pivot>0 then check rest (c^2/pivot) else false

theorem check_sound (rows : Rows) (old : Rat) (valid : check rows old=true)
    (x : Nat→Rat) : old*(x 0)^2 ≤ form rows x := by
  induction rows generalizing old x with
  | nil =>
    have hz : old≤0 := by simpa [check] using valid
    have h := Rat.mul_nonneg (show 0≤ -old by grind) (OrderedRing.sq_nonneg (a:=x 0))
    simp only [form]; grind only
  | cons dc rows ih =>
    rcases dc with ⟨d,c⟩
    simp only [check] at valid
    split at valid
    next positive =>
      have tail := ih _ valid (fun n => x (n+1))
      let p := down (d-old)
      have hp : 0<p := positive
      have rp : c^2/p*p=c^2 := by grind
      have s := OrderedRing.sq_nonneg (a:=p*x 0+c*x 1)
      have l := Rat.mul_nonneg (show 0≤d-old-p by have := down_le (d-old); grind)
                                (OrderedRing.sq_nonneg (a:=x 0))
      have hq : 0≤p*(x 0)^2+2*c*x 0*x 1+(c^2/p)*(x 1)^2 := by
        apply Classical.byContradiction
        intro bad
        have := Rat.mul_lt_mul_of_pos_left (show p*(x 0)^2+2*c*x 0*x 1+(c^2/p)*(x 1)^2<0 by grind) hp
        have ident : p*(p*(x 0)^2+2*c*x 0*x 1+(c^2/p)*(x 1)^2)=(p*x 0+c*x 1)^2 := by grind only
        rw [ident,Rat.mul_zero] at this
        grind only
      simp only [form]
      simp only [Nat.zero_add] at tail
      grind only
    next => contradiction
end Aquila.Pencil
