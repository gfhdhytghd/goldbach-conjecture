import Sub550CenteredGoldbach1Plus1.ProfileSound

namespace AO2.Profile
open Std

def Contains (q : Rect) (h ρ : Rat) : Prop :=
  (q.a : Rat)≤h ∧ h≤q.b ∧ (q.l : Rat)≤ρ ∧ ρ≤q.r

private theorem natMin (a b : Nat) : ((min a b : Nat) : Rat) = min (a:Rat) (b:Rat) := by
  rcases Nat.le_total a b with t|t
  · rw [Nat.min_eq_left t]
    exact Rat.le_antisymm (le_min_iff.mpr ⟨Rat.le_refl,Rat.natCast_le_natCast.mpr t⟩) min_le_left
  · rw [Nat.min_eq_right t]
    exact Rat.le_antisymm (le_min_iff.mpr ⟨Rat.natCast_le_natCast.mpr t,Rat.le_refl⟩) min_le_right

/-- Splitting a height band still covers points below the diagonal ρ=h. -/
private theorem height_split (p : Params) (a b m l r : Nat) (h ρ : Rat)
    (inside : Contains (rect p a b l r) h ρ) (diag : ρ≤h) :
    Contains (rect p a m l r) h ρ ∨ Contains (rect p m b l r) h ρ := by
  simp only [Contains,rect,natMin] at inside ⊢
  by_cases hm : h≤min (p.top:Rat) ((p.time+m*p.hStep:Nat):Rat)
  · left
    exact ⟨inside.1,hm,inside.2.2.1,le_min_iff.mpr ⟨(Rat.le_trans diag hm),
      (Rat.le_trans inside.2.2.2 min_le_right)⟩⟩
  · right
    exact ⟨by grind,inside.2⟩

private theorem level_split (p : Params) (a b m l r : Nat) (h ρ : Rat)
    (inside : Contains (rect p a b l r) h ρ) :
    Contains (rect p a b l m) h ρ ∨ Contains (rect p a b m r) h ρ := by
  simp only [Contains,rect,natMin] at inside ⊢
  by_cases hm : ρ≤((m*p.rStep:Nat):Rat)
  · left
    exact ⟨inside.1,inside.2.1,inside.2.2.1,
      le_min_iff.mpr ⟨(Rat.le_trans inside.2.2.2 min_le_left),hm⟩⟩
  · right
    exact ⟨inside.1,inside.2.1,by grind,inside.2.2.2⟩

/-- Every point of a successfully replayed cell tree lies in a rectangle
with a law that passes all four exact corner tests. -/
theorem point_in_checked_cell (p : Params) (xs : List Nat) (proof : Proof)
    (h ρ : Rat) (diag : ρ≤h) {a b l r : Nat}
    (ok : replay p xs a b l r proof=true) (inside : Contains (rect p a b l r) h ρ) :
    ∃ q den law, Contains q h ρ ∧ cellOK p xs q den law=true := by
  induction proof generalizing a b l r with
  | vac =>
    have gap : (rect p a b l r).r < (rect p a b l r).l := of_decide_eq_true ok
    have strict := Rat.natCast_lt_natCast.mpr gap
    obtain ⟨_,_,low,high⟩ := inside
    grind
  | cell d w => exact ⟨_,d,w,inside,ok⟩
  | heights left right ih jh =>
    simp only [replay,Bool.and_eq_true] at ok
    rcases height_split p a b ((a+b)/2) l r h ρ inside diag with u|u
    · exact ih ok.1.2 u
    · exact jh ok.2 u
  | levels left right ih jh =>
    simp only [replay,Bool.and_eq_true] at ok
    rcases level_split p a b ((l+r)/2) l r h ρ inside with u|u
    · exact ih ok.1.2 u
    · exact jh ok.2 u

theorem gmLong_denominators_exact : ∀ k : Fin 12, ∀ j : Fin 3,
    ([10,2,8,6*(j.val+1),24*(j.val+1)] : List Nat).all
      (fun d => 2794176000%(d*(k.val+1))==0)=true := by decide +kernel

private theorem ceil_times (n k : Nat) (positive : 0<k) :
    n≤((n+k-1)/k)*k := by
  have m := Nat.mod_lt (n+k-1) positive
  have e := Nat.mod_add_div (n+k-1) k
  rw [Nat.mul_comm k] at e
  omega

/-- A lookup covers every rational point in the physical diagonal strip. -/
theorem entry_covers_strip {p : Params} (e : Entry p) {h ρ : Rat}
    (low : (p.time:Rat)≤h) (high : h≤(p.top:Rat)) (positive : 0≤ρ) (diag : ρ≤h) :
    ∃ q den law, Contains q h ρ ∧ cellOK p e.lengths q den law=true := by
  have data := e.checked
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at data
  have ht : p.time≤p.top := by grind
  have hs : 0<p.hStep := by grind
  have rs : 0<p.rStep := by grind
  have height : p.top≤p.time+((p.top-p.time+p.hStep-1)/p.hStep)*p.hStep := by
    have := ceil_times (p.top-p.time) p.hStep hs
    omega
  have level := ceil_times p.top p.rStep rs
  apply point_in_checked_cell p e.lengths e.proof h ρ diag data.2
  simp only [Contains,rect,Nat.min_eq_left height,Nat.min_eq_left level,
    Nat.zero_mul,Nat.add_zero,Nat.min_eq_right ht]
  exact ⟨low,high,positive,Rat.le_trans diag high⟩

end AO2.Profile
