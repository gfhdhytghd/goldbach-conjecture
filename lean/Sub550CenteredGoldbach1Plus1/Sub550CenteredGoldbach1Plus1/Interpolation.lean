import Sub550CenteredGoldbach1Plus1.ProfileEvidence

namespace AO2.Profile

/-- Scaled surplus at a corner, before the Boolean comparison. -/
def cornerSurplus (p : Params) (xs tags : List Nat) (d h r top : Nat) : Int :=
  (tags.map fun tag =>
    estimate p (tag%16) (tag%256/16+1) (subset xs (tag/256)) h r top).sum +
    (d:Int)*(((h:Int)-p.time)*(scale/2)-(r:Int)*scale)

theorem checked_surplus {p : Params} {xs tags : List Nat} {d h r top : Nat}
    (ok : corner p xs tags d h r top=true) :
    (0:Rat)≤(cornerSurplus p xs tags d h r top:Rat) ∧
    (0<r → (0:Rat)<(cornerSurplus p xs tags d h r top:Rat)) := by
  by_cases zero : r=0
  · have le : 0≤cornerSurplus p xs tags d h r top := by
      simpa [corner,cornerSurplus,zero] using ok
    exact ⟨Rat.intCast_le_intCast.mpr le, by omega⟩
  · have lt : 0<cornerSurplus p xs tags d h r top := by
      simpa [corner,cornerSurplus,zero] using ok
    have positive : (0:Rat)<(cornerSurplus p xs tags d h r top:Rat) := Rat.intCast_lt_intCast.mpr lt
    exact ⟨Rat.le_of_lt positive, fun _ => positive⟩

/-- The minimum of the affine disjunction limbs at a corner is a lower
bound for *each* choice of one limb per group. The hypotheses below compare
one such sum to these four kernel-computed integers. The resulting strict
inequality holds everywhere in the rectangle, including its lower face
when that face has positive cardinality. -/
theorem cell_affine_surplus {p : Params} {xs : List Nat} {q : Rect} {d w : Nat}
    (cell : cellOK p xs q d w=true) {h r a b c : Rat}
    (inside : Contains q h r) (positive : 0<r)
    (limbs : ∀ x, x=q.a ∨ x=q.b → ∀ y, y=q.l ∨ y=q.r →
      (cornerSurplus p xs (unpack 8 w) d x y q.b:Rat)≤a*(x:Rat)+b*(y:Rat)+c) :
    0<a*h+b*r+c := by
  simp only [cellOK,Bool.and_eq_true] at cell
  obtain ⟨hl,hu,rl,ru⟩ := inside
  have tl : 0<q.r := by
    by_cases zero : q.r=0
    · simp [zero] at ru
      grind
    · omega
  have step {u v : Rat} (strict : 0<u) (bound : u≤v) : 0<v := by grind
  have bottomL := checked_surplus cell.1.1.1.2
  have bottomR := checked_surplus cell.1.2
  have topL := (checked_surplus cell.1.1.2).2 tl
  have topR := (checked_surplus cell.2).2 tl
  apply affine_rectangle hl hu rl ru positive
  · exact Rat.le_trans bottomL.1 (limbs _ (.inl rfl) _ (.inl rfl))
  · exact Rat.le_trans bottomR.1 (limbs _ (.inr rfl) _ (.inl rfl))
  · exact step topL (limbs _ (.inl rfl) _ (.inr rfl))
  · exact step topR (limbs _ (.inr rfl) _ (.inr rfl))
  · intro lower
    have pos : 0<q.l := Rat.natCast_lt_natCast.mp lower
    exact ⟨step (bottomL.2 pos) (limbs _ (.inl rfl) _ (.inl rfl)),
           step (bottomR.2 pos) (limbs _ (.inr rfl) _ (.inl rfl))⟩
  · exact Rat.natCast_nonneg

/-- Every stored profile yields an interior large-value inequality for every
choice of its affine large-value limbs dominating the recorded corner minima. -/
theorem entry_affine_surplus {p : Params} (e : Entry p) {h r : Rat}
    (lo : (p.time:Rat)≤h) (hi : h≤(p.top:Rat)) (pos : 0<r) (diag : r≤h) :
    ∃ q d w, Contains q h r ∧ cellOK p e.lengths q d w=true ∧
      ∀ a b c : Rat, (∀ x, x=q.a ∨ x=q.b → ∀ y, y=q.l ∨ y=q.r →
        (cornerSurplus p e.lengths (unpack 8 w) d x y q.b:Rat)≤a*(x:Rat)+b*(y:Rat)+c) →
        0<a*h+b*r+c := by
  obtain ⟨q,d,w,inside,cell⟩ := entry_covers_strip e lo hi (Rat.le_of_lt pos) diag
  exact ⟨q,d,w,inside,cell,fun _ _ _ limbs => cell_affine_surplus cell inside pos limbs⟩

theorem cgl_lower {p h r v x : Rat}
    (input : r≤2*v ∨ 2*r≤h-2*p+8*v ∨ 5*r≤5*h-8*p+20*v)
    (a : 2*x≤r) (b : 8*x≤2*r+2*p-h) (c : 20*x≤5*r+8*p-5*h) : x≤v := by
  rcases input with i|i|i <;> grind

end AO2.Profile
