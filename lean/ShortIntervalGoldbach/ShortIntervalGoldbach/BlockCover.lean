import ShortIntervalGoldbach.Basic

namespace ShortIntervalGoldbach
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast

variable {R : Type} [Field R] [LE R] [LT R] [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R]

theorem RealScale.floor_mono (s : RealScale R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) :
    s.floorNat a ≤ s.floorNat b := by
  have h := Std.lt_of_le_of_lt (Std.le_trans (s.floor_le a ha) hab) (s.lt_succ b)
  have := OrderedRing.lt_of_natCast_lt_natCast _ _ h
  omega

theorem midpoint_mem (s : RealScale R) {a b : R} (ha : 0 ≤ a) (hab : a ≤ b) (n : Nat) :
    n ∈ midpoints s a b ↔ a < (n:R) ∧ (n:R) ≤ b := by
  have hf := s.floor_mono ha hab
  have fa := s.floor_le a ha
  have fb := s.floor_le b (Std.le_trans ha hab)
  have sa := s.lt_succ a
  have sb := s.lt_succ b
  simp only [midpoints, List.mem_range'_1]
  constructor
  · intro ⟨hl,hu⟩
    have h₁ := OrderedRing.natCast_le_natCast_of_le (R := R) _ _ hl
    have h₂ := OrderedRing.natCast_le_natCast_of_le (R := R) n (s.floorNat b) (by omega)
    exact ⟨Std.lt_of_lt_of_le sa h₁, Std.le_trans h₂ fb⟩
  · intro ⟨hl,hu⟩
    have h₁ := OrderedRing.lt_of_natCast_lt_natCast _ _ (Std.lt_of_le_of_lt fa hl)
    have h₂ := OrderedRing.lt_of_natCast_lt_natCast _ _ (Std.lt_of_le_of_lt hu sb)
    omega

omit [LawfulOrderLT R] [IsLinearOrder R] [OrderedRing R] in
theorem midpoint_nodup (s : RealScale R) (a b : R) : (midpoints s a b).Nodup :=
  List.nodup_range'

theorem midpoint_append (s : RealScale R) {a b c : R} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbc : b ≤ c) : midpoints s a b ++ midpoints s b c = midpoints s a c := by
  have := s.floor_mono ha hab
  have := s.floor_mono (Std.le_trans ha hab) hbc
  unfold midpoints
  have hb : s.floorNat b+1 = (s.floorNat a+1)+(s.floorNat b-s.floorNat a) := by omega
  rw [hb, List.range'_append_1]
  congr 1
  omega

structure BlockInterval (X h a b : R) : Prop where
  left : X/2 ≤ a
  ordered : a ≤ b
  right : b ≤ X
  width : b-a ≤ h/2

theorem BlockInterval.centered {X h a b : R} (I : BlockInterval X h a b)
    {n : Nat} (hn : a < (n:R) ∧ (n:R) ≤ b) :
    InWindow ((a+b)/2) (h/4) n := by
  have := I.width
  unfold InWindow
  grind

/-- Every positive-weight prime pair in the block is a centered pair at n. -/
theorem no_local_pair {x h H : R} {n : Nat} (close : InWindow x (h/4) n)
    (width : 5*h/4 ≤ H) (he : exceptional H n = true) : ¬ PrimePair x h n := by
  intro ⟨p,q,hp,hq,hs,wp,wq⟩
  apply exceptional_spec.mp he
  refine ⟨p,q,hp,hq,hs,?_,?_⟩ <;> unfold InWindow at * <;> grind

/-- A capped last edge also handles exact multiples of the step. In that
case the final list is empty. -/
noncomputable def edge (X h : R) (j : Nat) : R := by
  classical
  let z := X/2+(j:R)*h/2
  exact if z ≤ X then z else X

theorem edge_start {X h : R} (hx : 0 ≤ X) : edge X h 0 = X/2 := by
  simp only [edge, Semiring.natCast_zero, Semiring.zero_mul]
  split <;> grind

theorem edge_step {X h : R} (hx : 0 ≤ X) (hh : 0 ≤ h) (j : Nat) :
    BlockInterval X h (edge X h j) (edge X h (j+1)) := by
  have hn := OrderedRing.natCast_nonneg (R := R) (a := j)
  have hm := OrderedRing.mul_nonneg hn hh
  unfold edge
  simp only [Semiring.natCast_succ]
  split <;> split <;> constructor <;> grind

/-- Aggregate any uniform per-block budget. Multiplication by h preserves
the ceiling correction even at a nonintegral endpoint. -/
theorem cover_aggregate (s : RealScale R) {X H h per : R}
    (hx : 0 < X) (hh : 0 < h) (hp : 0 ≤ per)
    (one : ∀ a b, BlockInterval X h a b →
      ((midpoints s a b).countP (exceptional H) : R) ≤ per) :
    (shortCount s X H : R)*h ≤ (X+h)*per := by
  let N := s.floorNat (X/h) + 1
  have xh := Field.div_mul_cancel (x := X) (Preorder.ne_of_gt hh)
  have hxh : 0 ≤ X/h := by
    apply (Field.IsOrdered.mul_le_mul_iff_of_pos_right (c := h) hh).mp
    grind
  have fl := s.floor_le (X/h) hxh
  have su := s.lt_succ (X/h)
  have above := OrderedRing.mul_le_mul_of_nonneg_right (Preorder.le_of_lt su) (Preorder.le_of_lt hh)
  have below := OrderedRing.mul_le_mul_of_nonneg_right fl (Preorder.le_of_lt hh)
  have hn : (N:R)*h ≤ X+h := by dsimp [N]; rw [Semiring.natCast_succ]; grind
  rw [xh] at above
  have endBound : X ≤ (N:R)*h := above
  have finish {y : R} (hy : X ≤ y) : X ≤ X/2+y/2 := by
    have := OrderedRing.mul_le_mul_of_nonneg_right hy (by grind : (0:R) ≤ 1/2)
    grind
  have last : edge X h N = X := by
    simp only [edge]
    split
    · exact Std.le_antisymm ‹_› (finish endBound)
    · rfl
  have count (j : Nat) :
      ((midpoints s (X/2) (edge X h j)).countP (exceptional H) : R) ≤ (j:R)*per := by
    induction j with
    | zero =>
      rw [edge_start (Preorder.le_of_lt hx)]
      simp [midpoints, Semiring.natCast_zero, Semiring.zero_mul]
    | succ j ih =>
      have I := edge_step (Preorder.le_of_lt hx) (Preorder.le_of_lt hh) j
      have ha := one _ _ I
      rw [← midpoint_append s (by grind : 0 ≤ X/2) I.left I.ordered,
        List.countP_append, Semiring.natCast_add, Semiring.natCast_succ]
      grind
  have done := count N
  rw [last] at done
  have h₁ := OrderedRing.mul_le_mul_of_nonneg_right done (Preorder.le_of_lt hh)
  have h₂ := OrderedRing.mul_le_mul_of_nonneg_right hn hp
  unfold shortCount
  grind

theorem total_scale (K : List Nat) (c : R) (f : Nat → R) :
    total K (fun n => c*f n) = c*total K f := by
  induction K with
  | nil => simp [total, Semiring.mul_zero]
  | cons n ns ih => simp only [total, List.map_cons, List.sum_cons] at ih ⊢; grind

omit [LawfulOrderLT R] in
theorem total_mono (K : List Nat) {f g : Nat → R} (hle : ∀ n ∈ K, f n ≤ g n) :
    total K f ≤ total K g := by
  induction K with
  | nil => simp [total, le_refl]
  | cons n ns ih =>
    have tail := ih (fun i hi => hle i (by simp [hi]))
    exact OrderedAdd.add_le_add (hle n (by simp)) tail

/-- Weighted Markov and the squared Fourier gap on the same frequency
list. The imaginary part is retained in the nonnegative energy. -/
theorem two_budget_count (K : List Nat) (E : Nat → Bool) (cost : Nat → R)
    (S M : Nat → Coefficient R) {delta gap wt we : R}
    (hδ : 0 ≤ wt) (hg : 0 ≤ we) (hgap : 0 ≤ gap)
    (tailUnit : 1 ≤ wt*delta) (energyUnit : 1 ≤ we*gap^2)
    (positive : ∀ n ∈ K, 0 ≤ cost n)
    (alternative : ∀ n ∈ K, E n = true →
      delta ≤ cost n ∨ gap ≤ (M n).re-(S n).re) :
    (K.countP E : R) ≤ wt*total K cost + we*energy K S M := by
  induction K with
  | nil => simp [total, energy, Semiring.natCast_zero, Semiring.mul_zero, Semiring.add_zero, le_refl]
  | cons n ns ih =>
    have tail := ih (fun i hi => positive i (by simp [hi]))
      (fun i hi => alternative i (by simp [hi]))
    have hc := positive n (by simp)
    have hcost := OrderedRing.mul_nonneg hδ hc
    have hi := OrderedRing.sq_nonneg (a := (M n).im-(S n).im)
    have hr := OrderedRing.sq_nonneg (a := (M n).re-(S n).re)
    have hd : 0 ≤ distanceSq (S n) (M n) := by unfold distanceSq; grind
    have he := OrderedRing.mul_nonneg hg hd
    by_cases hn : E n = true
    · have unit : 1 ≤ wt*cost n + we*distanceSq (S n) (M n) := by
        rcases alternative n (by simp) hn with h | h
        · have := OrderedRing.mul_le_mul_of_nonneg_left h hδ
          grind
        · have sq := sq_mono hgap h
          have d : gap^2 ≤ distanceSq (S n) (M n) := by unfold distanceSq; grind
          have := OrderedRing.mul_le_mul_of_nonneg_left d hg
          grind
      simp only [energy, total, List.map_cons, List.sum_cons] at tail ⊢
      simp [hn, Semiring.natCast_succ]
      grind
    · simp only [energy, total, List.map_cons, List.sum_cons] at tail ⊢
      simp [hn]
      grind

theorem shortCount_mono_window (s : RealScale R) (X : R) {h H : R} (hle : h ≤ H) :
    shortCount s X H ≤ shortCount s X h := by
  unfold shortCount
  apply List.countP_mono_left
  intro n _ hn
  apply exceptional_spec.mpr
  intro ⟨p,q,hp,hq,hs,wp,wq⟩
  apply exceptional_spec.mp hn
  refine ⟨p,q,hp,hq,hs,?_,?_⟩ <;> unfold InWindow at * <;> grind

end ShortIntervalGoldbach
